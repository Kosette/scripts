// ==UserScript==
// @name         X/Twitter 图片视频下载按钮
// @namespace    Twitter.downloader
// @version      2.0.0
// @description  拦截页面 GraphQL 数据（支持锁推/NSFW），辅以 DOM 原图提取与 fxtwitter/vxtwitter 回退，支持 ZIP 打包下载全部
// @author       kosette
// @match        https://twitter.com/*
// @match        https://x.com/*
// @connect      api.fxtwitter.com
// @connect      api.vxtwitter.com
// @connect      twimg.com
// @connect      pbs.twimg.com
// @connect      video.twimg.com
// @grant        unsafeWindow
// @grant        GM_xmlhttpRequest
// @grant        GM.xmlHttpRequest
// @grant        GM_download
// @grant        GM.download
// @grant        GM_addStyle
// @grant        GM.addStyle
// @run-at       document-start
// ==/UserScript==

(function () {
  "use strict";

  // ============================================================
  // 配置
  // ============================================================

  const REQUEST_TIMEOUT = 15000;
  const DOWNLOAD_TIMEOUT = 120000;

  // 扩大缓存容量以适配时间线被动拦截（仅存精简媒体列表，内存占用极低）
  const MAX_CACHE_SIZE = 1000;

  // 自定义 UA，便于外部兜底 API 识别并减少风控拦截
  const CUSTOM_UA = "TwitterMediaDownloader/2.0 (+https://x.com)";

  // 获取页面真实 window（油猴沙盒模式下必须通过 unsafeWindow 劫持页面网络请求）
  const pageWindow =
    typeof unsafeWindow !== "undefined" ? unsafeWindow : window;

  // ============================================================
  // 状态
  // ============================================================

  // 统一媒体缓存：key 为 tweetId，value 为 { type, url }[]
  const mediaCache = new Map();

  // 外部 API 并发去重：key 为 tweetId
  const inflight = new Map();

  // 当前菜单的清理函数
  let activeMenuCleanup = null;

  // 扫描防抖
  let debounceTimer = null;

  // ============================================================
  // LRU Cache（按 tweetId 缓存标准化媒体列表）
  // ============================================================

  function getCachedMedia(tweetId) {
    if (!tweetId || !mediaCache.has(tweetId)) {
      return undefined;
    }

    const value = mediaCache.get(tweetId);
    mediaCache.delete(tweetId);
    mediaCache.set(tweetId, value);
    return value;
  }

  function setCachedMedia(tweetId, mediaList) {
    if (!tweetId || !Array.isArray(mediaList) || mediaList.length === 0) {
      return;
    }

    // 防止不完整的精简节点覆盖已有的完整多图/视频记录
    const existing = mediaCache.get(tweetId);
    if (existing && existing.length > mediaList.length) {
      return;
    }

    if (mediaCache.has(tweetId)) {
      mediaCache.delete(tweetId);
    }

    mediaCache.set(tweetId, mediaList);

    while (mediaCache.size > MAX_CACHE_SIZE) {
      const oldestKey = mediaCache.keys().next().value;
      mediaCache.delete(oldestKey);
    }
  }

  // ============================================================
  // 媒体 URL 规范化与工具函数
  // ============================================================

  function isHlsVariant(variant) {
    if (!variant) {
      return false;
    }

    const url = variant.url || "";
    const contentType = variant.content_type || "";

    return /m3u8/i.test(contentType) || /\.m3u8(?:\?|$)/i.test(url);
  }

  function normalizeTwitterImageUrl(url) {
    if (!url) {
      return url;
    }

    try {
      const parsed = new URL(url);
      if (
        parsed.hostname.endsWith("twimg.com") &&
        parsed.pathname.startsWith("/media/")
      ) {
        parsed.searchParams.set("name", "orig");
        return parsed.toString();
      }
    } catch {
      // 忽略解析异常，保留原地址
    }

    return url;
  }

  function pickBestVideoVariant(variants, fallbackUrl = "") {
    if (!Array.isArray(variants) || variants.length === 0) {
      return fallbackUrl;
    }

    const downloadable = variants.filter(
      (variant) => variant && variant.url && !isHlsVariant(variant),
    );

    if (downloadable.length === 0) {
      return fallbackUrl;
    }

    const best = downloadable.reduce((currentBest, candidate) =>
      (candidate.bitrate || 0) > (currentBest.bitrate || 0)
        ? candidate
        : currentBest,
    );

    return best.url || fallbackUrl;
  }

  // ============================================================
  // Tier 1：拦截页面 GraphQL / X API 响应并被动缓存媒体
  // ============================================================

  function isTwitterApiUrl(url) {
    if (!url || typeof url !== "string") {
      return false;
    }

    return (
      url.includes("/i/api/graphql/") ||
      url.includes("/i/api/2/") ||
      url.includes("/i/api/1.1/") ||
      url.includes("api.x.com/") ||
      url.includes("api.twitter.com/")
    );
  }

  function extractMediaFromGraphqlEntities(rawMediaList) {
    if (!Array.isArray(rawMediaList) || rawMediaList.length === 0) {
      return [];
    }

    const result = [];

    for (const item of rawMediaList) {
      if (!item || !item.type) {
        continue;
      }

      if (item.type === "photo") {
        const rawUrl = item.media_url_https || item.media_url;
        if (rawUrl) {
          result.push({
            type: "photo",
            url: normalizeTwitterImageUrl(rawUrl),
          });
        }
        continue;
      }

      if (item.type === "video" || item.type === "animated_gif") {
        const bestUrl = pickBestVideoVariant(item.video_info?.variants);
        if (bestUrl) {
          result.push({
            type: item.type === "animated_gif" ? "gif" : "video",
            url: bestUrl,
          });
        }
      }
    }

    return result;
  }

  function walkAndIndexTweets(node, depth = 0) {
    if (!node || typeof node !== "object" || depth > 40) {
      return;
    }

    if (Array.isArray(node)) {
      for (let i = 0; i < node.length; i++) {
        walkAndIndexTweets(node[i], depth + 1);
      }
      return;
    }

    // 识别 GraphQL Tweet 节点（rest_id + legacy）或 v1.1 节点（id_str + extended_entities/entities）
    let tweetId = null;
    let legacy = null;

    if (
      typeof node.rest_id === "string" &&
      /^\d+$/.test(node.rest_id) &&
      node.legacy &&
      typeof node.legacy === "object"
    ) {
      tweetId = node.rest_id;
      legacy = node.legacy;
    } else if (
      typeof node.id_str === "string" &&
      /^\d+$/.test(node.id_str) &&
      (node.extended_entities || node.entities)
    ) {
      tweetId = node.id_str;
      legacy = node;
    }

    if (tweetId && legacy) {
      const rawMedia =
        legacy.extended_entities?.media || legacy.entities?.media;
      const mediaList = extractMediaFromGraphqlEntities(rawMedia);
      if (mediaList.length > 0) {
        setCachedMedia(tweetId, mediaList);
      }
    }

    // 继续向下遍历（覆盖 retweeted_status_result、quoted_status_result、TweetWithVisibilityResults 等）
    for (const key in node) {
      if (!Object.prototype.hasOwnProperty.call(node, key)) {
        continue;
      }

      const child = node[key];
      if (child && typeof child === "object") {
        walkAndIndexTweets(child, depth + 1);
      }
    }
  }

  function ingestApiResponseText(text) {
    if (!text || typeof text !== "string") {
      return;
    }

    // 快速过滤：不含媒体字段的响应跳过 JSON.parse，避免性能开销
    if (
      !text.includes('"extended_entities"') &&
      !text.includes('"media_url_https"') &&
      !text.includes('"video_info"')
    ) {
      return;
    }

    try {
      const data = JSON.parse(text);
      walkAndIndexTweets(data);
    } catch {
      // 忽略非标准 JSON 响应
    }
  }

  function installNetworkInterceptors() {
    if (pageWindow.__twDlNetworkHooked) {
      return;
    }
    pageWindow.__twDlNetworkHooked = true;

    // 1. 劫持 XMLHttpRequest
    try {
      const XHRProto = pageWindow.XMLHttpRequest?.prototype;
      if (XHRProto && typeof XHRProto.open === "function") {
        const origOpen = XHRProto.open;
        const origSend = XHRProto.send;

        XHRProto.open = function (method, url) {
          try {
            this.__twDlUrl = typeof url === "string" ? url : String(url || "");
          } catch {}
          return origOpen.apply(this, arguments);
        };

        XHRProto.send = function () {
          try {
            if (this.__twDlUrl && isTwitterApiUrl(this.__twDlUrl)) {
              this.addEventListener(
                "load",
                function () {
                  try {
                    if (this.status < 200 || this.status >= 300) {
                      return;
                    }

                    if (
                      this.responseType === "" ||
                      this.responseType === "text"
                    ) {
                      ingestApiResponseText(this.responseText);
                    } else if (this.responseType === "json" && this.response) {
                      walkAndIndexTweets(this.response);
                    }
                  } catch {}
                },
                { once: true },
              );
            }
          } catch {}
          return origSend.apply(this, arguments);
        };
      }
    } catch (error) {
      console.warn("[Twitter Downloader] XHR hook failed:", error);
    }

    // 2. 劫持 fetch
    try {
      const origFetch = pageWindow.fetch;
      if (typeof origFetch === "function") {
        pageWindow.fetch = function (input) {
          let url = "";
          try {
            url =
              typeof input === "string"
                ? input
                : input && typeof input.url === "string"
                  ? input.url
                  : "";
          } catch {}

          const promise = origFetch.apply(this, arguments);

          if (url && isTwitterApiUrl(url)) {
            promise
              .then((response) => {
                try {
                  if (response && response.ok) {
                    response
                      .clone()
                      .text()
                      .then((text) => {
                        try {
                          ingestApiResponseText(text);
                        } catch {}
                      })
                      .catch(() => {});
                  }
                } catch {}
              })
              .catch(() => {});
          }

          return promise;
        };
      }
    } catch (error) {
      console.warn("[Twitter Downloader] fetch hook failed:", error);
    }
  }

  // 在 document-start 阶段立即安装网络拦截器
  installNetworkInterceptors();

  // ============================================================
  // GM API 兼容层
  // ============================================================

  function gmXHR(details) {
    if (typeof GM_xmlhttpRequest === "function") {
      return new Promise((resolve, reject) => {
        GM_xmlhttpRequest({
          ...details,
          onload: (response) => resolve(response),
          onerror: (err) => reject(new Error(err?.error || "Network error")),
          ontimeout: () => reject(new Error("Timeout")),
        });
      });
    }

    if (typeof GM !== "undefined" && typeof GM.xmlHttpRequest === "function") {
      return new Promise((resolve, reject) => {
        const result = GM.xmlHttpRequest({
          ...details,
          onload: (response) => resolve(response),
          onerror: (err) => reject(new Error(err?.error || "Network error")),
          ontimeout: () => reject(new Error("Timeout")),
        });

        if (result && typeof result.then === "function") {
          result.then(resolve, (err) =>
            reject(new Error(err?.error || err?.message || "Network error")),
          );
        }
      });
    }

    return fetch(details.url, {
      method: details.method || "GET",
    }).then(async (response) => {
      if (details.responseType === "arraybuffer") {
        return {
          status: response.status,
          response: await response.arrayBuffer(),
        };
      }

      return {
        status: response.status,
        responseText: await response.text(),
      };
    });
  }

  function gmGet(url) {
    return gmXHR({
      method: "GET",
      url,
      anonymous: true,
      headers: {
        Accept: "application/json",
        "User-Agent": CUSTOM_UA,
        Referer: "",
        Origin: "",
      },
      timeout: REQUEST_TIMEOUT,
    }).then((response) => {
      if (response.status >= 200 && response.status < 300) {
        try {
          return JSON.parse(response.responseText);
        } catch (error) {
          throw new Error("JSON parse error: " + error.message);
        }
      }

      const snippet = String(response.responseText || "")
        .replace(/\s+/g, " ")
        .slice(0, 120);
      throw new Error(
        `HTTP ${response.status}${snippet ? ` - ${snippet}` : ""}`,
      );
    });
  }

  function gmGetBuffer(url) {
    return gmXHR({
      method: "GET",
      url,
      anonymous: true,
      headers: {
        Referer: "",
        Origin: "",
      },
      responseType: "arraybuffer",
      timeout: DOWNLOAD_TIMEOUT,
    }).then((response) => {
      if (
        response.status >= 200 &&
        response.status < 300 &&
        response.response
      ) {
        return response.response;
      }

      throw new Error("HTTP " + response.status);
    });
  }

  function gmDownload(details) {
    if (typeof GM_download === "function") {
      return new Promise((resolve, reject) => {
        GM_download({
          ...details,
          onload: () => resolve(),
          onerror: (error) => reject(error),
          ontimeout: () => reject(new Error("Download timeout")),
        });
      });
    }

    if (typeof GM !== "undefined" && typeof GM.download === "function") {
      return new Promise((resolve, reject) => {
        const result = GM.download({
          ...details,
          onload: () => resolve(),
          onerror: (error) => reject(error),
          ontimeout: () => reject(new Error("Download timeout")),
        });

        if (result && typeof result.then === "function") {
          result.then(resolve, reject);
        }
      });
    }

    return Promise.reject(new Error("GM_download is unavailable"));
  }

  // ============================================================
  // Tier 2：DOM 原图兜底（仅纯图片推文，自动排除引用推文与视频推文）
  // ============================================================

  function isInsideQuotedTweet(el, article, mainTweetId) {
    let cur = el;

    while (cur && cur !== article) {
      if (cur.tagName === "A") {
        const info = parseStatusFromUrl(cur.href);
        if (info && info.tweetId !== mainTweetId) {
          return true;
        }
      }

      // X 的引用推文卡片通常是 div[role="link"]，内部包含另一条推文的链接或时间
      if (cur.tagName === "DIV" && cur.getAttribute("role") === "link") {
        const links = cur.querySelectorAll('a[href*="/status/"]');
        for (const link of links) {
          const info = parseStatusFromUrl(link.href);
          if (info && info.tweetId !== mainTweetId) {
            return true;
          }
        }
      }

      cur = cur.parentElement;
    }

    return false;
  }

  function extractMediaFromDom(article, tweetId) {
    if (!article) {
      return null;
    }

    // 若主推文本身包含视频/GIF 播放器，放弃 DOM 兜底，交由外部 API 获取 MP4
    const videoNodes = article.querySelectorAll(
      'video, [data-testid="videoPlayer"], [data-testid="videoComponent"]',
    );
    for (const node of videoNodes) {
      if (!isInsideQuotedTweet(node, article, tweetId)) {
        return null;
      }
    }

    const imgNodes = article.querySelectorAll(
      'img[src*="pbs.twimg.com/media/"]',
    );
    const seen = new Set();
    const mediaList = [];

    for (const img of imgNodes) {
      if (isInsideQuotedTweet(img, article, tweetId)) {
        continue;
      }

      const url = normalizeTwitterImageUrl(img.src);
      if (url && !seen.has(url)) {
        seen.add(url);
        mediaList.push({
          type: "photo",
          url,
        });
      }
    }

    return mediaList.length > 0 ? mediaList : null;
  }

  // ============================================================
  // Tier 3：外部 API 回退（FxTwitter v2 -> FxTwitter v1 -> vxTwitter）
  // ============================================================

  function isValidExternalResponse(json) {
    if (!json || typeof json !== "object") {
      return false;
    }

    if (json.status || json.tweet) {
      return true;
    }

    if (
      Array.isArray(json.media_extended) ||
      Array.isArray(json.mediaURLs) ||
      typeof json.tweetID === "string"
    ) {
      return true;
    }

    return false;
  }

  function extractMediaFromExternalJson(tweetJson) {
    const mediaList = [];

    // 1. FxTwitter v2 (status) / v1 (tweet)
    const fxTweet = tweetJson?.status || tweetJson?.tweet;

    if (fxTweet) {
      const fxMedia = fxTweet.media || {};
      const fxAll = Array.isArray(fxMedia.all)
        ? fxMedia.all
        : [
            ...(Array.isArray(fxMedia.photos) ? fxMedia.photos : []),
            ...(Array.isArray(fxMedia.videos) ? fxMedia.videos : []),
          ];

      for (const item of fxAll) {
        if (!item || !item.type) {
          continue;
        }

        if (item.type === "photo") {
          const url = item.url || item.media_url_https || item.media_url;
          if (url) {
            mediaList.push({
              type: "photo",
              url: normalizeTwitterImageUrl(url),
            });
          }
          continue;
        }

        if (item.type === "video" || item.type === "gif") {
          const bestUrl = pickBestVideoVariant(item.variants, item.url);
          if (bestUrl) {
            mediaList.push({
              type: item.type,
              url: bestUrl,
            });
          }
        }
      }

      return mediaList;
    }

    // 2. vxTwitter: media_extended
    const vxMedia = tweetJson?.media_extended;

    if (Array.isArray(vxMedia) && vxMedia.length > 0) {
      for (const item of vxMedia) {
        if (!item || !item.url) {
          continue;
        }

        const rawType = String(item.type || "").toLowerCase();

        if (rawType === "image" || rawType === "photo") {
          mediaList.push({
            type: "photo",
            url: normalizeTwitterImageUrl(item.url),
          });
        } else if (rawType === "gif" || rawType === "animated_gif") {
          mediaList.push({
            type: "gif",
            url: item.url,
          });
        } else if (rawType === "video") {
          mediaList.push({
            type: "video",
            url: item.url,
          });
        }
      }

      return mediaList;
    }

    // 3. vxTwitter 兜底: mediaURLs
    if (Array.isArray(tweetJson?.mediaURLs)) {
      for (const url of tweetJson.mediaURLs) {
        if (!url) {
          continue;
        }

        const isVideo =
          /\.(mp4|mov|webm)(?:\?|$)/i.test(url) ||
          /video\.twimg\.com/i.test(url);

        mediaList.push({
          type: isVideo ? "video" : "photo",
          url: isVideo ? url : normalizeTwitterImageUrl(url),
        });
      }
    }

    return mediaList;
  }

  async function fetchMediaFromExternalApis(username, tweetId) {
    if (inflight.has(tweetId)) {
      return inflight.get(tweetId);
    }

    const encodedUser = encodeURIComponent(username);
    const encodedId = encodeURIComponent(tweetId);

    const endpoints = [
      {
        name: "fxtwitter-v2",
        url: `https://api.fxtwitter.com/2/status/${encodedId}`,
      },
      {
        name: "fxtwitter-v1",
        url: `https://api.fxtwitter.com/${encodedUser}/status/${encodedId}`,
      },
      {
        name: "vxtwitter",
        url: `https://api.vxtwitter.com/${encodedUser}/status/${encodedId}`,
      },
    ];

    const promise = (async () => {
      const errors = [];

      for (const endpoint of endpoints) {
        try {
          const json = await gmGet(endpoint.url);

          if (isValidExternalResponse(json)) {
            const mediaList = extractMediaFromExternalJson(json);
            if (mediaList.length > 0) {
              setCachedMedia(tweetId, mediaList);
            }
            return mediaList;
          }

          console.warn(
            `[Twitter Downloader] ${endpoint.name} malformed:`,
            json,
          );
          errors.push(`${endpoint.name}: Malformed response`);
        } catch (error) {
          const msg = error?.message || String(error);
          console.warn(`[Twitter Downloader] ${endpoint.name} failed:`, msg);
          errors.push(`${endpoint.name}: ${msg}`);
        }
      }

      throw new Error(errors.join(" | ") || "All APIs failed");
    })();

    inflight.set(tweetId, promise);

    try {
      return await promise;
    } finally {
      inflight.delete(tweetId);
    }
  }

  // 统一三级媒体获取入口
  async function resolveTweetMedia(article, username, tweetId) {
    // Tier 1：本地 GraphQL 拦截缓存（或之前外部 API 缓存）
    const cached = getCachedMedia(tweetId);
    if (cached && cached.length > 0) {
      return cached;
    }

    // Tier 2：DOM 纯图片原图兜底
    const domMedia = extractMediaFromDom(article, tweetId);
    if (domMedia && domMedia.length > 0) {
      setCachedMedia(tweetId, domMedia);
      return domMedia;
    }

    // Tier 3：外部 API 最终回退
    return fetchMediaFromExternalApis(username, tweetId);
  }

  // ============================================================
  // 文件扩展名与文件名处理
  // ============================================================

  function guessExt(url, mediaType = "") {
    try {
      const parsed = new URL(url);

      const format = parsed.searchParams.get("format");
      if (format && /^[a-zA-Z0-9]{1,5}$/.test(format)) {
        return format.toLowerCase();
      }

      const filename = parsed.pathname.split("/").pop() || "";
      const ext = filename.includes(".") ? filename.split(".").pop() : "";
      if (ext && ext.length <= 5 && /^[a-zA-Z0-9]+$/.test(ext)) {
        return ext.toLowerCase();
      }
    } catch {
      // 使用默认类型
    }

    switch (mediaType) {
      case "photo":
        return "jpg";
      case "gif":
      case "video":
        return "mp4";
      default:
        return "bin";
    }
  }

  function sanitizeFilename(value) {
    return String(value)
      .replace(/[\\/:*?"<>|]/g, "_")
      .replace(/\s+/g, "_")
      .slice(0, 180);
  }

  function buildFilename(username, tweetId, mediaType, index, total, url) {
    const ext = guessExt(url, mediaType);
    const suffix = total > 1 ? `_${index + 1}` : "";
    return sanitizeFilename(
      `${username}_${tweetId}_${mediaType}${suffix}.${ext}`,
    );
  }

  // ============================================================
  // ZIP 打包（无依赖，store 模式不压缩）
  // ============================================================

  const CRC_TABLE = (() => {
    const table = new Uint32Array(256);

    for (let i = 0; i < 256; i++) {
      let c = i;
      for (let k = 0; k < 8; k++) {
        c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
      }
      table[i] = c >>> 0;
    }

    return table;
  })();

  function crc32(bytes) {
    let crc = 0xffffffff;
    for (let i = 0; i < bytes.length; i++) {
      crc = CRC_TABLE[(crc ^ bytes[i]) & 0xff] ^ (crc >>> 8);
    }
    return (crc ^ 0xffffffff) >>> 0;
  }

  function createZipBlob(files) {
    const encoder = new TextEncoder();
    const now = new Date();

    const dosTime =
      (now.getHours() << 11) |
      (now.getMinutes() << 5) |
      (now.getSeconds() >> 1);

    const dosDate =
      ((now.getFullYear() - 1980) << 9) |
      ((now.getMonth() + 1) << 5) |
      now.getDate();

    const parts = [];
    const centralParts = [];

    let offset = 0;
    let centralSize = 0;

    for (const file of files) {
      const nameBytes = encoder.encode(file.name);
      const data = file.data;
      const crc = crc32(data);

      const local = new Uint8Array(30 + nameBytes.length);
      const lv = new DataView(local.buffer);

      lv.setUint32(0, 0x04034b50, true);
      lv.setUint16(4, 20, true);
      lv.setUint16(6, 0x0800, true);
      lv.setUint16(8, 0, true);
      lv.setUint16(10, dosTime, true);
      lv.setUint16(12, dosDate, true);
      lv.setUint32(14, crc, true);
      lv.setUint32(18, data.length, true);
      lv.setUint32(22, data.length, true);
      lv.setUint16(26, nameBytes.length, true);
      lv.setUint16(28, 0, true);
      local.set(nameBytes, 30);

      parts.push(local, data);

      const central = new Uint8Array(46 + nameBytes.length);
      const cv = new DataView(central.buffer);

      cv.setUint32(0, 0x02014b50, true);
      cv.setUint16(4, 20, true);
      cv.setUint16(6, 20, true);
      cv.setUint16(8, 0x0800, true);
      cv.setUint16(10, 0, true);
      cv.setUint16(12, dosTime, true);
      cv.setUint16(14, dosDate, true);
      cv.setUint32(16, crc, true);
      cv.setUint32(20, data.length, true);
      cv.setUint32(24, data.length, true);
      cv.setUint16(28, nameBytes.length, true);
      cv.setUint16(30, 0, true);
      cv.setUint16(32, 0, true);
      cv.setUint16(34, 0, true);
      cv.setUint16(36, 0, true);
      cv.setUint32(38, 0, true);
      cv.setUint32(42, offset, true);
      central.set(nameBytes, 46);

      centralParts.push(central);

      centralSize += central.length;
      offset += local.length + data.length;
    }

    const eocd = new Uint8Array(22);
    const ev = new DataView(eocd.buffer);

    ev.setUint32(0, 0x06054b50, true);
    ev.setUint16(4, 0, true);
    ev.setUint16(6, 0, true);
    ev.setUint16(8, files.length, true);
    ev.setUint16(10, files.length, true);
    ev.setUint32(12, centralSize, true);
    ev.setUint32(16, offset, true);
    ev.setUint16(20, 0, true);

    return new Blob([...parts, ...centralParts, eocd], {
      type: "application/zip",
    });
  }

  function saveBlob(blob, filename) {
    const objectUrl = URL.createObjectURL(blob);

    const anchor = document.createElement("a");
    anchor.href = objectUrl;
    anchor.download = filename;
    anchor.style.display = "none";

    document.body.appendChild(anchor);
    anchor.click();
    anchor.remove();

    setTimeout(() => URL.revokeObjectURL(objectUrl), 30000);
  }

  // ============================================================
  // 下载（GM_download -> GM_xmlhttpRequest Blob -> 新标签页兜底）
  // ============================================================

  async function downloadFile(url, filename) {
    try {
      await gmDownload({
        url,
        name: filename,
        saveAs: false,
      });
      return;
    } catch (error) {
      console.warn(
        "[Twitter Downloader] GM_download failed, trying Blob fallback:",
        error,
      );
    }

    try {
      const buffer = await gmGetBuffer(url);
      saveBlob(new Blob([buffer]), filename);
      return;
    } catch (error) {
      console.warn(
        "[Twitter Downloader] Blob fallback failed, opening link:",
        error,
      );
    }

    const anchor = document.createElement("a");
    anchor.href = url;
    anchor.download = filename;
    anchor.target = "_blank";
    anchor.rel = "noopener";

    document.body.appendChild(anchor);
    anchor.click();
    anchor.remove();
  }

  async function downloadAllAsZip(btn, username, tweetId, mediaList) {
    if (btn.classList.contains("loading")) {
      return;
    }

    const originalTitle = btn.title;
    const originalText = btn.textContent;

    const total = mediaList.length;
    let done = 0;

    const updateProgress = () => {
      btn.textContent = `${done}/${total}`;
      btn.title = `正在下载 ${done}/${total} ...`;
    };

    btn.classList.remove("error");
    btn.classList.add("loading", "packing");
    updateProgress();

    let resetDelay = 1000;

    try {
      const results = await Promise.all(
        mediaList.map(async (media, index) => {
          const filename = buildFilename(
            username,
            tweetId,
            media.type,
            index,
            total,
            media.url,
          );

          try {
            const buffer = await gmGetBuffer(media.url);
            return {
              name: filename,
              data: new Uint8Array(buffer),
            };
          } catch (error) {
            console.warn(
              "[Twitter Downloader] Failed to fetch:",
              media.url,
              error,
            );
            return null;
          } finally {
            done++;
            updateProgress();
          }
        }),
      );

      const files = results.filter(Boolean);

      if (files.length === 0) {
        throw new Error("所有文件下载失败");
      }

      btn.textContent = "…";
      btn.title = "正在打包...";

      const blob = createZipBlob(files);
      saveBlob(blob, sanitizeFilename(`${username}_${tweetId}.zip`));

      const failedCount = total - files.length;

      if (failedCount > 0) {
        btn.classList.add("error");
        btn.title = `已打包 ${files.length} 个文件，${failedCount} 个下载失败`;
        resetDelay = 3500;
      } else {
        btn.title = `已打包 ${files.length} 个文件`;
      }
    } catch (error) {
      console.error("[Twitter Downloader] ZIP failed:", error);

      btn.classList.add("error");
      btn.title = "打包失败: " + (error?.message || "未知错误");
      resetDelay = 3500;
    } finally {
      btn.classList.remove("loading", "packing");
      btn.textContent = originalText;

      setTimeout(() => {
        btn.classList.remove("error");
        btn.title = originalTitle;
      }, resetDelay);
    }
  }

  // ============================================================
  // 样式注入（兼容 document-start 与 GM.addStyle）
  // ============================================================

  function injectStyles() {
    const css = `
      .tw-dl-wrap {
        display: flex;
        align-items: center;
        justify-content: center;
        flex: 0 0 auto;
      }

      .tw-dl-btn {
        display: inline-flex;
        align-items: center;
        justify-content: center;
        width: 34.75px;
        height: 34.75px;
        border-radius: 50%;
        cursor: pointer;
        color: rgb(113, 118, 123);
        transition: background-color 0.2s, color 0.2s, opacity 0.2s;
        user-select: none;
        font-size: 15px;
        box-sizing: border-box;
      }

      .tw-dl-btn:hover {
        background-color: rgba(29, 155, 240, 0.1);
        color: rgb(29, 155, 240);
      }

      .tw-dl-btn.loading {
        opacity: 0.5;
        cursor: wait;
      }

      .tw-dl-btn.packing {
        font-size: 11px;
        opacity: 0.8;
        color: rgb(29, 155, 240);
      }

      .tw-dl-btn.error {
        color: rgb(244, 33, 46);
      }

      .tw-dl-menu {
        position: fixed;
        z-index: 999999;
        background: #ffffff;
        border: 1px solid #cfd9de;
        border-radius: 10px;
        box-shadow: 0 4px 12px rgba(0, 0, 0, 0.18);
        padding: 4px 0;
        min-width: 180px;
        max-width: 280px;
        font-size: 14px;
        overflow: hidden;
      }

      .tw-dl-menu-item {
        padding: 9px 14px;
        cursor: pointer;
        white-space: nowrap;
        overflow: hidden;
        text-overflow: ellipsis;
        color: #0f1419;
        transition: background-color 0.15s;
      }

      .tw-dl-menu-item:hover {
        background: rgba(15, 20, 25, 0.08);
      }

      .tw-dl-menu-item.tw-dl-zip {
        font-weight: 600;
        border-bottom: 1px solid #cfd9de;
        margin-bottom: 4px;
        padding-bottom: 11px;
      }

      @media (prefers-color-scheme: dark) {
        .tw-dl-menu {
          background: #16181c;
          border-color: #38444d;
          color: #e7e9ea;
        }

        .tw-dl-menu-item {
          color: #e7e9ea;
        }

        .tw-dl-menu-item:hover {
          background: rgba(231, 233, 234, 0.1);
        }

        .tw-dl-menu-item.tw-dl-zip {
          border-bottom-color: #38444d;
        }
      }
    `;

    if (typeof GM_addStyle === "function") {
      GM_addStyle(css);
      return;
    }

    if (typeof GM !== "undefined" && typeof GM.addStyle === "function") {
      GM.addStyle(css);
      return;
    }

    const style = document.createElement("style");
    style.textContent = css;
    (document.head || document.documentElement).appendChild(style);
  }

  // ============================================================
  // 菜单管理
  // ============================================================

  function closeExistingMenus() {
    document
      .querySelectorAll(".tw-dl-menu")
      .forEach((element) => element.remove());

    if (typeof activeMenuCleanup === "function") {
      activeMenuCleanup();
      activeMenuCleanup = null;
    }
  }

  function getMediaLabel(type) {
    switch (type) {
      case "photo":
        return "图片";
      case "video":
        return "视频";
      case "gif":
        return "GIF";
      default:
        return "媒体";
    }
  }

  function showMediaMenu(btn, username, tweetId, mediaList) {
    closeExistingMenus();

    const menu = document.createElement("div");
    menu.className = "tw-dl-menu";

    const zipItem = document.createElement("div");
    zipItem.className = "tw-dl-menu-item tw-dl-zip";
    zipItem.textContent = `📦 打包下载全部 (${mediaList.length} 个文件)`;
    zipItem.title = "将所有媒体打包为一个 ZIP 文件下载";

    zipItem.addEventListener("click", (event) => {
      event.preventDefault();
      event.stopPropagation();

      closeExistingMenus();
      downloadAllAsZip(btn, username, tweetId, mediaList);
    });

    menu.appendChild(zipItem);

    mediaList.forEach((media, index) => {
      const item = document.createElement("div");
      item.className = "tw-dl-menu-item";

      const label = getMediaLabel(media.type);
      item.textContent = `下载 ${label} ${index + 1}`;
      item.title = `下载 ${label} ${index + 1}`;

      item.addEventListener("click", async (event) => {
        event.preventDefault();
        event.stopPropagation();

        const filename = buildFilename(
          username,
          tweetId,
          media.type,
          index,
          mediaList.length,
          media.url,
        );

        closeExistingMenus();

        try {
          await downloadFile(media.url, filename);
        } catch (error) {
          console.error("[Twitter Downloader] Download failed:", error);
        }
      });

      menu.appendChild(item);
    });

    document.body.appendChild(menu);

    const rect = btn.getBoundingClientRect();
    const margin = 8;
    const menuWidth = menu.offsetWidth || 180;
    const menuHeight = menu.offsetHeight || 40;

    let left = rect.left;
    let top = rect.bottom + 4;

    if (left + menuWidth > window.innerWidth - margin) {
      left = window.innerWidth - menuWidth - margin;
    }

    left = Math.max(margin, left);

    if (top + menuHeight > window.innerHeight - margin) {
      top = rect.top - menuHeight - 4;
    }

    top = Math.max(margin, top);

    menu.style.left = `${Math.round(left)}px`;
    menu.style.top = `${Math.round(top)}px`;

    const onDocumentClick = (event) => {
      if (!menu.contains(event.target) && event.target !== btn) {
        closeExistingMenus();
      }
    };

    const onScroll = () => {
      closeExistingMenus();
    };

    activeMenuCleanup = () => {
      document.removeEventListener("click", onDocumentClick, true);
      window.removeEventListener("scroll", onScroll, true);
    };

    requestAnimationFrame(() => {
      document.addEventListener("click", onDocumentClick, true);
    });

    window.addEventListener("scroll", onScroll, true);
  }

  // ============================================================
  // 下载按钮点击
  // ============================================================

  async function onDownloadClick(btn, article, username, tweetId) {
    if (btn.classList.contains("loading")) {
      return;
    }

    closeExistingMenus();

    btn.classList.remove("error");
    btn.classList.add("loading");

    const originalTitle = btn.title;
    btn.title = "正在获取媒体信息...";

    try {
      const mediaList = await resolveTweetMedia(article, username, tweetId);

      btn.classList.remove("loading");
      btn.title = originalTitle;

      if (!mediaList || mediaList.length === 0) {
        btn.classList.add("error");
        btn.title = "未找到可下载的图片、视频或 GIF";

        setTimeout(() => {
          btn.classList.remove("error");
          btn.title = originalTitle;
        }, 2500);

        return;
      }

      if (mediaList.length === 1) {
        const media = mediaList[0];
        const filename = buildFilename(
          username,
          tweetId,
          media.type,
          0,
          1,
          media.url,
        );

        btn.title = "正在开始下载...";

        try {
          await downloadFile(media.url, filename);
        } finally {
          setTimeout(() => {
            btn.title = originalTitle;
          }, 1000);
        }

        return;
      }

      showMediaMenu(btn, username, tweetId, mediaList);
    } catch (error) {
      console.error("[Twitter Downloader] Resolve media failed:", error);

      btn.classList.remove("loading");
      btn.classList.add("error");
      btn.title = "获取失败: " + (error?.message || "未知错误");

      setTimeout(() => {
        btn.classList.remove("error");
        btn.title = originalTitle;
      }, 3000);
    }
  }

  // ============================================================
  // Tweet URL 解析与按钮注入
  // ============================================================

  function parseStatusFromUrl(url) {
    if (!url) {
      return null;
    }

    const match = url.match(
      /(?:twitter\.com|x\.com)\/([^/?#]+)\/status\/(\d+)/,
    );

    if (!match) {
      return null;
    }

    return {
      username: match[1],
      tweetId: match[2],
    };
  }

  function findStatusLinkInArticle(article) {
    // 优先通过主推文的 <time> 标签定位，避免误拿到引用推文的链接
    const timeLink = article
      .querySelector("time")
      ?.closest('a[href*="/status/"]');
    if (timeLink) {
      const info = parseStatusFromUrl(timeLink.href);
      if (info) {
        return info;
      }
    }

    const links = article.querySelectorAll('a[href*="/status/"]');
    for (const link of links) {
      const info = parseStatusFromUrl(link.href);
      if (info) {
        return info;
      }
    }

    return null;
  }

  function findActionBar(article) {
    return (
      article.querySelector('[role="group"][id^="id__"]') ||
      article.querySelector('div[role="group"]')
    );
  }

  function injectButton(article) {
    if (!article || article.dataset.twDlProcessed === "1") {
      return;
    }

    const info = findStatusLinkInArticle(article);
    if (!info) {
      return;
    }

    const actionBar = findActionBar(article);
    if (!actionBar) {
      return;
    }

    article.dataset.twDlProcessed = "1";

    const existingItem = actionBar.querySelector(":scope > div");

    const wrap = document.createElement("div");
    wrap.className = "tw-dl-wrap";

    if (existingItem?.className) {
      wrap.className = existingItem.className + " tw-dl-wrap";
    }

    const btn = document.createElement("div");
    btn.className = "tw-dl-btn";
    btn.title = "下载图片、视频或 GIF";
    btn.setAttribute("role", "button");
    btn.setAttribute("tabindex", "0");
    btn.setAttribute("aria-label", "下载媒体");
    btn.textContent = "⬇";

    btn.addEventListener("click", (event) => {
      event.preventDefault();
      event.stopPropagation();

      onDownloadClick(btn, article, info.username, info.tweetId);
    });

    btn.addEventListener("keydown", (event) => {
      if (event.key === "Enter" || event.key === " ") {
        event.preventDefault();

        onDownloadClick(btn, article, info.username, info.tweetId);
      }
    });

    wrap.appendChild(btn);
    actionBar.appendChild(wrap);
  }

  // ============================================================
  // DOM 扫描与初始化（适配 document-start）
  // ============================================================

  function scanForTweets(root) {
    if (!root) {
      return;
    }

    if (
      root.nodeType === Node.ELEMENT_NODE &&
      root.matches?.('article[data-testid="tweet"]')
    ) {
      injectButton(root);
    }

    if (typeof root.querySelectorAll === "function") {
      root
        .querySelectorAll('article[data-testid="tweet"]')
        .forEach(injectButton);
    }
  }

  function scheduleFullScan() {
    if (debounceTimer) {
      clearTimeout(debounceTimer);
    }

    debounceTimer = setTimeout(() => {
      debounceTimer = null;
      scanForTweets(document);
    }, 300);
  }

  const observer = new MutationObserver((mutations) => {
    for (const mutation of mutations) {
      if (!mutation.addedNodes || mutation.addedNodes.length === 0) {
        continue;
      }

      for (const node of mutation.addedNodes) {
        if (node.nodeType !== Node.ELEMENT_NODE) {
          continue;
        }

        if (node.classList?.contains("tw-dl-menu")) {
          continue;
        }

        scanForTweets(node);
      }
    }
  });

  function initUI() {
    injectStyles();

    if (document.body) {
      observer.observe(document.body, {
        childList: true,
        subtree: true,
      });
    }

    scheduleFullScan();

    let lastUrl = location.href;
    setInterval(() => {
      if (location.href !== lastUrl) {
        lastUrl = location.href;
        closeExistingMenus();
        scheduleFullScan();
      }
    }, 800);
  }

  if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", initUI, { once: true });
  } else {
    initUI();
  }
})();
