/* Pass-through Service Worker (v=20261231cc)
 * - Enables Android Chrome one-tap PWA install
 * - Fetches app shell resources with cache: "no-store" so updates appear immediately
 * - Lets cross-origin requests (Firebase RTDB PUT / SSE EventSource) bypass directly
 */
self.addEventListener("install", function () {
  self.skipWaiting();
});

self.addEventListener("activate", function (event) {
  event.waitUntil(self.clients.claim());
});

self.addEventListener("fetch", function (event) {
  var req = event.request;
  if (req.method !== "GET") return;
  try {
    var url = new URL(req.url);
    if (url.origin !== self.location.origin) return;
    var isFreshTarget = (req.mode === "navigate") || /\.(html|js|css|json)$/i.test(url.pathname);
    if (isFreshTarget) {
      event.respondWith(
        fetch(req, { cache: "no-store" }).catch(function () {
          return fetch(req);
        })
      );
      return;
    }
  } catch (e) {}
});
