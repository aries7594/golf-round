/* Pass-through Service Worker (v=20261229x)
 * - Enables Android Chrome one-tap PWA install
 * - Fetches app shell resources with cache: "no-store" so updates appear immediately
 */
self.addEventListener("install", function () {
  self.skipWaiting();
});

self.addEventListener("activate", function (event) {
  event.waitUntil(self.clients.claim());
});

self.addEventListener("fetch", function (event) {
  var req = event.request;
  if (req.method !== "GET") {
    event.respondWith(fetch(req));
    return;
  }

  var isFreshTarget = false;
  try {
    var url = new URL(req.url);
    var sameOrigin = (url.origin === self.location.origin);
    if (req.mode === "navigate") {
      isFreshTarget = true;
    } else if (sameOrigin && /\.(html|js|css|json)$/i.test(url.pathname)) {
      isFreshTarget = true;
    }
  } catch (e) {}

  if (isFreshTarget) {
    event.respondWith(
      fetch(req, { cache: "no-store" }).catch(function () {
        return fetch(req);
      })
    );
    return;
  }

  event.respondWith(fetch(req));
});
