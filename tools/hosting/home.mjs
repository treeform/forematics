// Let the R2 custom domain handle caching, content types and conditional requests.
export default {
  fetch(request) {
    const url = new URL(request.url);
    if (url.pathname !== "/") return fetch(request);
    url.pathname = "/index.html";
    url.search = "";
    return fetch(new Request(url, request));
  },
};
