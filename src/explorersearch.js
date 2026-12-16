(() => {
  const form = document.querySelector(".search-form");
  const field = form.elements.q;
  const status = document.querySelector(".search-status");
  const results = document.querySelector(".search-results");
  const more = document.querySelector("#more-results");
  const pageSize = 40;
  let matches = [];
  let shown = 0;

  function excerpt(text) {
    if (text.length <= 240) return text;
    const term = field.value.trim().toLowerCase().split(/\s+/)[0];
    const hit = text.toLowerCase().indexOf(term);
    const start = hit > 100 ? text.lastIndexOf(" ", hit - 45) + 1 : 0;
    const cut = text.indexOf(" ", start + 215);
    const end = cut === -1 ? text.length : cut;
    return (start ? "…" : "") + text.slice(start, end) + (end < text.length ? "…" : "");
  }

  function showMore() {
    const batch = matches.slice(shown, shown + pageSize);
    for (const i of batch) {
      const [label, kind, summary] = statementIndex[i];
      const link = document.createElement("a");
      link.href = "th" + (i + 1) + ".html";
      link.textContent = label;

      const entry = document.createElement("li");
      const meta = document.createElement("small");
      meta.textContent = kind + " · " + (i + 1).toLocaleString();
      entry.append(link, " ", meta);
      if (summary) {
        const description = document.createElement("p");
        description.textContent = excerpt(summary);
        entry.append(description);
      }
      results.append(entry);
    }
    shown += batch.length;
    more.hidden = shown >= matches.length;
  }

  function search() {
    const query = field.value.trim().toLowerCase();
    const words = query.split(/\s+/);
    const ranked = [[], [], []];
    if (query) {
      statementIndex.forEach(([label, kind, summary], i) => {
        const name = label.toLowerCase();
        if (name === query) ranked[0].push(i);
        else if (name.startsWith(query)) ranked[1].push(i);
        else {
          const text = (name + " " + kind + " " + summary).toLowerCase();
          if (words.every(word => text.includes(word))) ranked[2].push(i);
        }
      });
    }
    matches = ranked.flat();
    results.replaceChildren();
    shown = 0;
    status.textContent = !query ? "" : matches.length === 0
      ? "No matching statements."
      : matches.length.toLocaleString() + (matches.length === 1 ? " statement" : " statements");
    showMore();
  }

  field.value = new URLSearchParams(location.search).get("q") || "";
  form.addEventListener("submit", event => {
    event.preventDefault();
    // Navigate normally so the query is shareable, including under file://.
    const target = new URL(location.href);
    target.search = new URLSearchParams({q: field.value.trim()});
    location.assign(target.href);
  });
  more.addEventListener("click", showMore);
  let timer;
  field.addEventListener("input", () => {
    clearTimeout(timer);
    timer = setTimeout(search, 100);
  });
  search();
})();
