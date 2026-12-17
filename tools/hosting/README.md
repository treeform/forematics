# Hosting the proof explorer

Cloudflare R2 serves [forematics.treeform.org](https://forematics.treeform.org/)
from the bucket `forematics-treeform-org`. Each release is a static snapshot.
Running `nimble tree` builds the files locally. Publishing them is a separate step.

Inserting a theorem can renumber many proof pages. Each new edition therefore
gets its own directory in the bucket, such as `tree-1ec2623/`. This keeps
the tree, proof pages and search index together and preserves older links.

1. Build from a fixed database revision. Upload only the files listed after
   the first line of `tmp/explorer/.forematics-explorer` under a new
   `tree-` prefix. Set the corresponding HTML, JavaScript, CSS, text and WOFF
   content types. Keep the manifest and other build files private.
2. Verify the files and test the new edition at its explicit `index.html`.
3. For the three root entry pages only, copy the new edition's `search.html`,
   `tree.html` and `index.html` with a `<base href="/tree-1ec2623/">` in
   the head, using the new edition's prefix. Convert the root homepage's
   fragment links from `href="#…"` to `href="/#…"` so the shortcuts to
   the explorer, ZFC, theorems and contents stay on the homepage.
   Publish the root `index.html` last. Leave the files in the edition
   directory and the offline build unchanged.

## Home page

The Worker maps `/` to the bucket's `/index.html`, including when a shared
link has a query string. The browser keeps the original URL so `/#main`
still jumps to the catalogue. The zone has more specific routes with no
Worker for the existing file prefixes, so these requests go straight to R2.

```text
forematics.treeform.org/chapter*
forematics.treeform.org/et-book-*
forematics.treeform.org/explorer.css*
forematics.treeform.org/index.html*
forematics.treeform.org/search*
forematics.treeform.org/section*
forematics.treeform.org/th*
forematics.treeform.org/tree*
```

To update the Worker after changing its code, sign into the account owning
`treeform.org` and run this command from the repository root.

```sh
wrangler deploy --config tools/hosting/wrangler.jsonc
```

This command only deploys the route and Worker. Proof updates only require
publishing the generated files to R2.
