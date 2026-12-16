# Hosting the proof explorer

Cloudflare R2 serves [forematics.treeform.org](https://forematics.treeform.org/)
from the bucket `forematics-treeform-org`. Each release is a static snapshot.
Running `nimble tree` builds the files locally. Publishing them is a separate step.

For a new snapshot, use the filenames listed after the first line of
`tmp/explorer/.forematics-explorer`. Upload those files at the root of the
bucket with the corresponding HTML, JavaScript, CSS, text and WOFF content
types. Keep the manifest and all other build files private. Publish a complete
edition together since inserting a theorem can renumber many proof pages.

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
