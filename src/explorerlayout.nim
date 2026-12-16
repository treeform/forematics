## Minimal document frame shared by all pages of the proof explorer.
import explorerformat

const explorerCss* = staticRead("explorer.css")

proc wrapPage*(title, current, content: string): string =
  result = """<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>""" & escape(title) & """ · Forematics</title>
<link rel="stylesheet" href="explorer.css">
</head>
<body>
<main id="main" class="""" & escape(current) & """">
""" & content & """
</main>
</body>
</html>
"""
