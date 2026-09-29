# The blueprint

A [Verso Blueprint](https://github.com/leanprover/verso-blueprint) of the
paper's formalization, written as a companion for a reader of the paper.
Each result appears with the paper's own statement, the Lean declaration
that states it, and the paper's proof. Parts of a paper result that have
their own Lean theorem say which result they come from; facts the paper
uses without stating them are marked as supporting. The dependency graph is
the Lean one: an arrow means that a node's Lean statement or proof uses the
other node's Lean declaration.

This directory is its own Lake workspace. It requires the formalization by
path (`..`) and Verso Blueprint pinned to its `v4.33.0` release line, and it
has its own `.lake` (the first build downloads the Mathlib cache again).

## Build and preview

```bash
lake exe cache get          # once: the Mathlib build cache
for m in Main Optimization QFunctions Facts Support Notation; do lake build CDCBlueprint.Chapters.$m; done
lake exe vbp build          # the site, in _out/site/html-multi/
lake exe vbp check          # the generated site is consistent
lake exe vbp build --serve  # build, then serve it locally
```

The loop builds the chapters one at a time: each takes 5–10 GB to
elaborate, and `vbp build` alone would build them all in parallel.

`vbp build --serve` prints the local address. Serve the site; do not open
the files directly (the graph and the previews are JavaScript). A PDF is
`lake exe vbp build --pdf` (needs `lualatex`), written to
`_out/site/pdf/main.pdf`.

Every Lean name a node points at must exist:
`verso.blueprint.externalCode.strictResolve` is on, so a missing or renamed
declaration fails the build.

## Where the content comes from

The chapters under `CDCBlueprint/Chapters/` are generated. In the
development repository, `make blueprint` runs LeanForControl's
`tools/verso_blueprint.py`,
which reads `nodes.toml` (the nodes, their Lean declarations, where the
paper states them, and the statements and proof sketches the paper does not
give), the paper's `.tex` and `.aux` (statements and proofs verbatim;
numbers and citations) and the Lean kernel (the edges), and then builds the
site. Edit `nodes.toml`, not the chapters.
