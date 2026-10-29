# Lean typing and conversion: technical note

[PDF](lean-typing-theory.pdf) · [LaTeX source](lean-typing-theory.tex)

This ten-page note presents the Lean-mode typing and conversion rules and
proof architecture leading to the almost untyped checker. It distinguishes
proved results from the normalization and injectivity assumptions.

The note describes commit `5582ad98373620525c9881603805a8d234a857d0`;
all source links are pinned to that revision. In particular, its statements
about unavailable primitive rules describe that snapshot, before the subsequent
primitive-support merge. It does not cover the separate cumulativity experiment.

To rebuild with Tectonic (validated with version 0.17.0), run in this directory:

```sh
tectonic -X compile lean-typing-theory.tex
```

The PDF is committed for direct reading; rebuilding it is independent of the
Rocq theory build.
