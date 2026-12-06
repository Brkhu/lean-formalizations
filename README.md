# lean-formalizations

Lean 4 / Mathlib formalizations of some papers, by Zichang Wang.

| Paper | Directory | Status | DOI |
|---|---|---|---|
| An elementary proof of `a(2) = 9` for OEIS A253280 | [`A253280A2/`](A253280A2/) | complete, no `sorry` | — |

Each paper is one `lean_lib`; all of them share a single toolchain and a single Mathlib checkout, so building a new paper does not mean rebuilding Mathlib.

## Layout

```
<Paper>.lean        root module of the library `<Paper>` (imports its parts)
<Paper>/            sources, one file per paper section, plus its own README
lean-toolchain      pinned Lean version
lake-manifest.json  pinned Mathlib commit
lakefile.toml       one `[[lean_lib]]` per paper
```

## Build

```bash
lake exe cache get       # prebuilt Mathlib oleans (recommended, a few GB)
lake build <Paper>       # one paper
lake build               # every library in `defaultTargets`
```

Axiom audit of a paper's main results:

```bash
lake env lean <Paper>/Audit.lean
```

## License

Apache License 2.0 — see [LICENSE](LICENSE). Copyright 2026 Zichang Wang.
