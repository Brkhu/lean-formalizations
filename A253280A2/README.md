# A253280A2 — a formal proof that `a(2) = 9` for OEIS A253280

A standalone Lean 4 / Mathlib formalization of

> An Elementary Proof of a(2) = 9 and the Factor Threshold B = 62 for OEIS A253280

This package formalizes the `a(2) = 9` half of the paper (§1–§3, plus the §5 factor machinery `p, r, s, w` and the witness `F₆₂`), with every proof complete.

## Requirements

- Lean `4.36.0` (via [`elan`](https://github.com/leanprover/elan)); the pinned version is
  in `lean-toolchain`.
- Mathlib `v4.36.0`, pinned by commit in `lake-manifest.json`.

## Build

```bash
lake exe cache get   # download prebuilt Mathlib oleans (recommended, a few GB)
lake build A253280A2 # build this paper
```

Concretely:

| Command | Builds |
|---|---|
| `lake build A253280A2` | everything below |
| `lake build A253280A2.Main` | `thm:main`, i.e. `a(2) = 9` |
| `lake build A253280A2.Audit` | the audit module (prints each footprint while elaborating) |
| `lake env lean A253280A2/Audit.lean` | run the audit directly, without touching `.lake` |

The audit prints the axiom footprint of each main result; it should list only the standard
axioms (a subset of)

```
[propext, Classical.choice, Quot.sound]
```

## Contents (by paper section)

| File | Paper |
|---|---|
| `A253280A2/Basic.lean` | §1, §3: `q(X) = X² − 3X + 3`, `W`, `Bounded`; `0 ≤ h_k ≤ 9` when `q ∣ f` |
| `A253280A2/Blocks.lean` | §3 `prop:div25`: block decomposition of a multiple of `q` |
| `A253280A2/Dvd25.lean` | §3 `prop:div25`: `q ∣ f ⇒ 25 ∣ f(2)` |
| `A253280A2/Sharpness.lean` | §3: `F₁₀` with `F₁₀(2) = 1531` prime ⇒ `a(2) ≤ 9` |
| `A253280A2/Factors.lean` | §1, §5: `p, r, s, w`, `Counterexample`, `F₆₂`, `B ≤ B_prime ≤ 62` |
| `A253280A2/Reflection.lean` | §2 `lem:reflection`: `eq:reflect_id`, `eq:reflection_eval`, `eq:real_axis`, `eq:deg_bound` |
| `A253280A2/Height9.lean` | §3 `lem:h9_q`: at height 9 the only possible factor is `q` |
| `A253280A2/Main.lean` | §3 `thm:main`: `a(2) = 9` |
| `A253280A2/Audit.lean` | axiom audit |

## Scope

- **Included**: Theorem `thm:main` (`a(2) = 9`, §1–§3, formalizing `25 ∣ f(2)` directly in `prop:div25`), all four parts of Lemma `lem:reflection` (§2), and the §5 factor definitions together with the height-`62` upper-bound witness `F₆₂` (`B ≤ B_prime ≤ 62`).
- **Not included**: the §4 screening (`prop:screen61`), the §5 lower-bound exclusions (`B ≥ 62` and `prop:prime_heights`), §6 real-coefficient results, and Appendix A.

## Provenance

The theorem statements follow the accompanying paper. The Lean 4 formalization was
developed with AI coding assistants; every proof in this package is accepted by the Lean
kernel (`lake build`), and the author reviewed the statements and their correspondence
with the paper.

## Build environment note

This package declares `allowNonModules = true`: its files are written in Lean's legacy (non-`module`) style while importing the module-mode Mathlib `v4.36.0`, which is the supported way to consume Mathlib without migrating the whole development to the module system (Mathlib's own `Cache` library does the same).

## License

Apache License 2.0, see [`LICENSE`](../LICENSE).

Copyright 2026 Zichang Wang.
