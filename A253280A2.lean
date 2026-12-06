/-
# OEIS A253280: `a(2) = 9` (standalone package)

Lean 4 formalization of

  "An Elementary Proof of a(2) = 9 and the Factor Threshold B = 62 for OEIS A253280"
  (source `A253280_a2_paper.tex`).

This directory is a self-contained package: it carries its own `lakefile.toml`,
`lean-toolchain` and `lake-manifest.json`, and its modules use the `A253280A2.*`
prefix, so the directory can be copied out and built on its own.

## File layout (by paper section)

| File | Paper |
|---|---|
| `A253280A2/Basic.lean` | §1, §3: `q`, `W`, `Bounded`; bound `0 ≤ h_k ≤ 9` when `q ∣ f` |
| `A253280A2/Blocks.lean` | §3 `prop:div25`: block structure of a multiple of `q` |
| `A253280A2/Dvd25.lean` | §3 `prop:div25`: `q ∣ f ⇒ 25 ∣ f(2)` |
| `A253280A2/Sharpness.lean` | §3: `F₁₀` with `F₁₀(2) = 1531` prime ⇒ `a(2) ≤ 9` |
| `A253280A2/Factors.lean` | §1, §5: `p, r, s, w`, `Counterexample`, `F₆₂`, `B ≤ 62` |
| `A253280A2/Reflection.lean` | §2 `lem:reflection`: `eq:reflect_id` – `eq:deg_bound` |
| `A253280A2/Height9.lean` | §3 `lem:h9_q`: at height 9 the only factor is `q` |
| `A253280A2/Main.lean` | §3 Theorem `thm:main`: `a(2) = 9` |
| `A253280A2/Audit.lean` | axiom audit (`#print axioms` of the main results) |

Every declaration imported below is proved in full. The §4 screening (`prop:screen61`),
the §5 lower-bound exclusions, the §6 real-coefficient results and the appendix are not
part of this package; see `README.md` for the precise scope.

## Build

```
lake build A253280A2            # this paper
lake build A253280A2.Main      # a(2) = 9 only
lake build A253280A2.Audit     # axiom audit
```
-/
import A253280A2.Basic
import A253280A2.Blocks
import A253280A2.Dvd25
import A253280A2.Sharpness
import A253280A2.Factors
import A253280A2.Reflection
import A253280A2.Height9
import A253280A2.Main
