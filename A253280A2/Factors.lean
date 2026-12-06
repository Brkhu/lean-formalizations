/-
A253280 · §1 and §5: the candidate factors `p, r, s, w`, the predicate `Counterexample`
encoding the threshold `B`, and the height-`62` witness `F₆₂` (`B ≤ B_prime ≤ 62`).

Paper correspondence:
* `pPoly`, `rPoly`, `sPoly`, `wPoly` — the five factors `q, p, r, s, w` of §1
  (`q` itself lives in `Basic.lean`);
* `Counterexample M f g` — "`f` is a nonzero polynomial with coefficients in `[0,M]`,
  having a nonconstant factor `g` with `|g(2)| = 1` and `g ≠ ±q^m`"; the threshold `B`
  of §1 is the least `M ≥ 1` admitting such an `(f, g)`;
* `F62`, `h62`, `F62_factor`, `F62_bounded`, `F62_eval`, `F62_prime` — the witness
  `F₆₂ = r·h₆₂` of §5: height `62`, `F₆₂(2) = 86861` prime;
* `B_le_62`, `B_prime_le_62` — the upper bounds `B ≤ 62`, `B_prime ≤ 62`.
-/
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Analysis.Normed.Ring.Lemmas
import A253280A2.Basic

open Polynomial

namespace A253280A2

/-! ## The candidate factors of §1 -/

/-- `p(X) = 2X² - 6X + 5`; `p(1) = p(2) = 1`, leading coefficient `2`. -/
noncomputable def pPoly : ℤ[X] := 2 * X ^ 2 - 6 * X + 5

/-- `r(X) = X³ - 3X² + 2X + 1`; `r(1) = r(2) = 1`, monic. -/
noncomputable def rPoly : ℤ[X] := X ^ 3 - 3 * X ^ 2 + 2 * X + 1

/-- `s(X) = X² - 4X + 5`; `s(1) = 2`, `s(2) = 1`, monic. -/
noncomputable def sPoly : ℤ[X] := X ^ 2 - 4 * X + 5

/-- `w(X) = X³ - 2X² - X + 3`; `w(1) = w(2) = 1`, monic. -/
noncomputable def wPoly : ℤ[X] := X ^ 3 - 2 * X ^ 2 - X + 3

lemma pPoly_eval_two : pPoly.eval 2 = 1 := by
  simp only [pPoly]; norm_num

lemma pPoly_eval_one : pPoly.eval 1 = 1 := by
  simp only [pPoly]; norm_num

lemma pPoly_natDegree : pPoly.natDegree = 2 := by
  simp only [pPoly]; compute_degree!

lemma sPoly_eval_two : sPoly.eval 2 = 1 := by
  simp only [sPoly]; norm_num

lemma sPoly_eval_one : sPoly.eval 1 = 2 := by
  simp only [sPoly]; norm_num

lemma sPoly_natDegree : sPoly.natDegree = 2 := by
  simp only [sPoly]; compute_degree!

lemma rPoly_eval_two : rPoly.eval 2 = 1 := by
  simp only [rPoly]; norm_num

lemma rPoly_eval_one : rPoly.eval 1 = 1 := by
  simp only [rPoly]; norm_num

lemma rPoly_natDegree : rPoly.natDegree = 3 := by
  simp only [rPoly]; compute_degree!

lemma wPoly_eval_two : wPoly.eval 2 = 1 := by
  simp only [wPoly]; norm_num

lemma wPoly_eval_one : wPoly.eval 1 = 1 := by
  simp only [wPoly]; norm_num

lemma wPoly_natDegree : wPoly.natDegree = 3 := by
  simp only [wPoly]; compute_degree!

/-! ## The predicate `Counterexample` (§1) -/

/-- Height-`M` counterexample: `f ≠ 0` with coefficients in `[0,M]` and a nonconstant
factor `g` with `|g(2)| = 1` and `g ≠ ±q^m` (`m ≥ 1`).

The threshold `B` of §1 is the least `M` admitting such a pair `(f, g)`; by §1 this is
equivalent to asking for an *irreducible* factor `g ≠ ±q` with `|g(2)| = 1`. -/
def Counterexample (M : ℤ) (f g : ℤ[X]) : Prop :=
  f ≠ 0 ∧ Bounded f M ∧ 1 ≤ g.natDegree ∧ g ∣ f ∧ (g.eval 2).natAbs = 1 ∧
    (∀ m : ℕ, 1 ≤ m → g ≠ q ^ m) ∧ (∀ m : ℕ, 1 ≤ m → g ≠ -(q ^ m))

/-! ## `r` is not `±q^m` -/

lemma rPoly_ne_zero : rPoly ≠ 0 := by
  intro h
  have := rPoly_natDegree
  rw [h] at this
  simp at this

lemma rPoly_ne_q_pow (m : ℕ) (_hm : 1 ≤ m) : rPoly ≠ q ^ m := by
  intro h
  have hd : rPoly.natDegree = (q ^ m).natDegree := by rw [h]
  rw [rPoly_natDegree, natDegree_pow, q_natDegree] at hd
  omega

lemma rPoly_ne_neg_q_pow (m : ℕ) (_hm : 1 ≤ m) : rPoly ≠ -(q ^ m) := by
  intro h
  have hd : rPoly.natDegree = (-(q ^ m)).natDegree := by rw [h]
  rw [rPoly_natDegree, natDegree_neg, natDegree_pow, q_natDegree] at hd
  omega

/-! ## The height-`62` witness `F₆₂ = r · h₆₂` -/

/-- `F₆₂` of §5. -/
noncomputable def F62 : ℤ[X] :=
  X ^ 16 + 22 * X ^ 8 + 62 * X ^ 7 + 62 * X ^ 6 + 61 * X ^ 5 + 60 * X ^ 4
    + 62 * X ^ 3 + 61 * X ^ 2 + 61 * X + 15

/-- The cofactor of `F₆₂` with respect to `r`. -/
noncomputable def h62 : ℤ[X] :=
  X ^ 13 + 3 * X ^ 12 + 7 * X ^ 11 + 14 * X ^ 10 + 25 * X ^ 9 + 40 * X ^ 8
    + 56 * X ^ 7 + 63 * X ^ 6 + 59 * X ^ 5 + 57 * X ^ 4 + 52 * X ^ 3 + 44 * X ^ 2
    + 31 * X + 15

lemma F62_factor : F62 = rPoly * h62 := by
  simp only [F62, h62, rPoly]
  ring

lemma F62_natDegree : F62.natDegree = 16 := by
  simp only [F62]; compute_degree!

lemma F62_bounded : Bounded F62 62 := by
  intro k
  by_cases hk : k ≤ 16
  · interval_cases k <;> norm_num [F62, Polynomial.coeff_X]
  · have h0 : F62.coeff k = 0 := by
      apply coeff_eq_zero_of_natDegree_lt
      rw [F62_natDegree]; omega
    rw [h0]; norm_num

lemma F62_eval : F62.eval 2 = 86861 := by
  simp only [F62]; norm_num

lemma F62_prime : Nat.Prime (86861 : ℕ) := by norm_num

lemma F62_ne_zero : F62 ≠ 0 := by
  intro h
  have := F62_natDegree
  rw [h] at this
  simp at this

lemma h62_ne_zero : h62 ≠ 0 := by
  intro h
  have := F62_factor
  rw [h, mul_zero] at this
  exact F62_ne_zero this

/-! ## Upper bounds `B ≤ B_prime ≤ 62` -/

/-- **`B_prime ≤ 62`**: `F₆₂` has height `62`, contains the factor `r` with `r(2) = 1`
and `r ≠ ±q^m`, and satisfies `F₆₂(2) = 86861` prime. -/
theorem B_prime_le_62 :
    ∃ f g : ℤ[X], Counterexample 62 f g ∧ Nat.Prime (f.eval 2).natAbs := by
  refine ⟨F62, rPoly, ?_, ?_⟩
  · refine ⟨F62_ne_zero, F62_bounded, ?_, ⟨h62, F62_factor⟩, ?_, ?_, ?_⟩
    · rw [rPoly_natDegree]; norm_num
    · rw [rPoly_eval_two]; norm_num
    · intro m hm; exact rPoly_ne_q_pow m hm
    · intro m hm; exact rPoly_ne_neg_q_pow m hm
  · rw [F62_eval]; norm_num

/-- **`B ≤ 62`**: drop the primality of `F₆₂(2)`. -/
theorem B_le_62 : ∃ f g : ℤ[X], Counterexample 62 f g :=
  let ⟨f, g, h, _⟩ := B_prime_le_62
  ⟨f, g, h⟩

end A253280A2
