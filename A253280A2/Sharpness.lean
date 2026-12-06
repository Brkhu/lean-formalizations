/-
A253280 · Sharpness: `a(2) ≤ 9` (end of §3, Filaseta's height-10 counterexample).

`F(X) = X¹⁰ + 7X⁵ + 10X⁴ + 10X³ + 10X² + 3 = q(X)·G(X)`,
`H(F) = 10`, and `F(2) = 1531` is prime.

-/
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Analysis.Normed.Ring.Lemmas
import A253280A2.Basic

open Polynomial

namespace A253280A2

/-- Filaseta's counterexample polynomial. -/
noncomputable def F10 : ℤ[X] := X ^ 10 + 7 * X ^ 5 + 10 * X ^ 4 + 10 * X ^ 3 + 10 * X ^ 2 + 3

/-- The cofactor of `F10` with respect to `q`. -/
noncomputable def G10 : ℤ[X] :=
  X ^ 8 + 3 * X ^ 7 + 6 * X ^ 6 + 9 * X ^ 5 + 9 * X ^ 4 + 7 * X ^ 3 + 4 * X ^ 2 + X + 1

lemma F10_factor : F10 = q * G10 := by
  simp only [F10, G10, q]
  ring

lemma F10_eval : F10.eval 2 = 1531 := by
  simp only [F10]
  norm_num

lemma G10_eval : G10.eval 2 = 1531 := by
  simp only [G10]
  norm_num

lemma q_not_unit : ¬ IsUnit q := by
  intro h
  have h0 : q.natDegree = 0 := natDegree_eq_zero_of_isUnit h
  rw [q_natDegree] at h0
  exact absurd h0 (by norm_num)

lemma G10_not_unit : ¬ IsUnit G10 := by
  intro h
  have hd : G10 ∣ (1 : ℤ[X]) := isUnit_iff_dvd_one.mp h
  have hd' : G10.eval 2 ∣ (1 : ℤ) := by
    have := map_dvd (evalRingHom (2 : ℤ)) hd
    simpa using this
  rw [G10_eval] at hd'
  norm_num at hd'

lemma F10_prime : Nat.Prime (F10.eval 2).natAbs := by
  rw [F10_eval]
  norm_num

lemma F10_natDegree : F10.natDegree = 10 := by
  simp only [F10]
  compute_degree!

lemma F10_bounded : Bounded F10 10 := by
  intro k
  by_cases hk : k ≤ 10
  · interval_cases k <;> norm_num [F10]
  · have hz : F10.coeff k = 0 := by
      apply coeff_eq_zero_of_natDegree_lt
      rw [F10_natDegree]
      omega
    rw [hz]
    norm_num

/-- `H(F10) = 10`, `F10(2) = 1531` is prime, and `F10` is reducible; hence `a(2) ≤ 9`. -/
theorem sharpness : ∃ F : ℤ[X], Bounded F 10 ∧ Nat.Prime (F.eval 2).natAbs ∧ ¬ Irreducible F := by
  refine ⟨F10, F10_bounded, F10_prime, ?_⟩
  intro hirr
  rcases hirr.isUnit_or_isUnit (a := q) (b := G10) F10_factor with h | h
  · exact q_not_unit h
  · exact G10_not_unit h

end A253280A2
