/-
A253280 · Preliminaries, and the auxiliary factor `W` used in §3 (`q * W = X⁶ + 27`).

This file corresponds to §1 and §3 of the paper
"An Elementary Proof of a(2) = 9 and the Factor Threshold B = 62 for OEIS A253280":
* `q(X) = X² - 3X + 3`;
* the first part of the proof of Prop `prop:div25` in §3 (the coefficient bound `0 ≤ h_k ≤ 9`).

-/
import Mathlib.Tactic.ComputeDegree

open Polynomial

namespace A253280A2

/-! ## Basic definitions -/

/-- All coefficients of `f` lie in `[0, M]` (the paper's `0 ≤ f_k ≤ M`). -/
def Bounded (f : ℤ[X]) (M : ℤ) : Prop := ∀ k : ℕ, 0 ≤ f.coeff k ∧ f.coeff k ≤ M

/-- `q(X) = X² - 3X + 3`, with roots `(3 ± i√3)/2`; note `q(2) = 1`. -/
noncomputable def q : ℤ[X] := X ^ 2 - 3 * X + 3

/-! ## The auxiliary factor `W` (§3) -/

/-- `W = 9 + 9X + 6X² + 3X³ + X⁴` (coefficient sum `W(1) = 28`), satisfying `q * W = X⁶ + 27`.
The coefficients are written via `C` so that `coeff_C_mul` can extract them later. -/
noncomputable def W : ℤ[X] := C 9 + C 9 * X ^ 1 + C 6 * X ^ 2 + C 3 * X ^ 3 + X ^ 4

lemma W_eq : W = 9 + 9 * X + 6 * X ^ 2 + 3 * X ^ 3 + X ^ 4 := by
  simp only [W]
  simp

lemma q_mul_W : q * W = X ^ 6 + (27 : ℤ[X]) := by
  rw [W_eq]
  simp only [q]
  ring

lemma q_eval : q.eval 2 = 1 := by
  simp only [q]
  norm_num

lemma q_natDegree : q.natDegree = 2 := by
  simp only [q]
  compute_degree!

/-! ## §3, first part: `(X⁶+27)·h = W·f` yields `0 ≤ h_k ≤ 9`

In the paper, every coefficient of `(X⁶+27)·h` is a nonnegative linear combination of
coefficients of `f` with total weight `1+3+6+9+9 = 28`, hence lies in `[0, 252]`;
from `0 ≤ 27·h_k + h_{k-6} ≤ 252` one gets `|h_k| ≤ ⌊252/26⌋ = 9`, then `h_k ≥ 0`.

We keep exactly the same coefficient-inequality chain and constants (`252 = 9·28` and `27`),
but replace "take `K = max_k |h_k|`" by strong induction from the low-degree end
(mathematically equivalent; the information from `h_{k-6}` comes from the same inequality),
avoiding any `sup` construction on finite support.
-/

/-- The coefficient of `(W·f)` at position `m` is a nonnegative combination of `5` adjacent
coefficients of `f` (negative indices count as `0`). -/
lemma coeff_W_general (f : ℤ[X]) (m : ℕ) :
    (W * f).coeff m
      = 9 * f.coeff m
        + 9 * (if 1 ≤ m then f.coeff (m - 1) else 0)
        + 6 * (if 2 ≤ m then f.coeff (m - 2) else 0)
        + 3 * (if 3 ≤ m then f.coeff (m - 3) else 0)
        + (if 4 ≤ m then f.coeff (m - 4) else 0) := by
  simp only [W, add_mul, coeff_add, coeff_C_mul, mul_assoc, coeff_X_pow_mul']

/-- If `0 ≤ f_k ≤ 9`, then every coefficient of `(W·f)` lies in `[0, 9·28] = [0, 252]`. -/
lemma coeff_W_bounds (f : ℤ[X]) (hf : Bounded f 9) (m : ℕ) :
    0 ≤ (W * f).coeff m ∧ (W * f).coeff m ≤ 252 := by
  rw [coeff_W_general]
  have h0 := hf m
  have h1 := hf (m - 1)
  have h2 := hf (m - 2)
  have h3 := hf (m - 3)
  have h4 := hf (m - 4)
  split_ifs <;> constructor <;> nlinarith

/-- If `f = q·h` and `0 ≤ f_k ≤ 9`, then `0 ≤ h_k ≤ 9`. -/
lemma h_bounds (f h : ℤ[X]) (hf : Bounded f 9) (hqh : f = q * h) :
    ∀ m, 0 ≤ h.coeff m ∧ h.coeff m ≤ 9 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  -- `(X⁶ + 27) * h = W * f` because `q * W = X⁶ + 27`
  have key : (X ^ 6 + (27 : ℤ[X])) * h = W * f := by
    rw [hqh, ← q_mul_W]
    ring
  -- coefficient comparison: `27 * h_k + h_{k-6} = (W f)_k`
  have hcoeff : ((X ^ 6 + (27 : ℤ[X])) * h).coeff m
      = 27 * h.coeff m + (X ^ 6 * h).coeff m := by
    have h27 : (27 : ℤ[X]) = C 27 := by simp
    rw [add_mul, h27]
    simp only [coeff_add, coeff_C_mul]
    exact add_comm _ _
  have hx6 : (X ^ 6 * h).coeff m = if 6 ≤ m then h.coeff (m - 6) else 0 := by
    rw [coeff_X_pow_mul']
  rw [key, hx6] at hcoeff
  have hb := coeff_W_bounds f hf m
  split_ifs at hcoeff with h6
  · have ih' := ih (m - 6) (by omega)
    constructor <;> omega
  · constructor <;> omega

end A253280A2
