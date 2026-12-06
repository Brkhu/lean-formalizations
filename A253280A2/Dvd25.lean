/-
A253280 · §3 Prop `prop:div25`: `0 ≤ f_k ≤ 9` and `q ∣ f` imply `25 ∣ f(2)`.

Strategy (following §3 of the paper):
1. write `f = q·h` and show `0 ≤ h_k ≤ 9` (`Basic.h_bounds`);
2. extend the coefficients of `h` and `f` by zero along `ℤ` index into `HP` and `qconvZ HP`
   (agreeing with the coefficients of `(q·h)`);
3. `Blocks.dvd_25_seqZ`: top block → run of 9s → dual block tail → recursion, giving
   `25 ∣ ∑ HP k · 2^k`;
4. bridge `∑ HP k · 2^k = h.eval 2 = f.eval 2` (since `q(2) = 1`).

-/
import A253280A2.Blocks

open Polynomial

namespace A253280A2

theorem dvd_twentyfive (f : ℤ[X]) (hcoeff : Bounded f 9) (hq : q ∣ f) :
    (25 : ℤ) ∣ f.eval 2 := by
  obtain ⟨h, rfl⟩ := hq
  have hb : ∀ k, 0 ≤ h.coeff k ∧ h.coeff k ≤ 9 := h_bounds (q * h) h hcoeff rfl
  -- `HP`: coefficients of `h` extended by zero along `ℤ` index
  set HP : ℤ → ℤ := fun k => if 0 ≤ k then h.coeff k.toNat else 0 with hHP
  have hcoeffHP : ∀ k : ℤ, HP k = (if 0 ≤ k then h.coeff k.toNat else 0) := fun k => by
    rw [hHP]
  -- hypotheses for dvd_25_seqZ
  have hnat : ∀ m : ℕ, HP (m : ℤ) = h.coeff m := by
    intro m
    rw [hcoeffHP (m : ℤ), ite_eq_left (by omega), Int.toNat_natCast]
  have hpad : ∀ k : ℤ, k < 0 → HP k = 0 := by
    intro k hk
    rw [hcoeffHP k, ite_eq_right (by omega)]
  have hz : ∀ k : ℤ, (h.natDegree : ℤ) < k → HP k = 0 := by
    intro k hk
    have hk0 : 0 ≤ k := by omega
    rw [hcoeffHP k, ite_eq_left hk0]
    refine coeff_eq_zero_of_natDegree_lt ?_
    have hcast : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0
    omega
  have hH : ∀ k : ℤ, 0 ≤ HP k ∧ HP k ≤ 9 := by
    intro k
    by_cases hk : 0 ≤ k
    · rw [hcoeffHP k, ite_eq_left hk]; exact hb k.toNat
    · rw [hcoeffHP k, ite_eq_right hk]; exact ⟨le_refl 0, by norm_num⟩
  -- convolution correspondence at the `ℕ` level
  have hconv : ∀ m : ℕ, qconvZ HP (m : ℤ) = (q * h).coeff m := by
    intro m
    rw [coeff_q_general]
    simp only [qconvZ]
    have e0 : HP (m : ℤ) = h.coeff m := hnat m
    have e1 : HP ((m : ℤ) - 1) = (if 1 ≤ m then h.coeff (m - 1) else 0) := by
      by_cases hm : 1 ≤ m
      · have hsub : ((m : ℤ) - 1) = ((m - 1 : ℕ) : ℤ) := by omega
        rw [hsub, hnat (m - 1), ite_eq_left hm]
      · have hm0 : m = 0 := by omega
        subst hm0
        rw [show ((0 : ℕ) : ℤ) - 1 = -1 from by norm_num, hpad (-1) (by norm_num)]
        norm_num
    have e2 : HP ((m : ℤ) - 2) = (if 2 ≤ m then h.coeff (m - 2) else 0) := by
      by_cases hm : 2 ≤ m
      · have hsub : ((m : ℤ) - 2) = ((m - 2 : ℕ) : ℤ) := by omega
        rw [hsub, hnat (m - 2), ite_eq_left hm]
      · have hm01 : m = 0 ∨ m = 1 := by omega
        rcases hm01 with h0 | h1
        · subst h0
          rw [show ((0 : ℕ) : ℤ) - 2 = -2 from by norm_num, hpad (-2) (by norm_num)]
          norm_num
        · subst h1
          rw [show ((1 : ℕ) : ℤ) - 2 = -1 from by norm_num, hpad (-1) (by norm_num)]
          norm_num
    rw [e0, e1, e2]
  have hF : ∀ k : ℤ, 0 ≤ qconvZ HP k ∧ qconvZ HP k ≤ 9 := by
    intro k
    by_cases hk : 0 ≤ k
    · have hk' : k = ((k.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg hk).symm
      rw [hk', hconv k.toNat]; exact hcoeff k.toNat
    · have e : qconvZ HP k = 0 := by
        simp only [qconvZ]
        rw [hpad k (by omega), hpad (k - 1) (by omega), hpad (k - 2) (by omega)]
        ring
      rw [e]; exact ⟨le_refl 0, by norm_num⟩
  -- apply the main lemma and bridge
  have hmain := dvd_25_seqZ h.natDegree HP hpad hz hH hF
  have hsum : (∑ k ∈ Finset.range (h.natDegree + 1), HP (k : ℤ) * 2 ^ k) = h.eval 2 := by
    rw [Polynomial.eval_eq_sum_range]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [hnat i]
  rw [hsum] at hmain
  rwa [Polynomial.eval_mul, q_eval, one_mul]

end A253280A2
