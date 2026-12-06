/-
A253280 · §3 block decomposition (second half of Prop `prop:div25`).

The paper's recurrence: from `f = q·h`,
  `f_{k+2} = h_k - 3 h_{k+1} + 3 h_{k+2}`   (eq:qrec)
together with `0 ≤ h_k, f_k ≤ 9` and the zero-padding convention, the paper shows
(reading `(f_k)` in decreasing degree) runs of zeros plus blocks of the shape
`1,0,0,0,0,9,…,9,8,9,9,9,9`,
each block taking the value `25(2^{t+5} - 1)` at `X = 2`, so `f(2)` is a multiple of `25`.

This file formalizes the block decomposition behind `prop:div25`: a multiple of
`q` splits into blocks whose top five coefficients are forced, and each block
contributes `25(2^{t+5} - 1)` at `X = 2`.
-/
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Analysis.Normed.Ring.Lemmas
import A253280A2.Basic

open Polynomial

namespace A253280A2

/-- Write `q` in `C`-form so that `coeff_C_mul` can extract coefficients. -/
lemma q_eq : q = C 3 - C 3 * X ^ 1 + X ^ 2 := by
  simp only [q]
  simp
  ring

/-! ## §3 Ingredients: coefficient formula -/

/-- General coefficient formula for `q·h` (negative indices count as `0`). -/
lemma coeff_q_general (h : ℤ[X]) (m : ℕ) :
    (q * h).coeff m
      = 3 * h.coeff m - 3 * (if 1 ≤ m then h.coeff (m - 1) else 0)
        + (if 2 ≤ m then h.coeff (m - 2) else 0) := by
  rw [q_eq]
  simp only [sub_mul, add_mul, coeff_sub, coeff_add, coeff_C_mul, mul_assoc, coeff_X_pow_mul']

/-- Geometric sum `∑_{i<n} 2^i = 2^n - 1`. -/
lemma geom_two (n : ℕ) : (∑ i ∈ Finset.range n, (2 : ℤ) ^ i) = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- Shifted geometric sum `∑_{i<n} 2^(a+i) = 2^a (2^n - 1)`. -/
lemma geom_shift (a n : ℕ) :
    (∑ i ∈ Finset.range n, (2 : ℤ) ^ (a + i)) = 2 ^ a * (2 ^ n - 1) := by
  rw [← geom_two n, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [pow_add]

/-! ### Block sum

The paper: a block (top `d`, break point `m`) takes the value `25(2^{d-2} - 2^{m-2})` at `X = 2`.
Here, given the values of `H` on the block, `sum_range_peel3` peels off the top three terms,
`sum_range_add` splits off the middle run of 9s, and the bottom three terms are peeled off.
-/
lemma sum_range_peel3 (f : ℕ → ℤ) (n : ℕ) (h : 3 ≤ n) :
    (∑ k ∈ Finset.range n, f k)
      = (∑ k ∈ Finset.range (n - 3), f k) + f (n - 3) + f (n - 2) + f (n - 1) := by
  conv_lhs => rw [show n = n - 3 + 1 + 1 + 1 from by omega]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  rw [show n - 3 + 1 = n - 2 from by omega, show n - 3 + 1 + 1 = n - 1 from by omega]

lemma block_part (H : ℕ → ℤ) (d m : ℕ) (hm2 : 2 ≤ m) (hm5 : m + 5 ≤ d)
    (htop : H d = 1) (htop1 : H (d - 1) = 3) (htop2 : H (d - 2) = 6)
    (hrun : ∀ j, m < j → j ≤ d - 3 → H j = 9)
    (hbot : H m = 8) (hbot1 : H (m - 1) = 6) (hbot2 : H (m - 2) = 3) :
    (∑ k ∈ Finset.range (d + 1), H k * 2 ^ k) - (∑ k ∈ Finset.range (m - 2), H k * 2 ^ k)
      = 25 * (2 ^ (d - 2) - 2 ^ (m - 2)) := by
  have p1 : (2 : ℤ) ^ d = 4 * 2 ^ (d - 2) := by
    rw [show d = d - 2 + 2 from by omega, pow_add]
    norm_num
    ring
  have p2 : (2 : ℤ) ^ (d - 1) = 2 * 2 ^ (d - 2) := by
    rw [show d - 1 = d - 2 + 1 from by omega, pow_succ']
  have q1 : (2 : ℤ) ^ m = 4 * 2 ^ (m - 2) := by
    rw [show m = m - 2 + 2 from by omega, pow_add]
    norm_num
    ring
  have q2 : (2 : ℤ) ^ (m - 1) = 2 * 2 ^ (m - 2) := by
    rw [show m - 1 = m - 2 + 1 from by omega, pow_succ']
  have r1 : (2 : ℤ) ^ (m + 1) = 8 * 2 ^ (m - 2) := by
    rw [show m + 1 = m - 2 + 3 from by omega, pow_add]
    norm_num
    ring
  have h1 : (∑ k ∈ Finset.range (d + 1), H k * 2 ^ k)
      = (∑ k ∈ Finset.range (d - 2), H k * 2 ^ k) + 16 * 2 ^ (d - 2) := by
    rw [sum_range_peel3 (fun k => H k * 2 ^ k) (d + 1) (by omega)]
    rw [show d + 1 - 3 = d - 2 from by omega, show d + 1 - 2 = d - 1 from by omega,
      show d + 1 - 1 = d from by omega]
    rw [htop2, htop1, htop]
    have hfin : 6 * 2 ^ (d - 2) + 3 * 2 ^ (d - 1) + 1 * 2 ^ d = 16 * 2 ^ (d - 2) := by
      linarith [p1, p2]
    linarith
  have h2 : (∑ k ∈ Finset.range (d - 2), H k * 2 ^ k)
      = (∑ k ∈ Finset.range (m + 1), H k * 2 ^ k) + (9 * 2 ^ (d - 2) - 9 * 2 ^ (m + 1)) := by
    conv_lhs => rw [show d - 2 = m + 1 + (d - 2 - (m + 1)) from by omega]
    rw [Finset.sum_range_add]
    have hmid : (∑ x ∈ Finset.range (d - 2 - (m + 1)), H (m + 1 + x) * 2 ^ (m + 1 + x))
        = 9 * 2 ^ (d - 2) - 9 * 2 ^ (m + 1) := by
      have hcongr : ∀ x ∈ Finset.range (d - 2 - (m + 1)),
          H (m + 1 + x) * 2 ^ (m + 1 + x) = 9 * 2 ^ (m + 1 + x) := by
        intro x hx
        have hx' : x < d - 2 - (m + 1) := Finset.mem_range.mp hx
        rw [hrun (m + 1 + x) (by omega) (by omega)]
      rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, geom_shift (m + 1) (d - 2 - (m + 1))]
      have qq : (2 : ℤ) ^ (m + 1) * 2 ^ (d - 2 - (m + 1)) = 2 ^ (d - 2) := by
        rw [← pow_add]
        congr 1
        omega
      have expand : (9 : ℤ) * (2 ^ (m + 1) * (2 ^ (d - 2 - (m + 1)) - 1))
          = 9 * 2 ^ (d - 2) - 9 * 2 ^ (m + 1) := by
        rw [show (9 : ℤ) * (2 ^ (m + 1) * (2 ^ (d - 2 - (m + 1)) - 1))
            = 9 * (2 ^ (m + 1) * 2 ^ (d - 2 - (m + 1))) - 9 * 2 ^ (m + 1) from by ring_nf]
        rw [qq]
      exact expand
    rw [hmid]
  have h3 : (∑ k ∈ Finset.range (m + 1), H k * 2 ^ k)
      = (∑ k ∈ Finset.range (m - 2), H k * 2 ^ k) + 47 * 2 ^ (m - 2) := by
    rw [sum_range_peel3 (fun k => H k * 2 ^ k) (m + 1) (by omega)]
    rw [show m + 1 - 3 = m - 2 from by omega, show m + 1 - 2 = m - 1 from by omega,
      show m + 1 - 1 = m from by omega]
    rw [hbot2, hbot1, hbot]
    have hfin : 3 * 2 ^ (m - 2) + 6 * 2 ^ (m - 1) + 8 * 2 ^ m = 47 * 2 ^ (m - 2) := by
      linarith [q1, q2]
    linarith
  rw [h1, h2, h3]
  linarith [r1]

/-! ## §3 `ℤ`-indexed version

The paper already extends coefficients by zero along `ℤ` index. With `ℤ` indices:
* `qconvZ` needs no `if 1 ≤ k`;
* `block_atZ` holds for **every** `k : ℤ` (no longer requiring `4 ≤ k`),
  so all boundary cases of the break point `m ∈ {2,3,4}` disappear.
-/

/-- `q`-convolution (`ℤ` index, no zero-padding branches). -/
def qconvZ (H : ℤ → ℤ) (k : ℤ) : ℤ := 3 * H k - 3 * H (k - 1) + H (k - 2)

lemma qconvZ_core (H : ℤ → ℤ) (k : ℤ) :
    qconvZ H (k + 2) = H k - 3 * H (k + 1) + 3 * H (k + 2) := by
  simp only [qconvZ]
  rw [show k + 2 - 1 = k + 1 from by ring, show k + 2 - 2 = k from by ring]
  ring

/-- **Four-step expansion (`ℤ`-indexed)**: holds for every `k : ℤ`. -/
theorem block_atZ (H F : ℤ → ℤ) (hH : ∀ k, 0 ≤ H k ∧ H k ≤ 9)
    (hF : ∀ k, 0 ≤ F k ∧ F k ≤ 9)
    (hrec : ∀ k, F (k + 2) = H k - 3 * H (k + 1) + 3 * H (k + 2))
    (k : ℤ) (hk1 : H (k + 1) = 0) (hk2 : H (k + 2) = 0) (hk : 1 ≤ H k) :
    H k = 1 ∧ H (k - 1) = 3 ∧ H (k - 2) = 6 ∧ H (k - 3) = 9 ∧ H (k - 4) = 9 ∧
      F (k + 1) = 0 ∧ F k = 0 ∧ F (k - 1) = 0 ∧ F (k - 2) = 0 := by
  have r0 : F (k + 2) = H k := by
    have h := hrec k
    rw [hk1, hk2] at h
    linarith
  have r1 : F (k + 1) = H (k - 1) - 3 * H k := by
    have h := hrec (k - 1)
    rw [show k - 1 + 2 = k + 1 from by ring, show k - 1 + 1 = k from by ring, hk1] at h
    linarith
  have r2 : F k = H (k - 2) - 3 * H (k - 1) + 3 * H k := by
    have h := hrec (k - 2)
    rw [show k - 2 + 2 = k from by ring, show k - 2 + 1 = k - 1 from by ring] at h
    linarith
  have r3 : F (k - 1) = H (k - 3) - 3 * H (k - 2) + 3 * H (k - 1) := by
    have h := hrec (k - 3)
    rw [show k - 3 + 2 = k - 1 from by ring, show k - 3 + 1 = k - 2 from by ring] at h
    linarith
  have r4 : F (k - 2) = H (k - 4) - 3 * H (k - 3) + 3 * H (k - 2) := by
    have h := hrec (k - 4)
    rw [show k - 4 + 2 = k - 2 from by ring, show k - 4 + 1 = k - 3 from by ring] at h
    linarith
  have key : H (k - 4) = 9 * H k + 9 * F (k + 1) + 6 * F k + 3 * F (k - 1) + F (k - 2) := by
    linarith
  have e0 := hF (k + 1); have e1 := hF k; have e2 := hF (k - 1); have e3 := hF (k - 2)
  have g0 := hH (k - 4)
  have hk1' : H k = 1 := by linarith [key, e0.1, e0.2, e1.1, e2.1, e3.1, g0.2, hk]
  have f0 : F (k + 1) = 0 := by linarith [key, e1.1, e2.1, e3.1, g0.2, hk1']
  have f1 : F k = 0 := by linarith [key, e0.1, e2.1, e3.1, g0.2, hk1']
  have f2 : F (k - 1) = 0 := by linarith [key, e0.1, e1.1, e3.1, g0.2, hk1']
  have f3 : F (k - 2) = 0 := by linarith [key, e0.1, e1.1, e2.1, g0.2, hk1']
  exact ⟨hk1', by linarith [r1, f0], by linarith [r2, f1], by linarith [r3, f2],
    by linarith [r4, f3], f0, f1, f2, f3⟩

/-- The dual sequence `(9-H, 9-F)` preserves the recurrence. -/
lemma dual_recZ (H F : ℤ → ℤ)
    (hrec : ∀ k, F (k + 2) = H k - 3 * H (k + 1) + 3 * H (k + 2)) :
    ∀ k, 9 - F (k + 2) = (9 - H k) - 3 * (9 - H (k + 1)) + 3 * (9 - H (k + 2)) := by
  intro k
  rw [hrec k]
  ring

/-- Block sum, `ℤ`-indexed version (converted from the `ℕ` version via `simpa`). -/
lemma block_partZ (HP : ℤ → ℤ) (D m : ℕ) (hm2 : 2 ≤ m) (hm5 : m + 5 ≤ D)
    (htop : HP (D : ℤ) = 1) (htop1 : HP ((D : ℤ) - 1) = 3) (htop2 : HP ((D : ℤ) - 2) = 6)
    (hrun : ∀ j : ℕ, m < j → j ≤ D - 3 → HP (j : ℤ) = 9)
    (hbot : HP (m : ℤ) = 8) (hbot1 : HP ((m : ℤ) - 1) = 6) (hbot2 : HP ((m : ℤ) - 2) = 3) :
    (∑ k ∈ Finset.range (D + 1), HP (k : ℤ) * 2 ^ k)
      - (∑ k ∈ Finset.range (m - 2), HP (k : ℤ) * 2 ^ k)
      = 25 * (2 ^ (D - 2) - 2 ^ (m - 2)) := by
  have h1 : HP (((D - 1 : ℕ)) : ℤ) = 3 := by
    rw [show ((D - 1 : ℕ) : ℤ) = (D : ℤ) - 1 from by omega]; exact htop1
  have h2 : HP (((D - 2 : ℕ)) : ℤ) = 6 := by
    rw [show ((D - 2 : ℕ) : ℤ) = (D : ℤ) - 2 from by omega]; exact htop2
  have h3 : HP (((m - 1 : ℕ)) : ℤ) = 6 := by
    rw [show ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 from by omega]; exact hbot1
  have h4 : HP (((m - 2 : ℕ)) : ℤ) = 3 := by
    rw [show ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 from by omega]; exact hbot2
  simpa using block_part (fun k : ℕ => HP (k : ℤ)) D m hm2 hm5 htop h1 h2 hrun hbot h3 h4

/-- **§3 main lemma (`ℤ` index)**. -/
theorem dvd_25_seqZ : ∀ (D : ℕ) (HP : ℤ → ℤ),
    (∀ k, k < 0 → HP k = 0) →
    (∀ k, (D : ℤ) < k → HP k = 0) →
    (∀ k, 0 ≤ HP k ∧ HP k ≤ 9) →
    (∀ k, 0 ≤ qconvZ HP k ∧ qconvZ HP k ≤ 9) →
    (25 : ℤ) ∣ ∑ k ∈ Finset.range (D + 1), HP (k : ℤ) * 2 ^ k := by
  intro D
  induction D using Nat.strong_induction_on with
  | _ D ih =>
    intro HP hpad hz hH hF
    by_cases hD3 : D ≤ 3
    · have z4 : HP 4 = 0 := hz 4 (by norm_num; omega)
      have z5 : HP 5 = 0 := hz 5 (by norm_num; omega)
      have e0 : qconvZ HP 0 = (3 : ℤ) * HP 0 := by
        simp only [qconvZ]; norm_num
        rw [hpad (-1) (by norm_num), hpad (-2) (by norm_num)]
        ring
      have e1 : qconvZ HP 1 = (3 : ℤ) * HP 1 - 3 * HP 0 := by
        simp only [qconvZ]; norm_num
        rw [hpad (-1) (by norm_num)]
      have e2 : qconvZ HP 2 = (3 : ℤ) * HP 2 - 3 * HP 1 + HP 0 := by
        simp only [qconvZ]; norm_num
      have e3 : qconvZ HP 3 = (3 : ℤ) * HP 3 - 3 * HP 2 + HP 1 := by
        simp only [qconvZ]; norm_num
      have e4 : qconvZ HP 4 = -(3 : ℤ) * HP 3 + HP 2 := by
        simp only [qconvZ]; norm_num
        rw [z4]
      have e5 : qconvZ HP 5 = HP 3 := by
        simp only [qconvZ]; norm_num
        rw [z4, z5]
        ring
      have b0 := hF 0; have b1 := hF 1; have b2 := hF 2
      have b3 := hF 3; have b4 := hF 4; have b5 := hF 5
      have c00 := (hH 0).1; have c01 := (hH 0).2
      have c10 := (hH 1).1; have c11 := (hH 1).2
      have c20 := (hH 2).1; have c21 := (hH 2).2
      have c30 := (hH 3).1; have c31 := (hH 3).2
      have w0 : HP 0 = 0 := by omega
      have w1 : HP 1 = 0 := by omega
      have w2 : HP 2 = 0 := by omega
      have w3 : HP 3 = 0 := by omega
      rw [Finset.sum_eq_zero (fun k hk => by
        have hk' : k ≤ 3 := by have := Finset.mem_range.mp hk; omega
        have hz0 : HP (k : ℤ) = 0 := by interval_cases k <;> assumption
        rw [hz0]; ring)]
      exact dvd_zero 25
    · have hD4 : 4 ≤ D := by omega
      by_cases hD0 : HP (D : ℤ) = 0
      · have hz1 : ∀ k : ℤ, ((D - 1 : ℕ) : ℤ) < k → HP k = 0 := by
          intro k hk
          rcases lt_or_ge (D : ℤ) k with hlt | hge
          · exact hz k hlt
          · have hkD : k = (D : ℤ) := by
              have h1 : ((D - 1 : ℕ) : ℤ) = (D : ℤ) - 1 := by omega
              omega
            rw [hkD]; exact hD0
        have hIH := ih (D - 1) (by omega) HP hpad hz1 hH hF
        rw [show D - 1 + 1 = D from by omega] at hIH
        rw [Finset.sum_range_succ, hD0, zero_mul, add_zero]
        exact hIH
      · have hd1 : 1 ≤ HP (D : ℤ) := by have := (hH (D : ℤ)).1; omega
        obtain ⟨t1, t2, t3, t4, t5, f1, f2, f3, f4⟩ :=
          block_atZ HP (qconvZ HP) hH hF (qconvZ_core HP) (D : ℤ)
            (hz ((D : ℤ) + 1) (by omega)) (hz ((D : ℤ) + 2) (by omega)) hd1
        have hHP0 : HP 0 ≤ 3 := by
          have e0 : qconvZ HP 0 = (3 : ℤ) * HP 0 := by
            simp only [qconvZ]; norm_num
            rw [hpad (-1) (by norm_num), hpad (-2) (by norm_num)]
            ring
          have := (hF 0).2
          omega
        have hlt : HP 0 < 9 := by have := (hH 0).1; omega
        set S : Finset ℕ := (Finset.range (D - 3)).filter (fun j => HP (j : ℤ) < 9) with hS
        have hSne : S.Nonempty := by
          refine ⟨0, ?_⟩
          rw [hS]
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlt⟩
        obtain ⟨m, hmS, hmmax⟩ : ∃ m, m ∈ S ∧ ∀ j ∈ S, j ≤ m :=
          ⟨S.max' hSne, Finset.max'_mem S hSne, fun j hj => Finset.le_max' S j hj⟩
        have hm_lt3 : m < D - 3 := Finset.mem_range.mp (Finset.mem_filter.mp hmS).1
        have hmP : HP (m : ℤ) < 9 := (Finset.mem_filter.mp hmS).2
        have hrun : ∀ j : ℕ, m < j → j ≤ D - 3 → HP (j : ℤ) = 9 := by
          intro j hj1 hj2
          rcases lt_or_eq_of_le hj2 with hlt3 | heq
          · have hnot : ¬ (HP (j : ℤ) < 9) := by
              intro hc
              have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt3, hc⟩
              have := hmmax j hmem
              omega
            have := (hH (j : ℤ)).2
            omega
          · rw [heq]
            rw [show (((D - 3 : ℕ)) : ℤ) = (D : ℤ) - 3 from by omega]
            exact t4
        have hD4S : D - 4 ∉ S := by
          intro hmem
          have hp : HP (((D - 4 : ℕ)) : ℤ) < 9 := (Finset.mem_filter.mp hmem).2
          rw [show (((D - 4 : ℕ)) : ℤ) = (D : ℤ) - 4 from by omega] at hp
          omega
        have hne4 : m ≠ D - 4 := fun he => hD4S (he ▸ hmS)
        have hmle : m ≤ D - 5 := by omega
        have hm1lt : m < m + 1 := by omega
        have hm2lt : m < m + 2 := by omega
        have hm1le : m + 1 ≤ D - 3 := by omega
        have hm2le : m + 2 ≤ D - 3 := by omega
        have h9a : HP ((m : ℤ) + 1) = 9 := hrun (m + 1) hm1lt hm1le
        have h9b : HP ((m : ℤ) + 2) = 9 := hrun (m + 2) hm2lt hm2le
        obtain ⟨u1, u2, u3, u4, u5, g1, g2, g3, g4⟩ :=
          block_atZ (fun j => 9 - HP j) (fun j => 9 - qconvZ HP j)
            (fun k => by
              have h := hH k
              change (0:ℤ) ≤ 9 - HP k ∧ 9 - HP k ≤ 9
              constructor <;> omega)
            (fun k => by
              have h := hF k
              change (0:ℤ) ≤ 9 - qconvZ HP k ∧ 9 - qconvZ HP k ≤ 9
              constructor <;> omega)
            (dual_recZ HP (qconvZ HP) (qconvZ_core HP)) (m : ℤ)
            (by
              have hb : (fun j => 9 - HP j) ((m : ℤ) + 1) = 9 - HP ((m : ℤ) + 1) := rfl
              omega)
            (by
              have hb : (fun j => 9 - HP j) ((m : ℤ) + 2) = 9 - HP ((m : ℤ) + 2) := rfl
              omega)
            (by
              have hb : (fun j => 9 - HP j) (m : ℤ) = 9 - HP (m : ℤ) := rfl
              omega)
        have v8 : HP (m : ℤ) = 8 := by linarith
        have v6 : HP ((m : ℤ) - 1) = 6 := by linarith
        have v3 : HP ((m : ℤ) - 2) = 3 := by linarith
        have v0a : HP ((m : ℤ) - 3) = 0 := by linarith
        have v0b : HP ((m : ℤ) - 4) = 0 := by linarith
        have hm2 : 2 ≤ m := by
          rcases Nat.lt_or_ge m 2 with h | h
          · exfalso
            have hneg : (m : ℤ) - 2 < 0 := by omega
            rw [hpad ((m : ℤ) - 2) hneg] at v3
            omega
          · exact h
        have hbp := block_partZ HP D m hm2 (by omega) t1 t2 t3 hrun v8 v6 v3
        by_cases hm5 : 5 ≤ m
        · set HP' : ℤ → ℤ := fun k => if k ≤ (m : ℤ) - 5 then HP k else 0 with hP'
          have hpad' : ∀ k : ℤ, k < 0 → HP' k = 0 := by
            intro k hk
            rw [show HP' k = (if k ≤ (m : ℤ) - 5 then HP k else 0) from by rw [hP']]
            rw [ite_eq_left (by omega)]
            exact hpad k hk
          have hz2 : ∀ k : ℤ, (((m - 5 : ℕ)) : ℤ) < k → HP' k = 0 := by
            intro k hk
            rw [show HP' k = (if k ≤ (m : ℤ) - 5 then HP k else 0) from by rw [hP']]
            rw [ite_eq_right (by omega)]
          have hb2 : ∀ k : ℤ, 0 ≤ HP' k ∧ HP' k ≤ 9 := by
            intro k
            rw [show HP' k = (if k ≤ (m : ℤ) - 5 then HP k else 0) from by rw [hP']]
            by_cases hk : k ≤ (m : ℤ) - 5
            · rw [ite_eq_left hk]; exact hH k
            · rw [ite_eq_right hk]; exact ⟨le_refl 0, by norm_num⟩
          have hfb2 : ∀ k : ℤ, 0 ≤ qconvZ HP' k ∧ qconvZ HP' k ≤ 9 := by
            intro k
            rw [show HP' = (fun j : ℤ => if j ≤ (m : ℤ) - 5 then HP j else 0) from hP']
            by_cases hk : k ≤ (m : ℤ) - 3
            · have key : ∀ j : ℤ, j ≤ (m : ℤ) - 3 →
                  (if j ≤ (m : ℤ) - 5 then HP j else 0) = HP j := by
                intro j hj
                by_cases h : j ≤ (m : ℤ) - 5
                · rw [ite_eq_left h]
                · rw [ite_eq_right h]
                  have : j = (m : ℤ) - 4 ∨ j = (m : ℤ) - 3 := by omega
                  rcases this with hh | hh
                  · rw [hh]; exact v0b.symm
                  · rw [hh]; exact v0a.symm
              have e : qconvZ (fun j : ℤ => if j ≤ (m : ℤ) - 5 then HP j else 0) k
                  = qconvZ HP k := by
                simp only [qconvZ]
                rw [key k hk, key (k - 1) (by omega), key (k - 2) (by omega)]
              rw [e]; exact hF k
            · have e : qconvZ (fun j : ℤ => if j ≤ (m : ℤ) - 5 then HP j else 0) k = 0 := by
                have e0 : (if k ≤ (m : ℤ) - 5 then HP k else 0) = 0 := ite_eq_right (by omega)
                have e1 : (if k - 1 ≤ (m : ℤ) - 5 then HP (k - 1) else 0) = 0 :=
                  ite_eq_right (by omega)
                have e2 : (if k - 2 ≤ (m : ℤ) - 5 then HP (k - 2) else 0) = 0 :=
                  ite_eq_right (by omega)
                simp only [qconvZ]
                rw [e0, e1, e2]; ring
              rw [e]; exact ⟨le_refl 0, by norm_num⟩
          have hIH := ih (m - 5) (by omega) HP' hpad' hz2 hb2 hfb2
          have wb : HP (((m - 4 : ℕ)) : ℤ) = 0 := by
            rw [show ((m - 4 : ℕ) : ℤ) = (m : ℤ) - 4 from by omega]; exact v0b
          have wa : HP (((m - 3 : ℕ)) : ℤ) = 0 := by
            rw [show ((m - 3 : ℕ) : ℤ) = (m : ℤ) - 3 from by omega]; exact v0a
          have htail : (∑ k ∈ Finset.range (m - 2), HP (k : ℤ) * 2 ^ k)
              = (∑ k ∈ Finset.range (((m - 5 : ℕ)) + 1), HP' (k : ℤ) * 2 ^ k) := by
            rw [show m - 2 = m - 4 + 1 + 1 from by omega]
            rw [Finset.sum_range_succ, Finset.sum_range_succ]
            rw [show m - 4 + 1 = m - 3 from by omega, wb, wa]
            simp only [zero_mul, add_zero]
            rw [show ((m - 5 : ℕ)) + 1 = m - 4 from by omega]
            refine Finset.sum_congr rfl ?_
            intro k hk
            have hk' : k < m - 4 := Finset.mem_range.mp hk
            have hPk : HP' (k : ℤ) = (if (k : ℤ) ≤ (m : ℤ) - 5 then HP (k : ℤ) else 0) := by
              rw [hP']
            rw [hPk]
            rw [ite_eq_left (by omega)]
          have hA : (25 : ℤ) ∣ (∑ k ∈ Finset.range (D + 1), HP (k : ℤ) * 2 ^ k)
              - (∑ k ∈ Finset.range (m - 2), HP (k : ℤ) * 2 ^ k) := by
            rw [hbp]; exact dvd_mul_right 25 _
          have hB : (25 : ℤ) ∣ (∑ k ∈ Finset.range (m - 2), HP (k : ℤ) * 2 ^ k) := by
            rw [htail]; exact hIH
          have hsum := dvd_add hA hB
          rwa [sub_add_cancel] at hsum
        · have hzero : (∑ k ∈ Finset.range (m - 2), HP (k : ℤ) * 2 ^ k) = 0 := by
            refine Finset.sum_eq_zero (fun k hk => ?_)
            have hk' : k < m - 2 := Finset.mem_range.mp hk
            have hz0 : HP (k : ℤ) = 0 := by
              rcases lt_trichotomy (k : ℤ) ((m : ℤ) - 3) with h | h | h
              · rcases lt_or_eq_of_le (by omega : (k : ℤ) ≤ (m : ℤ) - 4) with h2 | h2
                · exact hpad (k : ℤ) (by omega)
                · rw [show (k : ℤ) = (m : ℤ) - 4 from h2]; exact v0b
              · rw [h]; exact v0a
              · omega
            rw [hz0]; ring
          have hA : (25 : ℤ) ∣ (∑ k ∈ Finset.range (D + 1), HP (k : ℤ) * 2 ^ k)
              - (∑ k ∈ Finset.range (m - 2), HP (k : ℤ) * 2 ^ k) := by
            rw [hbp]; exact dvd_mul_right 25 _
          rw [hzero, sub_zero] at hA
          exact hA

end A253280A2
