/-
A253280 · §3 `lem:h9_q`: at height `9` the only possible factor with `|g(2)| = 1` is
`q(X) = X² - 3X + 3`.

Paper proof: apply `eq:deg_bound` with `M = 9`, getting `2^{d-1}σ² ≤ 81/32 < 4`, hence `d = 2`
and `σ = g(1) = 1`; if `lc(f) ≥ 2` then `eq:deg_bound` with `M = 9/2` gives `2^{d-1}σ² ≤ 81/56 < 2`,
a contradiction, so `lc(f) = lc(g) = 1`; a monic quadratic with `g(1) = g(2) = 1` is
`g = 1 + (X-1)(X-2) = q`.

This file contains the coefficientwise cast `ℤ[X] → ℝ[X]` and its basic API.
-/
import Mathlib.Tactic.IntervalCases
import Mathlib.Topology.Algebra.Order.Polynomial
import A253280A2.Basic
import A253280A2.Reflection

open Polynomial

namespace A253280A2

/-! ## Casting integer polynomials to real polynomials -/

/-- The coefficientwise cast `ℤ[X] → ℝ[X]`. -/
noncomputable def toR (p : ℤ[X]) : ℝ[X] := p.map (Int.castRingHom ℝ)

@[simp] lemma toR_coeff (p : ℤ[X]) (k : ℕ) : (toR p).coeff k = (p.coeff k : ℝ) := by
  simp [toR]

lemma toR_injective : Function.Injective toR := by
  intro p q hpq
  ext k
  have hk : ((p.coeff k : ℤ) : ℝ) = ((q.coeff k : ℤ) : ℝ) := by
    simpa [toR] using congrArg (fun r : ℝ[X] => r.coeff k) hpq
  exact_mod_cast hk

@[simp] lemma toR_zero : toR (0 : ℤ[X]) = 0 := by simp [toR]

@[simp] lemma toR_one : toR (1 : ℤ[X]) = 1 := by simp [toR]

lemma toR_mul (p q : ℤ[X]) : toR (p * q) = toR p * toR q := by
  simp [toR]

lemma toR_add (p q : ℤ[X]) : toR (p + q) = toR p + toR q := by
  simp [toR]

lemma toR_natDegree (p : ℤ[X]) : (toR p).natDegree = p.natDegree := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · apply le_antisymm
    · rw [toR]
      exact natDegree_map_le ..
    · rw [toR]
      refine le_natDegree_of_ne_zero ?_
      rw [coeff_map, Int.coe_castRingHom]
      change ((p.coeff p.natDegree : ℤ) : ℝ) ≠ 0
      exact_mod_cast leadingCoeff_ne_zero.mpr hp

lemma toR_leadingCoeff (p : ℤ[X]) : (toR p).leadingCoeff = (p.leadingCoeff : ℝ) := by
  rw [leadingCoeff, leadingCoeff, toR_natDegree, toR_coeff]

lemma toR_eval_two (p : ℤ[X]) : (toR p).eval 2 = ((p.eval 2 : ℤ) : ℝ) := by
  rw [toR, eval_map, eval₂_eq_sum_range, eval_eq_sum_range]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Int.coe_castRingHom]

lemma toR_eval_one (p : ℤ[X]) : (toR p).eval 1 = ((p.eval 1 : ℤ) : ℝ) := by
  rw [toR, eval_map, eval₂_eq_sum_range, eval_eq_sum_range]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Int.coe_castRingHom]

/-- Nonnegative coefficients survive the cast. -/
lemma toR_nonneg (p : ℤ[X]) (hp : ∀ k, 0 ≤ p.coeff k) (k : ℕ) : 0 ≤ (toR p).coeff k := by
  rw [toR_coeff]
  exact_mod_cast hp k

/-- `Bounded` over `ℤ` gives the coefficient bounds over `ℝ`. -/
lemma toR_bounded (p : ℤ[X]) (M : ℤ) (hp : Bounded p M) (k : ℕ) :
    0 ≤ (toR p).coeff k ∧ (toR p).coeff k ≤ (M : ℝ) := by
  obtain ⟨h0, h1⟩ := hp k
  constructor
  · rw [toR_coeff]; exact_mod_cast h0
  · rw [toR_coeff]; exact_mod_cast h1

/-- `(toR p)(2) = ±1` implies `p(2) = ±1`. -/
lemma toR_eval_two_eq_one (p : ℤ[X]) (hp : (p.eval 2).natAbs = 1) :
    (toR p).eval 2 = 1 ∨ (toR p).eval 2 = -1 := by
  rw [toR_eval_two]
  rcases Int.natAbs_eq_iff.mp hp with h | h
  · exact Or.inl (by rw [h]; norm_num)
  · exact Or.inr (by rw [h]; norm_num)

/-- A nonzero real polynomial with positive leading coefficient is positive somewhere
on `(0, ∞)`. -/
lemma exists_pos_on_Ioi (g : ℝ[X]) (hg : g ≠ 0) (hlc : 0 < g.leadingCoeff) :
    ∃ x0 : ℝ, 0 < x0 ∧ 0 < g.eval x0 := by
  rcases Nat.eq_zero_or_pos g.natDegree with h0 | hpos
  · refine ⟨1, by norm_num, ?_⟩
    rw [eq_C_of_natDegree_eq_zero h0] at hlc ⊢
    simpa using hlc
  · have hdeg : 0 < g.degree := by
      rw [degree_eq_natDegree hg]
      exact_mod_cast hpos
    have hev : ∀ᶠ x in Filter.atTop, 0 < g.eval x :=
      (g.tendsto_atTop_of_leadingCoeff_nonneg hdeg hlc.le).eventually_gt_atTop 0
    rw [Filter.eventually_atTop] at hev
    obtain ⟨a, ha⟩ := hev
    exact ⟨max a 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ha _ (le_max_left _ _)⟩

/-- If `f = g·h` has nonnegative coefficients, `f ≠ 0` and `lc(g) > 0`, then `g` is
positive on `(0, ∞)`. -/
theorem pos_on_Ioi_of_lc (f g h : ℝ[X]) (hf : f = g * h) (hcoeff : ∀ k, 0 ≤ f.coeff k)
    (hne : f ≠ 0) (hlc : 0 < g.leadingCoeff) : ∀ x : ℝ, 0 < x → 0 < g.eval x := by
  have hfpos : ∀ y : ℝ, 0 < y → 0 < f.eval y :=
    fun y hy => eval_pos_of_coeff_nonneg f hcoeff hne hy
  have hgne : ∀ y : ℝ, 0 < y → g.eval y ≠ 0 := by
    intro y hy h0
    have hz : f.eval y = 0 := by rw [hf, eval_mul, h0, zero_mul]
    exact (hfpos y hy).ne' hz
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [hf, zero_mul] at hne
    exact hne rfl
  obtain ⟨x0, hx0, hgx0⟩ := exists_pos_on_Ioi g hg0 hlc
  intro x hx
  by_contra hcon
  push Not at hcon
  rcases lt_or_eq_of_le hcon with hlt | heq
  · rcases lt_or_ge x x0 with hxx0 | hxx0
    · have hmem : (0 : ℝ) ∈ Set.Ioo (g.eval x) (g.eval x0) := ⟨hlt, hgx0⟩
      obtain ⟨c, hc, hcz⟩ :=
        intermediate_value_Ioo (le_of_lt hxx0) g.continuous.continuousOn hmem
      exact hgne c (lt_trans hx hc.1) hcz
    · rcases lt_or_eq_of_le hxx0 with h0x | hEq
      · have hmem : (0 : ℝ) ∈ Set.Ioo (-(g.eval x0)) (-(g.eval x)) :=
          ⟨by linarith, by linarith⟩
        obtain ⟨c, hc, hcz⟩ :=
          intermediate_value_Ioo (le_of_lt h0x) (g.continuous.neg).continuousOn hmem
        have hczero : g.eval c = 0 := by simpa using hcz
        exact hgne c (lt_trans hx0 hc.1) hczero
      · rw [hEq] at hgx0
        exact absurd hgx0 (not_lt.mpr hcon)
  · exact hgne x hx heq

/-- **Lemma `lem:h9_q`**.  At height `9`, a nonconstant factor `g` of `f` with
`|g(2)| = 1` and positive leading coefficient is `q`.

Proof plan (paper): `g > 0` on `(0, ∞)` (so `g(2) = 1`, `σ = g(1) ≥ 1`); `eq:deg_bound` at `M = 9`
gives `2^{d-1}σ² ≤ 81/32 < 4`, hence `d ∈ {2}`
(a linear `g` with `g(1) > 0` and `g(2) = 1` is impossible); `σ = 1`; if `lc(f) ≥ 2`,
`eq:deg_bound` at `M = 9/2` gives `2^{d-1}σ² ≤ 81/56 < 2`, so
`lc(f) = lc(g) = 1`; a monic quadratic with `g(1) = g(2) = 1` is `q`. -/
theorem h9_q (f g : ℤ[X]) (hcoeff : Bounded f 9) (hne : f ≠ 0)
    (hdeg : 1 ≤ g.natDegree) (hdvd : g ∣ f) (hg2 : (g.eval 2).natAbs = 1)
    (hlc : 0 < g.leadingCoeff) : g = q := by
  obtain ⟨h, hf⟩ := hdvd
  have hgne : g ≠ 0 := by
    intro h0
    rw [h0] at hdeg
    simp at hdeg
  have hhne : h ≠ 0 := by
    intro h0
    rw [hf, h0, mul_zero] at hne
    exact hne rfl
  -- the leading coefficient of `f` is a positive integer
  have hflc : (0 : ℤ) < f.leadingCoeff := by
    have h0 : 0 ≤ f.leadingCoeff := by
      rw [← coeff_natDegree]
      exact (hcoeff f.natDegree).1
    have hne0 : f.leadingCoeff ≠ 0 := fun hh => hne (leadingCoeff_eq_zero.mp hh)
    omega
  -- transfer to ℝ
  set fr : ℝ[X] := toR f with hfrdef
  set gr : ℝ[X] := toR g with hgrdef
  set hr : ℝ[X] := toR h with hhrdef
  have hfr_eq : fr = gr * hr := by
    rw [hfrdef, hgrdef, hhrdef, hf, toR_mul]
  have hgrne : gr ≠ 0 := by
    intro h0
    apply hgne
    apply toR_injective
    rw [← hgrdef, h0, toR_zero]
  have hhrne : hr ≠ 0 := by
    intro h0
    apply hhne
    apply toR_injective
    rw [← hhrdef, h0, toR_zero]
  have hfrne : fr ≠ 0 := by
    rw [hfr_eq]
    exact mul_ne_zero hgrne hhrne
  have hcoeffR : ∀ k, 0 ≤ fr.coeff k := fun k => (toR_bounded f 9 hcoeff k).1
  have hcoeffR9 : ∀ k, fr.coeff k ≤ 9 := fun k => (toR_bounded f 9 hcoeff k).2
  have hlcR : 0 < gr.leadingCoeff := by
    rw [hgrdef, toR_leadingCoeff]
    exact_mod_cast hlc
  have hgrpos : ∀ x : ℝ, 0 < x → 0 < gr.eval x :=
    pos_on_Ioi_of_lc fr gr hr hfr_eq hcoeffR hfrne hlcR
  have hg2R : gr.eval 2 = 1 := by
    rcases toR_eval_two_eq_one g hg2 with h2 | h2
    · rw [hgrdef]; exact h2
    · exfalso
      have hp := hgrpos 2 (by norm_num)
      rw [hgrdef, h2] at hp
      norm_num at hp
  have hσpos : 0 < gr.eval 1 := hgrpos 1 (by norm_num)
  have hd_eq : gr.natDegree = g.natDegree := by rw [hgrdef]; exact toR_natDegree g
  have hdge1 : 1 ≤ gr.natDegree := by rw [hd_eq]; exact hdeg
  have hfrdeg : fr.natDegree = gr.natDegree + hr.natDegree := by
    rw [hfr_eq, natDegree_mul hgrne hhrne]
  have hf_lc_pos : 0 < fr.coeff (gr.natDegree + hr.natDegree) := by
    rw [← hfrdeg, coeff_natDegree, hfrdef, toR_leadingCoeff]
    exact_mod_cast hflc
  have hσint : gr.eval 1 = ((g.eval 1 : ℤ) : ℝ) := by rw [hgrdef, toR_eval_one]
  have hσ1 : (1 : ℝ) ≤ gr.eval 1 := by
    rw [hσint]
    have hpos : (0 : ℤ) < g.eval 1 := by
      have hp : (0 : ℝ) < ((g.eval 1 : ℤ) : ℝ) := by rw [← hσint]; exact hσpos
      exact_mod_cast hp
    exact_mod_cast (by omega : (1 : ℤ) ≤ g.eval 1)
  -- step 1: `2 ≤ d` (a linear `g = cX + e` with `c ≥ 1` and `g(2) = 1` has
  -- `g(1) = 1 - c ≤ 0`, contradicting positivity)
  have hd2 : 2 ≤ gr.natDegree := by
    by_contra hlt
    have hlt1 : gr.natDegree ≤ 1 := by omega
    have hd1 : gr.natDegree = 1 := le_antisymm hlt1 hdge1
    have hc1 : (1 : ℝ) ≤ gr.coeff 1 := by
      have h1 : gr.coeff 1 = gr.leadingCoeff := by
        rw [← hd1, coeff_natDegree]
      rw [h1, hgrdef, toR_leadingCoeff]
      exact_mod_cast hlc
    have hc0 : gr.coeff 0 = 1 - 2 * gr.coeff 1 := by
      have h2 := eval_eq_sum_range (p := gr) (x := (2 : ℝ))
      rw [hd1] at h2
      rw [hg2R] at h2
      simp only [Finset.sum_range_succ] at h2
      norm_num at h2
      linarith
    have h1 : gr.eval 1 = gr.coeff 0 + gr.coeff 1 := by
      have h2 := eval_eq_sum_range (p := gr) (x := (1 : ℝ))
      rw [hd1] at h2
      simp only [Finset.sum_range_succ] at h2
      norm_num at h2
      linarith
    have hpos1 : 0 < gr.eval 1 := hgrpos 1 (by norm_num)
    linarith [h1, hc0, hc1, hpos1]
  -- step 2: `eq:deg_bound` at `M = 9`
  have hden1 : (1 : ℝ) ≤ fr.coeff (gr.natDegree + hr.natDegree) := by
    rw [← hfrdeg, coeff_natDegree, hfrdef, toR_leadingCoeff]
    exact_mod_cast hflc
  have hu9 : ∀ j : ℕ,
      0 ≤ fr.coeff (gr.natDegree + hr.natDegree - j) /
        fr.coeff (gr.natDegree + hr.natDegree) ∧
      fr.coeff (gr.natDegree + hr.natDegree - j) /
        fr.coeff (gr.natDegree + hr.natDegree) ≤ (9 : ℝ) := by
    intro j
    have hden : 0 < fr.coeff (gr.natDegree + hr.natDegree) := hf_lc_pos
    constructor
    · exact div_nonneg (hcoeffR _) (le_of_lt hden)
    · rw [div_le_iff₀ hden]
      nlinarith [hcoeffR9 (gr.natDegree + hr.natDegree - j), hden1]
  have hb9 : 2 ^ (gr.natDegree - 1) * (gr.eval 1) ^ 2 ≤ (81 : ℝ) / 32 := by
    have h := deg_bound fr gr hr gr.natDegree hr.natDegree 9 hfr_eq rfl rfl hdge1
      (by norm_num) hf_lc_pos hσpos hu9 hg2R
    norm_num at h
    exact h
  -- step 3: `d = 2` and `σ = 1`
  have hgd2 : gr.natDegree = 2 := by
    by_contra hne2
    have h3 : 3 ≤ gr.natDegree := by omega
    have h4 : (4 : ℝ) ≤ 2 ^ (gr.natDegree - 1) := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (gr.natDegree - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith [hb9, h4, hσ1, sq_nonneg (gr.eval 1)]
  have hσ_eq : gr.eval 1 = 1 := by
    have hb : (2 : ℝ) * (gr.eval 1) ^ 2 ≤ (81 : ℝ) / 32 := by
      have h := hb9
      rw [hgd2] at h
      norm_num at h
      exact h
    have hlt : gr.eval 1 < 2 := by nlinarith [hb, hσ1]
    rw [hσint] at hlt ⊢
    have hpos : (0 : ℤ) < g.eval 1 := by
      have hp : (0 : ℝ) < ((g.eval 1 : ℤ) : ℝ) := by rw [← hσint]; exact hσpos
      exact_mod_cast hp
    have h2 : g.eval 1 < 2 := by exact_mod_cast hlt
    have hone : g.eval 1 = 1 := by omega
    rw [hone]; norm_num
  -- step 4: `lc f = 1`, hence `lc g = 1`
  have hflc1 : f.leadingCoeff = 1 := by
    by_contra hne1
    have h2 : (2 : ℤ) ≤ f.leadingCoeff := by omega
    have hden2 : (2 : ℝ) ≤ fr.coeff (gr.natDegree + hr.natDegree) := by
      rw [← hfrdeg, coeff_natDegree, hfrdef, toR_leadingCoeff]
      exact_mod_cast h2
    have hu9h : ∀ j : ℕ,
        0 ≤ fr.coeff (gr.natDegree + hr.natDegree - j) /
          fr.coeff (gr.natDegree + hr.natDegree) ∧
        fr.coeff (gr.natDegree + hr.natDegree - j) /
          fr.coeff (gr.natDegree + hr.natDegree) ≤ (9 / 2 : ℝ) := by
      intro j
      have hden : 0 < fr.coeff (gr.natDegree + hr.natDegree) := hf_lc_pos
      constructor
      · exact div_nonneg (hcoeffR _) (le_of_lt hden)
      · rw [div_le_iff₀ hden]
        nlinarith [hcoeffR9 (gr.natDegree + hr.natDegree - j), hden2]
    have h := deg_bound fr gr hr gr.natDegree hr.natDegree (9 / 2) hfr_eq rfl rfl hdge1
      (by norm_num) hf_lc_pos hσpos hu9h hg2R
    rw [hgd2, hσ_eq] at h
    norm_num at h
  have hglc1 : g.leadingCoeff = 1 := by
    have hmul : g.leadingCoeff * h.leadingCoeff = 1 := by
      rw [← leadingCoeff_mul, ← hf, hflc1]
    have habs : g.leadingCoeff.natAbs * h.leadingCoeff.natAbs = 1 := by
      rw [← Int.natAbs_mul, hmul]
      norm_num
    have h1 : g.leadingCoeff.natAbs = 1 :=
      Nat.dvd_one.mp ⟨h.leadingCoeff.natAbs, habs.symm⟩
    rcases Int.natAbs_eq_iff.mp h1 with h1' | h1'
    · exact h1'
    · omega
  -- step 5: coefficient comparison gives `g = q`
  have hgnat : g.natDegree = 2 := by rw [← hd_eq]; exact hgd2
  have hc2 : g.coeff 2 = 1 := by
    have h : g.coeff 2 = g.leadingCoeff := by rw [← hgnat, coeff_natDegree]
    rw [h, hglc1]
  have hg1Z : g.eval 1 = 1 := by
    have h : ((g.eval 1 : ℤ) : ℝ) = 1 := by rw [← hσint]; exact hσ_eq
    exact_mod_cast h
  have hg2Z : g.eval 2 = 1 := by
    have h : ((g.eval 2 : ℤ) : ℝ) = 1 := by
      rw [← toR_eval_two g, ← hgrdef]
      exact hg2R
    exact_mod_cast h
  have h1 : g.coeff 0 + g.coeff 1 + g.coeff 2 = 1 := by
    have h := eval_eq_sum_range (p := g) (x := (1 : ℤ))
    rw [hgnat] at h
    norm_num [Finset.sum_range_succ] at h
    rw [hg1Z] at h
    linarith
  have h2 : g.coeff 0 + 2 * g.coeff 1 + 4 * g.coeff 2 = 1 := by
    have h := eval_eq_sum_range (p := g) (x := (2 : ℤ))
    rw [hgnat] at h
    norm_num [Finset.sum_range_succ] at h
    rw [hg2Z] at h
    linarith
  have hgc0 : g.coeff 0 = 3 := by
    rw [hc2] at h1 h2
    linarith
  have hgc1 : g.coeff 1 = -3 := by
    rw [hc2] at h1 h2
    linarith
  ext k
  have hq0 : q.coeff 0 = 3 := by simp [q, coeff_X]
  have hq1 : q.coeff 1 = -3 := by simp [q, coeff_X]
  have hq2 : q.coeff 2 = 1 := by simp [q, coeff_X]
  rcases Nat.lt_or_ge k 3 with hk | hk
  · interval_cases k
    · rw [hgc0, hq0]
    · rw [hgc1, hq1]
    · rw [hc2, hq2]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < k),
      coeff_eq_zero_of_natDegree_lt (by rw [q_natDegree]; omega : q.natDegree < k)]

end A253280A2
