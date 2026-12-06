/-
A253280 · §2 `lem:reflection`: the circle-reflection identity.

For `f = g·h` with nonnegative coefficients, `|g(2)| = 1`, `deg g = d`, and
`f_0^* = lc f > 0`, the paper proves the completed-square identity `eq:reflect_id`

  `t^d Σ_j t^j (P_j - Y)^2 + Σ_{j≥1} t^j u_j (M - u_j) = t^d Y^2/(1-t) - (M-1)`,

where `P(v) = g(v/t)·h^*(v)/f_0^*`, `u_j = f^*_j/f_0^*` and `Y = M·g(1/t)/(2·g(1))`,
then deduces the real-axis bound `eq:real_axis`, the degree bound `eq:deg_bound` and the evaluation
bound `eq:reflection_eval`.

We work over `ℝ[X]`; the applications start from `ℤ[X]` and map coefficients to `ℝ`.
The identity is purely algebraic in `t` (no integration or complex analysis): its
content is Parseval's identity for reciprocal polynomials, obtained by a coefficient
computation.

## Finite sums

`P` has degree `≤ n = d + m`, so `P_j = 0` for `j > n`; the paper's sums over `j ≥ 0`
therefore split into the part `j ≤ n` and an explicit geometric tail.  We state `eq:reflect_id`
with the tail written out:

  `t^d Σ_{j≤n} t^j (P_j - Y)^2 + t^d Y^2 t^{n+1}/(1-t) + Σ_{1≤j≤n} t^j u_j (M - u_j)
     = t^d Y^2/(1-t) - (M-1)`.

This is exactly the paper's identity (`Σ_{j>n} (P_j - Y)^2 t^j = Y^2 t^{n+1}/(1-t)`),
and it is slightly stronger than what `eq:real_axis` and `eq:reflection_eval` need.

## Status

Everything below is proved.  The identity `eq:reflect_id` is stated in finite-sum form and
reduces to the paper's version by adding the geometric tail `Σ_{j>n} (P_j - Y)^2 t^j`.
-/
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Order.Lattice

open Polynomial

namespace A253280A2

/-! ## Reciprocal coefficients -/

/-- `p^*(v) = v^N p(1/v)` (mathlib's `Polynomial.reflect`).

If `p.natDegree ≤ N`, the `j`-th coefficient is `p_{N-j}` and all coefficients of index
`> N` vanish; this is the paper's coefficient convention `a_j^* = a_{m-j}`. -/
noncomputable def star (p : ℝ[X]) (N : ℕ) : ℝ[X] := reflect N p

lemma star_coeff (p : ℝ[X]) (N j : ℕ) : (star p N).coeff j = p.coeff (revAt N j) :=
  coeff_reflect N p j

lemma star_coeff_of_le (p : ℝ[X]) {N j : ℕ} (hj : j ≤ N) :
    (star p N).coeff j = p.coeff (N - j) := by
  rw [star_coeff, revAt_le hj]

lemma star_natDegree_le (p : ℝ[X]) {N : ℕ} (h : p.natDegree ≤ N) :
    (star p N).natDegree ≤ N := by
  simpa [star, max_eq_left h] using natDegree_reflect_le (N := N) (p := p)

/-- `star` is multiplicative when the degrees fit. -/
lemma star_mul (p q : ℝ[X]) {d m : ℕ} (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ m) :
    star (p * q) (d + m) = star p d * star q m :=
  reflect_mul p q hp hq

/-! ## The substitution `X ↦ t·X` -/

/-- Coefficient formula for `X ↦ t·X`: `(R(tX))_j = R_j · t^j`. -/
lemma comp_C_mul_X_coeff (R : ℝ[X]) (t : ℝ) (j : ℕ) :
    (R.comp (C t * X)).coeff j = R.coeff j * t ^ j := by
  induction R using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, hp, hq, coeff_add, add_mul]
  | monomial n a =>
      rw [monomial_comp, mul_pow, ← C_pow]
      rw [← mul_assoc, ← C_mul, coeff_C_mul, coeff_X_pow]
      by_cases h : j = n
      · subst h
        rw [ite_eq_left rfl, mul_one, coeff_monomial, Finsupp.single_eq_same]
      · rw [ite_eq_right h, mul_zero]
        have hn : ¬ n = j := fun hh => h hh.symm
        rw [coeff_monomial, Finsupp.single_eq_of_ne (Ne.symm hn), zero_mul]

/-- `R(tX)`. -/
noncomputable def stretch (R : ℝ[X]) (t : ℝ) : ℝ[X] := R.comp (C t * X)

lemma stretch_coeff (R : ℝ[X]) (t : ℝ) (j : ℕ) :
    (stretch R t).coeff j = R.coeff j * t ^ j := by
  rw [stretch]
  exact comp_C_mul_X_coeff R t j

lemma stretch_mul (A B : ℝ[X]) (t : ℝ) :
    stretch (A * B) t = stretch A t * stretch B t := by
  rw [stretch, stretch, stretch, mul_comp]

lemma stretch_natDegree_le (R : ℝ[X]) (t : ℝ) : (stretch R t).natDegree ≤ R.natDegree := by
  refine le_trans (natDegree_comp_le (p := R) (q := C t * X)) ?_
  have hq : (C t * X : ℝ[X]).natDegree ≤ 1 := by
    refine le_trans natDegree_mul_le ?_
    have h1 : (C t : ℝ[X]).natDegree = 0 := natDegree_C t
    have h2 : (X : ℝ[X]).natDegree = 1 := natDegree_X
    omega
  calc R.natDegree * (C t * X : ℝ[X]).natDegree ≤ R.natDegree * 1 :=
        Nat.mul_le_mul_left _ hq
    _ = R.natDegree := mul_one _

/-! ## `g(v/t)` and the mirror `v^N R(t/v)` -/

/-- `g(v/t)`, as a polynomial in `v` (of degree `≤ d`). -/
noncomputable def gscale (g : ℝ[X]) (d : ℕ) (t : ℝ) : ℝ[X] :=
  ∑ a ∈ Finset.range (d + 1), C (g.coeff a / t ^ a) * X ^ a

lemma gscale_coeff (g : ℝ[X]) (d : ℕ) (t : ℝ) (a : ℕ) :
    (gscale g d t).coeff a = if a ≤ d then g.coeff a / t ^ a else 0 := by
  have hcoeff : (∑ i ∈ Finset.range (d + 1), C (g.coeff i / t ^ i) * X ^ i).coeff a
      = ∑ i ∈ Finset.range (d + 1), (C (g.coeff i / t ^ i) * X ^ i).coeff a := by
    simp only [← lcoeff_apply]
    exact map_sum (lcoeff ℝ a) _ _
  rw [gscale, hcoeff]
  by_cases ha : a ≤ d
  · rw [ite_eq_left ha]
    have hmem : a ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single a]
    · rw [coeff_C_mul, coeff_X_pow, ite_eq_left rfl, mul_one]
    · intro i _ hne
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right (Ne.symm hne), mul_zero]
    · intro h; exact absurd hmem h
  · rw [ite_eq_right ha]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [coeff_C_mul, coeff_X_pow]
    have hne : ¬ (a = i) := by
      have hi' : i ≤ d := by simpa using hi
      omega
    rw [ite_eq_right hne, mul_zero]

lemma gscale_natDegree_le (g : ℝ[X]) (d : ℕ) (t : ℝ) : (gscale g d t).natDegree ≤ d := by
  refine le_trans (natDegree_sum_le _ _) (Finset.sup_le ?_)
  intro a ha
  refine le_trans (natDegree_C_mul_le _ _) ?_
  rw [natDegree_X_pow]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)

/-- `v^N R(t/v)`: the mirror of `star` with weights `t^j`. -/
noncomputable def mirror (R : ℝ[X]) (N : ℕ) (t : ℝ) : ℝ[X] := star (stretch R t) N

lemma mirror_coeff (R : ℝ[X]) (N : ℕ) (t : ℝ) (hR : R.natDegree ≤ N) (m : ℕ) :
    (mirror R N t).coeff m = if m ≤ N then R.coeff (N - m) * t ^ (N - m) else 0 := by
  rw [mirror]
  by_cases hm : m ≤ N
  · rw [star_coeff_of_le _ hm, stretch_coeff, ite_eq_left hm]
  · rw [ite_eq_right hm]
    refine coeff_eq_zero_of_natDegree_lt ?_
    have h := star_natDegree_le (p := stretch R t) (le_trans (stretch_natDegree_le R t) hR)
    omega

lemma mirror_mul (A B : ℝ[X]) (d m : ℕ) (t : ℝ)
    (hA : A.natDegree ≤ d) (hB : B.natDegree ≤ m) :
    mirror (A * B) (d + m) t = mirror A d t * mirror B m t := by
  rw [mirror, mirror, mirror, stretch_mul]
  exact star_mul _ _ (le_trans (stretch_natDegree_le A t) hA)
    (le_trans (stretch_natDegree_le B t) hB)

lemma mirror_C_mul (c : ℝ) (R : ℝ[X]) (N : ℕ) (t : ℝ) (hR : R.natDegree ≤ N) :
    mirror (C c * R) N t = C c * mirror R N t := by
  ext k
  rw [mirror_coeff (C c * R) N t (le_trans (natDegree_C_mul_le c R) hR) k,
    coeff_C_mul, coeff_C_mul, mirror_coeff R N t hR k]
  by_cases hk : k ≤ N
  · rw [ite_eq_left hk, ite_eq_left hk]
    ring
  · rw [ite_eq_right hk, ite_eq_right hk, mul_zero]

/-- `v^d · (g^*) (t/v) = t^d · g(v/t)`. -/
lemma mirror_gscale (g : ℝ[X]) (d : ℕ) (t : ℝ) (ht : t ≠ 0) (hg : g.natDegree ≤ d) :
    mirror (gscale g d t) d t = star g d := by
  have hdeg : (gscale g d t).natDegree ≤ d := gscale_natDegree_le g d t
  ext k
  rw [mirror_coeff (gscale g d t) d t hdeg k]
  by_cases hk : k ≤ d
  · rw [ite_eq_left hk, gscale_coeff, ite_eq_left (show d - k ≤ d by omega), star_coeff_of_le g hk]
    have h1 : t ^ (d - k) ≠ 0 := pow_ne_zero _ ht
    field_simp
  · rw [ite_eq_right hk]
    symm
    refine coeff_eq_zero_of_natDegree_lt ?_
    have h := star_natDegree_le g hg
    omega

/-- `v^d · (g^*)^*(t/v) = t^d · g(v/t)`, i.e. `mirror (g^*) = t^d • gscale`. -/
lemma mirror_star (g : ℝ[X]) (d : ℕ) (t : ℝ) (ht : t ≠ 0) (hg : g.natDegree ≤ d) :
    mirror (star g d) d t = C (t ^ d) * gscale g d t := by
  have hdeg : (star g d).natDegree ≤ d := star_natDegree_le g hg
  ext k
  rw [mirror_coeff (star g d) d t hdeg k]
  by_cases hk : k ≤ d
  · rw [ite_eq_left hk, star_coeff_of_le g (show d - k ≤ d by omega), coeff_C_mul,
      gscale_coeff, ite_eq_left hk, show d - (d - k) = k from by omega]
    have hd : d = (d - k) + k := (Nat.sub_add_cancel hk).symm
    have h1 : t ^ k ≠ 0 := pow_ne_zero _ ht
    rw [hd, pow_add]
    field_simp
    rw [Nat.add_sub_cancel]
  · rw [ite_eq_right hk, coeff_C_mul, gscale_coeff, ite_eq_right hk, mul_zero]

/-! ## Parseval's identity -/

/-- The middle coefficient of `R · mirror R` is the weighted sum of squares. -/
lemma coeff_mul_mirror (R : ℝ[X]) (N : ℕ) (t : ℝ) (hR : R.natDegree ≤ N) :
    (R * mirror R N t).coeff N = ∑ j ∈ Finset.range (N + 1), t ^ j * (R.coeff j) ^ 2 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => R.coeff a * (mirror R N t).coeff b) N]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [mirror_coeff R N t hR (N - j), ite_eq_left (show N - j ≤ N by omega)]
  rw [show N - (N - j) = j from by omega]
  ring

/-- **Parseval for reciprocal polynomials**: `F(v)F(t/v) = t^d P(v)P(t/v)` at the level
of polynomials, which yields `t^d Σ_j t^j P_j^2 = Σ_j t^j u_j^2` after taking the middle
coefficient.  This is the technical core of Lemma `lem:reflection`. -/
lemma parseval_poly (f g h : ℝ[X]) (d m : ℕ) (t : ℝ) (ht : t ≠ 0)
    (hf : f = g * h) (hgd : g.natDegree = d) (hmd : h.natDegree = m) :
    star f (d + m) * mirror (star f (d + m)) (d + m) t
      = C (t ^ d) * ((gscale g d t * star h m)
          * mirror (gscale g d t * star h m) (d + m) t) := by
  have hg : g.natDegree ≤ d := le_of_eq hgd
  have hh : h.natDegree ≤ m := le_of_eq hmd
  have hQ : (gscale g d t).natDegree ≤ d := gscale_natDegree_le g d t
  have hS : (star h m).natDegree ≤ m := star_natDegree_le h hh
  rw [hf, star_mul g h hg hh,
    mirror_mul (star g d) (star h m) d m t (star_natDegree_le g hg) hS,
    mirror_star g d t ht hg, mirror_star h m t ht hh,
    mirror_mul (gscale g d t) (star h m) d m t hQ hS,
    mirror_gscale g d t ht hg, mirror_star h m t ht hh]
  ring

/-! ## Positivity on the positive axis -/

/-- A nonzero polynomial with nonnegative coefficients is positive at every `x > 0`. -/
lemma eval_pos_of_coeff_nonneg (p : ℝ[X]) (hcoeff : ∀ k, 0 ≤ p.coeff k)
    (hne : p ≠ 0) {x : ℝ} (hx : 0 < x) : 0 < p.eval x := by
  have hex : ∃ k, 0 < p.coeff k := by
    by_contra h
    push Not at h
    exact hne (by ext k; exact le_antisymm (h k) (hcoeff k))
  obtain ⟨k, hk⟩ := hex
  have hkdeg : k ≤ p.natDegree := by
    by_contra h
    push Not at h
    exact absurd (coeff_eq_zero_of_natDegree_lt h) (ne_of_gt hk)
  rw [eval_eq_sum_range]
  exact Finset.sum_pos'
    (fun i _ => mul_nonneg (hcoeff i) (le_of_lt (pow_pos hx i)))
    ⟨k, Finset.mem_range.mpr (by omega), mul_pos hk (pow_pos hx k)⟩

/-- If `f = g·h` has nonnegative coefficients, `f ≠ 0` and `g(2) = 1`, then `g` is
positive on `(0, ∞)`.

Paper: `f` has no positive real root, hence neither does `g`; as `g(2) = 1 > 0` and `g`
is continuous, `g` is positive on the connected set `(0, ∞)`. -/
theorem pos_on_Ioi (f g h : ℝ[X]) (hf : f = g * h) (hcoeff : ∀ k, 0 ≤ f.coeff k)
    (hne : f ≠ 0) (hg2 : g.eval 2 = 1) : ∀ x : ℝ, 0 < x → 0 < g.eval x := by
  have hfpos : ∀ y : ℝ, 0 < y → 0 < f.eval y :=
    fun y hy => eval_pos_of_coeff_nonneg f hcoeff hne hy
  have hgne : ∀ y : ℝ, 0 < y → g.eval y ≠ 0 := by
    intro y hy h0
    have hz : f.eval y = 0 := by rw [hf, eval_mul, h0, zero_mul]
    exact (hfpos y hy).ne' hz
  intro x hx
  by_contra hcon
  push Not at hcon
  rcases lt_or_eq_of_le hcon with hlt | heq
  · rcases lt_or_ge x 2 with hx2 | hx2
    · have hmem : (0 : ℝ) ∈ Set.Ioo (g.eval x) (g.eval 2) :=
        ⟨hlt, by rw [hg2]; norm_num⟩
      obtain ⟨c, hc, hcz⟩ :=
        intermediate_value_Ioo (le_of_lt hx2) g.continuous.continuousOn hmem
      exact hgne c (lt_trans hx hc.1) hcz
    · rcases lt_or_eq_of_le hx2 with h2x | hEq
      · have hmem : (0 : ℝ) ∈ Set.Ioo (-(g.eval 2)) (-(g.eval x)) := by
          refine ⟨?_, ?_⟩
          · rw [hg2]; norm_num
          · linarith
        obtain ⟨c, hc, hcz⟩ :=
          intermediate_value_Ioo (le_of_lt h2x) (g.continuous.neg).continuousOn hmem
        have hczero : g.eval c = 0 := by simpa using hcz
        exact hgne c (lt_trans (by norm_num) hc.1) hczero
      · rw [← hEq, hg2] at hlt
        norm_num at hlt
  · exact hgne x hx heq

/-! ## The reflection identity and its consequences -/

/-- **Lemma `lem:reflection`** (identity `eq:reflect_id`), finite-sum form.

With `f = g·h`, `deg g = d`, `deg h = m`, `M > 1`, `0 < t < 1`, `f_0^* = f_{d+m} > 0`,
`P(v) = g(v/t)·h^*(v)/f_0^*`, `u_j = f^*_j/f_0^*` and `Y = M·g(1/t)/(2·g(1))`:

  `t^d Σ_{j≤n} t^j (P_j - Y)^2 + t^d Y^2 t^{n+1}/(1-t) + Σ_{1≤j≤n} t^j u_j (M - u_j)
     = t^d Y^2/(1-t) - (M-1)`,   `n = d + m`.

The middle term is the tail `Σ_{j>n} t^j (P_j - Y)^2 = Y^2 t^{n+1}/(1-t)` of the paper's
infinite sum. -/
theorem reflection_identity (f g h : ℝ[X]) (d m : ℕ) (M t : ℝ)
    (hf : f = g * h) (hgd : g.natDegree = d) (hmd : h.natDegree = m)
    (hM : 1 < M) (ht0 : 0 < t) (ht1 : t < 1)
    (hf0 : 0 < f.coeff (d + m)) (hσ : 0 < g.eval 1) :
    let n := d + m
    let P := C (f.coeff n)⁻¹ * (gscale g d t * star h m)
    let Y := M * g.eval (1 / t) / (2 * g.eval 1)
    t ^ d * (∑ j ∈ Finset.range (n + 1), t ^ j * (P.coeff j - Y) ^ 2)
        + t ^ d * Y ^ 2 * t ^ (n + 1) / (1 - t)
        + (∑ j ∈ Finset.Icc 1 n,
            t ^ j * ((f.coeff (n - j) / f.coeff n) * (M - f.coeff (n - j) / f.coeff n)))
      = t ^ d * Y ^ 2 / (1 - t) - (M - 1) := by
  dsimp only
  have htne : t ≠ 0 := ne_of_gt ht0
  have h1t : (1 : ℝ) - t ≠ 0 := by linarith
  have hg : g.natDegree ≤ d := le_of_eq hgd
  have hh : h.natDegree ≤ m := le_of_eq hmd
  have hfne : f ≠ 0 := by
    intro h0
    rw [h0] at hf0
    simp at hf0
  have hgne : g ≠ 0 := fun h0 => hfne (by rw [hf, h0, zero_mul])
  have hhne : h ≠ 0 := fun h0 => hfne (by rw [hf, h0, mul_zero])
  have hfdeg : f.natDegree = d + m := by
    rw [hf, natDegree_mul hgne hhne, hgd, hmd]
  set f0 : ℝ := f.coeff (d + m) with hf0def
  have hf0ne : f0 ≠ 0 := ne_of_gt hf0
  set Y : ℝ := M * g.eval (1 / t) / (2 * g.eval 1) with hYdef
  set Q : ℝ[X] := gscale g d t with hQdef
  set hS : ℝ[X] := star h m with hSdef
  set QQ : ℝ[X] := Q * hS with hQQdef
  set P : ℝ[X] := C f0⁻¹ * QQ with hPdef
  have hQdeg : Q.natDegree ≤ d := by rw [hQdef]; exact gscale_natDegree_le g d t
  have hSdeg : hS.natDegree ≤ m := by rw [hSdef]; exact star_natDegree_le h hh
  have hQQdeg : QQ.natDegree ≤ d + m := by
    rw [hQQdef]
    exact le_trans natDegree_mul_le (by omega)
  have hPcoe : ∀ j : ℕ, P.coeff j = f0⁻¹ * QQ.coeff j := by
    intro j
    rw [hPdef, coeff_C_mul]
  -- Parseval for the reciprocal polynomials, at the level of coefficients
  have hpar : t ^ d * (∑ j ∈ Finset.range (d + m + 1), t ^ j * (QQ.coeff j) ^ 2)
      = ∑ j ∈ Finset.range (d + m + 1), t ^ j * (f.coeff (d + m - j)) ^ 2 := by
    have hpp := parseval_poly f g h d m t htne hf hgd hmd
    have hL : (star f (d + m) * mirror (star f (d + m)) (d + m) t).coeff (d + m)
        = ∑ j ∈ Finset.range (d + m + 1), t ^ j * (f.coeff (d + m - j)) ^ 2 := by
      rw [coeff_mul_mirror (star f (d + m)) (d + m) t
        (star_natDegree_le f (le_of_eq hfdeg))]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [star_coeff_of_le f (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    have hQQdeg' : (Q * hS).natDegree ≤ d + m := by rw [← hQQdef]; exact hQQdeg
    have hRs : (QQ * mirror QQ (d + m) t).coeff (d + m)
        = ∑ j ∈ Finset.range (d + m + 1), t ^ j * (QQ.coeff j) ^ 2 := by
      simpa [hQQdef] using coeff_mul_mirror (Q * hS) (d + m) t hQQdeg'
    have hpp' : star f (d + m) * mirror (star f (d + m)) (d + m) t
        = C (t ^ d) * (QQ * mirror QQ (d + m) t) := by
      simpa [hQQdef] using hpp
    rw [← hRs, ← coeff_C_mul, ← hpp', hL]
  -- the geometric series, including the tail
  have hgeom : (∑ j ∈ Finset.range (d + m + 1), t ^ j) + t ^ (d + m + 1) / (1 - t)
      = 1 / (1 - t) := by
    have htm : t - 1 ≠ 0 := by linarith
    rw [geom_sum_eq (by linarith : t ≠ 1)]
    have e1 : (1 : ℝ) / (1 - t) = -(1 / (t - 1)) := by
      field_simp
      ring
    have e2 : t ^ (d + m + 1) / (1 - t) = -(t ^ (d + m + 1) / (t - 1)) := by
      field_simp
      ring
    rw [e1, e2]
    field_simp
    ring
  -- ① the `u`-sum over `Icc 1 n` is the range sum minus its `j = 0` term
  set G : ℕ → ℝ :=
    fun j => t ^ j * ((f.coeff (d + m - j) / f0) * (M - f.coeff (d + m - j) / f0)) with hG
  have hG0 : G 0 = M - 1 := by
    rw [hG]
    simp only [pow_zero, one_mul, Nat.sub_zero, ← hf0def]
    field_simp
  have hIcc : (∑ j ∈ Finset.Icc 1 (d + m), G j)
      = (∑ j ∈ Finset.range (d + m + 1), G j) - (M - 1) := by
    have hset : Finset.range (d + m + 1) = insert 0 (Finset.Icc 1 (d + m)) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hset, Finset.sum_insert (by simp [Finset.mem_Icc]), hG0]
    ring
  -- ② expand the squares
  have hsq : (∑ j ∈ Finset.range (d + m + 1), t ^ j * (P.coeff j - Y) ^ 2)
      = f0⁻¹ ^ 2 * (∑ j ∈ Finset.range (d + m + 1), t ^ j * (QQ.coeff j) ^ 2)
        - 2 * Y * f0⁻¹ * (∑ j ∈ Finset.range (d + m + 1), t ^ j * QQ.coeff j)
        + Y ^ 2 * (∑ j ∈ Finset.range (d + m + 1), t ^ j) := by
    have hstep : (∑ j ∈ Finset.range (d + m + 1), t ^ j * (P.coeff j - Y) ^ 2)
        = ∑ j ∈ Finset.range (d + m + 1), (f0⁻¹ ^ 2 * (t ^ j * (QQ.coeff j) ^ 2)
            - 2 * Y * f0⁻¹ * (t ^ j * QQ.coeff j) + Y ^ 2 * t ^ j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hPcoe j]
      ring
    rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  -- ③ expand the `u M - u^2` sum
  have hsum_u : (∑ j ∈ Finset.range (d + m + 1), G j)
      = M * (f0⁻¹ * (∑ j ∈ Finset.range (d + m + 1), t ^ j * f.coeff (d + m - j)))
        - f0⁻¹ ^ 2 * (∑ j ∈ Finset.range (d + m + 1),
            t ^ j * (f.coeff (d + m - j)) ^ 2) := by
    have hstep : (∑ j ∈ Finset.range (d + m + 1), G j)
        = ∑ j ∈ Finset.range (d + m + 1),
            (M * (f0⁻¹ * (t ^ j * f.coeff (d + m - j)))
              - f0⁻¹ ^ 2 * (t ^ j * (f.coeff (d + m - j)) ^ 2)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hG]
      ring
    rw [hstep, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  -- ④ the evaluation identity
  have hrefl : reflect d (star g d) = g := by
    have h1 : star g d = reflect d g := rfl
    rw [h1]
    ext i
    rw [coeff_reflect, coeff_reflect, revAt_invol]
  have hgs : (star g d).eval t = t ^ d * g.eval (1 / t) := by
    have : Invertible t := invertibleOfNonzero htne
    have h := eval₂_reflect_mul_pow (RingHom.id ℝ) t d (star g d) (star_natDegree_le g hg)
    have h1 : eval₂ (RingHom.id ℝ) (⅟ t) (reflect d (star g d)) = g.eval (⅟ t) := by
      rw [eval₂_id, hrefl]
    have h2 : eval₂ (RingHom.id ℝ) t (star g d) = (star g d).eval t := eval₂_id
    rw [h1, h2] at h
    have h3 : (⅟ t : ℝ) = 1 / t := by
      rw [invOf_eq_inv, one_div]
    rw [h3] at h
    rw [← h]
    ring
  have hgscale_eq : gscale g d t = g.comp (C t⁻¹ * X) := by
    ext a
    rw [gscale_coeff, comp_C_mul_X_coeff]
    by_cases ha : a ≤ d
    · rw [ite_eq_left ha, inv_pow, div_eq_mul_inv]
    · rw [ite_eq_right ha]
      have h0 : g.coeff a = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h0, zero_mul]
  have hQeval : (gscale g d t).eval t = g.eval 1 := by
    rw [hgscale_eq, eval_comp]
    congr 1
    simp only [eval_mul, eval_C, eval_X]
    rw [inv_mul_cancel₀ htne]
  have hQQeval : QQ.eval t = ∑ j ∈ Finset.range (d + m + 1), t ^ j * QQ.coeff j := by
    have e1 : QQ.eval t = ∑ j ∈ Finset.range (d + m + 1), QQ.coeff j * t ^ j := by
      rw [eval_eq_sum_range]
      refine Finset.sum_subset ?_ ?_
      · intro x hx
        simp only [Finset.mem_range] at hx ⊢
        omega
      · intro x hx hxnot
        simp only [Finset.mem_range] at hx hxnot
        rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    rw [e1]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hFeval : (star f (d + m)).eval t
      = ∑ j ∈ Finset.range (d + m + 1), t ^ j * f.coeff (d + m - j) := by
    have hstar_deg : (star f (d + m)).natDegree ≤ d + m := star_natDegree_le f (le_of_eq hfdeg)
    have e1 : (star f (d + m)).eval t
        = ∑ j ∈ Finset.range (d + m + 1), (star f (d + m)).coeff j * t ^ j := by
      rw [eval_eq_sum_range]
      refine Finset.sum_subset ?_ ?_
      · intro x hx
        simp only [Finset.mem_range] at hx ⊢
        omega
      · intro x hx hxnot
        simp only [Finset.mem_range] at hx hxnot
        rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    rw [e1]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [star_coeff_of_le f (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    ring
  set F : ℝ[X] := C f0⁻¹ * star f (d + m) with hFdef
  have hα : star g d * P = Q * F := by
    rw [hPdef, hQQdef, hQdef, hSdef, hFdef, hf, star_mul g h hg hh]
    ring
  have hPev : P.eval t
      = f0⁻¹ * (∑ j ∈ Finset.range (d + m + 1), t ^ j * QQ.coeff j) := by
    rw [hPdef, eval_mul, eval_C, hQQeval]
  have hFev : F.eval t
      = f0⁻¹ * (∑ j ∈ Finset.range (d + m + 1), t ^ j * f.coeff (d + m - j)) := by
    rw [hFdef, eval_mul, eval_C, hFeval]
  have heval : 2 * t ^ d * Y *
        (f0⁻¹ * (∑ j ∈ Finset.range (d + m + 1), t ^ j * QQ.coeff j))
      = M * (f0⁻¹ * (∑ j ∈ Finset.range (d + m + 1), t ^ j * f.coeff (d + m - j))) := by
    have h := congrArg (fun p : ℝ[X] => p.eval t) hα
    simp only [eval_mul] at h
    rw [hgs, hQeval, hPev, hFev] at h
    have h2Y : 2 * t ^ d * Y = t ^ d * (M * g.eval (1 / t) / g.eval 1) := by
      rw [hYdef]
      field_simp
    rw [h2Y]
    have hg1ne : g.eval 1 ≠ 0 := ne_of_gt hσ
    calc t ^ d * (M * g.eval (1 / t) / g.eval 1)
            * (f0⁻¹ * (∑ j ∈ Finset.range (d + m + 1), t ^ j * QQ.coeff j))
        = M / g.eval 1 * (t ^ d * g.eval (1 / t)
            * (f0⁻¹ * (∑ j ∈ Finset.range (d + m + 1), t ^ j * QQ.coeff j))) := by ring
      _ = M / g.eval 1 * (g.eval 1
            * (f0⁻¹ * (∑ j ∈ Finset.range (d + m + 1), t ^ j * f.coeff (d + m - j)))) := by
          rw [h]
      _ = M * (f0⁻¹ * (∑ j ∈ Finset.range (d + m + 1), t ^ j * f.coeff (d + m - j))) := by
          field_simp
  -- ⑤ assemble
  rw [hIcc, hsq, hsum_u]
  linear_combination (f0⁻¹) ^ 2 * hpar - heval + Y ^ 2 * t ^ d * hgeom

/-- `eval` as a sum over `range (n+1)` when `natDegree ≤ n`. -/
lemma eval_eq_sum_range' (p : ℝ[X]) {n : ℕ} (hn : p.natDegree ≤ n) (t : ℝ) :
    p.eval t = ∑ j ∈ Finset.range (n + 1), t ^ j * p.coeff j := by
  have e1 : p.eval t = ∑ j ∈ Finset.range (n + 1), p.coeff j * t ^ j := by
    rw [eval_eq_sum_range]
    refine Finset.sum_subset ?_ ?_
    · intro x hx
      simp only [Finset.mem_range] at hx ⊢
      omega
    · intro x hx hxnot
      simp only [Finset.mem_range] at hx hxnot
      rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  rw [e1]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- `(g^*)(t) = t^d · g(1/t)`. -/
lemma star_eval (g : ℝ[X]) (d : ℕ) (t : ℝ) (ht : t ≠ 0) (hg : g.natDegree ≤ d) :
    (star g d).eval t = t ^ d * g.eval (1 / t) := by
  have : Invertible t := invertibleOfNonzero ht
  have hrefl : reflect d (star g d) = g := by
    have h1 : star g d = reflect d g := rfl
    rw [h1]
    ext i
    rw [coeff_reflect, coeff_reflect, revAt_invol]
  have h := eval₂_reflect_mul_pow (RingHom.id ℝ) t d (star g d) (star_natDegree_le g hg)
  have h1 : eval₂ (RingHom.id ℝ) (⅟ t) (reflect d (star g d)) = g.eval (⅟ t) := by
    rw [eval₂_id, hrefl]
  have h2 : eval₂ (RingHom.id ℝ) t (star g d) = (star g d).eval t := eval₂_id
  rw [h1, h2] at h
  have h3 : (⅟ t : ℝ) = 1 / t := by
    rw [invOf_eq_inv, one_div]
  rw [h3] at h
  rw [← h]
  ring

/-- `g(v/t)` evaluated at `v = t` gives `g(1)`. -/
lemma gscale_eval (g : ℝ[X]) (d : ℕ) (t : ℝ) (ht : t ≠ 0) (hg : g.natDegree ≤ d) :
    (gscale g d t).eval t = g.eval 1 := by
  have hgscale_eq : gscale g d t = g.comp (C t⁻¹ * X) := by
    ext a
    rw [gscale_coeff, comp_C_mul_X_coeff]
    by_cases ha : a ≤ d
    · rw [ite_eq_left ha, inv_pow, div_eq_mul_inv]
    · rw [ite_eq_right ha]
      have h0 : g.coeff a = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h0, zero_mul]
  rw [hgscale_eq, eval_comp]
  congr 1
  simp only [eval_mul, eval_C, eval_X]
  rw [inv_mul_cancel₀ ht]

/-- `(g^*)·P = g(v/t)·F` at `v = t`: `t^d·g(1/t)·P(t) = g(1)·F(t)`. -/
lemma star_eval_mul (f g h : ℝ[X]) (d m : ℕ) (t : ℝ) (ht : t ≠ 0)
    (hf : f = g * h) (hgd : g.natDegree = d) (hmd : h.natDegree = m) :
    t ^ d * g.eval (1 / t) * (C (f.coeff (d + m))⁻¹ * (gscale g d t * star h m)).eval t
      = g.eval 1 * (C (f.coeff (d + m))⁻¹ * star f (d + m)).eval t := by
  have hg : g.natDegree ≤ d := le_of_eq hgd
  have hh : h.natDegree ≤ m := le_of_eq hmd
  have hgs := star_eval g d t ht hg
  have hQeval := gscale_eval g d t ht hg
  have hα : star g d * (C (f.coeff (d + m))⁻¹ * (gscale g d t * star h m))
      = gscale g d t * (C (f.coeff (d + m))⁻¹ * star f (d + m)) := by
    rw [hf, star_mul g h hg hh]
    ring
  have h := congrArg (fun p : ℝ[X] => p.eval t) hα
  simp only [eval_mul, eval_C, hgs, hQeval] at h
  simp only [eval_mul, eval_C, hQeval]
  linarith [h]

/-- Weighted Cauchy–Schwarz with one extra term (the collapsed geometric tail). -/
lemma cs_tail (n : ℕ) {t T Y : ℝ} (v : ℕ → ℝ) (ht : 0 ≤ t) (hT : 0 ≤ T) :
    ((∑ j ∈ Finset.range (n + 1), t ^ j * v j) - Y * T) ^ 2
      ≤ ((∑ j ∈ Finset.range (n + 1), t ^ j) + T)
        * ((∑ j ∈ Finset.range (n + 1), t ^ j * (v j) ^ 2) + Y ^ 2 * T) := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range (n + 2))
    (r := fun j => if j ≤ n then t ^ j * v j else -(Y * T))
    (f := fun j => if j ≤ n then t ^ j else T)
    (g := fun j => if j ≤ n then t ^ j * (v j) ^ 2 else Y ^ 2 * T)
    (by
      intro j _
      split_ifs with hj
      · positivity
      · exact hT)
    (by
      intro j _
      split_ifs with hj
      · positivity
      · positivity)
    (by
      intro j _
      split_ifs with hj
      · rw [mul_pow]; exact le_of_eq (by ring)
      · rw [neg_sq]; exact le_of_eq (by ring))
  -- split off the last term in all three sums
  have h1 : ∀ j ∈ Finset.range (n + 1),
      (if j ≤ n then t ^ j * v j else -(Y * T)) = t ^ j * v j := by
    intro j hj
    rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  have h2 : ∀ j ∈ Finset.range (n + 1),
      (if j ≤ n then t ^ j else T) = t ^ j := by
    intro j hj
    rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  have h3 : ∀ j ∈ Finset.range (n + 1),
      (if j ≤ n then t ^ j * (v j) ^ 2 else Y ^ 2 * T) = t ^ j * (v j) ^ 2 := by
    intro j hj
    rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  rw [Finset.sum_range_succ (fun j => if j ≤ n then t ^ j * v j else -(Y * T))] at h
  rw [Finset.sum_range_succ (fun j => if j ≤ n then t ^ j else T)] at h
  rw [Finset.sum_range_succ (fun j => if j ≤ n then t ^ j * (v j) ^ 2 else Y ^ 2 * T)] at h
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_congr rfl h3] at h
  have e1 : (if n + 1 ≤ n then t ^ (n + 1) * v (n + 1) else -(Y * T)) = -(Y * T) := by
    rw [ite_eq_right (by omega)]
  have e2 : (if n + 1 ≤ n then t ^ (n + 1) else T) = T := by
    rw [ite_eq_right (by omega)]
  have e3 : (if n + 1 ≤ n then t ^ (n + 1) * (v (n + 1)) ^ 2 else Y ^ 2 * T) = Y ^ 2 * T := by
    rw [ite_eq_right (by omega)]
  rw [e1, e2, e3] at h
  exact h

set_option maxHeartbeats 1000000 in
-- The proof normalises the large identity `eq:reflect_id` several times and the default limit is
-- too small for the `field_simp`/`ring` steps below.
/-- **Lemma `lem:reflection`** (`eq:reflection_eval`): the evaluation bound

  `(1-t)·t^{-d}·(g(1)/g(1/t))^2·F(t)^2 ≤ 1 + M·(F(t) - 1)`,

multiplied through by `t^d > 0` to avoid negative powers; here
`F(t) = Σ_j u_j t^j = (Σ_j f_{n-j} t^j)/f_0^*` with `n = d + m`. -/
theorem reflection_eval (f g h : ℝ[X]) (d m : ℕ) (M t : ℝ)
    (hf : f = g * h) (hgd : g.natDegree = d) (hmd : h.natDegree = m)
    (hM : 1 < M) (ht0 : 0 < t) (ht1 : t < 1)
    (hf0 : 0 < f.coeff (d + m)) (hσ : 0 < g.eval 1)
    (hu : ∀ j : ℕ, 0 ≤ f.coeff (d + m - j) / f.coeff (d + m) ∧
      f.coeff (d + m - j) / f.coeff (d + m) ≤ M)
    (hγ : 0 < g.eval (1 / t)) :
    let n := d + m
    let F := (∑ j ∈ Finset.range (n + 1), f.coeff (n - j) * t ^ j) / f.coeff n
    (1 - t) * (g.eval 1 / g.eval (1 / t)) ^ 2 * F ^ 2
      ≤ t ^ d * (1 + M * (F - 1)) := by
  dsimp only
  have htne : t ≠ 0 := ne_of_gt ht0
  have h1t : (0 : ℝ) < 1 - t := by linarith
  have hg : g.natDegree ≤ d := le_of_eq hgd
  have hh : h.natDegree ≤ m := le_of_eq hmd
  have hfne : f ≠ 0 := by
    intro h0
    rw [h0] at hf0
    simp at hf0
  have hgne : g ≠ 0 := fun h0 => hfne (by rw [hf, h0, zero_mul])
  have hhne : h ≠ 0 := fun h0 => hfne (by rw [hf, h0, mul_zero])
  have hfdeg : f.natDegree = d + m := by
    rw [hf, natDegree_mul hgne hhne, hgd, hmd]
  have hid := reflection_identity f g h d m M t hf hgd hmd hM ht0 ht1 hf0 hσ
  dsimp only at hid
  set f0 : ℝ := f.coeff (d + m) with hf0def
  have hf0ne : f0 ≠ 0 := ne_of_gt hf0
  set γ : ℝ := g.eval (1 / t) with hγdef
  have hγpos : 0 < γ := by rw [hγdef]; exact hγ
  set σ : ℝ := g.eval 1 with hσdef
  have hσpos : 0 < σ := by rw [hσdef]; exact hσ
  set Y : ℝ := M * γ / (2 * σ) with hYdef
  set P : ℝ[X] := C f0⁻¹ * (gscale g d t * star h m) with hPdef
  set F : ℝ := (∑ j ∈ Finset.range (d + m + 1), f.coeff (d + m - j) * t ^ j) / f0 with hFdef
  set S : ℝ := ∑ j ∈ Finset.range (d + m + 1), t ^ j with hSdef
  set B : ℝ := ∑ j ∈ Finset.range (d + m + 1), t ^ j * (P.coeff j - Y) ^ 2 with hBdef
  set U : ℝ := ∑ j ∈ Finset.Icc 1 (d + m),
    t ^ j * ((f.coeff (d + m - j) / f0) * (M - f.coeff (d + m - j) / f0)) with hUdef
  have hU_nn : 0 ≤ U := by
    rw [hUdef]
    refine Finset.sum_nonneg fun j _ => ?_
    obtain ⟨h0, hle⟩ := hu j
    exact mul_nonneg (pow_nonneg ht0.le j) (mul_nonneg h0 (by linarith))
  -- bound from the identity
  have hId : t ^ d * B + t ^ d * Y ^ 2 * t ^ (d + m + 1) / (1 - t) + U
      = t ^ d * Y ^ 2 / (1 - t) - (M - 1) := by
    simpa [hBdef, hUdef, hPdef, hYdef, hf0def, hσdef, hγdef] using hid
  have h2 : t ^ d * (B + Y ^ 2 * (t ^ (d + m + 1) / (1 - t)))
      ≤ t ^ d * Y ^ 2 / (1 - t) - (M - 1) := by
    have e : t ^ d * (B + Y ^ 2 * (t ^ (d + m + 1) / (1 - t)))
        = t ^ d * B + t ^ d * Y ^ 2 * t ^ (d + m + 1) / (1 - t) := by
      field_simp
    rw [e]
    linarith [hId, hU_nn]
  have hB_bound : B + Y ^ 2 * (t ^ (d + m + 1) / (1 - t))
      ≤ Y ^ 2 / (1 - t) - (M - 1) / t ^ d := by
    have htd : (0 : ℝ) < t ^ d := pow_pos ht0 d
    have key : t ^ d * (Y ^ 2 / (1 - t) - (M - 1) / t ^ d)
        = t ^ d * Y ^ 2 / (1 - t) - (M - 1) := by
      field_simp
    rw [← key] at h2
    exact le_of_mul_le_mul_left h2 htd
  -- Cauchy–Schwarz with the collapsed tail
  have hCS : ((∑ j ∈ Finset.range (d + m + 1), t ^ j * (P.coeff j - Y))
        - Y * (t ^ (d + m + 1) / (1 - t))) ^ 2
      ≤ (S + t ^ (d + m + 1) / (1 - t))
        * (B + Y ^ 2 * (t ^ (d + m + 1) / (1 - t))) := by
    rw [hSdef, hBdef]
    exact cs_tail (d + m) (fun j => P.coeff j - Y) ht0.le (by positivity)
  have hST : S + t ^ (d + m + 1) / (1 - t) = 1 / (1 - t) := by
    rw [hSdef]
    have htm : t - 1 ≠ 0 := by linarith
    rw [geom_sum_eq (by linarith : t ≠ 1)]
    have e1 : (1 : ℝ) / (1 - t) = -(1 / (t - 1)) := by field_simp; ring
    have e2 : t ^ (d + m + 1) / (1 - t) = -(t ^ (d + m + 1) / (t - 1)) := by
      field_simp; ring
    rw [e1, e2]
    field_simp
    ring
  have hPdeg : P.natDegree ≤ d + m := by
    rw [hPdef]
    refine le_trans (natDegree_C_mul_le _ _) ?_
    refine le_trans natDegree_mul_le ?_
    have h1 := gscale_natDegree_le g d t
    have h2 := star_natDegree_le h hh
    omega
  have hPsum : P.eval t = ∑ j ∈ Finset.range (d + m + 1), t ^ j * P.coeff j :=
    eval_eq_sum_range' P hPdeg t
  have hAeval : (∑ j ∈ Finset.range (d + m + 1), t ^ j * (P.coeff j - Y))
      = P.eval t - Y * S := by
    rw [hSdef, hPsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hYeq : Y / (1 - t) = Y * (S + t ^ (d + m + 1) / (1 - t)) := by
    rw [div_eq_mul_inv, ← one_div, ← hST]
  have hAtail : P.eval t - Y / (1 - t)
      = (∑ j ∈ Finset.range (d + m + 1), t ^ j * (P.coeff j - Y))
        - Y * (t ^ (d + m + 1) / (1 - t)) := by
    rw [hYeq, hAeval]
    ring
  have hCs : (P.eval t - Y / (1 - t)) ^ 2
      ≤ (1 / (1 - t)) * (Y ^ 2 / (1 - t) - (M - 1) / t ^ d) := by
    have hstep1 : (P.eval t - Y / (1 - t)) ^ 2
        ≤ (1 / (1 - t)) * (B + Y ^ 2 * (t ^ (d + m + 1) / (1 - t))) := by
      calc (P.eval t - Y / (1 - t)) ^ 2
          = ((∑ j ∈ Finset.range (d + m + 1), t ^ j * (P.coeff j - Y))
              - Y * (t ^ (d + m + 1) / (1 - t))) ^ 2 := by rw [hAtail]
        _ ≤ (S + t ^ (d + m + 1) / (1 - t))
              * (B + Y ^ 2 * (t ^ (d + m + 1) / (1 - t))) := hCS
        _ = (1 / (1 - t)) * (B + Y ^ 2 * (t ^ (d + m + 1) / (1 - t))) := by rw [hST]
    have hstep2 : (1 / (1 - t)) * (B + Y ^ 2 * (t ^ (d + m + 1) / (1 - t)))
        ≤ (1 / (1 - t)) * (Y ^ 2 / (1 - t) - (M - 1) / t ^ d) :=
      mul_le_mul_of_nonneg_left hB_bound (by positivity)
    linarith [hstep1, hstep2]
  have hCs2 : t ^ d * ((1 - t) * P.eval t - Y) ^ 2 ≤ t ^ d * Y ^ 2 - (1 - t) * (M - 1) := by
    have hle := mul_le_mul_of_nonneg_left hCs (by positivity : (0 : ℝ) ≤ (1 - t) ^ 2 * t ^ d)
    have e1 : (1 - t) ^ 2 * t ^ d * (P.eval t - Y / (1 - t)) ^ 2
        = t ^ d * ((1 - t) * P.eval t - Y) ^ 2 := by
      field_simp
    have e2 : (1 - t) ^ 2 * t ^ d * ((1 / (1 - t)) * (Y ^ 2 / (1 - t) - (M - 1) / t ^ d))
        = t ^ d * Y ^ 2 - (1 - t) * (M - 1) := by
      field_simp
    rwa [e1, e2] at hle
  have hQ : (1 - t) * t ^ d * (P.eval t) ^ 2 ≤ 2 * t ^ d * Y * P.eval t - (M - 1) := by
    have hkey : (1 - t) * ((1 - t) * t ^ d * (P.eval t) ^ 2)
        ≤ (1 - t) * (2 * t ^ d * Y * P.eval t - (M - 1)) := by
      nlinarith [hCs2]
    exact le_of_mul_le_mul_left hkey h1t
  -- substitute `P(t) = σF/(t^d γ)`
  have hPev : t ^ d * γ * P.eval t = σ * F := by
    have h := star_eval_mul f g h d m t htne hf hgd hmd
    rw [← hγdef, ← hσdef, ← hPdef, ← hf0def] at h
    have hF : (C (f.coeff (d + m))⁻¹ * star f (d + m)).eval t = F := by
      have h1 : (star f (d + m)).eval t
          = ∑ j ∈ Finset.range (d + m + 1), t ^ j * f.coeff (d + m - j) := by
        rw [eval_eq_sum_range' (star f (d + m)) (star_natDegree_le f (le_of_eq hfdeg)) t]
        exact Finset.sum_congr rfl fun j hj => by
          rw [star_coeff_of_le f (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      rw [hFdef, ← hf0def, eval_mul, eval_C, h1, div_eq_mul_inv]
      ring_nf
    rw [hF] at h
    exact h
  have hPsub : P.eval t = σ * F / (t ^ d * γ) := by
    have hne : t ^ d * γ ≠ 0 := by
      have : (0 : ℝ) < t ^ d * γ := by positivity
      linarith
    field_simp
    linarith [hPev]
  have h2Y : 2 * Y * σ = M * γ := by
    rw [hYdef]
    field_simp
  rw [hPsub] at hQ
  have htd : (0 : ℝ) < t ^ d := pow_pos ht0 d
  have htde : t ^ d ≠ 0 := ne_of_gt htd
  have hγe : γ ≠ 0 := ne_of_gt hγpos
  field_simp at hQ
  field_simp
  have key : σ * F * 2 * Y = M * γ * F := by
    rw [show σ * F * 2 * Y = (2 * Y * σ) * F by ring, h2Y]
  rw [show t ^ d * γ * (σ * F * 2 * Y - γ * (M - 1)) = t ^ d * γ ^ 2 * (M * F - (M - 1)) by
    rw [key]; ring] at hQ
  linarith [hQ]

/-- The inequality behind `eq:real_axis`: dropping the two nonnegative sums in `eq:reflect_id`,
`t^d · Y^2/(1-t) ≥ M - 1` where `Y = M·g(1/t)/(2·g(1))`. -/
lemma reflection_ineq (f g h : ℝ[X]) (d m : ℕ) (M t : ℝ)
    (hf : f = g * h) (hgd : g.natDegree = d) (hmd : h.natDegree = m)
    (hM : 1 < M) (ht0 : 0 < t) (ht1 : t < 1)
    (hf0 : 0 < f.coeff (d + m)) (hσ : 0 < g.eval 1)
    (hu : ∀ j : ℕ, 0 ≤ f.coeff (d + m - j) / f.coeff (d + m) ∧
      f.coeff (d + m - j) / f.coeff (d + m) ≤ M) :
    M - 1 ≤ t ^ d * (M * g.eval (1 / t) / (2 * g.eval 1)) ^ 2 / (1 - t) := by
  have hid := reflection_identity f g h d m M t hf hgd hmd hM ht0 ht1 hf0 hσ
  dsimp only at hid
  have h1 : 0 ≤ t ^ d * (∑ j ∈ Finset.range (d + m + 1),
      t ^ j * ((C (f.coeff (d + m))⁻¹ * (gscale g d t * star h m)).coeff j
        - M * g.eval (1 / t) / (2 * g.eval 1)) ^ 2) :=
    mul_nonneg (pow_nonneg ht0.le d)
      (Finset.sum_nonneg fun j _ => mul_nonneg (pow_nonneg ht0.le j) (sq_nonneg _))
  have h2 : 0 ≤ ∑ j ∈ Finset.Icc 1 (d + m),
      t ^ j * ((f.coeff (d + m - j) / f.coeff (d + m))
        * (M - f.coeff (d + m - j) / f.coeff (d + m))) := by
    refine Finset.sum_nonneg fun j _ => ?_
    obtain ⟨h0, hle⟩ := hu j
    exact mul_nonneg (pow_nonneg ht0.le j) (mul_nonneg h0 (by linarith))
  have h3 : 0 ≤ t ^ d * (M * g.eval (1 / t) / (2 * g.eval 1)) ^ 2 * t ^ (d + m + 1)
      / (1 - t) := by
    have : 0 < 1 - t := by linarith
    positivity
  linarith [hid, h1, h2, h3]

/-- **Lemma `lem:reflection`** (`eq:real_axis`): the real-axis lower bound

  `g(x)^2 ≥ 4(M-1)/M^2 · g(1)^2 · x^{d-1} (x-1)`  for `x > 1`. -/
theorem real_axis (f g h : ℝ[X]) (d m : ℕ) (M x : ℝ)
    (hf : f = g * h) (hgd : g.natDegree = d) (hmd : h.natDegree = m)
    (hd : 1 ≤ d) (hM : 1 < M) (hf0 : 0 < f.coeff (d + m)) (hσ : 0 < g.eval 1)
    (hu : ∀ j : ℕ, 0 ≤ f.coeff (d + m - j) / f.coeff (d + m) ∧
      f.coeff (d + m - j) / f.coeff (d + m) ≤ M)
    (hx : 1 < x) :
    4 * (M - 1) / M ^ 2 * (g.eval 1) ^ 2 * x ^ (d - 1) * (x - 1) ≤ (g.eval x) ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hxne : x ≠ 0 := ne_of_gt hx0
  have hx1 : x - 1 ≠ 0 := by linarith
  have ht0 : 0 < 1 / x := by positivity
  have ht1 : 1 / x < 1 := by
    rw [div_lt_one hx0]
    exact hx
  have h := reflection_ineq f g h d m M (1 / x) hf hgd hmd hM ht0 ht1 hf0 hσ hu
  have e3 : (1 : ℝ) / (1 / x) = x := by field_simp
  rw [e3] at h
  have e1 : (1 / x) ^ d = 1 / x ^ d := by
    rw [one_div, inv_pow, one_div]
  have e2 : (1 : ℝ) - 1 / x = (x - 1) / x := by
    field_simp
  rw [e1, e2] at h
  have hxpow : x ^ d = x * x ^ (d - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    rw [pow_succ, Nat.succ_sub_one]
    ring
  rw [hxpow] at h
  have hg1ne : g.eval 1 ≠ 0 := ne_of_gt hσ
  have hxd : x ^ (d - 1) ≠ 0 := pow_ne_zero _ hxne
  have key : (1 / (x * x ^ (d - 1))) * (M * g.eval x / (2 * g.eval 1)) ^ 2 / ((x - 1) / x)
      = M ^ 2 * (g.eval x) ^ 2 / (4 * (g.eval 1) ^ 2 * x ^ (d - 1) * (x - 1)) := by
    field_simp
    ring
  rw [key] at h
  have hden : 0 < 4 * (g.eval 1) ^ 2 * x ^ (d - 1) * (x - 1) := by
    have h1 : (0 : ℝ) < (g.eval 1) ^ 2 := by positivity
    have h2 : (0 : ℝ) < x ^ (d - 1) := pow_pos hx0 _
    have h3 : (0 : ℝ) < x - 1 := by linarith
    exact mul_pos (mul_pos (mul_pos (by norm_num) h1) h2) h3
  rw [le_div_iff₀ hden] at h
  have hM2 : (0 : ℝ) < M ^ 2 := by positivity
  have key2 : 4 * (M - 1) / M ^ 2 * (g.eval 1) ^ 2 * x ^ (d - 1) * (x - 1)
      = 4 * (M - 1) * (g.eval 1) ^ 2 * x ^ (d - 1) * (x - 1) / M ^ 2 := by
    field_simp
  rw [key2, div_le_iff₀ hM2]
  nlinarith [h]

/-- **Lemma `lem:reflection`** (`eq:deg_bound`): the degree bound at `x = 2`,

  `2^{d-1} · g(1)^2 ≤ M^2/(4(M-1))`  (using `g(2) = ±1`). -/
theorem deg_bound (f g h : ℝ[X]) (d m : ℕ) (M : ℝ)
    (hf : f = g * h) (hgd : g.natDegree = d) (hmd : h.natDegree = m)
    (hd : 1 ≤ d) (hM : 1 < M) (hf0 : 0 < f.coeff (d + m)) (hσ : 0 < g.eval 1)
    (hu : ∀ j : ℕ, 0 ≤ f.coeff (d + m - j) / f.coeff (d + m) ∧
      f.coeff (d + m - j) / f.coeff (d + m) ≤ M)
    (hg2 : g.eval 2 = 1) :
    2 ^ (d - 1) * (g.eval 1) ^ 2 ≤ M ^ 2 / (4 * (M - 1)) := by
  have h := real_axis f g h d m M 2 hf hgd hmd hd hM hf0 hσ hu (by norm_num)
  rw [hg2] at h
  have hM2 : (0 : ℝ) < M ^ 2 := by positivity
  have h4 : (0 : ℝ) < 4 * (M - 1) := by linarith
  rw [le_div_iff₀ h4]
  field_simp at h
  nlinarith [h]

end A253280A2
