/-
A253280 · §3 `thm:main`: `a(2) = 9`.

If `f` has coefficients in `[0,9]` and `f(2)` is prime, then `f` is irreducible:
a nontrivial factor `a` has `|a(2)| = 1`; Lemma `lem:h9_q` forces `q ∣ a`, and
Prop. `prop:div25` gives `25 ∣ f(2)`, contradicting primality of `f(2)`.
Sharpness is Filaseta's height-`10` polynomial (`Sharpness.sharpness`).
-/
import A253280A2.Dvd25
import A253280A2.Sharpness
import A253280A2.Height9

open Polynomial

namespace A253280A2

/-- A unit in `ℤ[X]` evaluates to `±1` at `X = 2`. -/
lemma eval_two_of_isUnit {u : ℤ[X]} (h : IsUnit u) : u.eval 2 = 1 ∨ u.eval 2 = -1 := by
  have hd : u ∣ (1 : ℤ[X]) := isUnit_iff_dvd_one.mp h
  have hd' : u.eval 2 ∣ (1 : ℤ) := by
    have := map_dvd (evalRingHom (2 : ℤ)) hd
    simpa using this
  obtain ⟨c, hc⟩ := hd'
  have h2 : ((u.eval 2) * c).natAbs = 1 := by
    rw [← hc]
    rfl
  rw [Int.natAbs_mul] at h2
  exact Int.natAbs_eq_iff.mp (Nat.dvd_one.mp ⟨c.natAbs, h2.symm⟩)

/-- A constant polynomial that evaluates to `±1` at `2` is a unit. -/
lemma isUnit_of_natDegree_eq_zero {a : ℤ[X]} (h0 : a.natDegree = 0)
    (ha : (a.eval 2).natAbs = 1) : IsUnit a := by
  have hev : a.coeff 0 = a.eval 2 := by
    conv_rhs => rw [eq_C_of_natDegree_eq_zero h0]
    simp
  rw [eq_C_of_natDegree_eq_zero h0, hev]
  rcases Int.natAbs_eq_iff.mp ha with h | h
  · rw [h]
    simp
  · rw [h]
    simp

/-- If `f = a·b` has coefficients in `[0,9]`, `f ≠ 0`, `deg a ≥ 1` and `|a(2)| = 1`,
then `q ∣ a` (up to the sign of `a`, which Lemma `lem:h9_q` controls). -/
lemma dvd_q_of_factor {f a b : ℤ[X]} (hcoeff : Bounded f 9) (hfne : f ≠ 0)
    (hab : f = a * b) (hdeg : 1 ≤ a.natDegree) (ha : (a.eval 2).natAbs = 1) :
    q ∣ a := by
  have hane : a ≠ 0 := by
    intro h0
    rw [h0] at hdeg
    simp at hdeg
  by_cases hlc : 0 < a.leadingCoeff
  · refine ⟨1, ?_⟩
    rw [h9_q f a hcoeff hfne hdeg ⟨b, hab⟩ ha hlc, mul_one]
  · have hlc' : a.leadingCoeff < 0 := by
      have hne0 : a.leadingCoeff ≠ 0 := fun h0 => hane (leadingCoeff_eq_zero.mp h0)
      rcases lt_or_gt_of_ne hne0 with h | h
      · exact h
      · exact absurd h hlc
    have hneg : f = (-a) * (-b) := by
      rw [hab]
      ring
    have hdeg' : 1 ≤ (-a).natDegree := by rwa [natDegree_neg]
    have ha' : ((-a).eval 2).natAbs = 1 := by
      rw [eval_neg, Int.natAbs_neg]
      exact ha
    have hlc'' : 0 < (-a).leadingCoeff := by
      rw [leadingCoeff_neg]
      linarith
    have hq : -a = q := h9_q f (-a) hcoeff hfne hdeg' ⟨-b, hneg⟩ ha' hlc''
    refine ⟨-1, ?_⟩
    calc a = -(-a) := by ring
      _ = -q := by rw [hq]
      _ = q * (-1) := by ring

/-- If `f = a·b`, `|a(2)| = 1`, coefficients lie in `[0,9]` and `f(2)` is prime, then
`a` is a unit (because `q ∣ a ∣ f` forces `25 ∣ f(2)`). -/
lemma isUnit_of_eval_two_natAbs_one {f a b : ℤ[X]} (hcoeff : Bounded f 9)
    (hp : Nat.Prime (f.eval 2).natAbs) (hab : f = a * b) (ha : (a.eval 2).natAbs = 1) :
    IsUnit a := by
  by_cases hdeg : a.natDegree = 0
  · exact isUnit_of_natDegree_eq_zero hdeg ha
  · exfalso
    have hf0 : f ≠ 0 := by
      intro hf
      rw [hf] at hp
      exact hp.ne_zero (by simp)
    have hdeg1 : 1 ≤ a.natDegree := Nat.one_le_iff_ne_zero.mpr hdeg
    have hadvd : a ∣ f := ⟨b, hab⟩
    have hqf : q ∣ f := (dvd_q_of_factor hcoeff hf0 hab hdeg1 ha).trans hadvd
    have h25 : (25 : ℤ) ∣ f.eval 2 := dvd_twentyfive f hcoeff hqf
    obtain ⟨c, hc⟩ := h25
    have hp25 : (25 : ℕ) ∣ (f.eval 2).natAbs :=
      ⟨c.natAbs, by rw [hc, Int.natAbs_mul]; norm_num⟩
    rcases hp.eq_one_or_self_of_dvd 25 hp25 with h | h
    · norm_num at h
    · rw [← h] at hp
      norm_num at hp

/-- **Main theorem (lower bound `a(2) ≥ 9`).** If coefficients lie in `[0,9]` and `f(2)`
is prime, then `f` is irreducible in `ℤ[X]`. -/
theorem irreducible_of_prime_eval (f : ℤ[X]) (hcoeff : Bounded f 9)
    (hp : Nat.Prime (f.eval 2).natAbs) : Irreducible f := by
  refine ⟨?_, ?_⟩
  · intro hunit
    rcases eval_two_of_isUnit hunit with h | h
    · rw [h] at hp
      norm_num at hp
    · rw [h] at hp
      norm_num at hp
  · intro a b hab
    have hprod : (a.eval 2).natAbs * (b.eval 2).natAbs = (f.eval 2).natAbs := by
      conv_rhs => rw [hab]
      simp [Int.natAbs_mul]
    rcases hp.eq_one_or_self_of_dvd (a.eval 2).natAbs ⟨_, hprod.symm⟩ with h1 | h1
    · exact Or.inl (isUnit_of_eval_two_natAbs_one hcoeff hp hab h1)
    · have hb : (b.eval 2).natAbs = 1 := by
        have hmul : (f.eval 2).natAbs * (b.eval 2).natAbs = (f.eval 2).natAbs * 1 := by
          rw [← h1, hprod, mul_one]
          exact h1.symm
        exact Nat.eq_of_mul_eq_mul_left hp.pos hmul
      exact Or.inr (isUnit_of_eval_two_natAbs_one (b := a) hcoeff hp (by rw [hab, mul_comm]) hb)

/-- **`a(2) = 9`**: at height `9`, `f(2)` prime ⇒ `f` irreducible; at height `10` there
is a reducible `f` with `f(2)` prime. -/
theorem a2 :
    (∀ f : ℤ[X], Bounded f 9 → Nat.Prime (f.eval 2).natAbs → Irreducible f) ∧
      ∃ F : ℤ[X], Bounded F 10 ∧ Nat.Prime (F.eval 2).natAbs ∧ ¬ Irreducible F :=
  ⟨fun f hf hp => irreducible_of_prime_eval f hf hp, sharpness⟩

end A253280A2
