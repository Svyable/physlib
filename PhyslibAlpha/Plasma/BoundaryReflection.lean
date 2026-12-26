/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.VirtualCathode
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Reflection from planar boundary measurements
Two squared field readings separate a slow return current from a faster population.

## i. Overview

The slow incident current is known. Measure the squared field at each boundary
divided by twice the local slow speed. The two weights depend only on speeds.
The unknown fast current contributes with the same sign at both ends.
The return current contributes with opposite signs.

## ii. Key results

* `Joined.readings` derives both measurements from the two field equations.
* `Joined.reflection` recovers the reflected fraction without a fast current meter.
* `realizable` tests boundary data against the gap and constructs the joined profile.

## iii. Table of contents

- A. Boundary observables
- B. Inversion
- C. Gap compatibility

## iv. References

The model and orientation conventions are defined in VirtualCathode.
-/

@[expose] public section
noncomputable section
namespace TwoStream.VirtualCathode
open Set Real

/-! ## A. Boundary observables -/

/-- Fast speed increment per unit slow speed from a zero slow speed. -/
def coefficient (c t : ℝ) := t^2 / (√((t^2)^2 + c) + √c)

/-- Squared endpoint field divided by twice the local slow speed. -/
def reading (t E : ℝ) := E^2 / (2*t^2)

/-- Incident slow current including the part which will return. -/
def Shape.incident (s : Shape) (k : ℝ) := k^2 + s.back k

lemma coefficient_pos {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    0 < coefficient c t :=
  div_pos (sq_pos_of_pos ht) (add_pos_of_nonneg_of_pos (sqrt_nonneg _) (sqrt_pos_of_pos hc))

lemma endpoint {p : Profile} {k T : ℝ} {x a : ℝ → ℝ}
    (h : Branch p k T x a) (hm : p.m = 0) (hz : a 0 = 0) :
    reading T (a T) = k^2 + coefficient p.c T * (p.r*k^2) := by
  have eq : p.ratio T = coefficient p.c T := by
    simp [Profile.ratio, Profile.fast, Profile.slow, hm, coefficient]
  have ht := h.span
  rw [reading, h.invariant ⟨ht.le, le_rfl⟩, hz, mul_pow, p.critical_sq, p.increment, eq]
  field_simp
  ring

variable {s : Shape} {k d : ℝ} {x a y b : ℝ → ℝ}

lemma Shape.incident_pos (s : Shape) (hk : 0 < k) : 0 < s.incident k :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos hk) (s.currents k).1

/-- The readings use only the exterior fields and endpoint speeds. -/
lemma Joined.readings (h : Joined s k d x a y b) :
    reading s.l (a s.l) = s.incident k + s.back k + coefficient s.c s.l * (s.r*k^2) ∧
    reading s.u (b s.u) = s.incident k - s.back k + coefficient s.c s.u * (s.r*k^2) := by
  constructor
  · rw [endpoint h.left rfl h.traces.1, (s.currents k).2.2, (s.currents k).2.1]
    rfl
  · rw [endpoint h.right rfl h.traces.2, Shape.incident, add_sub_cancel_right]
    rfl

/-! ## B. Inversion -/

/-- Inferred return current from incident current I and normalized readings L and R. -/
def returned (α β I L R : ℝ) := (β*(L-I) - α*(R-I)) / (α+β)

/-- Inferred gross fast current. -/
def through (α β I L R : ℝ) := (L+R-2*I) / (α+β)

/-- The boundary equations have exactly one algebraic solution. -/
lemma invert {α β : ℝ} (ha : 0 < α) (hb : 0 < β) (I L R B F : ℝ) :
    (L = I+B+α*F ∧ R = I-B+β*F) ↔
    (B = returned α β I L R ∧ F = through α β I L R) := by
  have h := (add_pos ha hb).ne'
  unfold returned through
  constructor
  · rintro ⟨rfl,rfl⟩
    constructor <;> field_simp <;> ring
  · rintro ⟨rfl,rfl⟩
    constructor <;> field_simp <;> ring

/-- Return fraction and fast current identified from the exterior data. -/
lemma Joined.reflection (h : Joined s k d x a y b) :
    let L := reading s.l (a s.l)
    let R := reading s.u (b s.u)
    let I := s.incident k
    let α := coefficient s.c s.l
    let β := coefficient s.c s.u
    s.back k / I = returned α β I L R / I ∧
    s.r*k^2 = through α β I L R ∧ 0 ≤ s.back k / I ∧ s.back k / I < 1 := by
  have hi := s.incident_pos h.right.amplitude
  have z := (invert (coefficient_pos s.hc s.hl) (coefficient_pos s.hc s.hu)
    _ _ _ _ _).mp h.readings
  refine ⟨congrArg (fun v => v / s.incident k) z.1, z.2,
    div_nonneg (s.currents k).1 hi.le, (div_lt_one hi).mpr ?_⟩
  exact lt_add_of_pos_left _ (sq_pos_of_pos h.right.amplitude)

/-- Exact propagation of additive errors in normalized readings. -/
lemma perturb {α β : ℝ} (ha : 0 < α) (hb : 0 < β) (I L R e f : ℝ) :
    returned α β I (L+e) (R+f) - returned α β I L R =
      (β*e - α*f)/(α+β) := by
  have := (add_pos ha hb).ne'
  unfold returned
  field_simp
  ring

lemma noise {α β : ℝ} (ha : 0 < α) (hb : 0 < β) (I L R : ℝ)
    {e f ε : ℝ} (he : |e| ≤ ε) (hf : |f| ≤ ε) :
    |returned α β I (L+e) (R+f) - returned α β I L R| ≤ ε := by
  rw [perturb ha hb, abs_div, abs_of_pos (add_pos ha hb), div_le_iff₀ (add_pos ha hb)]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
  linarith [mul_le_mul_of_nonneg_left he hb.le, mul_le_mul_of_nonneg_left hf ha.le]

lemma sharpNoise {α β : ℝ} (ha : 0 < α) (hb : 0 < β) (I L R ε : ℝ) :
    returned α β I (L+ε) (R+ -ε) - returned α β I L R = ε := by
  rw [perturb ha hb, div_eq_iff (add_pos ha hb).ne']
  ring

/-! ## C. Gap compatibility -/

/-- Boundary measurements with no prescribed reflection coefficient. -/
structure Data where
  /-- Squared speed excess of the fast population. -/
  c : ℝ
  /-- Square root of the incident slow speed. -/
  l : ℝ
  /-- Square root of the exit slow speed. -/
  u : ℝ
  /-- Incident slow current. -/
  I : ℝ
  /-- Normalized incident-side field reading. -/
  L : ℝ
  /-- Normalized exit-side field reading. -/
  R : ℝ
  hc : 0 < c
  hl : 0 < l
  hu : 0 < u
  hi : 0 < I

namespace Data
variable (z : Data)

/-- Return current inferred before any gap test. -/
def back := returned (coefficient z.c z.l) (coefficient z.c z.u) z.I z.L z.R

/-- Fast through-current determined by the sum of the readings. -/
def fast := through (coefficient z.c z.l) (coefficient z.c z.u) z.I z.L z.R

/-- Physical current signs and nonzero slow transmission. -/
def admissible := 0 ≤ z.back ∧ z.back < z.I ∧ 0 ≤ z.fast

/-- Reconstruct the ratios from the readings. -/
def shape (h : z.admissible) : Shape where
  c := z.c
  l := z.l
  u := z.u
  q := √((z.I + z.back) / (z.I - z.back))
  r := z.fast / (z.I - z.back)
  hc := z.hc
  hl := z.hl
  hu := z.hu
  hr := div_nonneg h.2.2 (sub_nonneg.mpr h.2.1.le)
  hq := by
    have e : 1 ≤ (z.I + z.back) / (z.I - z.back) :=
      (le_div_iff₀ (sub_pos.mpr h.2.1)).mpr (by linarith [h.1])
    simpa using Real.sqrt_le_sqrt e

lemma reconstructed (h : z.admissible) :
    let k := √(z.I - z.back)
    (z.shape h).incident k = z.I ∧ (z.shape h).back k = z.back ∧
      (z.shape h).r*k^2 = z.fast := by
  have ht := sub_pos.mpr h.2.1
  have hp := add_pos_of_pos_of_nonneg z.hi h.1
  have he : (z.shape h).back (√(z.I-z.back)) = z.back := by
    unfold Shape.back shape
    dsimp only
    rw [sq_sqrt (div_pos hp ht).le, sq_sqrt ht.le]
    field_simp
    ring
  refine ⟨?_, he, ?_⟩
  · rw [Shape.incident, he, sq_sqrt ht.le, sub_add_cancel]
  · rw [sq_sqrt ht.le]
    exact div_mul_cancel₀ _ ht.ne'

/-- Once the two currents pass the sign test, one scalar gap equation
is necessary and sufficient for a profile matching all the readings. -/
lemma realizable (h : z.admissible) (hd : 0 < d) :
    let w := z.shape h
    let K := √(z.I - z.back)
    (∃ x a y b, Joined w K d x a y b ∧ w.incident K = z.I ∧
      reading z.l (a z.l) = z.L ∧ reading z.u (b z.u) = z.R) ↔ K*d = w.span := by
  dsimp only
  constructor
  · rintro ⟨x,a,y,b,H,_⟩
    exact H.exact
  · intro e
    obtain ⟨x,a,y,b,H⟩ := (feasible (z.shape h) hd).mpr ((eq_div_iff hd.ne').mpr e)
    obtain ⟨hi,hb,hf⟩ := z.reconstructed h
    have r := H.readings
    rw [hi, hb, hf] at r
    have t := (invert (coefficient_pos z.hc z.hl) (coefficient_pos z.hc z.hu)
      z.I z.L z.R z.back z.fast).mpr ⟨rfl,rfl⟩
    exact ⟨x,a,y,b,H,hi,r.1.trans t.1.symm,r.2.trans t.2.symm⟩

/-- Every solution producing these observations recovers the same ratios
and amplitude. This direction rules out hidden alternative splits. -/
lemma unique (h : Joined s k d x a y b) (hc : s.c = z.c) (hl : s.l = z.l) (hu : s.u = z.u)
    (hi : s.incident k = z.I) (hL : reading s.l (a s.l) = z.L)
    (hR : reading s.u (b s.u) = z.R) :
    ∃ hz : z.admissible, k = √(z.I - z.back) ∧ s = z.shape hz := by
  have r := h.readings
  rw [hL,hR,hi,hc,hl,hu] at r
  obtain ⟨hb,hf⟩ := (invert (coefficient_pos z.hc z.hl) (coefficient_pos z.hc z.hu)
    z.I z.L z.R (s.back k) (s.r*k^2)).mp r
  change s.back k = z.back at hb
  change s.r*k^2 = z.fast at hf
  have hk := h.right.amplitude
  have he : z.I - z.back = k^2 := by rw [← hi, ← hb, Shape.incident, add_sub_cancel_right]
  have hz : z.admissible := ⟨hb ▸ (s.currents k).1, sub_pos.mp (he ▸
    (sq_pos_of_pos hk)), hf ▸ mul_nonneg s.hr (sq_nonneg _)⟩
  refine ⟨hz, by rw [he, sqrt_sq hk.le], ?_⟩
  have hq : s.q = (z.shape hz).q := by
    change s.q = √((z.I + z.back) / (z.I - z.back))
    rw [he, ← hi, ← hb, Shape.incident, ← (s.currents k).2.1, mul_pow,
      mul_div_cancel_right₀ _ (sq_pos_of_pos hk).ne', sqrt_sq (one_pos.le.trans s.hq)]
  have hr : s.r = (z.shape hz).r := by
    change s.r = z.fast / (z.I - z.back)
    rw [he, ← hf, mul_div_cancel_right₀ _ (sq_pos_of_pos hk).ne']
  have ext {v w : Shape} (ec : v.c = w.c) (er : v.r = w.r) (eq : v.q = w.q)
      (el : v.l = w.l) (eu : v.u = w.u) : v = w := by
    cases v
    cases w
    simp_all only
  exact ext hc hr hq hl hu

end Data
end TwoStream.VirtualCathode
