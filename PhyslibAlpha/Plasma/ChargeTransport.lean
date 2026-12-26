/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.ZeroPersistence
import Mathlib.Tactic.Positivity

/-!
# Integrated kinetic charge transport
Common voltage converts signed interval transport into uniform field stability.

## i. Overview

D is the field difference. A backward interval test P acts on initial
phase charge and on a signed force response R at each intermediate time.
For a characteristic representation P tests arrival in the interval,
vanishing on absorbed paths. The source density R represents the signed
velocity derivative of the comparison population relative to a dominating
phase measure. Matching incoming data leave no boundary source.

The integrated identity and finite response variation are hypotheses.
No differentiability of the fields or bounded spatial density is required.
A cold velocity atom need not have a measure valued velocity derivative.

## ii. Key results

* `increment` bounds transported charge on a single interval.
* `stability` closes the field estimate with the initial phase error alone.

## iii. Table of contents

- A. Phase tests
- B. Exponential comparison
- C. Common voltage

## iv. References

The spatial voltage argument uses SingularTracking.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Charge
open Set MeasureTheory Real Filter

/-! ## A. Phase tests -/

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
variable {T d L M t ε : ℝ} {D : ℝ → ℝ → ℝ} {p : Ω → ℝ}

/-- Absolute phase charge, without the probability normalization factor. -/
def size (ν : Measure Ω) (p : Ω → ℝ) := ∫ z, |p z| ∂ν

lemma test {w : Ω → ℝ} (ip : Integrable p ν) (bound : ∀ z, |w z| ≤ M) :
    |∫ z, w z * p z ∂ν| ≤ M * size ν p := by
  unfold size
  rw [← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (Eventually.of_forall (fun _ => abs_nonneg _)) (ip.abs.const_mul M) ?_)
  exact Eventually.of_forall fun z => by
    dsimp only
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (bound z) (abs_nonneg _)

/-- Signed Duhamel representation of the Gauss increment between two samples.
The test may be oriented in either direction. -/
structure Law (ν : Measure Ω) (p : Ω → ℝ) (D : ℝ → ℝ → ℝ) (T d L : ℝ) : Prop where
  initial : Integrable p ν
  continuous : Continuous (fun z : ℝ × ℝ => D z.1 z.2)
  voltage : ∀ t ∈ Icc 0 T, (∫ x in (0:ℝ)..d, D t x) = 0
  transport : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 d, ∀ y ∈ Icc 0 d,
    ∃ (P R : ℝ → Ω → ℝ) (X : Ω → ℝ),
      (∀ s ∈ Icc 0 t, ∀ z, |P s z| ≤ 1) ∧ (∀ z, X z ∈ Icc 0 d) ∧
      (∀ s ∈ Icc 0 t, Integrable (R s) ν ∧ size ν (R s) ≤ L) ∧
      Integrable (fun z => P 0 z * p z) ν ∧
      (∀ s ∈ Icc 0 t, Integrable (fun z => P s z * D s (X z) * R s z) ν) ∧
      IntervalIntegrable (fun s => ∫ z, P s z * D s (X z) * R s z ∂ν) volume 0 t ∧
      D t y - D t x = (∫ z, P 0 z * p z ∂ν) +
        ∫ s in (0:ℝ)..t, ∫ z, P s z * D s (X z) * R s z ∂ν

/-! ## B. Exponential comparison -/

lemma growth (M L t : ℝ) :
    (∫ s in (0:ℝ)..t, M * exp (L*s) * L) = M * exp (L*t) - M := by
  have c : Continuous (fun s => M * exp (L*s) * L) :=
    (continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const (y := L)).mul continuous_id'))).mul continuous_const
  have e (s : ℝ) : HasDerivAt (fun u => M * exp (L*u)) (M * exp (L*s) * L) s := by
    simpa only [mul_one,mul_assoc] using!
      (((hasDerivAt_id' s).const_mul L).exp.const_mul M)
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => e s) (c.intervalIntegrable 0 t)

lemma increment (h : Law ν p D T d L) (ht : t ∈ Icc 0 T)
    {x y : ℝ} (hx : x ∈ Icc 0 d) (hy : y ∈ Icc 0 d)
    (env : ∀ s ∈ Icc 0 t, ∀ z ∈ Icc 0 d, |D s z| ≤ M * exp (L*s)) :
    |D t y - D t x| ≤ size ν p + (M * exp (L*t) - M) := by
  obtain ⟨P,R,X,b,loc,r,_,_,i,e⟩ := h.transport t ht x hx y hy
  rw [e,← growth M L t]
  apply (abs_add_le _ _).trans
  refine add_le_add (by simpa using test h.initial (b 0 (left_mem_Icc.mpr ht.1))) ?_
  have c : Continuous (fun s => M * exp (L*s) * L) :=
    (continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const (y := L)).mul continuous_id'))).mul continuous_const
  refine (intervalIntegral.abs_integral_le_integral_abs ht.1).trans
    (intervalIntegral.integral_mono_on ht.1 i.abs (c.intervalIntegrable _ _) ?_)
  intro s hs
  refine (test (w := fun z => P s z * D s (X z)) (r s hs).1
    (M := M * exp (L*s)) ?_).trans (mul_le_mul_of_nonneg_left (r s hs).2
      ((abs_nonneg _).trans (env s hs x hx)))
  intro z
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (b s hs z)).trans (env s hs _ (loc z))

/-! ## C. Common voltage -/

lemma stability (h : Law ν p D T d L) (hd : 0 < d) (ht : t ∈ Icc 0 T)
    {w : ℝ} (hw : w ∈ Icc 0 d) : |D t w| ≤ size ν p * exp (L*t) := by
  let F := fun z : ℝ × ℝ => |D z.1 z.2| / exp (L*z.1)
  have cf : Continuous F := h.continuous.abs.div
    (Real.continuous_exp.comp ((continuous_const (y := L)).mul continuous_fst))
    (fun _ => (exp_pos _).ne')
  let B := Icc (0:ℝ) T ×ˢ Icc (0:ℝ) d
  have compact : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have mem : (t,w) ∈ B := ⟨ht,hw⟩
  obtain ⟨⟨s,x⟩,⟨hs,hx⟩,mx⟩ := compact.exists_isMaxOn ⟨_,mem⟩ cf.continuousOn
  have c : Continuous (D s) := h.continuous.comp (continuous_const.prodMk continuous_id')
  obtain ⟨y,hy,e⟩ := Singular.sample hd c (h.voltage s hs)
  have a := increment (M := F (s,x)) h hs hy hx (by
    intro u hu z hz
    exact (div_le_iff₀ (exp_pos _)).mp
      (mx (show (u,z) ∈ B from ⟨⟨hu.1,hu.2.trans hs.2⟩,hz⟩)))
  have b : F (s,x) * exp (L*s) = |D s x| := div_mul_cancel₀ _ (exp_pos _).ne'
  rw [e,sub_zero,b] at a
  apply (div_le_iff₀ (exp_pos _)).mp
  exact (show F (t,w) ≤ F (s,x) from mx mem).trans (by linarith)

end TwoStream.Charge
