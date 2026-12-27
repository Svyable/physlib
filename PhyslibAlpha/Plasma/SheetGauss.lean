/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.OrderedMotion
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The fixed voltage force from planar Gauss data
Integrating a rank cut in two orders determines the electrode field.

## i. Overview

The charge labels fill [0,M] and remain in [0,d]. The signed voltage is the
spatial integral of the field. The area formula permits repeated positions.
Strict ordering is used to identify the force at each label, including zero.
No spatial derivative of a charge distribution is required.

## ii. Key results

* `Ranked.area` expresses integrated cumulative charge by the position moment.
* `GaussData.offset` recovers the electrode field from voltage.
* `PlanarFlow.sheet` derives the normalized sheet equations from Newton and Gauss.

## iii. Table of contents

- A. Area formula
- B. Voltage offset
- C. Particle dynamics

## iv. References

OrderedCharge defines the rank cut and OrderedMotion specifies the sheet law.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Charge
open Set MeasureTheory

/-! ## A. Area formula -/

variable {M d U : ℝ} {X F E : ℝ → ℝ}

lemma Ranked.mono (h : Ranked M F X) : Monotone F := by
  intro x y le
  rcases le_or_gt (F x) 0 with l | l
  · exact l.trans (h.bounds y).1
  have m := (h.bounds x).2
  exact (h.cut _ l m y).mp (((h.cut _ l m x).mpr le_rfl).trans le)

private lemma sectionMass (h : Ranked M F X) {z : ℝ} (hz : z ≤ d) :
    (∫ i in Ioc (0:ℝ) M, (Icc (X i) d).indicator (fun _ => (1:ℝ)) z) = F z := by
  have e : EqOn (fun i => (Icc (X i) d).indicator (fun _ => (1:ℝ)) z)
      ((Ioc 0 (F z)).indicator (fun _ => (1:ℝ))) (Ioc 0 M) := by
    intro i hi
    simp only [indicator, mem_Icc, mem_Ioc, h.cut i hi.1 hi.2 z, hi.1, hz, and_true, true_and]
  rw [setIntegral_congr_fun measurableSet_Ioc e, setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right (Ioc_subset_Ioc_right (h.bounds z).2), setIntegral_const,
    Real.volume_real_Ioc_of_le (h.bounds z).1, smul_eq_mul, mul_one, sub_zero]

/-- A Fubini identity for the region X(i) ≤ z. The two sections have
lengths d - X(i) and F(z), respectively. -/
lemma Ranked.area (h : Ranked M F X) (hd : 0 ≤ d) (mx : Measurable X)
    (inside : MapsTo X (Icc 0 M) (Icc 0 d)) :
    (∫ z in (0:ℝ)..d, F z) = M*d - ∫ i in (0:ℝ)..M, X i := by
  have hm := (h.bounds 0).1.trans (h.bounds 0).2
  let f := fun i z : ℝ => (Icc (X i) d).indicator (fun _ => (1:ℝ)) z
  have hi : Integrable (Function.uncurry f)
      ((volume.restrict (Ioc 0 M)).prod (volume.restrict (Icc 0 d))) := by
    have ms : MeasurableSet {p : ℝ × ℝ | X p.1 ≤ p.2 ∧ p.2 ≤ d} :=
      (measurableSet_le (mx.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const)
    exact (integrable_const (1:ℝ)).indicator ms
  have ix : IntervalIntegrable X volume 0 M := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hm]
    exact (integrableOn_const (C := d) (s := Icc 0 M) (μ := volume) (by finiteness)).mono'
      mx.aestronglyMeasurable.restrict (ae_restrict_of_forall_mem measurableSet_Icc
        (fun i hi => by rw [Real.norm_eq_abs, abs_of_nonneg (inside hi).1]; exact (inside hi).2))
  have col (i : ℝ) (hi : i ∈ Ioc 0 M) : (∫ z in Icc 0 d, f i z) = d - X i := by
    have l := inside (Ioc_subset_Icc_self hi)
    unfold f
    rw [setIntegral_indicator measurableSet_Icc,
      inter_eq_self_of_subset_right (Icc_subset_Icc_left l.1), setIntegral_const,
      Real.volume_real_Icc_of_le l.2, smul_eq_mul, mul_one]
  rw [← show (∫ i in (0:ℝ)..M, d - X i) = M*d - ∫ i in (0:ℝ)..M, X i by
    rw [intervalIntegral.integral_sub intervalIntegrable_const ix,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]]
  rw [intervalIntegral.integral_of_le hd, ← integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hm, ← setIntegral_congr_fun measurableSet_Ioc col,
    integral_integral_swap hi]
  exact setIntegral_congr_fun measurableSet_Icc (fun z hz => (sectionMass h hz.2).symm)

/-! ## B. Voltage offset -/

/-- Gauss data at one observation time. The charge counts labels from the left.
The voltage U fixes the spatially constant part of E. -/
structure GaussData (M d U : ℝ) (F X E : ℝ → ℝ) : Prop where
  rank : Ranked M F X
  measurable : Measurable X
  inside : MapsTo X (Icc 0 M) (Icc 0 d)
  gauss : ∀ z ∈ Icc 0 d, E z = E 0 + F z
  voltage : (∫ z in (0:ℝ)..d, E z) = U

lemma GaussData.offset (h : GaussData M d U F X E) (hd : 0 < d) :
    E 0 = U/d - M + (∫ i in (0:ℝ)..M, X i) / d := by
  have e := h.voltage
  rw [intervalIntegral.integral_congr (g := fun z => E 0 + F z)
    (by rw [uIcc_of_le hd.le]; exact fun z hz => h.gauss z hz),
    intervalIntegral.integral_add intervalIntegrable_const h.rank.mono.intervalIntegrable,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    h.rank.area hd.le h.measurable h.inside] at e
  field_simp
  linarith

lemma Ranked.label (h : Ranked M F X) (order : StrictMonoOn X (Icc 0 M))
    {i : ℝ} (hi : i ∈ Icc 0 M) : F (X i) = i := by
  have b := h.bounds (X i)
  apply le_antisymm
  · by_contra! l
    exact (order hi b l).not_ge ((h.cut _ (hi.1.trans_lt l) b.2 _).mpr le_rfl)
  rcases hi.1.eq_or_lt with e | l
  · exact e ▸ b.1
  exact (h.cut _ l hi.2 _).mp le_rfl

/-! ## C. Particle dynamics -/

/-- Newton's equation for an ordered, confined family with prescribed voltage. -/
structure PlanarFlow (M d T : ℝ) (voltage : ℝ → ℝ)
    (F X V E : ℝ → ℝ → ℝ) : Prop where
  data : ∀ t ∈ Icc 0 T, GaussData M d (voltage t) (F t) (X t) (E t)
  order : ∀ t ∈ Icc 0 T, StrictMonoOn (X t) (Icc 0 M)
  cont : ContinuousOn (fun z : ℝ × ℝ => X z.1 z.2) (Icc 0 T ×ˢ Icc 0 M)
  motion : ∀ i ∈ Icc 0 M, ∀ t ∈ Icc 0 T, HasDerivAt (fun u => X u i) (V t i) t
  newton : ∀ i ∈ Icc 0 M, ∀ t ∈ Icc 0 T, HasDerivAt (fun u => V u i) (E t (X t i)) t

/-- The drive is determined by the signed voltage and the total confined charge. -/
lemma PlanarFlow.sheet {T : ℝ} {u : ℝ → ℝ} {G Y V H : ℝ → ℝ → ℝ}
    (p : PlanarFlow M d T u G Y V H) (hd : 0 < d) :
    Sheet M d T (fun t => u t / d - M) Y V where
  cont := p.cont
  motion := p.motion
  newton i hi t ht := by
    have h := p.data t ht
    have e := p.newton i hi t ht
    rw [h.gauss _ (h.inside hi), h.offset hd, h.rank.label (p.order t ht) hi] at e
    convert e using 1
    unfold force
    ring

/-- At common voltage the label-independent force difference at zero label
is exactly the difference of electrode fields. -/
lemma PlanarFlow.offset_bound {T t R : ℝ} {u : ℝ → ℝ} {A B P Q V W H K : ℝ → ℝ → ℝ}
    (f : PlanarFlow M d T u A P V H) (g : PlanarFlow M d T u B Q W K)
    (hd : 0 < d) (hm : 0 ≤ M) (ht : t ∈ Icc 0 T)
    (move : ∀ i ∈ Icc 0 M, |P t i - Q t i| ≤ R) : |H t 0 - K t 0| ≤ M/d * R := by
  rw [(f.data t ht).offset hd, (g.data t ht).offset hd]
  simpa only [force, zero_add] using
    (f.sheet hd).force_bound (g.sheet hd) hd hm ht move 0

end TwoStream.Charge
