/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.PairedMotion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Initial profiles and electrode loss
Surviving labels move by a common translation of a quadratic initial profile.

## i. Overview

The voltage bounds the translation. Only short profile gaps within reach of
an electrode can contribute to mismatched absorption. Their largest label
width gives a modulus determined before solving the two evolution problems.

## ii. Key results

* `LivePrefix.profile_gap` gives exact separation from initial data.
* `LivePrefix.drift` bounds the common translation by the voltage and mass.
* `exposure_le` converts an initial spacing test to a charge estimate.

## iii. Table of contents

- A. Translation
- B. Exposure

## iv. References

EscapeMoment supplies the electrode offset and PairedMotion the prefix dynamics.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Charge
open Set MeasureTheory

/-! ## A. Translation -/

/-- Free profile with the label-dependent acceleration included. -/
def profile (X V : ℝ → ℝ) (t i : ℝ) := X i + t*V i + t^2/2*i

variable {M d T i j B D C : ℝ} {u l h X Y : ℝ → ℝ} {A P V J : ℝ → ℝ → ℝ}
    (f : LivePrefix M d T u l h A P V J) (ht : 0 ≤ T)

private lemma twice {F G H : ℝ → ℝ} (time : 0 ≤ T)
    (df : ∀ t ∈ Icc 0 T, HasDerivWithinAt F (G t) (Icc 0 T) t)
    (dg : ∀ t ∈ Icc 0 T, HasDerivWithinAt G (H t) (Icc 0 T) t)
    (start : F 0 = 0) (speed : G 0 = 0) (acc : ∀ t ∈ Icc 0 T, |H t| ≤ B) :
    |F T| ≤ B*T^2/2 := by
  have e (t : ℝ) (st : t ∈ Icc 0 T) : |G t| ≤ B*t := by
    have sub := Icc_subset_Icc (le_refl (0:ℝ)) st.2
    have a := prefixIntegral (f := G) (g := fun z => B*z) st.1
      (fun z hz => (dg z (sub hz)).mono sub)
      (fun z _ => by simpa using (hasDerivAt_id' z).const_mul B) (fun z hz => acc z (sub hz))
    simpa [speed] using a
  have a := prefixIntegral (g := fun z => B*z^2/2) time df (b := fun z => B*z)
    (fun z _ => by
      convert (((hasDerivAt_id' z).pow 2).const_mul B).div_const 2 using 1
      simp; ring) e
  simpa [start] using a

private def delta (P V : ℝ → ℝ → ℝ) (i t : ℝ) := P t i - profile (P 0) (V 0) t i

private def residualSpeed (V : ℝ → ℝ → ℝ) (i t : ℝ) := V t i - (V 0 i + t*i)

include f ht

omit ht in
private lemma firstDeriv (hi : i ∈ Icc (l T) (h T)) (t : ℝ) (st : t ∈ Icc 0 T) :
    HasDerivWithinAt (delta P V i) (residualSpeed V i t) (Icc 0 T) t := by
  have a : HasDerivAt (fun z => profile (P 0) (V 0) z i) (V 0 i + t*i) t := by
    unfold profile
    convert (((hasDerivAt_id' t).mul_const (V 0 i)).const_add (P 0 i)).fun_add
      ((((hasDerivAt_id' t).pow 2).div_const 2).mul_const i) using 1
    simp
  exact (f.motion i hi t st).fun_sub a.hasDerivWithinAt

private lemma secondDeriv (hi : i ∈ Icc (l T) (h T)) (t : ℝ) (st : t ∈ Icc 0 T) :
    HasDerivWithinAt (residualSpeed V i) (J t 0-l t) (Icc 0 T) t := by
  have et := right_mem_Icc.mpr ht
  have live : i ∈ Icc (l t) (h t) :=
    ⟨(f.left st et st.2).trans hi.1,hi.2.trans (f.right st et st.2)⟩
  have a := f.newton i hi t st
  rw [(f.data t st).field (f.order t st) live] at a
  have b := a.fun_sub (((hasDerivAt_id' t).mul_const i).const_add (V 0 i)).hasDerivWithinAt
  rw [one_mul,add_sub_cancel_right] at b
  exact b

/-- The same electrode force acts on both corrected trajectories. -/
lemma LivePrefix.profile_gap (hi : i ∈ Icc (l T) (h T)) (hj : j ∈ Icc (l T) (h T)) :
    profile (P 0) (V 0) T j - profile (P 0) (V 0) T i = P T j - P T i := by
  have e := twice (B := 0) ht
    (fun t st => (firstDeriv f hj t st).fun_sub (firstDeriv f hi t st))
    (fun t st => (secondDeriv f ht hj t st).fun_sub (secondDeriv f ht hi t st))
    (by simp [delta,profile]) (by simp [residualSpeed]) (by intros; simp)
  simp only [zero_mul,zero_div,abs_nonpos_iff,delta] at e
  linarith

/-- The voltage and full mass bound the translation up to the last live time. -/
lemma LivePrefix.drift (hd : 0 < d) (drive : ∀ t ∈ Icc 0 T, |u t/d| + M ≤ B)
    (hi : i ∈ Icc (l T) (h T)) :
    |P T i - profile (P 0) (V 0) T i| ≤ B*T^2/2 := by
  refine twice ht (firstDeriv f hi) (secondDeriv f ht hi)
    (by simp [delta,profile]) (by simp [residualSpeed]) ?_
  intro t st
  have o := f.data t st
  have hm := o.nonneg.trans (o.live.trans o.cap)
  have cx : ContinuousOn (P t) (Icc 0 M) :=
    f.cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hj => ⟨st,hj⟩)
  have ix := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hm cx
  have a : 0 ≤ (∫ j in (0:ℝ)..M, P t j)/d :=
    div_nonneg (intervalIntegral.integral_nonneg hm (fun j hj => (o.inside hj).1)) hd.le
  have b : (∫ j in (0:ℝ)..M, P t j)/d ≤ M := by
    rw [div_le_iff₀ hd]
    simpa using intervalIntegral.integral_mono_on hm ix (intervalIntegrable_const (c := d))
      (fun j hj => (o.inside hj).2)
  rw [o.offset hd]
  exact abs_le.mpr ⟨by linarith [drive t st,neg_le_abs (u t/d)],
    by linarith [drive t st,le_abs_self (u t/d)]⟩

/-! ## B. Exposure -/

omit f ht

/-- A pair with positive separation at most D near a reachable electrode.
The large displacement case admits the whole label interval. -/
def Exposed (M d T B D : ℝ) (X Y : ℝ → ℝ) (i j : ℝ) : Prop :=
  0 ≤ i ∧ i ≤ j ∧ j ≤ M ∧ (d ≤ D ∨
    (profile X Y T j - profile X Y T i ∈ Ioc 0 D ∧
      (profile X Y T j ≤ D+B*T^2/2 ∨ d-D-B*T^2/2 ≤ profile X Y T i)))

/-- Largest potentially mismatched charge computed from the initial profile. -/
def exposure (M d T B D : ℝ) (X Y : ℝ → ℝ) :=
  sSup (insert 0 {z : ℝ | ∃ i j, Exposed M d T B D X Y i j ∧ z = j-i})

private lemma bounded (hm : 0 ≤ M) :
    BddAbove (insert 0 {z : ℝ | ∃ i j, Exposed M d T B D X Y i j ∧ z = j-i}) := by
  refine ⟨M,?_⟩
  rintro z (rfl | ⟨i,j,h,rfl⟩)
  · exact hm
  · exact (sub_le_self _ h.1).trans h.2.2.1

lemma exposure_nonneg (hm : 0 ≤ M) : 0 ≤ exposure M d T B D X Y :=
  le_csSup (bounded hm) (mem_insert _ _)

lemma Exposed.width (e : Exposed M d T B D X Y i j) : j-i ≤ exposure M d T B D X Y :=
  le_csSup (bounded (e.1.trans (e.2.1.trans e.2.2.1))) (Or.inr ⟨i,j,e,rfl⟩)

/-- A bound for all candidate intervals bounds exposure, including the empty case. -/
lemma exposure_le (nc : 0 ≤ C)
    (test : ∀ i j, Exposed M d T B D X Y i j → j-i ≤ C) :
    exposure M d T B D X Y ≤ C := by
  refine csSup_le ⟨0,mem_insert _ _⟩ ?_
  rintro z (rfl | ⟨i,j,h,rfl⟩)
  · exact nc
  · exact test i j h

/-- Only the initial pairs capable of reaching a boundary need a lower spacing bound. -/
lemma exposure_linear (small : D < d) (nd : 0 ≤ D) (nc : 0 ≤ C)
    (spacing : ∀ i j, Exposed M d T B D X Y i j →
      j-i ≤ C*(profile X Y T j - profile X Y T i)) :
    exposure M d T B D X Y ≤ C*D := by
  refine exposure_le (mul_nonneg nc nd) (fun i j e => (spacing i j e).trans ?_)
  exact mul_le_mul_of_nonneg_left ((e.2.2.2.resolve_left small.not_ge).1.2) nc

end TwoStream.Charge
