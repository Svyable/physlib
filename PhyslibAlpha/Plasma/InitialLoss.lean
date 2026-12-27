/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.AbsorbedMotion
public import PhyslibAlpha.Plasma.ExitExposure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Boundary loss from initial errors
Each unmatched strip is bounded by exposure in the less depleted population at that end.

## i. Overview

At the larger left cutoff one record vanishes. At the smaller right cutoff
one record equals the gap length. The other record is within the initial data
radius. Apply the profile gap identity to the surviving strip at each end.

## ii. Key results

* `Absorbing.loss_bound` bounds both loss discrepancies at any chosen time.
* `Absorbing.loss_linear` gives a linear estimate under an initial spacing test.

## iii. Table of contents

- A. One population
- B. Independent escape

## iv. References

AbsorbedMotion controls the records. ExitExposure defines the initial profile test.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Charge
open Set

/-! ## A. One population -/

variable {M d T t B D r p v C : ℝ} {u l h m n : ℝ → ℝ}
    {A P V J G Q W K : ℝ → ℝ → ℝ}

/-- Every positive excess loss of the other population is the width of a narrow live
strip touching the corresponding boundary layer. -/
lemma LivePrefix.strips (a : LivePrefix M d t u l h A P V J)
    (b : LivePrefix M d t u m n G Q W K) (ht : 0 ≤ t) (small : D < d)
    (move : ∀ j ∈ Icc 0 M, |P t j - Q t j| ≤ D) {Good : ℝ → Prop}
    (test : ∀ i j, i ∈ Icc (l t) (h t) → j ∈ Icc (l t) (h t) → i < j →
      profile (P 0) (V 0) t j - profile (P 0) (V 0) t i ∈ Ioc 0 D →
      P t j ≤ D ∨ d-D ≤ P t i → Good (j-i)) :
    (m t ≤ l t ∨ Good (m t-l t)) ∧ (h t ≤ n t ∨ Good (h t-n t)) := by
  have et := right_mem_Icc.mpr ht
  have o := a.data t et
  have q := b.data t et
  constructor
  · rcases le_or_gt (m t) (l t) with le | lt
    · exact Or.inl le
    right
    have jm := q.live.trans q.cap
    have e := move (m t) ⟨q.nonneg,jm⟩
    rw [q.left_pin (o.nonneg.trans_lt lt),sub_zero] at e
    have near := (le_abs_self _).trans e
    have live : m t ≤ h t := le_of_not_gt fun z =>
      small.not_ge ((o.right _ ⟨z,jm⟩).ge.trans near)
    have i := left_mem_Icc.mpr o.live
    have j : m t ∈ Icc (l t) (h t) := ⟨lt.le,live⟩
    refine test _ _ i j lt ?_ (Or.inl near)
    rw [a.profile_gap ht i j]
    exact ⟨sub_pos.mpr (a.order t et i j lt),
      (sub_le_self _ (o.inside (a.labels ht i)).1).trans near⟩
  · rcases le_or_gt (h t) (n t) with le | lt
    · exact Or.inl le
    right
    have jn := q.nonneg.trans q.live
    have e := move (n t) ⟨jn,q.cap⟩
    have cy : ContinuousOn (Q t) (Icc 0 M) :=
      b.cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hj => ⟨et,hj⟩)
    rw [q.right_pin cy (lt.trans_le o.cap)] at e
    have near := (abs_le.mp e).1
    have live : l t ≤ n t := by
      by_contra! z
      have pin := o.left_pin (jn.trans_lt z)
      have le := o.record_order
        (a.cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hj => ⟨et,hj⟩))
        (a.order t et) ⟨jn,q.cap⟩ ⟨o.nonneg,o.live.trans o.cap⟩ z.le
      linarith
    have i : n t ∈ Icc (l t) (h t) := ⟨live,lt.le⟩
    have j := right_mem_Icc.mpr o.live
    refine test _ _ i j lt ?_ (Or.inr (by linarith))
    rw [a.profile_gap ht i j]
    exact ⟨sub_pos.mpr (a.order t et i j lt),by linarith [(o.inside (a.labels ht j)).2]⟩

private lemma side (a : LivePrefix M d t u l h A P V J)
    (b : LivePrefix M d t u m n G Q W K) (hd : 0 < d) (ht : 0 ≤ t)
    (drive : ∀ s ∈ Icc 0 t, |u s/d| + M ≤ B)
    (move : ∀ j ∈ Icc 0 M, |P t j - Q t j| ≤ D) :
    m t-l t ≤ exposure M d t B D (P 0) (V 0) ∧
      h t-n t ≤ exposure M d t B D (P 0) (V 0) := by
  have et := right_mem_Icc.mpr ht
  have o := a.data t et
  have q := b.data t et
  have hm := o.nonneg.trans (o.live.trans o.cap)
  have nz := exposure_nonneg (d := d) (B := B) (T := t) (D := D)
    (X := P 0) (Y := V 0) hm
  rcases le_or_gt d D with big | small
  · have e : Exposed M d t B D (P 0) (V 0) 0 M := ⟨le_rfl,hm,le_rfl,Or.inl big⟩
    exact ⟨by linarith [e.width,q.live,q.cap,o.nonneg],
      by linarith [e.width,o.cap,q.nonneg,q.live]⟩
  suffices e : (m t ≤ l t ∨ m t-l t ≤ exposure M d t B D (P 0) (V 0)) ∧
      (h t ≤ n t ∨ h t-n t ≤ exposure M d t B D (P 0) (V 0)) from
    ⟨e.1.elim (fun z => (sub_nonpos.mpr z).trans nz) id,
      e.2.elim (fun z => (sub_nonpos.mpr z).trans nz) id⟩
  apply a.strips b ht small move (Good := fun z => z ≤ exposure M d t B D (P 0) (V 0))
  intro i j hi hj lt gap near
  refine Exposed.width ⟨(a.labels ht hi).1,lt.le,(a.labels ht hj).2,Or.inr ⟨gap,?_⟩⟩
  rcases near with left | right
  · exact Or.inl (by linarith [abs_le.mp (a.drift ht hd drive hj)])
  · exact Or.inr (by linarith [abs_le.mp (a.drift ht hd drive hi)])

/-! ## B. Independent escape -/

variable (f : Absorbing M d T u l h A P V J) (g : Absorbing M d T u m n G Q W K)
    (hd : 0 < d) (ht : 0 ≤ T) (hr : 0 < r) (freq : r^2 = M/d)
    (pos : ∀ j ∈ Icc 0 M, |P 0 j - Q 0 j| ≤ p)
    (vel : ∀ j ∈ Icc 0 M, |V 0 j - W 0 j| ≤ v)
    (st : t ∈ Icc 0 T) (drive : ∀ s ∈ Icc 0 t, |u s/d| + M ≤ B)

include f g hd ht hr freq pos vel st drive

/-- No loss observations are needed. The same upper bound works at both electrodes. -/
lemma Absorbing.loss_bound :
    let D := radius r p v t
    max |l t-m t| |h t-n t| ≤ max (exposure M d t B D (P 0) (V 0))
      (exposure M d t B D (Q 0) (W 0)) := by
  have move := fun i hi => f.records g hd ht hr freq pos vel st (i := i) hi
  obtain ⟨a,b⟩ := side (f t st) (g t st) hd st.1 drive move
  obtain ⟨c,e⟩ := side (g t st) (f t st) hd st.1 drive
    (fun i hi => (abs_sub_comm _ _).le.trans (move i hi))
  dsimp only
  exact max_le (abs_le.mpr ⟨by linarith [a.trans (le_max_left _ (exposure M d t B
    (radius r p v t) (Q 0) (W 0)))],c.trans (le_max_right _ _)⟩)
    (abs_le.mpr ⟨by linarith [e.trans (le_max_right (exposure M d t B
      (radius r p v t) (P 0) (V 0)) _)],b.trans (le_max_left _ _)⟩)

/-- Uniform inverse spacing is needed only for exposed pairs in the initial profiles. -/
lemma Absorbing.loss_linear (nc : 0 ≤ C) (small : radius r p v t < d)
    (one : ∀ i j, Exposed M d t B (radius r p v t) (P 0) (V 0) i j →
      j-i ≤ C*(profile (P 0) (V 0) t j - profile (P 0) (V 0) t i))
    (two : ∀ i j, Exposed M d t B (radius r p v t) (Q 0) (W 0) i j →
      j-i ≤ C*(profile (Q 0) (W 0) t j - profile (Q 0) (W 0) t i)) :
    |l t-m t| + |h t-n t| ≤ 2*C*radius r p v t := by
  have o := (f t st).data t (right_mem_Icc.mpr st.1)
  have hm := o.nonneg.trans (o.live.trans o.cap)
  have nd := (abs_nonneg _).trans (f.records g hd ht hr freq pos vel st (left_mem_Icc.mpr hm))
  have e := (f.loss_bound g hd ht hr freq pos vel st drive).trans
    (max_le (exposure_linear small nd nc one) (exposure_linear small nd nc two))
  linarith [max_le_iff.mp e]

end TwoStream.Charge
