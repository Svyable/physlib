/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.OpenTransport
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entry data from continuous moving boundaries

## i. Overview

For a live particle take the last time its label touched either
boundary, or zero if it never did. Reversals of the charge flux
are allowed. The injection data are measured at the electrodes.

## ii. Key results

* `lastEntry` constructs the active part of a trajectory.
* `fromBoundary` reduces trace control to initial and electrode errors.

## iii. Table of contents

- A. Last contact
- B. Electrode data

## iv. References

OpenTransport defines the moving label model.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Rank
open Set

/-! ## A. Last contact -/

variable {L U r s : ℝ → ℝ} {d T t i p v : ℝ} {X Y V W E H : ℝ → ℝ → ℝ}

lemma lastEntry (ht : 0 ≤ t) (hl : ContinuousOn L (Icc 0 t)) (hu : ContinuousOn U (Icc 0 t))
    (hi : i ∈ Icc (L t) (U t)) :
    ∃ a ∈ Icc 0 t, (∀ u ∈ Icc a t, i ∈ Icc (L u) (U u)) ∧
      (a = 0 ∨ i = L a ∨ i = U a) := by
  let S := {u ∈ Icc 0 t | u = 0 ∨ i = L u ∨ i = U u}
  have compact : IsCompact S := by
    have l : IsClosed {u ∈ Icc 0 t | i = L u} :=
      by simpa only [inter_def,mem_preimage,mem_singleton_iff,eq_comm] using
        hl.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := i))
    have h : IsClosed {u ∈ Icc 0 t | i = U u} :=
      by simpa only [inter_def,mem_preimage,mem_singleton_iff,eq_comm] using
        hu.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := i))
    exact isCompact_Icc.of_isClosed_subset
      (show IsClosed S by
        simp only [S,ofPred_and,ofPred_or,inter_union_distrib_left]
        exact (isClosed_Icc.inter (isClosed_eq continuous_id continuous_const)).union (l.union h))
      (fun _ hx => hx.1)
  obtain ⟨a,ha,mx⟩ := compact.exists_isMaxOn
    ⟨0,left_mem_Icc.mpr ht,Or.inl rfl⟩ continuousOn_id
  refine ⟨a,ha.1,?_,ha.2⟩
  intro u h
  have sub : Icc u t ⊆ Icc 0 t := Icc_subset_Icc_left (ha.1.1.trans h.1)
  constructor
  · by_contra! bad
    obtain ⟨w,hw,e⟩ := intermediate_value_Icc' h.2 (hl.mono sub)
      (show i ∈ Icc (L t) (L u) from ⟨hi.1,bad.le⟩)
    have m : w ≤ a := mx (show w ∈ S from ⟨sub hw,Or.inr (Or.inl e.symm)⟩)
    exact bad.ne (by rw [le_antisymm hw.1 (m.trans h.1)]; exact e.symm)
  · by_contra! bad
    obtain ⟨w,hw,e⟩ := intermediate_value_Icc h.2 (hu.mono sub)
      (show i ∈ Icc (U u) (U t) from ⟨bad.le,hi.2⟩)
    have m : w ≤ a := mx (show w ∈ S from ⟨sub hw,Or.inr (Or.inr e.symm)⟩)
    exact bad.ne (by rw [le_antisymm hw.1 (m.trans h.1)]; exact e)

/-! ## B. Electrode data -/

lemma electrodes (f : OpenFlow L U d T r X V E) (hd : 0 < d) (ht : t ∈ Icc 0 T)
    (h : L t ≤ U t) : X (L t) t = 0 ∧ X (U t) t = d := by
  have z := f.cover t ht
  obtain ⟨a,ha,e⟩ := z.full 0 (left_mem_Icc.mpr hd.le)
  obtain ⟨b,hb,w⟩ := z.full d (right_mem_Icc.mpr hd.le)
  have l := z.mono (e.trans_le (f.inside t ht _ (left_mem_Icc.mpr h)).1)
  have u := z.mono ((f.inside t ht _ (right_mem_Icc.mpr h)).2.trans_eq w.symm)
  rw [z.law a ha,z.law _ (left_mem_Icc.mpr h)] at l
  rw [z.law _ (right_mem_Icc.mpr h),z.law b hb] at u
  rw [show L t = a by linarith [ha.1],show U t = b by linarith [hb.2]]
  exact ⟨e,w⟩

lemma fromBoundary (f : OpenFlow L U d T r X V E) (g : OpenFlow L U d T s Y W H)
    (hd : 0 < d) (hl : ContinuousOn L (Icc 0 T)) (hu : ContinuousOn U (Icc 0 T))
    (hp : 0 ≤ p)
    (init : ∀ i ∈ Icc (L 0) (U 0), |X i 0 - Y i 0| ≤ p ∧ |V i 0 - W i 0| ≤ v)
    (edge : ∀ u ∈ Icc 0 T, ∀ i, i = L u ∨ i = U u → |V i u - W i u| ≤ v) :
    Traces L U d T p v X V Y W := by
  intro t ht i hi
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  obtain ⟨a,ha,live,h⟩ := lastEntry ht.1 (hl.mono sub) (hu.mono sub) hi
  refine ⟨a,ha,live,?_⟩
  have j := live a (left_mem_Icc.mpr ha.2)
  rcases h with e | h
  · subst a
    exact ⟨Or.inl rfl,init i j⟩
  have b := edge a (sub ha) i h
  have x := electrodes f hd (sub ha) (j.1.trans j.2)
  have y := electrodes g hd (sub ha) (j.1.trans j.2)
  rcases h with rfl | rfl
  · exact ⟨Or.inr (Or.inl ⟨x.1,y.1⟩),by simpa [x.1,y.1] using hp,b⟩
  · exact ⟨Or.inr (Or.inr ⟨x.2,y.2⟩),by simpa [x.2,y.2] using hp,b⟩

end TwoStream.Rank
