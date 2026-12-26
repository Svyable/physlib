/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.ResetRestriction

/-!
# Exact hierarchy of adaptive probe widths

## i. Overview

A width budget of k on any larger uniform reset network has exactly the
same power at each rate as the unrestricted k-site network. The optimal
constants strictly decrease with dimension.

## ii. Key results

- `profile_reduction` handles each query separately.
- `strict_dimension` proves strict separation between every two dimensions.
- `profile_ray` replaces the larger search by a scalar search on the smaller space.

## iii. Table of contents

- A. Restriction and extension
- B. Sharp thresholds

## iv. References

Combines the full-width obstruction with the one-parameter reduction.
-/

@[expose] public section
open Finset
namespace QuantumRelaxation.UniformReset
open Grid
variable {ι κ H K : Type*} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ] [Nontrivial ι] [Nontrivial κ]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K]
variable (e : OrthonormalBasis ι ℂ H) (f : OrthonormalBasis κ ℂ K)

/-! ## A. Restriction and extension -/

lemma unrestricted (e : OrthonormalBasis ι ℂ H) (t : ℚ) :
    Profile ι (Fintype.card ι) t ↔
      ∀ n, level (base ι) (fun _ => base ι) t n = true := by
  constructor
  · exact (sharp_width e _).mpr le_rfl t
  intro h c _
  have hb (i j : ι) : base ι i * base ι j = base ι j * base ι i := mul_comm _ _
  exact (passes_iff e _ _ _ _ base_pos hb).mpr
    ((all_levels_iff e _ _ _ base_pos hb).mp h _ (state_pos e c))

include e f in
lemma profile_reduction (hk : Fintype.card κ ≤ Fintype.card ι) (t : ℚ) :
    Profile ι (Fintype.card κ) t ↔ Profile κ (Fintype.card κ) t := by
  rw [profile_iff e,profile_iff f]
  have hle : Fintype.card κ ≤ (univ : Finset ι).card := by simpa using hk
  constructor
  · intro h y hy _
    obtain ⟨s,_,_,hs⟩ := exists_subsuperset_card_eq (empty_subset (univ : Finset ι)) (by simp) hle
    let σ : κ ≃ ↥s := Fintype.equivOfCardEq (by simp [hs])
    obtain ⟨x,hx,hc,he⟩ := pad_profile σ hy t
    rw [← he]
    exact h x hx (hc.trans_eq hs)
  intro h x hx hc
  obtain ⟨s,hsub,_,hs⟩ := exists_subsuperset_card_eq
    (subset_univ (univ.filter fun i => x i ≠ 1)) hc hle
  let σ : κ ≃ ↥s := Fintype.equivOfCardEq (by simp [hs])
  have hout (i) (hi : i ∉ s) : x i = 1 := by
    by_contra hh
    exact hi (hsub (mem_filter.mpr ⟨mem_univ i,hh⟩))
  obtain ⟨hv,he⟩ := restrict_profile σ hx hout t
  rw [he]
  exact h _ hv (card_le_univ _)

include e f in
lemma profile_ray (hk : Fintype.card κ ≤ Fintype.card ι) (hc : 2 < Fintype.card κ)
    (j : κ) (t : ℚ) :
    Profile ι (Fintype.card κ) t ↔ ∀ n, rayLevel j t n = true := by
  rw [profile_reduction e f hk,unrestricted f,ray_levels f hc]

/-! ## B. Sharp thresholds -/

/-- The uniform reset optimum at a specified dimension. -/
noncomputable def constant (e : OrthonormalBasis ι ℂ H) :=
  optimum e (fun i => (base ι i : ℝ)) (fun _ j => (base ι j : ℝ))

lemma threshold (e : OrthonormalBasis ι ℂ H) (t : ℚ) :
    Profile ι (Fintype.card ι) t ↔ (t : ℝ) ≤ constant e := by
  have hn : ∑ i, base ι i = 1 := by
    have hp := Fintype.card_pos (α := ι)
    simp [base,nsmul_eq_mul,hp.ne']
  have hh := refutation_iff e (base ι) (fun _ => base ι) base_pos hn
    (fun _ j => (base_pos j).le) (fun i j => mul_comm _ _) t
  rw [unrestricted e,constant,← not_lt,← hh]
  simp

omit [DecidableEq κ] in
include e f in
lemma width_threshold (hk : Fintype.card κ ≤ Fintype.card ι) (t : ℚ) :
    Profile ι (Fintype.card κ) t ↔ (t : ℝ) ≤ constant f := by
  classical
  exact (profile_reduction e f hk t).trans (threshold f t)

omit [DecidableEq ι] [DecidableEq κ] in
lemma strict_dimension (e : OrthonormalBasis ι ℂ H) (f : OrthonormalBasis κ ℂ K)
    (hk : Fintype.card κ < Fintype.card ι) : constant e < constant f := by
  classical
  have hh := mt (sharp_width e (Fintype.card κ)).mp hk.not_ge
  unfold Complete at hh
  obtain ⟨t,ht⟩ := not_forall.mp hh
  obtain ⟨hp,hf⟩ := not_imp.mp ht
  have hl := (width_threshold e f hk.le t).mp hp
  have hu : ¬ (t : ℝ) ≤ constant e :=
    fun h => hf ((unrestricted e t).mp ((threshold e t).mpr h))
  exact (lt_of_not_ge hu).trans_le hl

end QuantumRelaxation.UniformReset
