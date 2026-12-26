/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.EntropyComparison
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.EntropySwap

/-!
# Finite rational certificates for quantum entropy decay

## i. Overview

Search all binary cuts and all critical scales from row totals and individual
jump comparisons. Discard intervals wider than the requested tolerance.
An empty answer is inconclusive.

## ii. Key results

- `scores_sound` bounds the optimum using every nontrivial cut.
- `bounds` certifies both endpoints of every returned interval.
- `exact_value` reads off the optimum at tolerance zero.
- `trial_spec` certifies an explicit rational diagonal test above the upper endpoint.

## iii. Table of contents

- A. Executable search
- B. Soundness

## iv. References

The analytic estimates are in EntropyCut and EntropyComparison.
-/

@[expose] public section
open Finset
namespace QuantumRelaxation.Cut
variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ## A. Executable search -/

/-- Rational directed flux. -/
def flux (q : ι → ℚ) (r : ι → ι → ℚ) (s : ι → Bool) : ℚ :=
  ∑ i, ∑ j, if s i = s j then 0 else q i * r i j

/-- Candidate scales include every possible active constraint. -/
def scales (q : ι → ℚ) (r : ι → ι → ℚ) (s : ι → Bool) :=
  insert 0 ((univ.image fun i => (∑ j, r i j) / 2) ∪
    (univ : Finset (ι × ι)).image fun p =>
      r p.1 p.2 / (q p.2 * (if s p.1 = s p.2 then 3 else 1)))

/-- Each output (s,a) proposes the interval [2a,4 flux(s)]. -/
def brackets (q : ι → ℚ) (r : ι → ι → ℚ) (ε : ℚ) :=
  (univ : Finset (ι → Bool)).biUnion fun s =>
    ((scales q r s).filter fun a =>
      0 ≤ a ∧ (∀ b : Bool, ∑ i ∈ univ.filter (fun i => s i = b), q i = 1/2) ∧
      (∀ i j, i ≠ j → a * q j * (if s i = s j then 3 else 1) ≤ r i j) ∧
      (∀ i, 2*a ≤ ∑ j, r i j) ∧ 4 * flux q r s - 2*a ≤ ε).image fun a => (s,a)

/-- Rational populations for refuting a larger proposed constant. -/
def trial (q : ι → ℚ) (r : ι → ι → ℚ) (s : ι → Bool) (c : ℚ) (i : ι) :=
  let u := (c - 4 * flux q r s) / (2*c)
  q i * (if s i then 1 + u else 1 - u)

/-! ## B. Soundness -/

variable {q : ι → ℚ} {r : ι → ι → ℚ} {s : ι → Bool} {a ε : ℚ} {m g : ℝ}
local notation "Q" => (fun i => (q i : ℝ))
local notation "R" => (fun i j => (r i j : ℝ))

omit [DecidableEq ι] in
lemma cast_flux (s : ι → Bool) : (flux q r s : ℝ) = crossing Q R s := by
  simp [flux,crossing,apply_ite Rat.cast]

/-- An executable upper certificate for each nontrivial cut, including unbalanced ones. -/
def scores (q : ι → ℚ) (r : ι → ι → ℚ) :=
  let mass := fun (s : ι → Bool) (b : Bool) => ∑ i ∈ univ.filter (fun i => s i = b), q i
  ((univ : Finset (ι → Bool)).filter fun s => 0 < mass s true ∧ 0 < mass s false).image
    fun s => flux q r s / (mass s true * mass s false)

lemma scores_sound [Nontrivial ι] (e : OrthonormalBasis ι ℂ H) (h : Network Q R m g)
    (ha : a ∈ scores q r) : optimum e Q R ≤ (a : ℝ) := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
  obtain ⟨_,hp,ht'⟩ := mem_filter.mp ht
  rw [Rat.cast_div,Rat.cast_mul,cast_flux]
  apply any_cut e h (s := t)
  · simp [side]
  · simp [side]
  · exact_mod_cast hp
  · exact_mod_cast ht'

lemma bounds [Nontrivial ι] (e : OrthonormalBasis ι ℂ H) (h : Network Q R m g)
    (hc : (s,a) ∈ brackets q r ε) :
    Balanced Q s ∧ 2*(a : ℝ) ≤ optimum e Q R ∧
    optimum e Q R ≤ 4*(flux q r s : ℝ) ∧ 4 * flux q r s - 2*a ≤ ε := by
  obtain ⟨t,_,ht⟩ := mem_biUnion.mp hc
  obtain ⟨b,hb,he⟩ := mem_image.mp ht
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  obtain ⟨_,ha,hs,hr,hi,hw⟩ := mem_filter.mp hb
  have hh : Balanced Q t := by
    intro j
    unfold side
    dsimp only
    rw [← Rat.cast_sum,hs j]
    norm_num
  refine ⟨hh,cut_lower (a := (b : ℝ)) e h hh (by exact_mod_cast ha) ?_ ?_,?_,hw⟩
  · intro i j hij
    unfold multiplier
    split <;> rename_i hj <;> have hl := hr i j hij <;> simp [hj] at hl ⊢ <;> exact_mod_cast hl
  · intro i
    unfold outRate
    dsimp only
    exact_mod_cast hi i
  · rw [cast_flux]
    exact cut_upper e h hh

lemma exact_value [Nontrivial ι] (e : OrthonormalBasis ι ℂ H) (h : Network Q R m g)
    (hc : (s,a) ∈ brackets q r 0) : optimum e Q R = 2*(a : ℝ) := by
  obtain ⟨_,hl,hu,hw⟩ := bounds e h hc
  exact le_antisymm (hu.trans (by exact_mod_cast sub_nonpos.mp hw)) hl

omit [DecidableEq ι] in
lemma trial_spec (h : Network Q R m g) (hs : Balanced Q s) {c : ℚ}
    (hc : 4 * flux q r s < c) :
    let p := fun i => (trial q r s c i : ℝ)
    (∀ i, 0 < p i) ∧ ∑ i, p i = 1 ∧ classicalI Q R p < c * classicalD Q p := by
  have hu : 4 * crossing Q R s < (c : ℝ) := by
    rw [← cast_flux]
    exact_mod_cast hc
  simpa [trial,tilt,bias,apply_ite Rat.cast,cast_flux] using cut_witness h hs hu

end QuantumRelaxation.Cut
