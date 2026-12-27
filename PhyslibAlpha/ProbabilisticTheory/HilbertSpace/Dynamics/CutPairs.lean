/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.CutCheck

/-!
# Adaptive rational certificates from both sides of a cut
Use the computed lower endpoint as the rate required of each row.

## i. Overview
The test allows zero slack at the exact coefficient. Testing at upper endpoints
can lose this boundary case. The all-precision criterion is complete for the
pair and out-rate floors, which are sufficient conditions for sharpness.

## ii. Key results
* `pair_interval` certifies a single quantum enclosure.
* `sharp_of_upper` proves equality from a single finite check.
* `all_precisions` characterizes success for every positive tolerance.

## iii. Table of contents
* A. Finite tests
* B. Correctness

## iv. References
Uses the results in CutCheck.
-/

@[expose] public section
open Finset Real Filter Topology ReversibleFlow
namespace QuantumRelaxation.Cut

variable {ι : Type*} [Fintype ι] {q x z : ι → ℝ} {r : ι → ι → ℝ}
  {m g a : ℝ} {s : ι → Bool}

open UniformReset

/-! ## A. Finite tests -/

variable (Q : ι → ℚ) (R : ι → ι → ℚ) (S : ι → Bool)

/-- Check both blocks together at the proposed rate. -/
def checkPairs [DecidableEq ι] (Q : ι → ℚ) (R : ι → ι → ℚ) (S : ι → Bool) (a : ℚ) :=
  decide ((∀ i j, S i = S j → escape R S i = escape R S j) ∧
    (∀ i j k, i ≠ j → i ≠ k → S j = true → S k = false →
      a ≤ (∑ l ∈ side S true, Q l)*(R i j/Q j) + (∑ l ∈ side S false, Q l)*(R i k/Q k)) ∧
    (∀ i, a ≤ ∑ j, R i j))

/-- Test at the lower endpoint returned by the binary solver. -/
def testLower [DecidableEq ι] (Q : ι → ℚ) (R : ι → ι → ℚ) (S : ι → Bool)
    (hu : 0 < (cutData Q R S).1) (hv : 2*(cutData Q R S).1 < 1) {ε : ℚ} (he : 0 < ε) :=
  checkPairs Q R S (cutInterval (cutData Q R S).1 (cutData Q R S).2 ε hu hv he).1

/-! ## B. Correctness -/

variable [DecidableEq ι]

lemma pairs_cast (a : ℚ) :
    let q := fun i => (Q i:ℝ)
    let r := fun i j => (R i j:ℝ)
    checkPairs Q R S a = true ↔
      Lumpable r S ∧ PairFloor q r S (a:ℝ) ∧ ∀ i, (a:ℝ) ≤ outRate r i := by
  have esc (i) : (escape R S i : ℝ) = exitToOther (fun i j => R i j) S i := by
    simp [escape,exitToOther,Rat.cast_sum,apply_ite]
  simp only [checkPairs,decide_eq_true_eq,Lumpable,← esc,PairFloor,blockMass,outRate,
    ← Rat.cast_sum,← Rat.cast_div,← Rat.cast_mul,← Rat.cast_add,Rat.cast_le,Rat.cast_inj]

variable [Nontrivial ι] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (e : OrthonormalBasis ι ℂ H)

lemma pair_interval (h : Network (fun i => Q i) (fun i j => R i j) m g)
    (hu : 0 < (cutData Q R S).1) (hv : 2*(cutData Q R S).1 < 1)
    {ε : ℚ} (he : 0 < ε) (hc : testLower Q R S hu hv he = true) :
    let q := fun i => (Q i:ℝ)
    let r := fun i j => (R i j:ℝ)
    let d := cutData Q R S
    let p := cutInterval d.1 d.2 ε hu hv he
    (p.1:ℝ) ≤ optimum e q r ∧ optimum e q r ≤ (p.2:ℝ) ∧ p.2-p.1 < ε := by
  intro q r d p
  have hp : (0:ℝ) < d.1 := by exact_mod_cast hu
  have hh : (2:ℝ)*d.1 < 1 := by exact_mod_cast hv
  have hs := (cutData_cast Q R S).1.symm
  obtain ⟨hl,hr,hi⟩ := (pairs_cast Q R S p.1).mp hc
  obtain ⟨a,ha,hb,hc',hw,hu'⟩ :=
    cutInterval_spec e h hs (cutData_cast Q R S).2.symm hu hv he
  exact ⟨pair_lower e h hs hp (by linarith) hl hr hi ha.1 hb,hu'.trans hc',hw⟩

lemma lower_limit {a v : ℝ} {u F : ℚ} (hu : 0 < u) (hv : 2*u < 1)
    (h : ∀ ε : ℚ, ∀ he : 0 < ε,
      let p := cutInterval u F ε hu hv he
      (p.1:ℝ) ≤ v ∧ a ≤ (p.2:ℝ) ∧ p.2-p.1 < ε) : a ≤ v := by
  by_contra! hn
  obtain ⟨ε,he,hε⟩ := exists_rat_btwn (sub_pos.mpr hn)
  have hp : 0 < ε := by exact_mod_cast he
  obtain ⟨hl,hr,hw⟩ := h ε hp
  have hw' := Rat.cast_lt (K := ℝ) |>.mpr hw
  rw [Rat.cast_sub] at hw'
  linarith only [hl,hr,hw',hε]

include e in
lemma all_precisions (h : Network (fun i => Q i) (fun i j => R i j) m g)
    (hu : 0 < (cutData Q R S).1) (hv : 2*(cutData Q R S).1 < 1)
    (ha : IsGreatest (cutRates (fun i => Q i) (fun i j => R i j) S (cutData Q R S).1) a) :
    let r := fun i j => (R i j:ℝ)
    (∀ ε : ℚ, ∀ he : 0 < ε, testLower Q R S hu hv he = true) ↔
      Lumpable r S ∧ PairFloor (fun i => Q i) r S a ∧ ∀ i, a ≤ outRate r i := by
  intro r
  let d := cutData Q R S
  have spec (ε : ℚ) (he : 0 < ε) :
      let p := cutInterval d.1 d.2 ε hu hv he
      (p.1:ℝ) ≤ a ∧ a ≤ (p.2:ℝ) ∧ p.2-p.1 < ε := by
    obtain ⟨b,hb,hl,hr,hw,_⟩ := cutInterval_spec e h (cutData_cast Q R S).1.symm
      (cutData_cast Q R S).2.symm hu hv he
    rw [← hb.unique ha]
    exact ⟨hl,hr,hw⟩
  simp only [testLower,pairs_cast]
  constructor
  · intro hc
    refine ⟨(hc 1 one_pos).1,?_,?_⟩
    · intro i j k hij hik hj hk
      exact lower_limit (F := d.2) hu hv fun ε he =>
        ⟨(hc ε he).2.1 i j k hij hik hj hk,(spec ε he).2⟩
    intro i
    exact lower_limit (F := d.2) hu hv fun ε he => ⟨(hc ε he).2.2 i,(spec ε he).2⟩
  rintro ⟨hl,hr,hi⟩ ε he
  exact ⟨hl,fun i j k hij hik hj hk => (spec ε he).1.trans (hr i j k hij hik hj hk),
    fun i => (spec ε he).1.trans (hi i)⟩

/-- Arbitrarily precise successful lower tests force exact quantum sharpness. -/
lemma sharp_of_all_precisions (h : Network (fun i => Q i) (fun i j => R i j) m g)
    (hu : 0 < (cutData Q R S).1) (hv : 2*(cutData Q R S).1 < 1)
    (hc : ∀ ε : ℚ, ∀ he : 0 < ε, testLower Q R S hu hv he = true) :
    let q := fun i => (Q i:ℝ)
    let r := fun i j => (R i j:ℝ)
    IsGreatest (cutRates q r S (cutData Q R S).1) (optimum e q r) := by
  intro q r
  have spec (ε : ℚ) (he : 0 < ε) :=
    cutInterval_spec e h (cutData_cast Q R S).1.symm (cutData_cast Q R S).2.symm hu hv he
  obtain ⟨a,ha,_,_,_,hb⟩ := spec 1 one_pos
  have hl : a ≤ optimum e q r := by
    apply lower_limit (F := (cutData Q R S).2) hu hv
    intro ε he
    obtain ⟨b,hb',_,hr,hw,_⟩ := spec ε he
    rw [← hb'.unique ha]
    exact ⟨(pair_interval Q R S e h hu hv he (hc ε he)).1,hr,hw⟩
  rw [le_antisymm hb hl]
  exact ha

/-- A single success at an upper endpoint settles equality for every precision. -/
lemma sharp_of_upper (h : Network (fun i => Q i) (fun i j => R i j) m g)
    (hu : 0 < (cutData Q R S).1) (hv : 2*(cutData Q R S).1 < 1)
    {ε : ℚ} (he : 0 < ε)
    (hc : checkPairs Q R S
      (cutInterval (cutData Q R S).1 (cutData Q R S).2 ε hu hv he).2 = true) :
    let q := fun i => (Q i:ℝ)
    let r := fun i j => (R i j:ℝ)
    IsGreatest (cutRates q r S (cutData Q R S).1) (optimum e q r) := by
  obtain ⟨a,ha,_,hr,_,_⟩ :=
    cutInterval_spec e h (cutData_cast Q R S).1.symm (cutData_cast Q R S).2.symm hu hv he
  obtain ⟨hl,hp,hi⟩ := (pairs_cast Q R S _).mp hc
  apply sharp_of_all_precisions Q R S e h hu hv
  exact (all_precisions Q R S e h hu hv ha).mpr
    ⟨hl,fun i j k hij hik hj hk => hr.trans (hp i j k hij hik hj hk),fun i => hr.trans (hi i)⟩

end QuantumRelaxation.Cut
