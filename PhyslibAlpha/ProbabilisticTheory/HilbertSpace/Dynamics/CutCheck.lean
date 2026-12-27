/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.CutSharpness

/-!
# Rational lower certificates for quantum cut optima
Check the mixing conditions once, then refine to any rational precision.

## i. Overview
Twice the speed dominates every biased contact rate after scaling.
The check uses just the rational network and the proposed cut.

## ii. Key results
* `checkCut_spec` proves exactness and two-sided enclosure for every tolerance.

## iii. Table of contents
* A. Finite tests
* B. Correctness

## iv. References
Uses the results in CutSharpness.
-/

@[expose] public section
open Finset Real Filter Topology ReversibleFlow
namespace QuantumRelaxation.Cut

variable {ι : Type*} [Fintype ι] {q x z : ι → ℝ} {r : ι → ι → ℝ}
  {m g a : ℝ} {s : ι → Bool}

open UniformReset

/-! ## A. Finite tests -/

variable (Q : ι → ℚ) (R : ι → ι → ℚ) (S : ι → Bool)

/-- Rational rate of crossing from one site. -/
def escape (R : ι → ι → ℚ) (S : ι → Bool) (i : ι) : ℚ := ∑ j, if S i = S j then 0 else R i j

/-- Twice the speed of the projected chain. -/
def ceilingRate (Q : ι → ℚ) (R : ι → ι → ℚ) (S : ι → Bool) : ℚ :=
  let d := cutData Q R S
  d.2 / (d.1*(1-d.1))

/-- A sufficient test. Rejection does not imply a strict gap. -/
def checkCut [DecidableEq ι] (Q : ι → ℚ) (R : ι → ι → ℚ) (S : ι → Bool) : Bool :=
  let a := ceilingRate Q R S
  decide ((∀ i j, S i = S j → escape R S i = escape R S j) ∧
    (∀ i j, i ≠ j → S i = S j → a*Q j / (∑ k ∈ side S (S i), Q k) ≤ R i j) ∧
    (∀ i, a ≤ ∑ j, R i j))

/-! ## B. Correctness -/

lemma ceiling_cast :
    (ceilingRate Q R S : ℝ) =
      speed (fun i => Q i) (fun i j => R i j) S (cutData Q R S).1 * 2 := by
  unfold ceilingRate speed
  simp only [Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,(cutData_cast Q R S).2]
  rw [mul_assoc (2:ℝ),div_mul_eq_mul_div,mul_comm _ (2:ℝ),
    mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

lemma check_cast [DecidableEq ι] (hc : checkCut Q R S = true) :
    let q := fun i => (Q i:ℝ)
    let r := fun i j => (R i j:ℝ)
    let a := (ceilingRate Q R S:ℝ)
    Lumpable r S ∧ InternalFloor q r S a ∧ ∀ i, a ≤ outRate r i := by
  simp only [checkCut,decide_eq_true_eq] at hc
  refine ⟨fun i j he => ?_,fun i j hij he => ?_,fun i => ?_⟩
  · have ht := congrArg (fun v : ℚ => (v:ℝ)) (hc.1 i j he)
    simpa [escape,exitToOther,Rat.cast_sum,apply_ite] using ht
  · unfold blockMass
    simpa only [Rat.cast_div,Rat.cast_mul,Rat.cast_sum] using
      (Rat.cast_le (K := ℝ)).mpr (hc.2.1 i j hij he)
  unfold outRate
  simpa only [Rat.cast_sum] using (Rat.cast_le (K := ℝ)).mpr (hc.2.2 i)

lemma checkCut_spec [DecidableEq ι] [Nontrivial ι] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (e : OrthonormalBasis ι ℂ H)
    (h : Network (fun i => Q i) (fun i j => R i j) m g)
    (hu : 0 < (cutData Q R S).1) (hv : 2*(cutData Q R S).1 < 1)
    (hc : checkCut Q R S = true) {ε : ℚ} (he : 0 < ε) :
    let q := fun i => (Q i:ℝ)
    let r := fun i j => (R i j:ℝ)
    let d := cutData Q R S
    let p := cutInterval d.1 d.2 ε hu hv he
    IsGreatest (cutRates q r S d.1) (optimum e q r) ∧
      (p.1:ℝ) ≤ optimum e q r ∧ optimum e q r ≤ (p.2:ℝ) ∧ p.2-p.1 < ε := by
  intro q r d p
  have hp : (0:ℝ) < d.1 := by exact_mod_cast hu
  have hh : (2:ℝ)*d.1 < 1 := by exact_mod_cast hv
  have hv' : (d.1:ℝ) < 1/2 := by linarith
  have hs := (cutData_cast Q R S).1.symm
  obtain ⟨t,y,hy,_,ht⟩ := biased_contact hp hv'
  obtain ⟨hl,hr,hi⟩ := check_cast Q R S hc
  have hb : speed q r S d.1 * t ≤ ceilingRate Q R S := by
    rw [ceiling_cast]
    exact mul_le_mul_of_nonneg_left ht.le
      (div_nonneg (crossing_nonneg h S) (mul_nonneg (by positivity) (by linarith)))
  have hr' : InternalFloor q r S (speed q r S d.1 * t) := by
    intro i j hij hsi
    exact le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hb (h.positive j).le)
      (block_positive h hs hp (by linarith) _).le) (hr i j hij hsi)
  have hg := cut_greatest h hs hp hv' hy ht
  have eq := (exact_iff_lumpable e h hs hp hv' hy ht hr' (fun i => hb.trans (hi i))).mpr hl
  obtain ⟨a,ha,hb',hc',hw,_⟩ :=
    cutInterval_spec e h hs (cutData_cast Q R S).2.symm hu hv he
  rw [eq,← ha.unique hg]
  exact ⟨ha,hb',hc',hw⟩

end QuantumRelaxation.Cut
