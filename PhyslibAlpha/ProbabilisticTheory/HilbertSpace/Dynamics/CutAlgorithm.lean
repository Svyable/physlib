/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.BiasedCut

/-!
# Certified rational cut intervals
An executable approximation to the best two-level upper test.

## i. Overview
Only two rational statistics of the network enter the calculation.
The factor in front of the binary rate determines the required inner accuracy.

## ii. Key results
* `cutInterval_spec` encloses the optimal cut value and bounds the full rate above.

## iii. Table of contents
* A. Rational statistics
* B. Network guarantee

## iv. References
Uses the exact two-level variational reduction in BiasedCut.
-/

@[expose] public section
open Finset
namespace QuantumRelaxation.Cut
open UniformReset

/-! ## A. Rational statistics -/

variable {ι H : Type*} [Fintype ι]

/-- Compute the true-side mass and the flow across the cut in both directions. -/
def cutData (q : ι → ℚ) (r : ι → ι → ℚ) (s : ι → Bool) : ℚ × ℚ :=
  (∑ i ∈ side s true, q i, ∑ i, ∑ j, if s i = s j then 0 else q i * r i j)

/-- Compute a rate interval from the light mass u and the bidirectional flow F. -/
def cutInterval (u F ε : ℚ) (hu : 0 < u) (hv : 2*u < 1) (he : 0 < ε) : ℚ × ℚ :=
  let k := |F|/(2*u*(1-u))
  have hk : 0 ≤ k := div_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (by linarith))
  let p := solveReset (biased_searchable hu hv)
    (div_pos he (show 0 < k+1 by linarith))
  (k*p.1,k*p.2)

lemma cutData_cast (q : ι → ℚ) (r : ι → ι → ℚ) (s : ι → Bool) :
    ((cutData q r s).1:ℝ) = ∑ i ∈ side s true, (q i:ℝ) ∧
    ((cutData q r s).2:ℝ) = crossing (fun i => q i) (fun i j => r i j) s := by
  simp [cutData,crossing,Rat.cast_sum,apply_ite]

/-! ## B. Network guarantee -/

variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {q : ι → ℝ} {r : ι → ι → ℝ} {m g : ℝ} {s : ι → Bool} {u F ε : ℚ}

lemma scaled_interval (hu : 0 < u) (hv : 2*u < 1) (he : 0 < ε) (hf : 0 ≤ F)
    {t x : ℝ} (h : Contact u t x) :
    let p := cutInterval u F ε hu hv he
    let v := (F:ℝ)/(2*u*(1-u))
    (p.1:ℝ) ≤ v*t ∧ v*t ≤ (p.2:ℝ) ∧ p.2-p.1 < ε := by
  let k := |F|/(2*u*(1-u))
  have hk : 0 ≤ k := div_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (by linarith))
  have hp : 0 < k+1 := by linarith
  let z := solveReset (biased_searchable hu hv) (div_pos he hp)
  obtain ⟨hl,hr,hw⟩ := solveReset_spec (biased_searchable hu hv) (div_pos he hp) h
  have hv' : (k:ℝ) = (F:ℝ)/(2*u*(1-u)) := by
    unfold k
    rw [abs_of_nonneg hf]
    push_cast
    rfl
  have hn : 0 ≤ (k:ℝ) := by exact_mod_cast hk
  change ((k*z.1:ℚ):ℝ) ≤ _ ∧ _ ≤ ((k*z.2:ℚ):ℝ) ∧ k*z.2-k*z.1 < ε
  rw [Rat.cast_mul,Rat.cast_mul,← hv',← mul_sub]
  refine ⟨mul_le_mul_of_nonneg_left hl hn,mul_le_mul_of_nonneg_left hr hn,?_⟩
  have ha : z.1 ≤ z.2 := Rat.cast_le.mp (hl.trans hr)
  have hb := (lt_div_iff₀ hp).mp hw
  change (z.2-z.1)*(k+1) < ε at hb
  linarith only [ha,hb]

/-- The lower endpoint applies to the restricted optimum. Only the upper
endpoint transfers to the quantum optimum for a general reversible network. -/
lemma cutInterval_spec [Nontrivial ι] (e : OrthonormalBasis ι ℂ H)
    (h : Network q r m g) (hs : ∑ i ∈ side s true, q i = (u:ℝ))
    (hf : crossing q r s = (F:ℝ)) (hu : 0 < u) (hv : 2*u < 1) (he : 0 < ε) :
    let p := cutInterval u F ε hu hv he
    ∃ a, IsGreatest (cutRates q r s u) a ∧ (p.1:ℝ) ≤ a ∧ a ≤ (p.2:ℝ) ∧
      p.2-p.1 < ε ∧ optimum e q r ≤ a := by
  have hp : (0:ℝ) < u := by exact_mod_cast hu
  have hh : (2:ℝ)*u < 1 := by exact_mod_cast hv
  have hl : (u:ℝ) < 1/2 := by linarith
  have hn : (0:ℝ) ≤ F := (crossing_nonneg h s).trans_eq hf
  obtain ⟨t,x,hc,_,ht⟩ := biased_contact hp hl
  obtain ⟨ha,hb,hw⟩ := scaled_interval hu hv he (F := F) (by exact_mod_cast hn) hc
  rw [← hf] at ha hb
  exact ⟨_,cut_greatest h hs hp hl hc ht,ha,hb,hw,quantum_cut_bound e h hs hp hl hc ht⟩

end QuantumRelaxation.Cut
