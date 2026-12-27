/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.ResetPrecision

/-!
# Rational logarithm bounds for entropy tests
Finite sums bound positive logarithms with vanishing error.

## i. Overview
For a ratio above one the Cayley transform lies between zero and one.
The odd power series then supplies a rational lower bound and a geometric tail.

## ii. Key results
* `log_bounds` encloses the real logarithm at every truncation.
* `log_limits` proves convergence of both endpoints.

## iii. Table of contents
* A. Rational truncation
* B. Convergence

## iv. References
Uses the log series estimates from Mathlib.Analysis.SpecialFunctions.Log.Deriv.
-/

@[expose] public section
open Finset Real Filter Topology
namespace QuantumRelaxation.UniformReset

/-! ## A. Rational truncation -/

/-- Cayley transform of a positive ratio. -/
def cayley (q : ℚ) := (q-1)/(q+1)

/-- Twice the first n odd terms of the inverse hyperbolic tangent. -/
def logLo (q : ℚ) (n : ℕ) :=
  2 * ∑ i ∈ range n, cayley q ^ (2*i+1) / (2*(i:ℚ)+1)

/-- Truncation with a geometric bound on the omitted tail. -/
def logHi (q : ℚ) (n : ℕ) :=
  logLo q n + 2 * cayley q ^ (2*n+1) / (1-cayley q ^ 2)

variable {q : ℚ}

lemma cayley_mem (h : 1 ≤ q) : 0 ≤ (cayley q : ℝ) ∧ (cayley q : ℝ) < 1 := by
  have hp : 0 < q+1 := by linarith
  have hl := div_nonneg (sub_nonneg.mpr h) hp.le
  have hu : cayley q < 1 := (div_lt_one hp).mpr (by linarith)
  exact ⟨by unfold cayley; exact_mod_cast hl,by exact_mod_cast hu⟩

lemma log_bounds (h : 1 ≤ q) (n : ℕ) :
    0 ≤ (logLo q n : ℝ) ∧ (logLo q n : ℝ) ≤ log q ∧ log q ≤ (logHi q n : ℝ) := by
  obtain ⟨hl,hu⟩ := cayley_mem h
  have he : (1+(cayley q:ℝ))/(1-cayley q) = q := by
    rw [div_eq_iff (sub_pos.mpr hu).ne']
    have hp : (1:ℝ) ≤ q := by exact_mod_cast h
    unfold cayley
    push_cast
    have hx : 0 < (q:ℝ)+1 := by linarith
    field_simp
    ring
  have ha := sum_range_le_log_div hl hu n
  have hb := log_div_le_sum_range_add hl hu n
  rw [he] at ha hb
  unfold logHi logLo
  push_cast
  refine ⟨mul_nonneg (by norm_num) (sum_nonneg fun i _ => by positivity),?_,?_⟩
  · linarith only [ha]
  rw [mul_div_assoc]
  linarith only [hb]

/-! ## B. Convergence -/

lemma log_limits (h : 1 ≤ q) :
    Tendsto (fun n => (logLo q n : ℝ)) atTop (𝓝 (log q)) ∧
    Tendsto (fun n => (logHi q n : ℝ)) atTop (𝓝 (log q)) := by
  obtain ⟨hl,hu⟩ := cayley_mem h
  have ht : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2*n+1; omega) tendsto_id
  have hd : Tendsto (fun n => (logHi q n : ℝ) - logLo q n) atTop (𝓝 0) := by
    have hv := (((tendsto_pow_atTop_nhds_zero_of_lt_one hl hu).comp ht).const_mul
      (2:ℝ)).div_const (1-(cayley q:ℝ)^2)
    simpa [Function.comp_def,logHi] using hv
  have hs : Tendsto (fun n => (logLo q n : ℝ)) atTop (𝓝 (log q)) := by
    have hf := (tendsto_const_nhds (x := log (q:ℝ))).sub hd
    rw [sub_zero] at hf
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hf tendsto_const_nhds
      (fun n => by dsimp; linarith only [(log_bounds h n).2.2])
      (fun n => (log_bounds h n).2.1)
  exact ⟨hs,by simpa using hd.add hs⟩

end QuantumRelaxation.UniformReset
