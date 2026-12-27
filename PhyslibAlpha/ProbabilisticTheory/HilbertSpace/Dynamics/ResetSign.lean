/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.ResetLog

/-!
# Rational signs of reset variations
Two increasing polynomials enclose the entropy-weighted marginal.

## i. Overview
The quotient in the trial rate disappears after multiplying by entropy.
Separate the positive and negative terms before bounding the logarithms.

## ii. Key results
* `probe_bounds` proves soundness at every precision.
* `probe_limits` gives convergence without requiring an equality test.

## iii. Table of contents
* A. Algebra
* B. Enclosures

## iv. References
Uses the stationary marginal of ResetContact.
-/

@[expose] public section
open Real Filter Topology
namespace QuantumRelaxation.UniformReset

/-! ## A. Algebra -/

/-- Evaluate the two positive parts with a chosen logarithm approximation. -/
def parts (u y : ℚ) (f : ℚ → ℕ → ℚ) (n : ℕ) : ℚ × ℚ :=
  let A := f (y/u) n
  let B := f ((1-u)/(1-y)) n
  let k := (1-u)/(1-y)-u/y
  (A*(k*y+u*(A+B)), B*(k*(1-y)+(1-u)*(A+B)))

/-- Lower and upper bounds on the entropy-weighted marginal. -/
def probe (u y : ℚ) (n : ℕ) : ℚ × ℚ :=
  let l := parts u y logLo n
  let h := parts u y logHi n
  (l.1-h.2,h.1-l.2)

/-- Multiplying by positive entropy preserves the sign at a nonuniform trial. -/
noncomputable def weighted (u y : ℝ) :=
  marginal u (trialRate u y) y * binaryEntropy u y

lemma weighted_eq {u y : ℝ} (hu : 0 < u) (hy : u < y) (hz : y < 1) :
    let A := log (y/u)
    let B := log ((1-u)/(1-y))
    let k := (1-u)/(1-y)-u/y
    weighted u y = A*(k*y+u*(A+B)) - B*(k*(1-y)+(1-u)*(A+B)) := by
  have h : trialRate u y * binaryEntropy u y = binarySlack u 0 y :=
    div_mul_cancel₀ _ (binaryEntropy_pos hu hy hz).ne'
  have hr : log ((1-y)/(1-u)) = -log ((1-u)/(1-y)) := by
    rw [← log_inv,inv_div]
  dsimp only [weighted,marginal,slope,binaryEntropy,binarySlack,term] at *
  rw [hr] at h ⊢
  linear_combination -(log (y/u)+log ((1-u)/(1-y))) * h

/-! ## B. Enclosures -/

variable {u y : ℚ}

lemma probe_bounds (hu : 0 < u) (hy : u < y) (hz : y < 1) (n : ℕ) :
    ((probe u y n).1 : ℝ) ≤ weighted u y ∧ weighted u y ≤ ((probe u y n).2 : ℝ) := by
  have hp := hu.trans hy
  have hw := sub_pos.mpr hz
  obtain ⟨a,b,c⟩ := log_bounds ((one_lt_div hu).mpr hy).le n
  obtain ⟨d,e,f⟩ := log_bounds ((one_lt_div hw).mpr (show 1-y < 1-u by linarith)).le n
  have hk : 0 ≤ (1-u)/(1-y)-u/y :=
    sub_nonneg.mpr (((div_lt_one hp).mpr hy).le.trans
      ((one_lt_div hw).mpr (by linarith)).le)
  have h₁ : (0:ℝ) < u := by exact_mod_cast hu
  have h₂ : (u:ℝ) < y := by exact_mod_cast hy
  have h₃ : (y:ℝ) < 1 := by exact_mod_cast hz
  have h₄ : (0:ℝ) ≤ (((1-u)/(1-y)-u/y : ℚ) : ℝ) := by exact_mod_cast hk
  have h₅ := h₁.trans h₂
  have h₆ := sub_pos.mpr h₃
  have h₇ := sub_pos.mpr (h₂.trans h₃)
  rw [weighted_eq h₁ h₂ h₃]
  dsimp only [probe,parts]
  push_cast at b c e f h₄ ⊢
  have ha := a.trans b
  have hb := d.trans e
  have ha' := ha.trans c
  have hb' := hb.trans f
  constructor
  · apply sub_le_sub
    · gcongr
    · gcongr
  · apply sub_le_sub
    · gcongr
    · gcongr

lemma probe_limits (hu : 0 < u) (hy : u < y) (hz : y < 1) :
    Tendsto (fun n => ((probe u y n).1 : ℝ)) atTop (𝓝 (weighted u y)) ∧
    Tendsto (fun n => ((probe u y n).2 : ℝ)) atTop (𝓝 (weighted u y)) := by
  obtain ⟨a,b⟩ := log_limits ((one_lt_div hu).mpr hy).le
  obtain ⟨c,d⟩ := log_limits ((one_lt_div (sub_pos.mpr hz)).mpr
    (show 1-y < 1-u by linarith)).le
  rw [weighted_eq (u := (u:ℝ)) (y := (y:ℝ)) (by exact_mod_cast hu) (by exact_mod_cast hy) (by exact_mod_cast hz)]
  dsimp only [probe,parts]
  push_cast at a b c d ⊢
  have h (p q : ℝ) {f g : ℕ → ℝ} {A B : ℝ} (hf : Tendsto f atTop (𝓝 A))
      (hg : Tendsto g atTop (𝓝 B)) :
      Tendsto (fun i => f i*(p+q*(f i+g i))) atTop (𝓝 (A*(p+q*(A+B)))) :=
    hf.mul (((hf.add hg).const_mul q).const_add p)
  have k (p q : ℝ) {f g : ℕ → ℝ} {A B : ℝ} (hf : Tendsto f atTop (𝓝 A))
      (hg : Tendsto g atTop (𝓝 B)) :
      Tendsto (fun i => g i*(p+q*(f i+g i))) atTop (𝓝 (B*(p+q*(A+B)))) :=
    hg.mul (((hf.add hg).const_mul q).const_add p)
  exact ⟨(h _ _ a c).sub (k _ _ b d),(h _ _ b d).sub (k _ _ a c)⟩

end QuantumRelaxation.UniformReset
