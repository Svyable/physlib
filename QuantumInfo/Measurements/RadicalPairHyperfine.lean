/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Tactic.FieldSimp
public import QuantumInfo.Measurements.RadicalPairKinetics

/-!
# Hyperfine shifts and cancellation in a two-state radical pair

A static spin-half nucleus can erase the response at a nonzero splitting.

## i. Overview

Use the secular longitudinal interaction on the first electron. In each
nuclear sector the electronic frequency difference is shifted by the coupling
times the fixed nuclear projection. The initial nuclear ensemble is unpolarized.
The two sectors evolve independently at their shifted splittings. This
approximation omits nuclear flips, transverse terms and the other two triplets.
A binary measurement of the product gives the final trigger probability.

## ii. Key results

- `Rates.averaged_limit` relates sector dynamics to the measured yield.
- `Rates.triplet_lt` gives strict suppression by dephasing in a single active sector.
- `Rates.difference` factors the signed response relative to zero applied splitting.
- `Rates.blind_iff` characterizes indistinguishable on and off conditions.

## iii. Table of contents

- A. Nuclear spin sectors
- B. Hyperfine cancellation

## iv. References

The sector model specializes the equations of `QuantumInfo.Measurements.RadicalPairKinetics`.
For context on the distinction between high and low fields see Lewis et al.,
"On the low magnetic field effect in radical pair reactions" (2018).
-/

@[expose] public section
noncomputable section

namespace GuessTrial.RadicalPair.Rates

open Filter

/-! ## A. Nuclear spin sectors -/

variable (r : Rates)

/-- In the secular interaction `A S₁z I_z` each fixed nuclear projection
shifts the electron frequency difference. The two projections are ±1/2. -/
def splitting (x A : ℝ) (up : Bool) : ℝ := x + A * (if up then 1 / 2 else -(1 / 2))

/-- An unpolarized nucleus is sampled once per pair and remains fixed during
mixing. Each sector has its own evolution and product flux. -/
def averaged (x A : ℝ) : Prob :=
  Receptor.mix ⟨1 / 2, by constructor <;> norm_num⟩
    (r.triplet (splitting x A true)) (r.triplet (splitting x A false))

lemma averaged_eq (x h : ℝ) :
    (r.averaged x (2 * h) : ℝ) =
      ((r.triplet (x + h) : ℝ) + (r.triplet (x - h) : ℝ)) / 2 := by
  simp only [averaged, Receptor.mix, splitting, Bool.false_eq_true, ↓reduceIte]
  rw [show 2 * h * (1 / 2) = h by ring, show x + 2 * h * -(1 / 2) = x - h by ring]
  ring

/-- The mixture is the limiting product of two time-resolved trajectories. -/
lemma averaged_limit {x A : ℝ} {a b y p : Bool → ℝ → ℝ}
    (he : ∀ j, r.Evolution (splitting x A j) (a j) (b j) (y j) (p j)) :
    Tendsto (fun u ↦ (p true u + p false u) / 2) atTop (nhds (r.averaged x A : ℝ)) := by
  have h := ((yield_limit (he true)).add (yield_limit (he false))).div_const 2
  convert h using 2
  simp only [averaged, Receptor.mix]
  ring

/-- Increasing pure dephasing suppresses each nonzero-splitting yield strictly. -/
lemma triplet_lt {q : Rates} (hs : r.s = q.s) (ht : r.t = q.t) (hg : r.γ < q.γ)
    {w : ℝ} (hw : w ≠ 0) : (q.triplet w : ℝ) < (r.triplet w : ℝ) := by
  have hd : r.damping < q.damping := by
    unfold damping
    rw [hs, ht]
    exact add_lt_add_right hg _
  have hc : r.scale w < q.scale w := by
    unfold scale
    rw [hs, ht]
    exact add_lt_add_left (mul_lt_mul_of_pos_left hd
      (mul_pos (mul_pos (by norm_num) q.hs) q.ht)) _
  change q.t * w ^ 2 / q.scale w < r.t * w ^ 2 / r.scale w
  rw [ht, div_lt_div_iff₀ (q.scale_pos w) (r.scale_pos w)]
  exact mul_lt_mul_of_pos_left hc (mul_pos q.ht (sq_pos_of_ne_zero hw))

/-! ## B. Hyperfine cancellation -/

/-- The measured binary response includes an imperfect readout of the products. -/
def readout (dark bright : Prob) (x A : ℝ) : Prob :=
  Receptor.mix (r.averaged x A) dark bright

/-- Switching off the hyperfine interaction, additional dephasing and rate
asymmetry recovers the calibrated sensor of the coherent model. -/
lemma recover (s : Sensor) (g B : ℝ) :
    (Rates.mk s.pair.rate s.pair.rate 0 s.pair.positive s.pair.positive le_rfl).readout
      s.dark s.bright (g * B) 0 = s.response g B := by
  unfold readout Sensor.response
  congr 1
  apply Subtype.ext
  simp only [averaged, Receptor.mix, splitting, zero_mul, add_zero, coherent]
  ring

/-- Exact change in the average yield. The signed factor in the numerator
can vanish even for nonzero field and nonzero readout contrast. -/
lemma difference (x h : ℝ) :
    (r.averaged x (2 * h) : ℝ) - (r.averaged 0 (2 * h) : ℝ) =
      r.t * r.scale 0 * x ^ 2 * (r.scale x - 3 * (r.s + r.t) * h ^ 2) /
        (r.scale h * r.scale (x + h) * r.scale (x - h)) := by
  have he : r.triplet (-h) = r.triplet h := by
    apply Subtype.ext
    simp only [triplet, scale, neg_sq]
  rw [averaged_eq, averaged_eq, zero_add, zero_sub, he]
  simp only [triplet]
  have ha := r.scale_pos h
  have hb := r.scale_pos (x + h)
  have hc := r.scale_pos (x - h)
  field_simp
  unfold scale
  ring

lemma readout_sub (dark bright : Prob) (x A : ℝ) :
    (r.readout dark bright x A : ℝ) - (r.readout dark bright 0 A : ℝ) =
      ((bright : ℝ) - (dark : ℝ)) * ((r.averaged x A : ℝ) - (r.averaged 0 A : ℝ)) := by
  simp only [readout, Receptor.mix]
  ring

/-- Exactly three ways to lose all on/off discrimination. The readout is
flat, the applied splitting is zero, or the two nuclear sectors cancel. -/
lemma blind_iff (dark bright : Prob) (x h : ℝ) :
    r.readout dark bright x (2 * h) = r.readout dark bright 0 (2 * h) ↔
      bright = dark ∨ x = 0 ∨ r.scale x = 3 * (r.s + r.t) * h ^ 2 := by
  rw [Subtype.ext_iff, ← sub_eq_zero, r.readout_sub, r.difference]
  have hd := mul_pos (mul_pos (r.scale_pos h) (r.scale_pos (x + h))) (r.scale_pos (x - h))
  simp only [mul_eq_zero, div_eq_zero_iff, sub_eq_zero, hd.ne', r.ht.ne',
    (r.scale_pos 0).ne', false_or, or_false, sq_eq_zero_iff, Subtype.ext_iff]

end GuessTrial.RadicalPair.Rates

end
