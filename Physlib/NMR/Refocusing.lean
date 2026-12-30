/-
Copyright (c) 2026 Svyable. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic

/-!
# Ideal pulse refocusing
A signed time coordinate describes the phase between hard pulses.

## i. Overview
Use dimensionless time and divide phase by the constant offset. In the local
slope frame each free segment adds its duration and a pulse reverses the frame.
The integral of squared time gives the geometric factor for free diffusion.

## ii. Key results
`segment_integral` evaluates one leg and `echo_condition` characterizes refocusing.

## iii. Table of contents
* A. Free evolution and reflection

## iv. References
The companion FormalChem SpinEcho module gives the equal-spacing convention.

## A. Free evolution and reflection
-/

@[expose] public section
namespace NMR.Refocusing

/-- Local signed time immediately after a pulse. -/
def reflect (q d : ℝ) : ℝ := -(q + d)

/-- In the local slope frame the last free segment cancels every static offset
precisely when its length is the negative incoming coordinate. -/
lemma echo_condition (q d : ℝ) :
    (∀ ω : ℝ, ω * (q + d) = 0) ↔ d = -q := by
  constructor
  · intro h
    linarith [h 1]
  · intro h ω
    rw [h, add_neg_cancel, mul_zero]

/-- Exact integrated square used by the arbitrary timing recurrence. -/
lemma segment_integral (q d : ℝ) :
    (∫ t in (0 : ℝ)..d, (q + t)^2) = d^3/12 + d*(q + d/2)^2 := by
  rw [intervalIntegral.integral_comp_add_left (fun x : ℝ => x^2) q,
    integral_pow]
  ring

/-- Reflection preserves the squared phase and reverses the slope frame. -/
lemma reflected_square (q d : ℝ) : reflect q d ^ 2 = (q+d)^2 := by
  unfold reflect
  ring

/-- A displaced pulse changes the terminal coordinate by twice its displacement
when the time of the next observation is held fixed. -/
lemma pulse_displacement (q d e δ : ℝ) :
    reflect q (d+δ) + (e-δ) - (reflect q d + e) = -2*δ := by
  unfold reflect
  ring

end NMR.Refocusing
