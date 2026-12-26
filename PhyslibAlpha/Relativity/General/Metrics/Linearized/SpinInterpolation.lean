/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Linearized.SpinDecay

/-!
# Interpolation by decaying spin-two fields

Five polarized packets realize arbitrary complex spinor data at the origin.

## i. Overview

The degree-four polarization polynomial is sampled at zero, one, minus one,
two and infinity. An explicit inverse combines the packets while preserving
both vacuum equations and uniform decay.

## ii. Key results

- `spin_interpolation` supplies a globally regular packet superposition
  for any five complex amplitudes at the observation event.

## iii. Table of contents

- A. Closure of the field class
- B. Five polarizations

## iv. References

* Direct derivation using the component conventions in the imported modules.
-/

@[expose] public section

namespace GeneralRelativity.Metrics.Linearized

open scoped SpaceTime

/-!
## A. Closure of the field class
-/

noncomputable section

/-- The spin-two equations and uniform spatial decay on the real slice. -/
structure LocalizedSpin (F : SpinField) : Prop where
  /-- First-order massless field equations. -/
  vacuum : SpinVacuum F
  /-- Bounded amplitudes with a uniform inverse-radius envelope. -/
  decay : SpinDecay F

variable {f g h k : ℂ → ℂ} {u v : ℂ} {F G : SpinField}

private lemma opposite_add (a : OppositePartials f g u v) (b : OppositePartials h k u v) :
    OppositePartials (fun z => f z + h z) (fun z => g z + k z) u v := by
  obtain ⟨r, hr, hr'⟩ := a
  obtain ⟨s, hs, hs'⟩ := b
  refine ⟨r + s, hr.add hs, ?_⟩
  rw [neg_add]
  exact hr'.add hs'

private lemma opposite_mul (c : ℂ) (a : OppositePartials f g u v) :
    OppositePartials (fun z => c * f z) (fun z => c * g z) u v := by
  obtain ⟨r, hr, hr'⟩ := a
  refine ⟨c * r, hr.const_mul c, ?_⟩
  rw [← mul_neg]
  exact hr'.const_mul c

/-- Superposition preserves the bound, with the sum of the two envelope constants. -/
lemma LocalizedSpin.add (a : LocalizedSpin F) (b : LocalizedSpin G) :
    LocalizedSpin (F + G) := by
  constructor
  · intro A B C D hn j
    obtain ⟨ha, hb⟩ := a.vacuum A B C D hn j
    obtain ⟨hc, hd⟩ := b.vacuum A B C D hn j
    exact ⟨opposite_add ha hc, opposite_add hb hd⟩
  · obtain ⟨r, hr, he⟩ := a.decay
    obtain ⟨s, hs, hf⟩ := b.decay
    refine ⟨r + s, add_nonneg hr hs, ?_⟩
    intro t x y z j
    have hu := norm_add_le (spinSlice F t x y z j) (spinSlice G t x y z j)
    refine (mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg _)).trans ?_
    rw [add_mul]
    exact add_le_add (he t x y z j) (hf t x y z j)

/-- Complex scaling includes a duality phase. -/
lemma LocalizedSpin.scale (a : LocalizedSpin F) (c : ℂ) : LocalizedSpin (c • F) := by
  constructor
  · intro A B C D hn j
    obtain ⟨ha, hb⟩ := a.vacuum A B C D hn j
    exact ⟨opposite_mul c ha, opposite_mul c hb⟩
  · obtain ⟨r, hr, he⟩ := a.decay
    refine ⟨‖c‖ * r, by positivity, ?_⟩
    intro t x y z j
    change ‖c * spinSlice F t x y z j‖ * _ ≤ _
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (he t x y z j) (norm_nonneg c)

/-!
## B. Five polarizations
-/

/-- A right inverse for evaluation at the origin of the real slice. -/
def packetInterpolate (w : Fin 5 → ℂ) : SpinField :=
  (w 0 - w 1 / 2 - w 2 + w 3 / 2) • spinPacket 1 0 +
  (w 1 + w 2 / 2 - w 3 / 2) • spinPacket 1 1 +
  (-w 1 / 3 + w 2 / 2 - w 3 / 6) • spinPacket 1 (-1) +
  ((w 3 - w 1) / 6) • spinPacket 1 2 +
  (2 * w 1 - w 2 - 2 * w 3 + w 4) • spinPacket 0 1

/-- Every complex spinor is realized without using spatially constant curvature. -/
lemma spin_interpolation (w : Fin 5 → ℂ) :
    LocalizedSpin (packetInterpolate w) ∧ spinSlice (packetInterpolate w) 0 0 0 0 = w := by
  have h (p q : ℂ) : LocalizedSpin (spinPacket p q) :=
    ⟨spinPacket_vacuum p q, spinPacket_decay p q⟩
  constructor
  · unfold packetInterpolate
    repeat' first | apply LocalizedSpin.add | apply LocalizedSpin.scale | apply h
  · funext j
    have hi : (⟨1, (0 : ℝ)⟩ : ℂ) = 1 := rfl
    have ho : (⟨0, (0 : ℝ)⟩ : ℂ) = 0 := rfl
    simp only [spinSlice, add_zero, sub_zero, neg_zero, hi, ho]
    have he (p q : ℂ) : spinPacket p q 1 0 0 1 j = p ^ (4 - j.val) * q ^ j.val := by
      simp [spinPacket]
    simp only [packetInterpolate, Pi.add_apply, Pi.smul_apply, smul_eq_mul, he]
    fin_cases j <;> norm_num <;> ring

end

end GeneralRelativity.Metrics.Linearized
