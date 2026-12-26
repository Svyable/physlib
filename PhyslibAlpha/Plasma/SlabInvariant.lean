/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.SecondAction
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Second-order magnetic moment in a slab

An explicit second correction and inverse-square stability for a nonuniform field.

## i. Overview

Take a vertical field with reciprocal frequency f depending on the slow first
coordinate alone. The second component of velocity differentiates to minus the
first component divided by f. This yields a particularly simple primitive at
each order, with coefficients obtained by repeatedly applying f times the
spatial derivative. The axial speed is unrestricted.

The only inputs to the time estimate beyond the trajectory and regularity are
a speed cap and three scalar profile bounds. There is no gyroaverage hypothesis.

## ii. Key results

- `slab_deriv` leaves only the spatial derivative of the second coefficient.
- `slab_stability` controls the magnetic moment up to time S divided by ε squared.

## iii. Table of contents

- A. The two corrections
- B. Long-time stability

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics.
  [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public noncomputable section

namespace Plasma.Gyro

open Matrix Set

/-!

## A. The two corrections

-/

/-- Apply the reciprocal-frequency weighted spatial derivative to a scalar. -/
def slabStep (f g : ℝ → ℝ) (y : ℝ) := f y * deriv g y

/-- A vertical field sampled at the slow first coordinate. -/
abbrev Slab (f : ℝ → ℝ) (ε : ℝ) (x v : ℝ → Vec) :=
  Motion (fun _ => ![0, 0, 1]) (fun z => f (ε * z 0)) x v

/-- Transverse kinetic energy per unit mass. -/
def perpendicularEnergy (w : Vec) := (w ⬝ᵥ w - w 2 ^ 2) / 2

variable {f : ℝ → ℝ} {ε : ℝ} {x v : ℝ → Vec}

/-- The free axial motion removes the parallel kinetic energy from the budget. -/
lemma slab_moment (h : Slab f ε x v) (t : ℝ) :
    moment (fun _ => ![0, 0, 1]) (fun z => f (ε * z 0)) (x t) (v t) =
      perpendicularEnergy (v 0) * f (ε * x t 0) := by
  have hz (s : ℝ) : HasDerivAt (fun r => v r 2) 0 s := by
    refine ((hasDerivAt_pi.mp (h.velocity s)) 2).congr_deriv ?_
    simp [cross_apply]
  have he := is_const_of_deriv_eq_zero (f := fun s => v s 2)
    (fun s => (hz s).differentiableAt) (fun s => (hz s).deriv) t 0
  rw [moment, h.energy_eq t, perpendicularEnergy]
  have hu : v t ⬝ᵥ ![(0 : ℝ), 0, 1] = v t 2 := by rw [vec3_dotProduct]; simp
  rw [hu, he]
  ring

/-- The signed action with its explicit two corrections has a cubic rate. -/
lemma slab_deriv (h : Slab f ε x v) (hf : Differentiable ℝ f)
    (ha : Differentiable ℝ (slabStep f f))
    (hb : Differentiable ℝ (slabStep f (slabStep f f))) (E t : ℝ) :
    HasDerivAt (fun s => E * f (ε * x s 0) - ε * (-(E * slabStep f f (ε * x s 0) * v s 1)) +
      ε ^ 2 * (E * slabStep f (slabStep f f) (ε * x s 0) * (v s 1 * v s 1) / 2))
      (ε ^ 3 * (E * deriv (slabStep f (slabStep f f)) (ε * x t 0) * v t 0 *
        (v t 1 * v t 1) / 2)) t := by
  have hy := ((hasDerivAt_pi.mp (h.position t)) 0).const_mul ε
  have hw : HasDerivAt (fun s => v s 1) ((f (ε * x t 0))⁻¹ * (-v t 0)) t := by
    refine ((hasDerivAt_pi.mp (h.velocity t)) 1).congr_deriv ?_
    simp [cross_apply]
  have hd := (hf _).hasDerivAt.comp t hy
  have h₁ := (ha _).hasDerivAt.comp t hy
  have h₂ := (hb _).hasDerivAt.comp t hy
  have hq := (((h₁.const_mul E).mul hw).neg).const_mul ε
  have hp := ((((h₂.const_mul E).mul (hw.mul hw)).div_const 2).const_mul (ε ^ 2))
  refine (((hd.const_mul E).sub hq).add hp).congr_deriv ?_
  have hn : f (ε * x t 0) ≠ 0 := h.nz t
  simp only [Function.comp_apply, Pi.mul_apply, slabStep]
  field_simp
  ring

/-!

## B. Long-time stability

-/

/-- Uniform bounds on the two spatial coefficients and the derivative of the
second suffice for stability, with no restriction to a compact spatial set. -/
lemma slab_stability (h : Slab f ε x v) (hf : Differentiable ℝ f)
    (ha : Differentiable ℝ (slabStep f f)) (hb : Differentiable ℝ (slabStep f (slabStep f f)))
    {A B C V T S : ℝ} (hA : ∀ y, |slabStep f f y| ≤ A)
    (hB : ∀ y, |slabStep f (slabStep f f) y| ≤ B)
    (hC : ∀ y, |deriv (slabStep f (slabStep f f)) y| ≤ C)
    (hV : 0 ≤ V) (hv : v 0 ⬝ᵥ v 0 ≤ V ^ 2) (hε : 0 < ε) (hs : ε ^ 2 * T ≤ S)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let E := |perpendicularEnergy (v 0)|
    |moment (fun _ => ![0, 0, 1]) (fun z => f (ε * z 0)) (x t) (v t) -
      moment (fun _ => ![0, 0, 1]) (fun z => f (ε * z 0)) (x 0) (v 0)| ≤
      ε * (2 * (E * A * V) + E * C * V * (V * V) / 2 * S) +
        2 * ε ^ 2 * (E * B * (V * V) / 2) := by
  let E := perpendicularEnergy (v 0)
  have hw (s : ℝ) (i : Fin 3) : |v s i| ≤ V := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ i).trans (h.speed_cap hV hv s)
  have hc := (abs_nonneg _).trans (hC 0)
  have hbb := (abs_nonneg _).trans (hB 0)
  have haa := (abs_nonneg _).trans (hA 0)
  dsimp only
  rw [slab_moment h, slab_moment h]
  refine inverse_square (L := |E| * C * V * (V * V) / 2) (C := |E| * A * V)
    (D := |E| * B * (V * V) / 2) (m := fun s => E * f (ε * x s 0))
    (q := fun s => -(E * slabStep f f (ε * x s 0) * v s 1))
    (p := fun s => E * slabStep f (slabStep f f) (ε * x s 0) * (v s 1 * v s 1) / 2)
    (r := fun s => E * deriv (slabStep f (slabStep f f)) (ε * x s 0) * v s 0 *
      (v s 1 * v s 1) / 2) hε (by positivity) hs (fun s _ => slab_deriv h hf ha hb E s)
      ?_ ?_ ?_ ht
  · intro s _
    simp only [abs_div, abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
    gcongr
    · exact hC _
    all_goals exact hw _ _
  · intro s _
    simp only [abs_neg, abs_mul]
    gcongr
    · exact hA _
    · exact hw _ _
  · intro s _
    simp only [abs_div, abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
    gcongr
    · exact hB _
    all_goals exact hw _ _

end Plasma.Gyro
