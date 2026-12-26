/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.AdiabaticConfinement
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Quasisymmetry and helical momentum

Two independent symmetry hypotheses give conservation laws at different levels.

## i. Overview

In a reduced model take a potential depending on lifted angles through
mθ minus nζ. The canonical equations use the two angular partial derivatives
of the potential. This describes a Hamiltonian whose remaining terms have
no angle dependence. The weights in the conserved momentum are n and m.

For the full Lorentz orbit use a Euclidean screw generator and a scalar flux
whose differential compensates the magnetic force. This stronger geometric
hypothesis is separate from quasisymmetry of a reduced scalar potential.

## ii. Key results

- `helical_momentum` proves the reduced conservation law.
- `momentum_error` bounds the cost of a symmetry-breaking torque.
- `Motion.screw_momentum` proves exact conservation for a three-dimensional particle.

## iii. Table of contents

- A. Quasisymmetric potential
- B. Euclidean screw motion

## iv. References

* L. Spitzer, The Stellarator Concept. [ref: spitzer1958stellarator]
-/

@[expose] public noncomputable section

namespace Plasma.Gyro

open Matrix Set

/-!

## A. Quasisymmetric potential

-/

/-- Angular dependence in straight field-line coordinates with an external radial label. -/
def quasiPotential (F : ℝ → ℝ → ℝ) (m n r θ ζ : ℝ) := F r (m * θ - n * ζ)

/-- Simultaneous displacement along the symmetry keeps the potential fixed. -/
lemma quasi_shift (F : ℝ → ℝ → ℝ) (m n r θ ζ s : ℝ) :
    quasiPotential F m n r (θ + n * s) (ζ + m * s) = quasiPotential F m n r θ ζ := by
  unfold quasiPotential
  congr 1
  ring

/-- Cancellation of torques after differentiating the two angular arguments. -/
lemma angular_torque {F : ℝ → ℝ → ℝ} {m n r θ ζ : ℝ}
    (hf : DifferentiableAt ℝ (F r) (m * θ - n * ζ)) :
    n * deriv (fun y => quasiPotential F m n r y ζ) θ +
      m * deriv (fun y => quasiPotential F m n r θ y) ζ = 0 := by
  have hθ : HasDerivAt (fun y => quasiPotential F m n r y ζ)
      (deriv (F r) (m * θ - n * ζ) * m) θ :=
    hf.hasDerivAt.comp θ ((hasDerivAt_const_mul (x := θ) m).sub_const (n * ζ))
  have hζ : HasDerivAt (fun y => quasiPotential F m n r θ y)
      (deriv (F r) (m * θ - n * ζ) * (-n)) ζ :=
    hf.hasDerivAt.comp ζ ((hasDerivAt_const_mul (x := ζ) n).const_sub (m * θ))
  rw [hθ.deriv, hζ.deriv]
  ring

/-- Canonical momenta driven by the angular derivatives have a conserved combination. -/
lemma helical_momentum {F : ℝ → ℝ → ℝ} {m n : ℝ} {r θ ζ P Q : ℝ → ℝ}
    (hf : ∀ s, DifferentiableAt ℝ (F (r s)) (m * θ s - n * ζ s))
    (hp : ∀ s, HasDerivAt P (-deriv (fun y => quasiPotential F m n (r s) y (ζ s)) (θ s)) s)
    (hq : ∀ s, HasDerivAt Q (-deriv (fun y => quasiPotential F m n (r s) (θ s) y) (ζ s)) s)
    (t : ℝ) : n * P t + m * Q t = n * P 0 + m * Q 0 := by
  have hd (s : ℝ) : HasDerivAt (fun y => n * P y + m * Q y) 0 s := by
    refine (((hp s).const_mul n).add ((hq s).const_mul m)).congr_deriv ?_
    linarith [angular_torque (F := F) (m := m) (n := n) (r := r s)
      (θ := θ s) (ζ := ζ s) (hf s)]
  exact is_const_of_deriv_eq_zero (f := fun y => n * P y + m * Q y)
    (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

/-- A bounded symmetry torque permits at most linear momentum loss. -/
lemma momentum_error {P Q p q : ℝ → ℝ} {m n T δ : ℝ} (hT : 0 ≤ T)
    (hp : ∀ s ∈ Icc 0 T, HasDerivAt P (p s) s)
    (hq : ∀ s ∈ Icc 0 T, HasDerivAt Q (q s) s)
    (he : ∀ s ∈ Ico 0 T, |n * p s + m * q s| ≤ δ) :
    |n * P T + m * Q T - (n * P 0 + m * Q 0)| ≤ δ * T := by
  have hd (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivAt (fun y => n * P y + m * Q y) (n * p s + m * q s) s :=
    ((hp s hs).const_mul n).add ((hq s hs).const_mul m)
  have hb := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s hs => (hd s hs).hasDerivWithinAt) (by simpa only [Real.norm_eq_abs] using he)
    T (right_mem_Icc.mpr hT)
  rwa [Real.norm_eq_abs, sub_zero] at hb

/-!

## B. Euclidean screw motion

-/

/-- Rotation about the third axis plus axial translation per radian. -/
def screw (a : ℝ) (z : Vec) : Vec := ![-z 1, z 0, a]

/-- For unit mass the mechanical screw momentum plus the compensating flux is constant. -/
lemma Motion.screw_momentum {b : Vec → Vec} {k : Vec → ℝ} {x v : ℝ → Vec}
    (h : Motion b k x v) (a : ℝ) (ψ : Vec → ℝ)
    (hd : ∀ s, DifferentiableAt ℝ ψ (x s))
    (hf : ∀ s w, fderiv ℝ ψ (x s) w = (k (x s))⁻¹ * (w ⬝ᵥ (screw a (x s) ⨯₃ b (x s))))
    (t : ℝ) :
    v t ⬝ᵥ screw a (x t) + ψ (x t) = v 0 ⬝ᵥ screw a (x 0) + ψ (x 0) := by
  have hg (s : ℝ) : HasDerivAt (fun r => screw a (x r)) (![-v s 1, v s 0, 0] : Vec) s := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact ((hasDerivAt_pi.mp (h.position s)) 1).neg
    · exact (hasDerivAt_pi.mp (h.position s)) 0
    · exact hasDerivAt_const s a
  have hz (s : ℝ) : HasDerivAt (fun r => v r ⬝ᵥ screw a (x r) + ψ (x r)) 0 s := by
    refine ((pairing_deriv (h.velocity s) (hg s)).add
      ((hd s).hasFDerivAt.comp_hasDerivAt s (h.position s))).congr_deriv ?_
    rw [hf, smul_dotProduct, smul_eq_mul]
    simp only [vec3_dotProduct]
    simp [cross_apply, screw]
    ring
  exact is_const_of_deriv_eq_zero (f := fun r => v r ⬝ᵥ screw a (x r) + ψ (x r))
    (fun s => (hz s).differentiableAt) (fun s => (hz s).deriv) t 0

end Plasma.Gyro
