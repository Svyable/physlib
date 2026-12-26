/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.CurvatureDrift
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!

# Magnetic moment balance in three dimensions

The frozen rotation has no constant contribution to the moment derivative.

## i. Overview

Use the signed reciprocal frequency `k` and unit direction `b` of the Lorentz
equation. The signed moment is the transverse kinetic energy per unit mass
multiplied by `k`. For positive frequency this is the usual positive action.

For the local field derivatives `L = Db` and `a = Dk`, unit direction gives
`b · Lw = 0` and solenoidality of `b/k` gives `a b = k tr L`. Under these two
differential conditions the exact rate splits into terms linear in the
transverse velocity and a trace-free quadratic term. No choice of gyrophase
or division by transverse speed is needed.

## ii. Key results

- `Motion.moment_deriv` gives the instantaneous rate from the Lorentz equation.
- `transverse_trace` computes the sum over a transverse quarter turn.
- `rate_eq_oscillation` removes the rotation-independent part.

## iii. Table of contents

- A. Exact rate
- B. Transverse trace and cancellation

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics.
  [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public noncomputable section

namespace Plasma.Gyro

open Matrix

/-!

## A. Exact rate

-/

/-- Velocity orthogonal to a unit direction. -/
def transverse (d w : Vec) : Vec := w - along d w

/-- Signed magnetic action per unit mass. -/
def moment (b : Vec → Vec) (k : Vec → ℝ) (z w : Vec) : ℝ :=
  k z * (w ⬝ᵥ w - (w ⬝ᵥ b z) ^ 2) / 2

/-- Local rate expressed using the derivatives of direction and reciprocal frequency. -/
def momentRate (d : Vec) (c : ℝ) (L : Vec →L[ℝ] Vec) (a : Vec →L[ℝ] ℝ) (w : Vec) : ℝ :=
  a w * (w ⬝ᵥ w - (w ⬝ᵥ d) ^ 2) / 2 - c * (w ⬝ᵥ d) * (w ⬝ᵥ L w)

/-- Product rule for a time-dependent Cartesian pairing. -/
lemma pairing_deriv {u v : ℝ → Vec} {p q : Vec} {t : ℝ}
    (hu : HasDerivAt u p t) (hv : HasDerivAt v q t) :
    HasDerivAt (fun s => u s ⬝ᵥ v s) (p ⬝ᵥ v t + u t ⬝ᵥ q) t := by
  have hd (i : Fin 3) := ((hasDerivAt_pi.mp hu) i).mul ((hasDerivAt_pi.mp hv) i)
  simp only [vec3_dotProduct]
  exact (((hd 0).add (hd 1)).add (hd 2)).congr_deriv (by ring)

variable {b : Vec → Vec} {k : Vec → ℝ} {x v : ℝ → Vec}

/-- The magnetic acceleration does not contribute directly to parallel acceleration. -/
lemma Motion.parallel_deriv (h : Motion b k x v) (t : ℝ) :
    HasDerivAt (fun s => v s ⬝ᵥ b (x s)) (v t ⬝ᵥ fderiv ℝ b (x t) (v t)) t := by
  refine (pairing_deriv (h.velocity t)
    ((h.dir t).hasFDerivAt.comp_hasDerivAt t (h.position t))).congr_deriv ?_
  change _ ⬝ᵥ b (x t) + v t ⬝ᵥ fderiv ℝ b (x t) (v t) = _
  rw [smul_dotProduct, dotProduct_comm _ (b (x t)), dot_cross_self, smul_zero, zero_add]

/-- Exact magnetic moment derivative before imposing the divergence constraint. -/
lemma Motion.moment_deriv (h : Motion b k x v) (t : ℝ) :
    HasDerivAt (fun s => moment b k (x s) (v s))
      (momentRate (b (x t)) (k (x t)) (fderiv ℝ b (x t)) (fderiv ℝ k (x t)) (v t)) t := by
  have hd := (h.freq t).hasFDerivAt.comp_hasDerivAt t (h.position t)
  have he : HasDerivAt (fun s => v s ⬝ᵥ v s) 0 t := by
    rw [show (fun s => v s ⬝ᵥ v s) = (fun _ => v 0 ⬝ᵥ v 0) from funext h.energy_eq]
    exact hasDerivAt_const _ _
  have hu := h.parallel_deriv t
  simp only [moment, sq]
  refine ((hd.mul (he.sub (hu.mul hu))).div_const 2).congr_deriv ?_
  simp only [Function.comp_apply, momentRate, Pi.sub_apply, Pi.mul_apply]
  ring

/-!

## B. Transverse trace and cancellation

-/

/-- Cartesian trace of a spatial derivative. -/
def jacTrace (L : Vec →L[ℝ] Vec) : ℝ := ∑ i, L (Pi.single i 1) i

private lemma plane_resolution {p d : Vec} (hd : d ⬝ᵥ d = 1) (hp : p ⬝ᵥ d = 0) (w : Vec) :
    (p ⬝ᵥ w) • p + ((p ⨯₃ d) ⬝ᵥ w) • (p ⨯₃ d) =
      (p ⬝ᵥ p) • (w - (d ⬝ᵥ w) • d) := by
  have he := cross_cross_eq_smul_sub_smul (p ⨯₃ d) w (p ⨯₃ d)
  rw [cross_dot_cross, hd, hp, mul_one, zero_mul, sub_zero, dotProduct_comm w,
    cross_cross_eq_smul_sub_smul p d w, map_sub, LinearMap.sub_apply,
    map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
    cross_cross_eq_smul_sub_smul', cross_cross_eq_smul_sub_smul', hd, hp,
    one_smul, zero_smul, sub_zero, zero_smul, zero_sub] at he
  rw [← sub_sub_cancel ((p ⬝ᵥ p) • w) (((p ⨯₃ d) ⬝ᵥ w) • (p ⨯₃ d)), ← he]
  module

/-- The two quadratures resolve the transverse trace, including at zero pitch angle. -/
lemma transverse_trace {p d : Vec} (hd : d ⬝ᵥ d = 1) (hp : p ⬝ᵥ d = 0)
    (L : Vec →L[ℝ] Vec) :
    p ⬝ᵥ L p + (p ⨯₃ d) ⬝ᵥ L (p ⨯₃ d) = (p ⬝ᵥ p) * (jacTrace L - d ⬝ᵥ L d) := by
  have hz : d ⬝ᵥ L d = ∑ i, d i * L d i := rfl
  rw [dotProduct, dotProduct, ← Finset.sum_add_distrib, jacTrace, hz,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he := congrArg (fun z => L z i) (plane_resolution hd hp (Pi.single i 1))
  simpa only [dotProduct_single_one, map_add, map_sub, map_smul, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using he

/-- First and second harmonics of the unaveraged moment rate. -/
def oscillation (d : Vec) (c : ℝ) (L : Vec →L[ℝ] Vec) (a : Vec →L[ℝ] ℝ) (w : Vec) : ℝ :=
  let p := transverse d w
  let j := w ⨯₃ d
  let u := w ⬝ᵥ d
  (w ⬝ᵥ w - u ^ 2) / 2 * a p - c * u ^ 2 * (p ⬝ᵥ L d) -
    c * u / 2 * (p ⬝ᵥ L p - j ⬝ᵥ L j)

/-- Solenoidality cancels the constant Fourier mode of the moment rate. -/
lemma rate_eq_oscillation {d : Vec} {c : ℝ} {L : Vec →L[ℝ] Vec} {a : Vec →L[ℝ] ℝ}
    (hd : d ⬝ᵥ d = 1) (hn : ∀ u, d ⬝ᵥ L u = 0) (hs : a d = c * jacTrace L) (w : Vec) :
    momentRate d c L a w = oscillation d c L a w := by
  have ho : transverse d w ⬝ᵥ d = 0 := by
    rw [transverse, along, sub_dotProduct, smul_dotProduct, hd, smul_eq_mul, mul_one, sub_self]
  have he := transverse_trace hd ho L
  have hj : transverse d w ⨯₃ d = w ⨯₃ d := by
    rw [transverse, along, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
      cross_self, smul_zero, sub_zero]
  rw [hj, hn, sub_zero] at he
  have hq : (w ⨯₃ d) ⬝ᵥ L (w ⨯₃ d) =
      (transverse d w ⬝ᵥ transverse d w) * jacTrace L - transverse d w ⬝ᵥ L (transverse d w) :=
    eq_sub_of_add_eq' he
  simp only [momentRate, oscillation, hq]
  simp only [transverse, along, map_sub, map_smul, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hn, hd, dotProduct_comm d w, hs]
  ring

end Plasma.Gyro
