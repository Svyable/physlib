/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.QuantumMechanics.MirrorPulseWork

/-!
# Renormalized stress at the endpoints of a mirror pulse

Integrate the zero-temperature conformal stress on the incoming and outgoing null intervals.

## i. Overview

We take the point-split stress formula as the model input. The Schwarzian contribution
splits into a boundary term and a positive square. The pulse has velocity jumps, so we
evaluate the two smooth endpoint profiles separately. There is no claim about a
distributional stress at a join. The bare cutoff vacuum energy is incompatible with the
renormalized incoming energy.

## ii. Key results

- `integrated` retains the boundary term for nonperiodic data.
- `incoming_ne_cutoff` separates the two energy conventions.
- `outgoing` evaluates the final pulse energy without a stress matching hypothesis.

## iii. Table of contents

- A. Conformal stress
- B. Pulse endpoints

## iv. References

- https://arxiv.org/abs/2202.00745, equations (7) and (8)
-/

@[expose] public section

namespace QuantumMechanics.DynamicalCasimir.MirrorAnomaly
open Real Constants intervalIntegral MirrorPulse MirrorPulseWork
noncomputable section

/-!
## A. Conformal stress
-/

/-- Schwarzian derivative in terms of the first three derivatives of the phase. -/
def schwarzian (p q r : ℝ) := r / p - 3 / 2 * (q / p) ^ 2

/-- Zero-temperature chiral stress, including the conformal anomaly. -/
def stress (p q r : ℝ) :=
  -(ℏ : ℝ) / (24 * π) * schwarzian p q r - (ℏ : ℝ) * π / 48 * p ^ 2

/-- Bulk term after integrating the derivative of the logarithmic slope. -/
def bulk (p q : ℝ) :=
  (ℏ : ℝ) / (48 * π) * (q / p) ^ 2 - (ℏ : ℝ) * π / 48 * p ^ 2

/-- The boundary correction depends on the change in logarithmic slope. -/
lemma integrated {p q r : ℝ → ℝ} (hp : ∀ x, HasDerivAt p (q x) x)
    (hq : ∀ x, HasDerivAt q (r x) x) (hr : Continuous r) (hn : ∀ x, 0 < p x)
    (a b : ℝ) :
    stored (fun x => stress (p x) (q x) (r x)) a b =
      (∫ x in a..b, bulk (p x) (q x)) -
        (ℏ : ℝ) / (24 * π) * (q b / p b - q a / p a) := by
  have cp := continuous_iff_continuousAt.mpr fun x ↦ (hp x).continuousAt
  have cq := continuous_iff_continuousAt.mpr fun x ↦ (hq x).continuousAt
  have nz : ∀ x, p x ≠ 0 := fun x ↦ (hn x).ne'
  let d := fun x => (r x * p x - q x * q x) / p x ^ 2
  have cd : Continuous d := by
    unfold d
    exact ((hr.mul cp).sub (cq.mul cq)).div (cp.pow 2) (fun x => pow_ne_zero _ (nz x))
  have cb : Continuous (fun x => bulk (p x) (q x)) := by unfold bulk; fun_prop
  have h := integral_eq_sub_of_hasDerivAt (fun x _ ↦ (hq x).fun_div (hp x) (nz x))
    (cd.intervalIntegrable a b)
  change (∫ x in a..b, d x) = _ at h
  rw [← h, ← integral_const_mul, ← integral_sub (cb.intervalIntegrable a b)
    ((cd.const_mul _).intervalIntegrable a b)]
  apply integral_congr
  intro x _
  dsimp only [stress, schwarzian, bulk, d]
  have hx := nz x
  field_simp
  ring

/-!
## B. Pulse endpoints
-/

/-- Static renormalized vacuum in a cavity of unit travel time. -/
lemma incoming : stored (fun _ => stress 1 0 0) (-1) 1 = -(ℏ : ℝ) * π / 24 := by
  rw [stored, integral_const, smul_eq_mul]
  unfold stress schwarzian
  ring

/-- Even an empty bare sum differs from the renormalized vacuum. -/
lemma incoming_ne_cutoff (N : ℕ) :
    stored (fun _ => stress 1 0 0) (-1) 1 ≠
      VacuumMixing.vacuumEnergy (fun i : Fin N => Mirror.frequency 1 i) := by
  rw [incoming]
  apply ne_of_lt
  refine lt_of_lt_of_le (b := 0) ?_ (Finset.sum_nonneg fun i _ ↦ ?_)
  · have := ℏ_pos
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos this) pi_pos)
      (by norm_num)
  · have := ℏ_pos
    unfold Mirror.frequency
    positivity

/-- Second derivative of the final pulse phase. -/
def curvature (x : ℝ) := -sin (2 * π * (x - 1)) * π / 16

/-- Third derivative of the final pulse phase. -/
def third (x : ℝ) := -cos (2 * π * (x - 1)) * π ^ 2 / 8

lemma slope_deriv (x : ℝ) : HasDerivAt slope (curvature x) x := by
  have h := (((((hasDerivAt_id' x).sub_const 1).const_mul (2 * π)).cos).div_const 32).const_add 1
  convert h using 1
  · rfl
  · unfold curvature
    ring

lemma curvature_deriv (x : ℝ) : HasDerivAt curvature (third x) x := by
  have h :=
    (((((hasDerivAt_id' x).sub_const 1).const_mul (2 * π)).sin.neg).mul_const
      π).div_const 16
  convert h using 1
  · rfl
  · unfold third
    ring

/-- The outgoing Moore phase differs from the smooth trajectory by a constant. -/
lemma outgoing_phase (u : ℝ) (hu : u ∈ Set.uIcc (1 : ℝ) 3) :
    wall.phase out.n u = path u + 2 := by
  have h := phase_eq (u - 1) (by rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
                                 rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3)] at hu
                                 constructor <;> linarith [hu.1, hu.2])
  change wall.phase out.n (1 + 1 * (u - 1)) = _ at h
  rw [one_mul, add_sub_cancel] at h
  rw [h]
  unfold path
  ring

/-- Exact final renormalized energy. The logarithmic boundary term vanishes. -/
lemma outgoing :
    stored (fun x => stress (slope x) (curvature x) (third x)) 1 3 =
      ∫ x in (1 : ℝ)..3, bulk (slope x) (curvature x) := by
  have hs : ∀ x, 0 < slope x := by
    intro x
    unfold MirrorPulseWork.slope
    linarith [neg_one_le_cos (2 * π * (x - 1))]
  rw [integrated slope_deriv curvature_deriv (by unfold third; fun_prop) hs]
  have h : curvature 3 = 0 := by
    unfold curvature
    rw [show 2 * π * (3 - 1) = 2 * π + 2 * π by ring, sin_add_two_pi, sin_two_pi]
    ring
  simp [h, show curvature 1 = 0 by simp [curvature]]

/-- Constant subtraction that converts the bare vacuum to the static Casimir value
per unit null coordinate, with sign chosen to recover bare energies by addition. -/
def offset (N : ℕ) := (VacuumMixing.vacuumEnergy (fun i : Fin N => Mirror.frequency 1 i) +
    (ℏ : ℝ) * π / 24) / 2

lemma restored_incoming (N : ℕ) :
    stored (fun _ => stress 1 0 0 + offset N) (-1) 1 =
      VacuumMixing.vacuumEnergy (fun i : Fin N => Mirror.frequency 1 i) := by
  rw [stored, integral_const, smul_eq_mul]
  unfold offset stress schwarzian
  ring

/-- At zero cutoff even the restored outgoing equality would require zero excess.
A common constant counterterm cannot turn one fixed pair of stresses into the
whole family of finite mode energies of the radiating pulse. -/
lemma no_common_shift {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {v : (n : ℕ) → Fin n → H} (hv : ∀ n, Orthonormal ℂ (v n)) (A B : ℝ) (c : ℕ → ℝ)
    (hi : ∀ n, A + c n = VacuumMixing.vacuumEnergy (fun i : Fin n => Mirror.frequency 1 i)) :
    ¬ ∀ n, B + c n = (Mirror.mixing out (hv n)).fieldEnergy (fun i => Mirror.frequency 1 i) := by
  intro ho
  have h (n : ℕ) : B - A = ∑ k ∈ Mirror.window n, Mirror.channel out k := by
    have hh := ho n
    rw [VacuumMixing.fieldEnergy_eq, ← hi n] at hh
    rw [← Mirror.radiation_eq out (hv n)]
    change B - A = (Mirror.mixing out (hv n)).radiation (fun i => Mirror.frequency 1 i)
    linarith only [hh]
  have hz := h 0
  have hp := h 1
  simp [Mirror.window, Finset.range_one] at hz hp
  linarith [photon_pos]

end
end QuantumMechanics.DynamicalCasimir.MirrorAnomaly
