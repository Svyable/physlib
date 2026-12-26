/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.QuantumMechanics.MirrorAnomaly

/-!
# Spectral endpoint energies for a mirror pulse

Integrate the finite normal-ordered intensity of the projected outgoing field.

## i. Overview

Use the static Casimir energy as the vacuum reference on both slices. The outgoing
intensity is a coherent square before integration. Off-diagonal terms disappear over
the full period. Adding the vacuum offset then recovers the finite bare endpoint values.
The local intensity is not identified with the point-split stress.

## ii. Key results

- `parseval` integrates the vector-valued Fourier synthesis.
- `endpoint` recovers the finite field energy with its counterterm removed.
- `stress_iff` isolates the scalar sum rule for the point-split and spectral limits to agree.

## iii. Table of contents

- A. Fourier synthesis
- B. Cutoff removal

## iv. References

- None.
-/

@[expose] public section

namespace QuantumMechanics.DynamicalCasimir.MirrorEndpoints
open Real Constants intervalIntegral MirrorPulse MirrorPulseWork MirrorAnomaly Mirror VacuumMixing
open scoped InnerProductSpace ComplexConjugate
noncomputable section

/-!
## A. Fourier synthesis
-/

/-- Positive Fourier harmonic referred to the beginning of the final interval. -/
def harmonic (i : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (((i : ℂ) + 1) * π * Complex.I * (x - 1 : ℝ))

lemma orthogonal (i j : ℕ) :
    (∫ x in (1 : ℝ)..3, conj (harmonic i x) * harmonic j x) =
      if i = j then (2 : ℂ) else 0 := by
  let c : ℂ := ((j : ℂ) - i) * π * Complex.I
  have he (x : ℝ) : conj (harmonic i x) * harmonic j x =
      Complex.exp (c * (x - 1 : ℝ)) := by
    unfold harmonic c
    rw [← Complex.exp_conj, ← Complex.exp_add]
    simp only [map_mul, map_add, map_one, map_natCast, Complex.conj_I, Complex.conj_ofReal]
    congr 1
    ring
  simp only [he]
  split
  · rename_i h
    simp [c, h]
    norm_num
  · rename_i hn
    have hc : c ≠ 0 := by
      unfold c
      exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast Ne.symm hn))
        (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
    have hd (x : ℝ) : HasDerivAt (fun y : ℝ => Complex.exp (c * (y - 1 : ℝ)))
        (Complex.exp (c * (x - 1 : ℝ)) * c) x := by
      simpa using! (((hasDerivAt_id' x).sub_const 1).ofReal_comp.const_mul c).cexp
    have h := integral_eq_sub_of_hasDerivAt (a := 1) (b := 3) (fun x _ ↦ hd x)
      ((show Continuous (fun x : ℝ => Complex.exp (c * (x - 1 : ℝ)) * c) by
        fun_prop).intervalIntegrable _ _)
    have hz := Complex.exp_int_mul_two_pi_mul_I ((j : ℤ) - i)
    push_cast at hz
    rw [integral_mul_const, show c * ((↑((3 : ℝ) - 1)) : ℂ) =
      (j - i : ℂ) * (2 * π * Complex.I) by unfold c; push_cast; ring, hz] at h
    simp only [sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hc

variable {N : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Finite synthesis, with no orthogonality required of the amplitude vectors. -/
def synth (a : Fin N → H) (x : ℝ) := ∑ i : Fin N, harmonic i x • a i

lemma parseval (a : Fin N → H) :
    (∫ x in (1 : ℝ)..3, ‖synth a x‖ ^ 2) = 2 * ∑ i, ‖a i‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← integral_ofReal, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
  have hn (y : H) : ((‖y‖ ^ 2 : ℝ) : ℂ) = ⟪y, y⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
  simp only [hn, synth, sum_inner]
  simp only [inner_sum, inner_smul_left]
  simp only [inner_smul_right, ← mul_assoc]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum]
    · simp only [integral_mul_const, orthogonal, Fin.val_inj, ite_mul, zero_mul]
      simp
    · intro j _
      apply Continuous.intervalIntegrable
      unfold harmonic
      fun_prop
  · intro i _
    apply Continuous.intervalIntegrable
    unfold harmonic
    fun_prop

/-!
## B. Cutoff removal
-/

variable [CompleteSpace H] {v : Fin N → H}

/-- Fourier amplitudes of the projected field weighted by the square root of
the mode energy. -/
def amplitude (hv : Orthonormal ℂ v) (i : Fin N) :=
  (√((ℏ : ℝ) * frequency 1 i) : ℂ) • (mixing out hv).outgoing i

/-- Spectral intensity relative to the static Casimir vacuum on the output slice. -/
def spectral (hv : Orthonormal ℂ v) (x : ℝ) :=
  stress 1 0 0 + (1 / 2 : ℝ) * ‖synth (amplitude hv) x‖ ^ 2

lemma endpoint (hv : Orthonormal ℂ v) :
    stored (spectral hv) 1 3 + offset N * 2 =
      (mixing out hv).fieldEnergy (fun i => frequency 1 i) := by
  have hc : Continuous (fun x => ‖synth (amplitude hv) x‖ ^ 2) := by
    unfold synth harmonic
    fun_prop
  unfold stored spectral
  rw [integral_add intervalIntegrable_const
    ((hc.const_mul (1/2)).intervalIntegrable _ _), integral_const_mul, parseval,
    integral_const, smul_eq_mul]
  have h := restored_incoming N
  rw [stored, integral_const, smul_eq_mul] at h
  have hs : (∑ i, ‖amplitude hv i‖ ^ 2) =
      (mixing out hv).radiation (fun i => frequency 1 i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hh := ℏ_pos
    unfold amplitude
    rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg _),
      sq_sqrt (by unfold frequency; positivity), occupation_eq]
  rw [hs, fieldEnergy_eq]
  linarith only [h]

/-- Integrated outgoing intensity minus the incoming Casimir energy. -/
lemma excess (hv : Orthonormal ℂ v) :
    stored (spectral hv) 1 3 - stored (fun _ => stress 1 0 0) (-1) 1 =
      ∑ k ∈ window N, channel out k := by
  have h := endpoint hv
  rw [fieldEnergy_eq] at h
  rw [← radiation_eq out hv, incoming]
  unfold offset at h
  change _ = (mixing out hv).radiation (fun i => frequency 1 i)
  linarith only [h]

/-- Exact remaining sum rule for agreement with point splitting. -/
lemma stress_iff {w : (n : ℕ) → Fin n → H} (hw : ∀ n, Orthonormal ℂ (w n)) :
    Filter.Tendsto (fun n => stored (spectral (hw n)) 1 3) Filter.atTop
      (nhds (stored (fun x => stress (slope x) (curvature x) (third x)) 1 3)) ↔
    (∑' k, channel out k) = (∫ x in (1 : ℝ)..3, bulk (slope x) (curvature x)) +
      (ℏ : ℝ) * π / 24 := by
  have h := (radiation_limit_iff out _).mpr ultraviolet.hasSum
  have he (n : ℕ) := sub_eq_iff_eq_add.mp (excess (hw n))
  simp only [he, incoming, outgoing]
  have ht := h.add_const (-(ℏ : ℝ) * π / 24)
  constructor
  · intro hl
    linarith only [tendsto_nhds_unique ht hl]
  · intro hr
    convert ht using 2
    linarith only [hr]

end
end QuantumMechanics.DynamicalCasimir.MirrorEndpoints
