/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Physlib.Electromagnetism.ThreeDimension.MaxwellEquations
public import Physlib.Electromagnetism.Vacuum.IsPlaneWave

/-!
# Observation of vacuum plane waves

Single-point detection of electromagnetic fields in free space.

## i. Overview

We work directly with the two divergence and two curl equations in three
dimensions. A smooth transverse plane wave can vanish at a detector until
any prescribed time. For finite sums the magnetic record can also be tested
using electric differences and the magnetic value at one reference time.

## ii. Key results

- `delayed_vacuum_wave` constructs a delayed solution of all four equations.
- `invisible_iff_directional_sum` tests the magnetic and electric records.
- `invisible_iff_mode_sums` tests independent temporal modes.
- `invisible_four` gives an explicit nonzero example.

## iii. Table of contents

- A. Polarized vacuum fields
- B. Delayed signals
- C. Cancellation at a stationary detector
- D. Independent temporal modes
- E. A nonzero invisible superposition
- F. Rigidity of three polarizations
- G. From the curl laws to polarization

## iv. References

* None.
-/

@[expose] public noncomputable section

namespace Electromagnetism.ThreeDimension

open Space Time ClassicalMechanics ContDiff InnerProductSpace

/-!
## A. Polarized vacuum fields
-/

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- The four vacuum Maxwell equations in field form. -/
def VacuumFields (F : FreeSpace) (E B : Time → Space → V) : Prop :=
  ∀ t x, (∇ ⬝ E t) x = 0 ∧ (∇ ⬝ B t) x = 0 ∧
    (∇ ⨯ B t) x = F.μ₀ • F.ε₀ • ∂ₜ (fun u => E u x) t ∧
    (∇ ⨯ E t) x = - ∂ₜ (fun u => B u x) t

private lemma profile_deriv {f : ℝ → ℝ} (hf : Differentiable ℝ f) (a : V) (z : ℝ) :
    fderiv ℝ (fun u => f u • a) z 1 = deriv f z • a := by
  rw [fderiv_eq_smul_deriv, one_smul]
  exact ((hf z).hasDerivAt.smul_const a).deriv

/-- Transversality and the two polarization relations suffice for Maxwell's
equations for every differentiable waveform. -/
lemma polarized_vacuum (F : FreeSpace) (s : Direction) (a b : V)
    (ha : ∑ i, s.unit i * a i = 0) (hb : ∑ i, s.unit i * b i = 0)
    (hB : ∀ i : Fin 3, s.unit (i+1) * b (i+2) - s.unit (i+2) * b (i+1) =
      -(F.μ₀ * F.ε₀ * F.c.1) * a i)
    (hE : ∀ i : Fin 3, s.unit (i+1) * a (i+2) - s.unit (i+2) * a (i+1) =
      F.c.1 * b i) {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    VacuumFields F (planeWave (fun z => f z • a) F.c s)
      (planeWave (fun z => f z • b) F.c s) := by
  intro t x
  have hd (v : V) : Differentiable ℝ (fun z => f z • v) := hf.smul_const v
  have hdiv (v : V) (hv : ∑ i, s.unit i * v i = 0) :
      (∇ ⬝ planeWave (fun z => f z • v) F.c s t) x = 0 := by
    unfold Space.div
    simp only [planeWave_apply_space_deriv (hd v)]
    simp only [Pi.smul_apply, smul_eq_mul,
      planeWave_eq, profile_deriv hf, PiLp.smul_apply]
    trans deriv f (⟪x, s.unit⟫_ℝ - F.c.1 * t.val) * ∑ i, s.unit i * v i
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    · rw [hv, mul_zero]
  refine ⟨hdiv a ha, hdiv b hb, ?_, ?_⟩
  · apply PiLp.ext
    intro i
    rw [planeWave_time_deriv (hd a)]
    simp only [Space.curl, PiLp.toLp_apply, planeWave_apply_space_deriv (hd b)]
    simp only [Pi.smul_apply, planeWave_eq, profile_deriv hf, PiLp.smul_apply, smul_eq_mul]
    linear_combination deriv f (⟪x, s.unit⟫_ℝ - F.c.1 * t.val) * hB i
  · apply PiLp.ext
    intro i
    rw [planeWave_time_deriv (hd b)]
    simp only [Space.curl, PiLp.toLp_apply, planeWave_apply_space_deriv (hd a)]
    simp only [Pi.smul_apply, planeWave_eq, profile_deriv hf, PiLp.smul_apply, PiLp.neg_apply,
      smul_eq_mul]
    linear_combination deriv f (⟪x, s.unit⟫_ℝ - F.c.1 * t.val) * hE i

/-!
## B. Delayed signals
-/

/-- A smooth vacuum field pair invisible through time `T` at an arbitrary
detector position, with a nonzero magnetic signal one phase unit later. -/
lemma delayed_vacuum_wave (F : FreeSpace) (x : Space) (T : ℝ) :
    ∃ (s : Direction) (e b : ℝ → V), ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ b ∧
      VacuumFields F (planeWave e F.c s) (planeWave b F.c s) ∧
      (∀ t : Time, t.val ≤ T →
        planeWave e F.c s t x = 0 ∧ planeWave b F.c s t x = 0) ∧
      planeWave b F.c s ⟨T + 1 / F.c.1⟩ x ≠ 0 := by
  let s : Direction := ⟨Space.basis 0, Space.basis.orthonormal.1 0⟩
  let a : V := WithLp.toLp 2 ![0, F.c.1, 0]
  let b : V := WithLp.toLp 2 ![0, 0, (1 : ℝ)]
  let u := ⟪x, s.unit⟫_ℝ - F.c.1 * T
  let f := fun z => Real.smoothTransition (u - z)
  have hf : ContDiff ℝ ∞ f :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hc : F.μ₀ * F.ε₀ * F.c.1 * F.c.1 = 1 := by
    rw [mul_assoc (F.μ₀ * F.ε₀), ← sq, F.c_sq]
    field_simp
  refine ⟨s, fun z => f z • a, fun z => f z • b, hf.smul contDiff_const,
    hf.smul contDiff_const, ?_, ?_, ?_⟩
  · refine polarized_vacuum F s a b ?_ ?_ ?_ ?_ (hf.differentiable (by simp))
    · simp [s, a, Space.basis_apply]
    · simp [s, b, Space.basis_apply]
    · intro i
      fin_cases i <;> norm_num [s, a, b, Space.basis_apply, neg_mul, hc]
    · intro i
      fin_cases i <;> norm_num [s, a, b, Space.basis_apply]
  · intro t ht
    have h : u - (⟪x, s.unit⟫_ℝ - F.c.1 * t.val) ≤ 0 :=
      sub_nonpos.mpr (sub_le_sub_left (mul_le_mul_of_nonneg_left ht F.c.pos.le) _)
    have hz := Real.smoothTransition.zero_of_nonpos h
    change f (⟪x, s.unit⟫_ℝ - F.c.1 * t.val) • a = 0 ∧
      f (⟪x, s.unit⟫_ℝ - F.c.1 * t.val) • b = 0
    simp [f, hz]
  · have h : u - (⟪x, s.unit⟫_ℝ - F.c.1 * (T + 1 / F.c.1)) = 1 := by
      unfold u
      rw [mul_add, mul_div_cancel₀ _ F.c.val_ne_zero]
      ring
    change Real.smoothTransition (u - (⟪x, s.unit⟫_ℝ - F.c.1 * (T + 1 / F.c.1))) • b ≠ 0
    rw [h, Real.smoothTransition.one, one_smul]
    intro he
    have := congrArg (fun v : V => v 2) he
    norm_num [b] at this

/-!
## C. Cancellation at a stationary detector

The magnetic field of each plane wave contains an unknown constant matrix.
Subtracting a reference event allows one to test cancellation with just
the electric histories, propagation directions and one total magnetic sample.
-/

open ElectromagneticPotential

section

variable {ι : Type} [Fintype ι] {d : ℕ} {F : FreeSpace}
  {A : ι → ElectromagneticPotential d} {s : ι → Direction d}

/-- The contribution to the magnetic matrix determined by a direction and
electric vector, without the constant background. -/
def magneticContribution (F : FreeSpace) (s : Direction d)
    (e : EuclideanSpace ℝ (Fin d)) (ij : Fin d × Fin d) : ℝ :=
  1 / F.c.1 * (s.unit ij.2 * e ij.1 - s.unit ij.1 * e ij.2)

/-- Total magnetic change equals the change in the summed directional
contributions. No choice of the individual background matrices is needed. -/
lemma magnetic_change_sum (P : ∀ k, IsPlaneWave F (A k) (s k))
    (hA : ∀ k, ContDiff ℝ 2 (A k)) (x : Space d) (t u : Time) (ij : Fin d × Fin d) :
    (∑ k, (A k).magneticFieldMatrix F.c t x ij) -
      (∑ k, (A k).magneticFieldMatrix F.c u x ij) =
    (∑ k, magneticContribution F (s k) ((A k).electricField F.c t x) ij) -
      (∑ k, magneticContribution F (s k) ((A k).electricField F.c u x) ij) := by
  obtain ⟨i, j⟩ := ij
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨C, hC⟩ := (P k).magneticFieldMatrix_eq_propogator_cross_electricField (hA k) i j
  rw [hC, hC, add_sub_add_right_eq_sub]
  rfl

/-- A finite superposition is invisible exactly when the electric contributions
cancel, the total magnetic field vanishes once, and the directional contributions
have constant sum. This applies in particular to smooth vacuum plane waves. -/
lemma invisible_iff_directional_sum (P : ∀ k, IsPlaneWave F (A k) (s k))
    (hA : ∀ k, ContDiff ℝ 2 (A k)) (x : Space d) (u : Time) :
    (∀ t, (∑ k, (A k).electricField F.c t x) = 0 ∧
      ∀ ij, (∑ k, (A k).magneticFieldMatrix F.c t x ij) = 0) ↔
    (∀ t, (∑ k, (A k).electricField F.c t x) = 0) ∧
    (∀ ij, (∑ k, (A k).magneticFieldMatrix F.c u x ij) = 0) ∧
    ∀ t ij, (∑ k, magneticContribution F (s k) ((A k).electricField F.c t x) ij) =
      ∑ k, magneticContribution F (s k) ((A k).electricField F.c u x) ij := by
  constructor
  · intro h
    refine ⟨fun t => (h t).1, (h u).2, fun t ij => sub_eq_zero.mp ?_⟩
    rw [← magnetic_change_sum P hA x t u ij, (h t).2, (h u).2, sub_zero]
  · rintro ⟨he, hb, hw⟩ t
    refine ⟨he t, fun ij => ?_⟩
    have h := magnetic_change_sum P hA x t u ij
    rwa [hb, sub_zero, hw, sub_self] at h

end

/-!
## D. Independent temporal modes
-/

/-- For any collection of detector channels, expand each wave's trace in
a common linearly independent family of time signals. Invisibility is
equivalent to cancellation of the coefficients separately in every mode
and channel. Channels may include all electric and magnetic components. -/
lemma invisible_iff_mode_sums {ι κ J : Type} [Fintype ι] [Fintype κ]
    (trace : ι → Time → J → ℝ) (mode : κ → Time → ℝ) (a : ι → κ → J → ℝ)
    (hi : LinearIndependent ℝ mode)
    (hexp : ∀ i t j, trace i t j = ∑ k, a i k j * mode k t) :
    (∀ t j, (∑ i, trace i t j) = 0) ↔ ∀ k j, (∑ i, a i k j) = 0 := by
  have hsum (t : Time) (j : J) :
      (∑ i, trace i t j) = ∑ k, (∑ i, a i k j) * mode k t := by
    simp_rw [hexp, Finset.sum_mul]
    rw [Finset.sum_comm]
  constructor
  · intro h k j
    refine Fintype.linearIndependent_iff.mp hi (fun l => ∑ i, a i l j) ?_ k
    funext t
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      hsum] using h t j
  · intro h t j
    simp [hsum, h]

/-!
## E. A nonzero invisible superposition
-/

private def axisDirection (i : Fin 3) : Direction :=
  ⟨Space.basis i, Space.basis.orthonormal.1 i⟩

private def reverseDirection (s : Direction) : Direction :=
  ⟨-s.unit, by rw [norm_neg, s.norm]⟩

set_option maxHeartbeats 1600000 in
/-- Four quadratic plane waves in two opposite pairs give zero electric and
magnetic records for all time at the origin, yet have nonzero total electric
field one unit along the first axis. -/
lemma invisible_four (F : FreeSpace) :
    ∃ E B : Fin 4 → Time → Space → V, (∀ k, VacuumFields F (E k) (B k)) ∧
      (∀ t, (∑ k, E k t 0) = 0 ∧ (∑ k, B k t 0) = 0) ∧
      (∑ k, E k 0 (Space.basis 0) 2) ≠ 0 := by
  let s : Fin 4 → Direction := ![axisDirection 0, reverseDirection (axisDirection 0),
    axisDirection 1, reverseDirection (axisDirection 1)]
  let z : V := WithLp.toLp 2 ![0, 0, F.c.1]
  let x : V := WithLp.toLp 2 ![(1 : ℝ), 0, 0]
  let y : V := WithLp.toLp 2 ![0, (1 : ℝ), 0]
  let a : Fin 4 → V := ![z, z, -z, -z]
  let b : Fin 4 → V := ![-y, y, -x, x]
  let wave := fun (v : Fin 4 → V) (k : Fin 4) =>
    planeWave (fun u => u ^ 2 • v k) F.c (s k)
  have hc : F.μ₀ * F.ε₀ * F.c.1 * F.c.1 = 1 := by
    rw [mul_assoc (F.μ₀ * F.ε₀), ← sq, F.c_sq]
    field_simp
  refine ⟨wave a, wave b, ?_, ?_, ?_⟩
  · intro k
    refine polarized_vacuum F (s k) (a k) (b k) ?_ ?_ ?_ ?_
      (f := fun u => u ^ 2) (by fun_prop)
    · fin_cases k <;> norm_num [s, a, z, axisDirection, reverseDirection,
        Fin.sum_univ_succ, Space.basis_apply]
    · fin_cases k <;> norm_num [s, b, x, y, axisDirection, reverseDirection,
        Fin.sum_univ_succ, Space.basis_apply]
    · intro i
      fin_cases k <;> fin_cases i <;> norm_num [s, a, b, x, y, z, axisDirection,
        reverseDirection, Space.basis_apply, neg_mul, mul_neg, hc]
    · intro i
      fin_cases k <;> fin_cases i <;> norm_num [s, a, b, x, y, z, axisDirection,
        reverseDirection, Space.basis_apply]
  · intro t
    simp [wave, planeWave, a, b, Fin.sum_univ_succ, smul_neg]
  · norm_num [wave, planeWave, s, a, z, axisDirection, reverseDirection,
      inner_neg_right, Fin.sum_univ_succ, Space.basis_apply]

/-!
## F. Rigidity of three polarizations

We encode a field derivative as E' + i c B'. The two curl laws give an
eigenvector of cross product with the propagation direction. The dot product
below is complex bilinear. In three dimensions two orthogonal null vectors
for this form are proportional.
-/

open scoped Matrix

local notation "Z" => Fin 3 → ℂ

private def axis (s : Direction) : Z := fun i => s.unit i

private def Polar (s : Direction) (v : Z) : Prop :=
  axis s ⨯₃ v = (-Complex.I) • v

private lemma polar_null {s : Direction} {v : Z} (h : Polar s v) :
    v ⬝ᵥ v = 0 := by
  have he := dot_cross_self (axis s) v
  unfold Polar at h
  rw [h, dotProduct_smul, smul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)

private lemma polar_perp {s : Direction} {v : Z} (h : Polar s v) :
    axis s ⬝ᵥ v = 0 := by
  have he := dot_self_cross (axis s) v
  unfold Polar at h
  rw [h, dotProduct_smul, smul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)

private lemma parallel_of_cross_zero {v w : Z} (hv : v ≠ 0) (h : v ⨯₃ w = 0) :
    ∃ a : ℂ, a • v = w := by
  by_contra hn
  have hi : LinearIndependent ℂ ![v, w] := by
    rw [LinearIndependent.pair_iff' hv]
    exact fun a ha => hn ⟨a, ha⟩
  exact (crossProduct_ne_zero_iff_linearIndependent.mpr hi) h

private lemma null_parallel {v w : Z} (hv : v ⬝ᵥ v = 0) (hw : w ⬝ᵥ w = 0)
    (h : v ⬝ᵥ w = 0) : v ⨯₃ w = 0 := by
  by_contra hn
  have ha : (v ⨯₃ w) ⨯₃ v = 0 := by
    rw [cross_cross_eq_smul_sub_smul, dotProduct_comm w v, hv, h, zero_smul, zero_smul, sub_zero]
  have hb : (v ⨯₃ w) ⨯₃ w = 0 := by
    rw [cross_cross_eq_smul_sub_smul, hw, h, zero_smul, zero_smul, sub_zero]
  obtain ⟨a, ea⟩ := parallel_of_cross_zero hn ha
  apply hn
  calc
    v ⨯₃ w = (a • (v ⨯₃ w)) ⨯₃ w := congrArg (fun u => u ⨯₃ w) ea.symm
    _ = 0 := by rw [map_smul, LinearMap.smul_apply, hb, smul_zero]

private lemma polar_unique {s r : Direction} {v : Z}
    (hv : v ≠ 0) (hs : Polar s v) (hr : Polar r v) : s.unit = r.unit := by
  let d := axis s - axis r
  have hd : d ⬝ᵥ v = 0 := by
    unfold d
    rw [sub_dotProduct, polar_perp hs, polar_perp hr, sub_zero]
  have hc : d ⨯₃ v = 0 := by
    unfold d
    unfold Polar at hs hr
    rw [map_sub, LinearMap.sub_apply, hs,
      hr, sub_self]
  have he := cross_cross_eq_smul_sub_smul d v d
  rw [hc, map_zero, LinearMap.zero_apply, dotProduct_comm v d, hd, zero_smul, sub_zero] at he
  have hz := (smul_eq_zero.mp he.symm).resolve_right hv
  have hsum : ∑ i, (s.unit i - r.unit i) ^ 2 = 0 := by
    apply Complex.ofReal_injective
    simpa [d, axis, dotProduct, sq] using hz
  apply Space.eq_of_apply
  intro i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => sq_nonneg (s.unit j - r.unit j))).mp hsum i (Finset.mem_univ i)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)

private lemma polar_pair {s r : Direction} {v w : Z} (hv : v ≠ 0) (hw : w ≠ 0)
    (hs : Polar s v) (hr : Polar r w) (hn : (v + w) ⬝ᵥ (v + w) = 0) :
    s.unit = r.unit := by
  rw [add_dotProduct, dotProduct_add, dotProduct_add, polar_null hs, polar_null hr,
    dotProduct_comm w v, zero_add, add_zero] at hn
  have h : v ⬝ᵥ w = 0 := by
    rw [← two_mul] at hn
    exact (mul_eq_zero.mp hn).resolve_left (by norm_num)
  obtain ⟨a, ha⟩ := parallel_of_cross_zero hv (null_parallel (polar_null hs) (polar_null hr) h)
  apply polar_unique hw _ hr
  unfold Polar at hs ⊢
  rw [← ha, map_smul, hs, smul_comm]

private lemma direction_of_small_sum {ι : Type} [Fintype ι] (hn : Fintype.card ι ≤ 3)
    (s : ι → Direction) (v : ι → Z) (hp : ∀ i, Polar (s i) (v i))
    (hz : ∑ i, v i = 0) (i j : ι) (hi : v i ≠ 0) (hj : v j ≠ 0) :
    (s i).unit = (s j).unit := by
  classical
  by_cases h : j = i
  · rw [h]
  apply polar_pair hi hj (hp i) (hp j)
  let R := (Finset.univ.erase i).erase j
  have hj' : j ∈ Finset.univ.erase i := by simp [h]
  have hc : R.card ≤ 1 := by
    unfold R
    rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ]
    omega
  have hr : (∑ k ∈ R, v k) ⬝ᵥ (∑ k ∈ R, v k) = 0 := by
    by_cases he : R.card = 0
    · rw [Finset.card_eq_zero.mp he, Finset.sum_empty, zero_dotProduct]
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp (show R.card = 1 by omega)
    rw [hk, Finset.sum_singleton, polar_null (hp k)]
  have eq : v i + v j + (∑ k ∈ R, v k) = 0 := by
    unfold R
    rw [add_assoc, Finset.add_sum_erase _ _ hj', Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact hz
  rw [eq_neg_of_add_eq_zero_left eq, neg_dotProduct, dotProduct_neg, hr, neg_zero, neg_zero]

/-!
## G. From the curl laws to polarization
-/

/-- A differentiable pair of profiles travelling in one direction and
satisfying all four field equations. Constant offsets are allowed. -/
structure VacuumWave (F : FreeSpace) where
  /-- Direction of propagation. -/
  dir : Direction
  /-- Electric profile. -/
  e : ℝ → V
  /-- Magnetic profile. -/
  b : ℝ → V
  /-- Electric regularity. -/
  de : Differentiable ℝ e
  /-- Magnetic regularity. -/
  db : Differentiable ℝ b
  /-- The vacuum field equations. -/
  laws : VacuumFields F (planeWave e F.c dir) (planeWave b F.c dir)

private def encode (F : FreeSpace) (e b : V) : Z :=
  fun i => (e i : ℂ) + Complex.I * (F.c.1 : ℂ) * (b i : ℂ)

private lemma cross_component (a v : Z) (i : Fin 3) :
    (a ⨯₃ v) i = a (i+1) * v (i+2) - a (i+2) * v (i+1) := by
  fin_cases i <;> rfl

private lemma curl_profile {f : ℝ → V} (hf : Differentiable ℝ f) (F : FreeSpace)
    (s : Direction) (t : Time) (i : Fin 3) :
    (∇ ⨯ planeWave f F.c s t) 0 i =
      s.unit (i+1) * deriv f (-(F.c.1 * t.val)) (i+2) -
      s.unit (i+2) * deriv f (-(F.c.1 * t.val)) (i+1) := by
  simp only [Space.curl, PiLp.toLp_apply, planeWave_apply_space_deriv hf]
  simp only [Pi.smul_apply, smul_eq_mul, planeWave_eq, inner_zero_left,
    zero_sub, fderiv_eq_smul_deriv, one_smul]

private lemma wave_polar {F : FreeSpace} (w : VacuumWave F) (u : ℝ) :
    Polar w.dir (encode F (deriv w.e u) (deriv w.b u)) := by
  let t : Time := ⟨-u / F.c.1⟩
  have ht : -(F.c.1 * t.val) = u := by
    change -(F.c.1 * (-u / F.c.1)) = u
    rw [mul_div_cancel₀ _ F.c.val_ne_zero, neg_neg]
  obtain ⟨_, _, ha, hf⟩ := w.laws t 0
  have hspeed : F.c.1 * (F.μ₀ * (F.ε₀ * (-F.c.1))) = -1 := by
    have h : F.μ₀ * F.ε₀ * F.c.1 * F.c.1 = 1 := by
      rw [mul_assoc (F.μ₀ * F.ε₀), ← sq, F.c_sq]
      field_simp
    linear_combination -h
  funext i
  have a := congrArg (fun v : V => v i) ha
  have b := congrArg (fun v : V => v i) hf
  rw [planeWave_time_deriv w.de] at a
  rw [planeWave_time_deriv w.db] at b
  simp only [curl_profile w.db F, curl_profile w.de F] at a b
  simp only [Pi.smul_apply, PiLp.smul_apply,
    smul_eq_mul, PiLp.neg_apply, planeWave_eq, inner_zero_left, zero_sub,
    fderiv_eq_smul_deriv, one_smul] at a b
  simp only [ht] at a b
  rw [cross_component]
  simp only [axis, encode, Pi.smul_apply, smul_eq_mul]
  apply Complex.ext
  · simp
    linarith
  · simp
    linear_combination F.c.1 * a + deriv w.e u i * hspeed

end Electromagnetism.ThreeDimension
