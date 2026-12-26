/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.QuantumMechanics.DynamicalCasimir
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Moving mirrors and dynamical Casimir work

Backwards reflection determines the outgoing Fourier coefficients of a massless scalar field.

## i. Overview

Use light travel time as the length coordinate. The left mirror is fixed at zero.
The right mirror is parametrized by its two null coordinates `u = t + L` and `p u = t - L`.
A positive minimum round trip bounds the number of reflections. Initially the length is
`a`. At the output slice the null interval is `[s, s + 2 b]` with length parameter `b`.
We use the static output basis with phase origin `s`. The common mode normalization cancels.

## ii. Key results

- `reflection` gives the Moore equation from the ray recursion.
- `projection_eq` separates annihilation and creation coefficients.
- `budget` expresses the work in terms of the reflected phase.
- `full_budget` characterizes convergence of the corrected work over all modes.

## iii. Table of contents

- A. Reflection at a moving boundary
- B. Projection onto outgoing modes
- C. Energy accounting

## iv. References

- https://arxiv.org/abs/2202.00745
-/

@[expose] public section

namespace QuantumMechanics.DynamicalCasimir

open Constants Real
noncomputable section

/-- A mirror parametrized by the advanced null coordinate, with a static initial history. -/
structure Mirror where
  /-- Initial one-way travel time. -/
  a : ℝ
  /-- Positive initial length. -/
  pos : 0 < a
  /-- Retarded coordinate of the reflection. -/
  p : ℝ → ℝ
  /-- Continuity of the mirror trajectory. -/
  cont : Continuous p
  /-- Causal ordering of reflected rays. -/
  mono : StrictMono p
  /-- The initial wall is at rest. -/
  initial : ∀ u ≤ a, p u = u - 2 * a
  /-- Uniform lower bound on a round trip. -/
  gap : ℝ
  /-- No collision of the two walls. -/
  gap_pos : 0 < gap
  /-- Each backwards step makes progress. -/
  step : ∀ u, p u ≤ u - gap

namespace Mirror

variable (M : Mirror)

/-!
## A. Reflection at a moving boundary
-/

/-- Trace back at most `n` times. Each reflection adds two units of phase coordinate. -/
def phase : ℕ → ℝ → ℝ
  | 0, u => u / M.a
  | n + 1, u => if u ≤ M.a then u / M.a else phase n (M.p u) + 2

lemma phase_initial (n : ℕ) {u : ℝ} (hu : u ≤ M.a) : M.phase n u = u / M.a := by
  cases n <;> simp [phase, hu]

lemma phase_continuous (n : ℕ) : Continuous (M.phase n) := by
  induction n with
  | zero => exact continuous_id.div_const _
  | succ n ih =>
    change Continuous (fun u => if u ≤ M.a then u / M.a else M.phase n (M.p u) + 2)
    refine Continuous.if_le (continuous_id.div_const _) ((ih.comp M.cont).add continuous_const)
      continuous_id continuous_const ?_
    intro x hx
    change x = M.a at hx
    subst x
    simp only [M.initial _ le_rfl]
    rw [M.phase_initial n (by linarith [M.pos]), sub_div, mul_div_cancel_right₀ _ M.pos.ne']
    ring

/-- Any two sufficient reflection depths give the same phase. -/
lemma stable (n m : ℕ) (u : ℝ) (hu : u ≤ M.a + n * M.gap) :
    M.phase (n + m) u = M.phase n u := by
  induction n generalizing u with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero] at hu
    rw [M.phase_initial _ hu, M.phase_initial _ hu]
  | succ n ih =>
    rw [Nat.succ_add, phase, phase]
    split
    · rfl
    · push_cast at hu
      rw [ih (M.p u) (by linarith [M.step u])]

lemma sufficient_depth (u : ℝ) : ∃ n : ℕ, u ≤ M.a + n * M.gap := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((u - M.a) / M.gap)
  exact ⟨n, by linarith [(div_lt_iff₀ M.gap_pos).mp hn]⟩

/-- Moore's equation holds throughout the covered part of the trajectory. -/
lemma reflection (n : ℕ) (u : ℝ) (hu : u ≤ M.a + n * M.gap) :
    M.phase n u = M.phase n (M.p u) + 2 := by
  rw [← M.stable n 1 u hu, phase]
  split
  · rename_i h
    rw [M.initial u h, M.phase_initial n (by linarith [M.pos]), sub_div,
      mul_div_cancel_right₀ _ M.pos.ne']
    ring
  · rfl

/-- Positive-frequency chiral factor of a mode, before normalization. -/
def wave (n j : ℕ) (u : ℝ) : ℂ := Complex.exp (-(j : ℂ) * π * Complex.I * M.phase n u)

/-- The difference of the two chiral factors vanishes at the moving mirror. -/
lemma dirichlet (n j : ℕ) (t L : ℝ) (hp : M.p (t + L) = t - L)
    (hu : t + L ≤ M.a + n * M.gap) :
    M.wave n j (t + L) - M.wave n j (t - L) = 0 := by
  unfold wave
  rw [M.reflection n _ hu, hp]
  push_cast
  have h := Complex.exp_int_mul_two_pi_mul_I (-(j : ℤ))
  push_cast at h
  rw [show -(j : ℂ) * π * Complex.I * ((M.phase n (t - L) : ℂ) + 2) =
    -(j : ℂ) * π * Complex.I * M.phase n (t - L) +
      -(j : ℂ) * (2 * π * Complex.I) by ring, Complex.exp_add, h, mul_one, sub_self]

/-!
## B. Projection onto outgoing modes
-/

/-- A final static cavity. The outgoing phase origin is the lower end of a null interval. -/
structure Slice (wall : Mirror) where
  /-- Start of the interval. -/
  s : ℝ
  /-- Final one-way travel time. -/
  b : ℝ
  /-- Positive final length. -/
  pos : 0 < b
  /-- The mirror stays at rest after the final reflection. -/
  rest : ∀ u ≥ s + 2 * b, wall.p u = u - 2 * b
  /-- Reflection depth. -/
  n : ℕ
  /-- All rays in the interval reach the initial static history. -/
  covers : s + 2 * b ≤ wall.a + n * wall.gap

variable {M : Mirror} (D : Slice M)

/-- The right endpoint of the output interval advances the phase by exactly two. -/
lemma output_period : M.phase D.n (D.s + 2 * D.b) = M.phase D.n D.s + 2 := by
  rw [M.reflection _ _ D.covers, D.rest _ le_rfl, add_sub_cancel_right]

/-- The incoming chiral mode in the outgoing coordinate. Indices start at zero. -/
def profile (j : ℕ) (x : ℝ) : ℂ :=
  M.wave D.n (j + 1) (D.s + D.b * x) / (√((j : ℝ) + 1) : ℂ)

/-- Positive-frequency Fourier extraction, including the inverse output normalization. -/
def kernel (i : ℕ) (x : ℝ) : ℂ :=
  (√((i : ℝ) + 1) : ℂ) / 2 * Complex.exp (((i : ℂ) + 1) * π * Complex.I * x)

/-- Coefficient multiplying the incoming annihilator. -/
def alpha (i j : ℕ) : ℂ := ∫ x in (0 : ℝ)..2, kernel i x * profile D j x

/-- Coefficient multiplying the incoming creator in the outgoing annihilator. -/
def beta (i j : ℕ) : ℂ := ∫ x in (0 : ℝ)..2, kernel i x * star (profile D j x)

lemma profile_continuous (j : ℕ) : Continuous (profile D j) := by
  unfold profile wave
  have h := M.phase_continuous D.n
  fun_prop

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N : ℕ}

/-- Project the full truncated chiral field before separating its two frequency signs. -/
def project (a c : Fin N → H) (i : ℕ) : H :=
  ∫ x in (0 : ℝ)..2, kernel i x • ∑ j : Fin N,
    (profile D j x • a j + star (profile D j x) • c j)

/-- The wall trajectory determines both matrices for arbitrary incoming vectors. -/
lemma projection_eq (a c : Fin N → H) (i : ℕ) :
    project D a c i = ∑ j : Fin N, (alpha D i j • a j + beta D i j • c j) := by
  have hk : Continuous (kernel i) := by unfold kernel; fun_prop
  have hf (j : Fin N) := (hk.mul (profile_continuous D j)).smul (continuous_const (y := a j))
  have hg (j : Fin N) := (hk.mul (profile_continuous D j).star).smul (continuous_const (y := c j))
  unfold project
  simp only [Finset.smul_sum, smul_add, smul_smul]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_add, intervalIntegral.integral_smul_const,
      intervalIntegral.integral_smul_const]
    · rfl
    · exact (hf j).intervalIntegrable _ _
    · exact (hg j).intervalIntegrable _ _
  · exact fun j _ ↦ ((hf j).add (hg j)).intervalIntegrable _ _

/-- The projected wall solution supplies all the data needed for the vacuum budget. -/
def mixing {v : Fin N → H} (hv : Orthonormal ℂ v) : VacuumMixing (Fin N) H where
  incoming _ := 0
  photon := v
  outgoing i := project D (fun _ => 0) v i
  α i j := alpha D i j
  β i j := beta D i j
  vacuum _ := rfl
  orthonormal := hv
  mixing i := projection_eq D _ _ i

/-!
## C. Energy accounting
-/

open VacuumMixing Filter Topology

/-- Angular frequency for a Dirichlet mode in a static cavity of travel time `b`. -/
def frequency (b : ℝ) (i : ℕ) : ℝ := ((i : ℝ) + 1) * π / b

/-- Energy in output mode `i` contributed by input mode `j`. -/
def channel (k : ℕ × ℕ) : ℝ := ℏ * frequency D.b k.1 * ‖beta D k.1 k.2‖ ^ 2

lemma channel_nonneg : 0 ≤ channel D := by
  intro k
  exact mul_nonneg (mul_nonneg ℏ_nonneg (by unfold frequency; have := D.pos; positivity))
    (sq_nonneg _)

/-- Finite section of the input and output modes. -/
def window (n : ℕ) := Finset.range n ×ˢ Finset.range n

lemma radiation_eq {v : Fin N → H} (hv : Orthonormal ℂ v) :
    (mixing D hv).radiation (fun i => frequency D.b i) =
      ∑ k ∈ window N, channel D k := by
  unfold radiation window channel
  rw [Finset.sum_product]
  simp only [mixing, Finset.mul_sum]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range]

/-- Drive required by the finite first law, including the zero-point shift.
No global energy identity is imposed on the Fourier coefficients. -/
lemma budget {v : Fin N → H} (hv : Orthonormal ℂ v) (drive loss : ℝ)
    (h : vacuumEnergy (fun i : Fin N => frequency M.a i) + drive =
      (mixing D hv).fieldEnergy (fun i => frequency D.b i) + loss) :
    drive = (∑ k ∈ window N, channel D k) + loss +
      (vacuumEnergy (fun i : Fin N => frequency D.b i) -
        vacuumEnergy (fun i : Fin N => frequency M.a i)) := by
  rw [← radiation_eq D hv]
  exact (mixing D hv).drive_eq _ _ _ _ h

/-- The square sections eventually contain every finite set of mode pairs. -/
lemma window_cofinal : Tendsto window atTop atTop := by
  refine tendsto_atTop.mpr fun s ↦ ?_
  filter_upwards [tendsto_finset_range.eventually (eventually_ge_atTop (s.image Prod.fst)),
    tendsto_finset_range.eventually (eventually_ge_atTop (s.image Prod.snd))] with n h₁ h₂
  exact Finset.subset_product.trans (Finset.product_subset_product h₁ h₂)

/-- A finite limit of the square sections forces unconditional summability.
Thus changing the order of the mode pairs cannot change the limiting energy. -/
lemma radiation_limit_iff (E : ℝ) :
    Tendsto (fun n => ∑ k ∈ window n, channel D k) atTop (𝓝 E) ↔ HasSum (channel D) E := by
  constructor
  · intro h
    obtain ⟨C, hC⟩ := h.bddAbove_range
    have hs : Summable (channel D) := by
      refine summable_of_sum_le (channel_nonneg D) (c := C) fun s ↦ ?_
      obtain ⟨n, hn⟩ := (window_cofinal.eventually (eventually_ge_atTop s)).exists
      exact (Finset.sum_le_sum_of_subset_of_nonneg hn
        (fun i _ _ ↦ channel_nonneg D i)).trans (hC ⟨n, rfl⟩)
    have ht : Tendsto (fun n => ∑ k ∈ window n, channel D k) atTop
        (𝓝 (∑' k, channel D k)) := hs.hasSum.comp window_cofinal
    rw [tendsto_nhds_unique h ht]
    exact hs.hasSum
  · intro h
    exact h.comp window_cofinal

/-- All-mode budget. Subtract the cutoff vacuum shift before passing to a limit.
No value is assigned to a divergent sum of zero-point energies. -/
lemma full_budget {v : (n : ℕ) → Fin n → H} (hv : ∀ n, Orthonormal ℂ (v n))
    (drive loss : ℕ → ℝ)
    (h : ∀ n, vacuumEnergy (fun i : Fin n => frequency M.a i) + drive n =
      (mixing D (hv n)).fieldEnergy (fun i => frequency D.b i) + loss n)
    (E : ℝ) :
    Tendsto (fun n => drive n - loss n -
      (vacuumEnergy (fun i : Fin n => frequency D.b i) -
        vacuumEnergy (fun i : Fin n => frequency M.a i))) atTop (𝓝 E) ↔
      HasSum (channel D) E := by
  rw [← radiation_limit_iff]
  have he (n : ℕ) := budget D (hv n) _ _ (h n)
  simp only [he, show ∀ a b c : ℝ, a + b + c - b - c = a from by intros; ring]

end Mirror
end
end QuantumMechanics.DynamicalCasimir
