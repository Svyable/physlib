/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.Thermodynamics.HeatNetwork.SpectralEuler

/-!
# Exact finite-time consensus and admissible step obstructions

## i. Overview

In a finite connected insulated network with absolutely summable Euler
increments, convergence to the conserved mean implies exact consensus after
finitely many steps. The finitely many active spectral coordinates must all have
been eliminated by a zero factor. A single slow nonzero mode can rule this out
under a uniform diagonal margin.

The three-body path exhibits the slow-mode obstruction even under the weak
step bound. The native two-body network attains the exact half-margin boundary.
The proofs concern discrete trajectories, not approximation of continuous flow.

## ii. Key results

- `finite_time_consensus_exact_iff`: limit versus exact finite-time consensus.
- `no_consensus_of_slow_mode`: admissible-step modal obstruction.
- `FiniteConsensusExamples.path_three_no_consensus`: three-body example.
- `FiniteConsensusExamples.coupled_margin_boundary`: sharp two-body margin.

## iii. Table of contents

- A. Exact finite-time consensus
- B. Step-cap mode obstruction
- C. Native examples

## iv. References

The complete finite spectral product classification is in
`Physlib.Thermodynamics.HeatNetwork.SpectralEuler`.
-/

@[expose] public section

open scoped BigOperators
open Finset Filter Topology

namespace Thermodynamics.HeatNetwork

noncomputable section

variable {ι : Type*} [Fintype ι] (N : HeatNetwork ι)

/-! ## A. Exact finite-time consensus -/

/-- Once a trajectory is constant at its conserved mean it remains there forever. -/
lemma exact_consensus_persists (h : ℕ → ℝ) (T : ℕ → ι → ℝ)
    (ht : ∀ n i, T (n + 1) i = T n i + h n * (N.inflow (T n) i / N.capacity i))
    (m : ℕ) (hm : ∀ i, T m i = N.mean (T 0)) :
    ∀ n, m ≤ n → ∀ i, T n i = N.mean (T 0) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hm
  | succ n _ ih =>
    intro i
    rw [ht]
    have hi : N.inflow (T n) i = 0 := by simp [inflow, ih]
    rw [hi, zero_div, mul_zero, add_zero, ih]

/-- Pairing with a uniform temperature is proportional to the mode's total heat. -/
lemma weightedPair_constant (v : ι → ℝ) (r : ℝ) :
    N.weightedPair v (fun _ => r) = r * N.heat v := by
  rw [weightedPair, heat, mul_sum]
  apply sum_congr rfl
  intro i _
  ring

/-- A constant eigenmode pairs with every temperature by its conserved heat. -/
lemma constant_mode_pair (v : ι → ℝ) (c : ℝ) (hv : ∀ i, v i = c) (T : ι → ℝ) :
    N.weightedPair v T = c * N.heat T := by
  rw [weightedPair, heat, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [hv]
  ring

variable [DecidableEq ι] [Nonempty ι]

/-- At finite total absolute step size, asymptotic consensus is equivalent to
exact consensus after some finite number of steps. -/
lemma finite_time_consensus_exact_iff (hconn : N.Connected)
    (h : ℕ → ℝ) (hs : Summable fun n => ‖h n‖) (T : ℕ → ι → ℝ)
    (ht : ∀ n i, T (n + 1) i = T n i + h n * (N.inflow (T n) i / N.capacity i)) :
    (∀ i, Tendsto (fun n => T n i) atTop (𝓝 (N.mean (T 0)))) ↔
      ∃ m, ∀ i, T m i = N.mean (T 0) := by
  let r := N.mean (T 0)
  let R : ι → ℝ := fun _ => r
  constructor
  · intro hlim
    have hkill := (N.finite_time_consensus_iff hconn h hs T ht).mp hlim
    have hR : N.heat R = N.heat (T 0) := by
      have hz := N.heat_sub_mean_eq_zero (T 0)
      rw [N.heat_sub_ref] at hz
      change (∑ i, N.capacity i * r) = N.heat (T 0)
      rw [← sum_mul]
      change N.heat (T 0) - (∑ i, N.capacity i) * r = 0 at hz
      linarith only [hz]
    have he (k : ι) : ∀ᶠ n : ℕ in atTop,
        N.weightedPair (N.physicalMode k) (T n) =
          N.weightedPair (N.physicalMode k) R := by
      by_cases hk : N.physicalEigenvalue k = 0
      · let i₀ : ι := Classical.choice ‹Nonempty ι›
        have hc (i : ι) : N.physicalMode k i = N.physicalMode k i₀ :=
          N.null_mode_constant (N.physicalMode k) hconn
            (fun j => by rw [N.physicalMode_eigen, hk, zero_mul]) i i₀
        apply Eventually.of_forall
        intro n
        rw [N.constant_mode_pair _ _ hc, N.constant_mode_pair _ _ hc,
          N.variable_euler_heat h T ht n, hR]
      · have hz : N.weightedPair (N.physicalMode k) R = 0 := by
          change N.weightedPair (N.physicalMode k) (fun _ => r) = 0
          rw [N.weightedPair_constant, N.eigenmode_heat_zero _ _ hk (N.physicalMode_eigen k),
            mul_zero]
        rcases hkill k hk with h0 | ⟨m, hm⟩
        · apply Eventually.of_forall
          intro n
          rw [N.mode_product _ _ (N.physicalMode_eigen k) h T ht n, h0, mul_zero, hz]
        · refine eventually_atTop.2 ⟨m + 1, fun n hn => ?_⟩
          have hp : (∏ j ∈ range n, (1 - N.physicalEigenvalue k * h j)) = 0 :=
            prod_eq_zero (mem_range.2 (Nat.lt_of_succ_le hn)) (by rw [hm, sub_self])
          rw [N.mode_product _ _ (N.physicalMode_eigen k) h T ht n, hp, zero_mul, hz]
    obtain ⟨m, hm⟩ := eventually_atTop.1 (Filter.eventually_all.2 he)
    refine ⟨m, fun i => ?_⟩
    change T m i = R i
    calc
      _ = ∑ k, N.weightedPair (N.physicalMode k) (T m) * N.physicalMode k i :=
        N.physicalMode_expansion (T m) i
      _ = ∑ k, N.weightedPair (N.physicalMode k) R * N.physicalMode k i := by
        apply sum_congr rfl
        intro k _
        rw [hm m le_rfl k]
      _ = _ := (N.physicalMode_expansion R i).symm
  · rintro ⟨m, hm⟩ i
    have he : (fun _ : ℕ => N.mean (T 0)) =ᶠ[atTop] (fun n => T n i) :=
      eventually_atTop.2 ⟨m, fun n hn => (N.exact_consensus_persists h T ht m hm n hn i).symm⟩
    exact tendsto_const_nhds.congr' he

/-! ## B. Step-cap mode obstruction -/

omit [DecidableEq ι] [Nonempty ι] in
/-- A single active eigenmode is enough to obstruct consensus if no step
can equal its reciprocal eigenvalue. -/
lemma no_consensus_of_no_reciprocal (v : ι → ℝ) (lam : ℝ)
    (hl : lam ≠ 0) (hv : ∀ i, N.generator v i = lam * v i)
    (h : ℕ → ℝ) (hs : Summable fun n => ‖h n‖)
    (hn : ∀ n, lam * h n ≠ 1) (T : ℕ → ι → ℝ)
    (ht : ∀ n i, T (n + 1) i = T n i + h n * (N.inflow (T n) i / N.capacity i))
    (ha : N.weightedPair v (T 0) ≠ 0) :
    ¬ ∀ i, Tendsto (fun n => T n i) atTop (𝓝 (N.mean (T 0))) := by
  intro hlim
  have hh := N.eigenmode_heat_zero v lam hl hv
  have hp : Tendsto (fun n => N.weightedPair v (T n)) atTop (𝓝 0) := by
    have he : N.weightedPair v (fun _ => N.mean (T 0)) = 0 := by
      rw [N.weightedPair_constant, hh, mul_zero]
    rw [← he]
    unfold weightedPair
    exact tendsto_finsetSum univ (fun i _ =>
      (hlim i).const_mul (N.capacity i * v i))
  rcases (N.modal_tendsto_zero_iff v lam hv h hs T ht).mp hp with h0 | ⟨n, hn'⟩
  · exact ha h0
  · exact hn n hn'

omit [Nonempty ι] in
/-- A rate larger than the mode's margin-adjusted rate prevents any reciprocal
step from being admissible, regardless of which time schedule is chosen. -/
lemma no_consensus_of_slow_mode (v : ι → ℝ) (lam eta : ℝ)
    (hl : 0 < lam) (hv : ∀ i, N.generator v i = lam * v i)
    (i : ι) (hslow : lam * (1 - eta) < N.exitRate i)
    (h : ℕ → ℝ) (hs : Summable fun n => ‖h n‖)
    (hm : ∀ n j, h n * N.exitRate j ≤ 1 - eta)
    (T : ℕ → ι → ℝ)
    (ht : ∀ n i, T (n + 1) i = T n i + h n * (N.inflow (T n) i / N.capacity i))
    (ha : N.weightedPair v (T 0) ≠ 0) :
    ¬ ∀ j, Tendsto (fun n => T n j) atTop (𝓝 (N.mean (T 0))) := by
  apply N.no_consensus_of_no_reciprocal v lam hl.ne' hv h hs _ T ht ha
  intro n hk
  have hp : 0 < h n := by
    by_contra! hn
    have hz := mul_nonpos_of_nonneg_of_nonpos hl.le hn
    linarith only [hz, hk]
  have hh := mul_lt_mul_of_pos_left hslow hp
  have he : h n * (lam * (1 - eta)) = 1 - eta := by
    rw [← mul_assoc, mul_comm (h n) lam, hk, one_mul]
  rw [he] at hh
  exact (not_lt_of_ge (hm n i)) hh

omit [Nonempty ι] in
/-- Quotient form of the step-cap obstruction when the diagonal margin is below one. -/
lemma no_consensus_of_slow_mode_div (v : ι → ℝ) (lam eta : ℝ)
    (hl : 0 < lam) (hv : ∀ i, N.generator v i = lam * v i)
    (i : ι) (hη : eta < 1) (hslow : lam < N.exitRate i / (1 - eta))
    (h : ℕ → ℝ) (hs : Summable fun n => ‖h n‖)
    (hm : ∀ n j, h n * N.exitRate j ≤ 1 - eta)
    (T : ℕ → ι → ℝ)
    (ht : ∀ n i, T (n + 1) i = T n i + h n * (N.inflow (T n) i / N.capacity i))
    (ha : N.weightedPair v (T 0) ≠ 0) :
    ¬ ∀ j, Tendsto (fun n => T n j) atTop (𝓝 (N.mean (T 0))) :=
  N.no_consensus_of_slow_mode v lam eta hl hv i
    ((lt_div_iff₀ (sub_pos.mpr hη)).mp hslow) h hs hm T ht ha

end

/-! ## C. Native examples -/

namespace FiniteConsensusExamples

noncomputable section

/-- The unit-capacity three-body conducting path. -/
def pathThree : HeatNetwork (Fin 3) where
  capacity := fun _ => 1
  conductance := fun i j => if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0
  capacity_pos := fun _ => zero_lt_one
  conductance_nonneg := fun _ _ => by split <;> norm_num
  conductance_symm := fun i j => by simp [or_comm]

lemma path_three_connected : pathThree.Connected := by
  let R : Fin 3 → Fin 3 → Prop := fun i j => 0 < pathThree.conductance i j
  have h01 : Relation.ReflTransGen R 0 1 := .single (by norm_num [R, pathThree])
  have h10 : Relation.ReflTransGen R 1 0 := .single (by norm_num [R, pathThree])
  have h12 : Relation.ReflTransGen R 1 2 := .single (by norm_num [R, pathThree])
  have h21 : Relation.ReflTransGen R 2 1 := .single (by norm_num [R, pathThree])
  intro i j
  change Relation.ReflTransGen R i j
  fin_cases i <;> fin_cases j
  all_goals first
    | exact .refl
    | exact h01
    | exact h10
    | exact h12
    | exact h21
    | exact h01.trans h12
    | exact h21.trans h10

/-- Antisymmetric endpoint mode of the unit path. -/
def pathMode (i : Fin 3) : ℝ := if i = 0 then 1 else if i = 2 then -1 else 0

lemma path_mode_eigen (i : Fin 3) : pathThree.generator pathMode i = pathMode i := by
  fin_cases i <;> norm_num [generator, inflow, pathThree, pathMode, Fin.sum_univ_succ]

lemma path_center_exit : pathThree.exitRate 1 = 2 := by
  norm_num [exitRate, eulerRate, pathThree, Fin.sum_univ_succ]

lemma path_mode_pair (T : Fin 3 → ℝ) :
    pathThree.weightedPair pathMode T = T 0 - T 2 := by
  norm_num [weightedPair, pathThree, pathMode, Fin.sum_univ_succ]
  ring

/-- For unequal initial endpoint temperatures, even the weak CFL cap prevents
consensus in finite cumulative absolute time. -/
lemma path_three_no_consensus (eta : ℝ) (hη : 0 ≤ eta) (h : ℕ → ℝ)
    (hs : Summable fun n => ‖h n‖) (hm : ∀ n j, h n * pathThree.exitRate j ≤ 1 - eta)
    (T : ℕ → Fin 3 → ℝ)
    (ht : ∀ n i, T (n + 1) i =
      T n i + h n * (pathThree.inflow (T n) i / pathThree.capacity i))
    (ha : T 0 0 ≠ T 0 2) :
    ¬ ∀ i, Tendsto (fun n => T n i) atTop (𝓝 (pathThree.mean (T 0))) := by
  apply pathThree.no_consensus_of_slow_mode pathMode 1 eta zero_lt_one
    (fun i => by rw [path_mode_eigen, one_mul]) 1 _ h hs hm T ht
  · rw [path_mode_pair]
    exact sub_ne_zero.mpr ha
  · rw [path_center_exit, one_mul]
    linarith

open Examples

/-- Difference mode of the native connected two-body network. -/
def coupledMode (i : Bool) : ℝ := if i then 1 else -1

lemma coupled_mode_eigen (i : Bool) :
    coupled.generator coupledMode i = 2 * coupledMode i := by
  cases i <;> norm_num [generator, inflow, coupled, coupledMode, Fintype.sum_bool]

lemma coupled_mode_pair (T : Bool → ℝ) :
    coupled.weightedPair coupledMode T = T true - T false := by
  norm_num [weightedPair, coupled, coupledMode, Fintype.sum_bool]
  ring

/-- Above margin one half, even a connected pair with unequal temperatures
cannot converge using summable increments. -/
lemma coupled_margin_obstruction (eta : ℝ) (hη : 1 / 2 < eta) (h : ℕ → ℝ)
    (hs : Summable fun n => ‖h n‖) (hm : ∀ n j, h n * coupled.exitRate j ≤ 1 - eta)
    (T : ℕ → Bool → ℝ)
    (ht : ∀ n i, T (n + 1) i = T n i + h n * (coupled.inflow (T n) i / coupled.capacity i))
    (ha : T 0 true ≠ T 0 false) :
    ¬ ∀ i, Tendsto (fun n => T n i) atTop (𝓝 (coupled.mean (T 0))) := by
  apply coupled.no_consensus_of_slow_mode coupledMode 2 eta (by norm_num)
    coupled_mode_eigen true _ h hs hm T ht
  · rw [coupled_mode_pair]
    exact sub_ne_zero.mpr ha
  · norm_num [coupled, exitRate, eulerRate, Fintype.sum_bool]
    linarith

/-- One half-unit increment followed by zero increments. -/
def boundaryStep (n : ℕ) : ℝ := if n = 0 then 1 / 2 else 0

/-- The corresponding actual trajectory from an arbitrary initial profile. -/
def boundaryTrajectory (T : Bool → ℝ) (n : ℕ) (i : Bool) : ℝ :=
  if n = 0 then T i else coupled.mean T

/-- Margin one half is attained by an actual, absolutely summable schedule,
and every initial profile is exactly at its mean after the first step. -/
lemma coupled_margin_boundary (T : Bool → ℝ) :
    (Summable fun n => ‖boundaryStep n‖) ∧
      (∀ n i, boundaryStep n * coupled.exitRate i ≤ 1 - (1 / 2 : ℝ)) ∧
      (∀ n i, boundaryTrajectory T (n + 1) i = boundaryTrajectory T n i +
        boundaryStep n *
          (coupled.inflow (boundaryTrajectory T n) i / coupled.capacity i)) ∧
      (∀ i, boundaryTrajectory T 1 i = coupled.mean T) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine summable_of_ne_finset_zero (s := {0}) (fun n hn => ?_)
    simp [boundaryStep, show n ≠ 0 by simpa using hn]
  · intro n i
    cases n with
    | zero => exact coupled_half_step_margin i
    | succ n => norm_num [boundaryStep]
  · intro n i
    cases n with
    | zero =>
      have h0 : boundaryTrajectory T 0 = T := by funext j; simp [boundaryTrajectory]
      rw [h0]
      simpa [boundaryTrajectory, boundaryStep] using (coupled_half_step T i).symm
    | succ n => simp [boundaryTrajectory, boundaryStep]
  · intro i
    simp [boundaryTrajectory]

end

end FiniteConsensusExamples

end Thermodynamics.HeatNetwork
