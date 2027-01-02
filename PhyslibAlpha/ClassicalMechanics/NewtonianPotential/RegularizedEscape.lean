/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.ClassicalMechanics.PointParticle.NewtonianSystem.KineticEnergy
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

/-!
# Uniform finite-horizon bounds from a lower interaction-energy floor

An exact conditional obstruction to finite-time positional escape: positive finite
masses, conservation of total energy, and a uniform lower bound on the interaction
potential imply bounded speed. A differentiable trajectory on a half-open finite
interval then remains bounded by the mean-value inequality.

In particular a Plummer-softened pair interaction with fixed positive softening
has the required floor. The singular point Newton potential does not have it.
This changes a premise of the Newtonian problem, not a refutation of its solutions.
No existence, uniqueness, continuation, or physical finite-size model is asserted.

Motivation: OpenAI, *Sharp phase-volume thresholds for Newtonian explosion and
superhyperbolic escape*, family 391, pinned release a2bbc6fd79ca59f967fa6599169d1e688ca75185.
Classical mechanical energy estimate and Plummer regularization; no priority claim.
AI-assisted source.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace ClassicalMechanics.PointParticle.RegularizedEscape

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- The conserved energy and uniform potential floor bound each particle's speed.
The sum convention agrees with native NewtonianSystem kinetic energy. -/
theorem speed_le (m : ι → ℝ) (v : ι → E) (hm : ∀ i, 0 < m i)
    (H L U : ℝ) (hU : L ≤ U) (henergy : (∑ i, m i * ‖v i‖^2 / 2) + U = H)
    (i : ι) : ‖v i‖ ≤ Real.sqrt (2 * (H-L) / m i) := by
  classical
  have hk : m i * ‖v i‖^2 / 2 ≤ ∑ j, m j * ‖v j‖^2 / 2 :=
    Finset.single_le_sum (f := fun j : ι => m j * ‖v j‖^2 / 2)
      (fun j _ => div_nonneg (mul_nonneg (hm j).le (sq_nonneg _)) (by norm_num))
      (Finset.mem_univ i)
  apply Real.le_sqrt_of_sq_le
  apply (le_div_iff₀ (hm i)).2
  nlinarith only [hk, hU, henergy]

/-- The constant speed cap from the energy floor and individual mass. -/
def speedCap (H L m : ℝ) : ℝ := Real.sqrt (2 * (H-L) / m)

/-- On a half-open interval, the derivative bound controls each displacement.
The quantified energy and derivative hypotheses concern that interval only. -/
theorem displacement_le (m : ι → ℝ) (x v : ι → ℝ → E)
    (U : ℝ → ℝ) (H L T : ℝ) (hm : ∀ i, 0 < m i) (hT : 0 < T)
    (hU : ∀ t ∈ Set.Ico 0 T, L ≤ U t)
    (henergy : ∀ t ∈ Set.Ico 0 T, (∑ i, m i * ‖v i t‖^2 / 2) + U t = H)
    (hderiv : ∀ i t, t ∈ Set.Ico 0 T →
      HasDerivWithinAt (x i) (v i t) (Set.Ico 0 T) t)
    (i : ι) (t : ℝ) (ht : t ∈ Set.Ico 0 T) :
    ‖x i t - x i 0‖ ≤ t * speedCap H L (m i) := by
  have hb : ∀ s ∈ Set.Ico 0 T, ‖v i s‖ ≤ speedCap H L (m i) := by
    intro s hs
    exact speed_le m (fun j => v j s) hm H L (U s) (hU s hs) (henergy s hs) i
  have h0 : (0 : ℝ) ∈ Set.Ico 0 T := ⟨le_rfl, hT⟩
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (hderiv i) hb (convex_Ico 0 T) h0 ht
  simpa [Real.norm_eq_abs, abs_of_nonneg ht.1, mul_comm] using h

/-- Individual position bound for every instant before the finite horizon. -/
theorem position_le (m : ι → ℝ) (x v : ι → ℝ → E)
    (U : ℝ → ℝ) (H L T : ℝ) (hm : ∀ i, 0 < m i) (hT : 0 < T)
    (hU : ∀ t ∈ Set.Ico 0 T, L ≤ U t)
    (henergy : ∀ t ∈ Set.Ico 0 T, (∑ i, m i * ‖v i t‖^2 / 2) + U t = H)
    (hderiv : ∀ i t, t ∈ Set.Ico 0 T →
      HasDerivWithinAt (x i) (v i t) (Set.Ico 0 T) t)
    (i : ι) (t : ℝ) (ht : t ∈ Set.Ico 0 T) :
    ‖x i t‖ ≤ ‖x i 0‖ + T * speedCap H L (m i) := by
  have hd := displacement_le m x v U H L T hm hT hU henergy hderiv i t ht
  have hc : t * speedCap H L (m i) ≤ T * speedCap H L (m i) :=
    mul_le_mul_of_nonneg_right ht.2.le (Real.sqrt_nonneg _)
  calc
    ‖x i t‖ = ‖(x i t - x i 0) + x i 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖x i t - x i 0‖ + ‖x i 0‖ := norm_add_le _ _
    _ ≤ _ := by linarith only [hd, hc]

/-- One uniform finite bound controls every particle and every pair distance
throughout the half-open horizon. This is positional boundedness, not an ODE
continuation theorem. -/
theorem bounded_horizon (m : ι → ℝ) (x v : ι → ℝ → E)
    (U : ℝ → ℝ) (H L T : ℝ) (hm : ∀ i, 0 < m i) (hT : 0 < T)
    (hU : ∀ t ∈ Set.Ico 0 T, L ≤ U t)
    (henergy : ∀ t ∈ Set.Ico 0 T, (∑ i, m i * ‖v i t‖^2 / 2) + U t = H)
    (hderiv : ∀ i t, t ∈ Set.Ico 0 T →
      HasDerivWithinAt (x i) (v i t) (Set.Ico 0 T) t) :
    ∃ R : ℝ, 0 ≤ R ∧ (∀ t ∈ Set.Ico 0 T, ∀ i, ‖x i t‖ ≤ R) ∧
      ∀ t ∈ Set.Ico 0 T, ∀ i j, ‖x i t - x j t‖ ≤ 2*R := by
  classical
  let R := ∑ i, (‖x i 0‖ + T * speedCap H L (m i))
  have hn (i : ι) : 0 ≤ ‖x i 0‖ + T * speedCap H L (m i) := by
    unfold speedCap
    positivity
  have hb : ∀ t ∈ Set.Ico 0 T, ∀ i, ‖x i t‖ ≤ R := by
    intro t ht i
    exact (position_le m x v U H L T hm hT hU henergy hderiv i t ht).trans
      (Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i))
  refine ⟨R, Finset.sum_nonneg (fun i _ => hn i), hb, ?_⟩
  intro t ht i j
  exact (norm_sub_le _ _).trans (by linarith only [hb t ht i, hb t ht j])

/-- Plummer-softened scalar pair potential. Fixed positive softening is the
essential premise in the bound below. -/
def plummerPair (G mi mj eps r : ℝ) : ℝ :=
  -(G*mi*mj) / Real.sqrt (r^2 + eps^2)

/-- A positive softening length gives a uniform pair potential floor,
even at zero separation. -/
theorem plummerPair_floor (G mi mj eps r : ℝ) (hG : 0 ≤ G)
    (hi : 0 ≤ mi) (hj : 0 ≤ mj) (heps : 0 < eps) :
    -(G*mi*mj) / eps ≤ plummerPair G mi mj eps r := by
  have hden : eps ≤ Real.sqrt (r^2 + eps^2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg r])
  have hdpos : 0 < Real.sqrt (r^2 + eps^2) := heps.trans_le hden
  have hratio : G*mi*mj / Real.sqrt (r^2 + eps^2) ≤ G*mi*mj / eps :=
    (div_le_div_iff₀ hdpos heps).2 (mul_le_mul_of_nonneg_left hden (by positivity))
  unfold plummerPair
  simpa only [neg_div] using neg_le_neg hratio

/-- The pair floor is attained at zero separation. -/
theorem plummerPair_floor_attained (G mi mj eps : ℝ) (heps : 0 < eps) :
    plummerPair G mi mj eps 0 = -(G*mi*mj)/eps := by
  simp [plummerPair, Real.sqrt_sq heps.le]

omit [Fintype ι] [NormedSpace ℝ E] in
/-- The finite pair sum inherits a constant floor. The caller supplies the
finite pair set (usually unordered pairs counted once). -/
theorem plummerSum_floor (pairs : Finset (ι × ι)) (m : ι → ℝ)
    (q : ι → E) (G eps : ℝ) (hm : ∀ i, 0 ≤ m i) (hG : 0 ≤ G) (heps : 0 < eps) :
    (∑ p ∈ pairs, -(G*m p.1*m p.2)/eps) ≤
      ∑ p ∈ pairs, plummerPair G (m p.1) (m p.2) eps ‖q p.1 - q p.2‖ := by
  exact Finset.sum_le_sum (fun p _ => plummerPair_floor G (m p.1) (m p.2) eps
    ‖q p.1 - q p.2‖ hG (hm _) (hm _) heps)

/-- Direct Plummer specialization: conservation under the softened pair sum
is sufficient for a common finite position and diameter bound. -/
theorem plummer_bounded_horizon (pairs : Finset (ι × ι)) (m : ι → ℝ)
    (x v : ι → ℝ → E) (G eps H T : ℝ)
    (hm : ∀ i, 0 < m i) (hG : 0 ≤ G) (heps : 0 < eps) (hT : 0 < T)
    (henergy : ∀ t ∈ Set.Ico 0 T,
      (∑ i, m i * ‖v i t‖^2 / 2) +
        (∑ p ∈ pairs, plummerPair G (m p.1) (m p.2) eps ‖x p.1 t - x p.2 t‖) = H)
    (hderiv : ∀ i t, t ∈ Set.Ico 0 T →
      HasDerivWithinAt (x i) (v i t) (Set.Ico 0 T) t) :
    ∃ R : ℝ, 0 ≤ R ∧ (∀ t ∈ Set.Ico 0 T, ∀ i, ‖x i t‖ ≤ R) ∧
      ∀ t ∈ Set.Ico 0 T, ∀ i j, ‖x i t - x j t‖ ≤ 2*R := by
  apply bounded_horizon m x v
    (fun t => ∑ p ∈ pairs, plummerPair G (m p.1) (m p.2) eps ‖x p.1 t - x p.2 t‖)
    H (∑ p ∈ pairs, -(G*m p.1*m p.2)/eps) T hm hT ?_ henergy hderiv
  intro t _
  exact plummerSum_floor pairs m (fun i => x i t) G eps (fun i => (hm i).le) hG heps

/-- Native point-particle client using the actual Physlib kinetic-energy definition.
Conservation and the potential floor are explicit hypotheses, not inferred from
Newton's laws alone. -/
theorem system_speed_le {d : ℕ} (S : NewtonianSystem d) (H L U t : ℝ)
    (hU : L ≤ U) (henergy : S.kineticEnergy t + U = H) (p : S.Particle) :
    ‖p.velocity t‖ ≤ speedCap H L p.mass.val := by
  classical
  apply speed_le (fun q : S.Particle => q.mass.val) (fun q => q.velocity t)
    (fun q => q.mass.property) H L U hU ?_ p
  simpa only [NewtonianSystem.kineticEnergy_eq_sum,
    NewtonianSystem.Particle.kineticEnergy_eq] using henergy

end ClassicalMechanics.PointParticle.RegularizedEscape
