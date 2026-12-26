/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module


public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.MaxwellianRate
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# From two Maxwellians to the fusion integral

The three-dimensional collision average reduces to the energy average at reduced mass.

## i. Overview

Use independent velocities in three dimensions in the common rest frame.
Assume each velocity density is normalized, with the zero-drift exponential
shape of `KineticTheory.VelocityDistribution.maxwellian` and a common positive
temperature in energy units. The proof works with arbitrary prefactors because
normalization determines the constant in the relative-energy law.

Translate to the velocity difference, complete the mass-weighted square, and
integrate out the shifted velocity. Radial integration and the energy substitution
then give the normalized energy law. The final observable is cross section times
relative speed. Use consistent units for mass, energy, speed and cross section.

## ii. Key results

- `relative_square` separates the center-of-mass and relative kinetic energies.
- `relative_average` gives the relative speed average of any integrable observable.
- `collision_rate_eq` identifies the two-velocity integral with `maxwellRate`.
- `peak_pair_rate` discharges integrability and evaluates the rate for a peak.

## iii. Table of contents

- A. Relative velocity
- B. Radial integration
- C. Collision average

## iv. References

* S. Atzeni and J. Meyer-ter-Vehn, The Physics of Inertial Fusion, section 1.4,
  equations 1.45 to 1.50. [ref: atzeni_2004_inertial_fusion]
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.DirectConverter

open MeasureTheory Real Set

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-!

## A. Relative velocity

-/

/-- Reduced mass of two ions. -/
def collisionMass (a b : ℝ) : ℝ := a * b / (a + b)

/-- Relative velocity density for independent draws from f and g. -/
def differenceLaw (f g : V → ℝ) (w : V) : ℝ := ∫ y, f y * g (y + w)

/-- Joint average of an observable of relative speed. -/
def pairAverage (f g : V → ℝ) (H : ℝ → ℝ) : ℝ :=
  ∫ y, ∫ x, f y * g x * H ‖x - y‖

variable {a b T A B : ℝ} {f g : V → ℝ}

lemma relative_square (ha : 0 < a) (hb : 0 < b) (y w : V) :
    a * ‖y‖ ^ 2 + b * ‖y + w‖ ^ 2 =
      (a + b) * ‖y + (b / (a + b)) • w‖ ^ 2 + collisionMass a b * ‖w‖ ^ 2 := by
  rw [norm_add_sq_real, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity), collisionMass]
  field_simp
  ring

lemma difference_shape (ha : 0 < a) (hb : 0 < b)
    (hf : ∀ y, f y = A * exp (-(a * ‖y‖ ^ 2 / (2 * T))))
    (hg : ∀ y, g y = B * exp (-(b * ‖y‖ ^ 2 / (2 * T)))) :
    ∃ C : ℝ, ∀ w, differenceLaw f g w =
      C * exp (-(collisionMass a b * ‖w‖ ^ 2 / (2 * T))) := by
  let h := fun y : V => A * B * exp (-((a + b) * ‖y‖ ^ 2 / (2 * T)))
  refine ⟨∫ y, h y, fun w => ?_⟩
  rw [differenceLaw, ← integral_add_right_eq_self h ((b / (a + b)) • w), ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with y
  rw [hf, hg, mul_mul_mul_comm, ← exp_add, ← neg_add, ← add_div, relative_square ha hb,
    add_div, neg_add, exp_add]
  unfold h
  ring

lemma difference_average (H : ℝ → ℝ)
    (hi : Integrable (fun p : V × V => f p.1 * g p.2 * H ‖p.2 - p.1‖)
      (volume.prod volume)) :
    pairAverage f g H = ∫ w, differenceLaw f g w * H ‖w‖ := by
  have hs : Integrable (fun p : V × V => f p.1 * g (p.1 + p.2) * H ‖p.2‖)
      (volume.prod volume) := by
    simpa only [Function.comp_def, add_sub_cancel_left] using
      (measurePreserving_prod_add volume volume).integrable_comp_of_integrable hi
  calc
    _ = ∫ y, ∫ w, f y * g (y + w) * H ‖w‖ := by
      apply integral_congr_ae
      filter_upwards with y
      simpa only [add_sub_cancel_left] using
        (integral_add_left_eq_self (μ := volume) (fun x => f y * g x * H ‖x - y‖) y).symm
    _ = _ := by
      rw [integral_integral_swap hs]
      simp_rw [differenceLaw, integral_mul_const]

lemma difference_normalized (hf : ∫ y, f y = 1) (hg : ∫ y, g y = 1) :
    ∫ w, differenceLaw f g w = 1 := by
  have hi : Integrable f := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans hf)
  have hj : Integrable g := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans hg)
  have h := difference_average (f := f) (g := g) (fun _ => 1)
    (by simpa only [mul_one] using hi.mul_prod hj)
  simpa only [pairAverage, mul_one, integral_const_mul, hg, hf] using h.symm

/-!

## B. Radial integration

-/

lemma radial_average (H : ℝ → ℝ) (A : ℝ) {v : ℝ} (hv : 0 < v) (ht : 0 < T) :
    (∫ w : V, A * exp (-(‖w‖ ^ 2 / (v ^ 2 * T))) * H ‖w‖) =
      3 * (volume : Measure V).real (Metric.ball 0 1) *
        (v ^ 3 * A * √π * T * √T / 4) *
          ∫ E in Ioi (0 : ℝ), H (v * √E) * relativeDensity T E := by
  rw [integral_fun_norm_addHaar (volume : Measure V)
    (fun x => A * exp (-(x ^ 2 / (v ^ 2 * T))) * H x)]
  simp only [finrank_euclideanSpace, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    smul_eq_mul, show 3 - 1 = (2 : ℕ) from rfl]
  have he := integral_comp_mul_left_Ioi'
    (fun x => x ^ 2 * (A * exp (-(x ^ 2 / (v ^ 2 * T))) * H x)) 0 hv
  rw [mul_zero, smul_eq_mul] at he
  rw [← he]
  conv_rhs => rw [← integral_comp_rpow_Ioi_of_pos (p := 2) (by norm_num)]
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, rpow_one, rpow_two, smul_eq_mul]
  rw [← mul_assoc 3, mul_assoc (3 * _)]
  congr 1
  rw [← integral_const_mul, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only [relativeDensity]
  rw [sqrt_sq (le_of_lt hx), show (v * x) ^ 2 / (v ^ 2 * T) = 1 / T * x ^ 2 by field_simp]
  field_simp
  ring

lemma normalized_radial (H : ℝ → ℝ) {v : ℝ} (hv : 0 < v) (ht : 0 < T)
    (hp : ∀ w, f w = A * exp (-(‖w‖ ^ 2 / (v ^ 2 * T))))
    (hn : ∫ w, f w = 1) :
    (∫ w, f w * H ‖w‖) = ∫ E in Ioi (0 : ℝ), H (v * √E) * relativeDensity T E := by
  have h := radial_average (fun _ => 1) A hv ht
  simp only [mul_one, one_mul, maxwell_normalized ht, ← hp, hn] at h
  simp_rw [hp]
  rw [radial_average H A hv ht, ← h, one_mul]

/-!

## C. Collision average

-/

/-- Speed at one unit of relative kinetic energy. -/
def relativeSpeed (a b : ℝ) : ℝ := √(2 / collisionMass a b)

lemma relative_speed_pos (ha : 0 < a) (hb : 0 < b) : 0 < relativeSpeed a b := by
  unfold relativeSpeed collisionMass
  positivity

variable (ha : 0 < a) (hb : 0 < b) (ht : 0 < T)
  (hf : ∀ y, f y = A * exp (-(a * ‖y‖ ^ 2 / (2 * T))))
  (hg : ∀ y, g y = B * exp (-(b * ‖y‖ ^ 2 / (2 * T))))
  (hn : ∫ y, f y = 1) (hm : ∫ y, g y = 1)

include ha hb ht hf hg hn hm in
/-- Push the joint velocity average onto the relative-energy axis. -/
lemma relative_average (H : ℝ → ℝ)
    (hi : Integrable (fun p : V × V => f p.1 * g p.2 * H ‖p.2 - p.1‖)
      (volume.prod volume)) :
    pairAverage f g H =
      ∫ E in Ioi (0 : ℝ), H (relativeSpeed a b * √E) * relativeDensity T E := by
  obtain ⟨C, hc⟩ := difference_shape ha hb hf hg
  rw [difference_average H hi]
  refine normalized_radial H (A := C) (relative_speed_pos ha hb) ht ?_
    (difference_normalized hn hm)
  intro w
  have hμ : 0 < collisionMass a b := by unfold collisionMass; positivity
  rw [hc, relativeSpeed, sq_sqrt (by positivity),
    show ‖w‖ ^ 2 / (2 / collisionMass a b * T) =
      collisionMass a b * ‖w‖ ^ 2 / (2 * T) by field_simp]

/-- Cross section evaluated at kinetic energy, multiplied by relative speed. -/
def collisionKernel (a b : ℝ) (σ : ℝ → ℝ) (r : ℝ) : ℝ :=
  σ (collisionMass a b * r ^ 2 / 2) * r

include ha hb ht hf hg hn hm in
/-- The two-velocity thermal collision rate equals the one-dimensional rate. -/
lemma collision_rate_eq (σ : ℝ → ℝ)
    (hi : Integrable (fun p : V × V =>
      f p.1 * g p.2 * collisionKernel a b σ ‖p.2 - p.1‖) (volume.prod volume)) :
    pairAverage f g (collisionKernel a b σ) = maxwellRate (relativeSpeed a b) σ T := by
  rw [relative_average ha hb ht hf hg hn hm _ hi, maxwellRate]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro E hE
  have hμ : 0 < collisionMass a b := by unfold collisionMass; positivity
  dsimp only [collisionKernel, relativeSpeed]
  rw [mul_pow, sq_sqrt (by positivity), sq_sqrt (le_of_lt hE),
    show collisionMass a b * (2 / collisionMass a b * E) / 2 = E by field_simp]

lemma peak_tail {x : ℝ} (hx : 0 ≤ x) {p : ℕ} (hp : 0 < p) :
    x * (x * exp (1 - x)) ^ p ≤ 2 * exp 1 := by
  have hu : x * exp (1 - x) ≤ 1 := by
    simpa [peakSection] using peak_le_height (s := 1) zero_le_one zero_lt_one 1 hx
  have hv := pow_le_pow_of_le_one (by positivity) hu (show 1 ≤ p from hp)
  rw [pow_one] at hv
  refine (mul_le_mul_of_nonneg_left hv hx).trans ?_
  rw [exp_sub]
  have hb := pow_div_factorial_le_exp x hx 2
  norm_num [Nat.factorial] at hb
  field_simp
  linarith

lemma peak_kernel_bound {s q r : ℝ} {p : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hs : 0 < s) (hq : 0 < q) (hp : 0 < p) (hr : 0 ≤ r) :
    ‖collisionKernel a b (peakSection s q p) r‖ ≤
      s + s * (2 * q / collisionMass a b) * (2 * exp 1) := by
  have hμ : 0 < collisionMass a b := by unfold collisionMass; positivity
  let E := collisionMass a b * r ^ 2 / 2
  have he : 0 ≤ E := by unfold E; positivity
  have hσ : 0 ≤ peakSection s q p E := by unfold peakSection; positivity
  have htail := peak_tail (div_nonneg he hq.le) hp
  rw [collisionKernel, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hσ hr)]
  refine (mul_le_mul_of_nonneg_left (show r ≤ 1 + r ^ 2 by nlinarith [sq_nonneg (r - 1)])
    hσ).trans ?_
  rw [mul_add, mul_one]
  refine add_le_add (peak_le_height hs.le hq p he) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left htail
    (show 0 ≤ s * (2 * q / collisionMass a b) by positivity))
  rw [peakSection, ← mul_assoc _ (E / q), show s * (2 * q / collisionMass a b) * (E / q) =
    s * r ^ 2 by unfold E; field_simp]
  exact le_of_eq (by unfold E; ring)

include ha hb ht hf hg hn hm in
/-- The peak model needs no additional joint integrability hypothesis. -/
lemma peak_pair_rate {s q : ℝ} {p : ℕ} (hs : 0 < s) (hq : 0 < q) (hp : 0 < p) :
    pairAverage f g (collisionKernel a b (peakSection s q p)) =
      T * peakYield (relativeSpeed a b) s q p T := by
  have hi : Integrable f := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans hn)
  have hj : Integrable g := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans hm)
  rw [← peak_rate_eq _ _ hq p ht]
  apply collision_rate_eq ha hb ht hf hg hn hm
  refine (hi.mul_prod hj).mul_bdd ?_ (Filter.Eventually.of_forall
    (fun z => peak_kernel_bound ha hb hs hq hp (norm_nonneg (z.2 - z.1))))
  apply Continuous.aestronglyMeasurable
  unfold collisionKernel peakSection
  fun_prop

end ClassicalMechanics.DirectConverter
