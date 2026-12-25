/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.ClassicalMechanics.Kuramoto.Triangle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.FieldSimp

/-!
# Transverse linear contraction of a drifting Kuramoto triangle

## i. Overview

The two spoke weights are normalized to one, the outer edge has weight
`h / 2`, and the frequencies are `(-b, b, 0)`. When the drift on the
symmetric circle is positive, the transverse linear comparison has a
one-turn exponential factor controlled by folding all four quadrants.
Removing the outer edge leaves the connected two-spoke graph but cancels
this linear contraction. No nonlinear return-map assertion is made.

## ii. Key results

- `weighted_velocity`: the centered two-coordinate equations.
- `foldedKernel_eq`: the exact four-term rational identity.
- `foldedKernel_lower`: its uniform pointwise lower bound.
- `transverseIntegral_lower`: the integrated one-turn bound.
- `linearMultiplier_lt_one`: strict linear contraction for a positive outer edge.

## iii. Table of contents

- A. Centered phase coordinates
- B. Four-quadrant cancellation and comparison
- C. The one-turn integral
- D. Actual transverse linear equation

## iv. References

* Chiba and Pazó, Stability of an [N/2]-dimensional invariant torus in the Kuramoto model
  at small coupling, Physica D (2009), section 4.1, [arXiv:0903.4840](https://arxiv.org/abs/0903.4840).
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators
namespace ClassicalMechanics.KuramotoTriangle

/-!
## A. Centered phase coordinates
-/

/-- The middle oscillator is joined to both outer oscillators with unit weight;
the direct outer edge has weight `h / 2`. -/
noncomputable def weightedNetwork (b h : ℝ) (hh : 0 ≤ h) : KuramotoNetwork (Fin 3) where
  frequency := ![-b, b, 0]
  coupling i j := if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then h / 2 else 1
  coupling_nonneg i j := by split <;> positivity
  coupling_symm i j := by fin_cases i <;> fin_cases j <;> simp

/-- Relative phases in the zero-total-phase frame. -/
def centeredPhases (m d : ℝ) : Fin 3 → ℝ := ![m-d,m+d,-2*m]

/-- The actual network velocity in centered half-difference and half-sum coordinates. -/
lemma weighted_velocity (b h m d : ℝ) (hh : 0 ≤ h) :
    let S := weightedNetwork b h hh
    let v := S.phaseVelocity (centeredPhases m d)
    (v 1 - v 0) / 2 = b - Real.sin d * (Real.cos (3*m) + h*Real.cos d) ∧
    (v 0 + v 1) / 2 = -Real.cos d * Real.sin (3*m) := by
  dsimp
  have h0 : (weightedNetwork b h hh).phaseVelocity (centeredPhases m d) 0 =
      -b + h/2*Real.sin (2*d) + Real.sin (d-3*m) := by
    simp [weightedNetwork, KuramotoNetwork.phaseVelocity, Fin.sum_univ_three, centeredPhases,
      show m + d - (m - d) = 2*d by ring]
    ring_nf
  have h1 : (weightedNetwork b h hh).phaseVelocity (centeredPhases m d) 1 =
      b - h/2*Real.sin (2*d) - Real.sin (d+3*m) := by
    simp [weightedNetwork, KuramotoNetwork.phaseVelocity, Fin.sum_univ_three, centeredPhases,
      show m-d-(m+d) = -(2*d) by ring, Real.sin_neg]
    ring_nf
    rw [show -d-m*3 = -(d+m*3) by ring, Real.sin_neg]
    ring
  rw [h0,h1,Real.sin_two_mul,Real.sin_sub,Real.sin_add]
  constructor <;> ring

/-- The connected two-spoke control: the coupling between the outer oscillators
is zero, while both spoke couplings remain one. -/
lemma zero_outer_edge (b : ℝ) :
    (weightedNetwork b 0 (by norm_num)).coupling 0 1 = 0 ∧
    (weightedNetwork b 0 (by norm_num)).coupling 0 2 = 1 ∧
    (weightedNetwork b 0 (by norm_num)).coupling 1 2 = 1 := by
  norm_num [weightedNetwork]

/-!
## B. Four-quadrant cancellation and comparison
-/

/-- Positive angular drift on the symmetric circle is the no-stationary-point premise. -/
noncomputable def slipDrift (b h t : ℝ) : ℝ :=
  b - Real.sin t * (1 + h * Real.cos t)

/-- The transverse linear coefficient in angular-progress coordinates, divided by -3. -/
noncomputable def transverseIntegrand (b h t : ℝ) : ℝ := Real.cos t / slipDrift b h t

/-- The four signed contributions after pairing reflected quadrants. -/
noncomputable def foldedKernel (b h s c : ℝ) : ℝ :=
  c/(b-s*(1+h*c)) - c/(b-s*(1-h*c)) -
    c/(b+s*(1-h*c)) + c/(b+s*(1+h*c))

/-- The cancellation exposes one factor of the direct outer-edge weight. -/
lemma foldedKernel_eq (b h s c : ℝ)
    (h₁ : b-s*(1+h*c) ≠ 0) (h₂ : b-s*(1-h*c) ≠ 0)
    (h₃ : b+s*(1-h*c) ≠ 0) (h₄ : b+s*(1+h*c) ≠ 0) :
    foldedKernel b h s c =
      8*h*b*s^2*c^2 / (((b-s)^2-h^2*s^2*c^2)*((b+s)^2-h^2*s^2*c^2)) := by
  have hp : (b-s)^2-h^2*s^2*c^2 = (b-s*(1+h*c))*(b-s*(1-h*c)) := by ring
  have hm : (b+s)^2-h^2*s^2*c^2 = (b+s*(1-h*c))*(b+s*(1+h*c)) := by ring
  have key (u v w z : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (hz : z ≠ 0) :
      c/u-c/v-c/w+c/z = c*(v*w*z-u*w*z-u*v*z+u*v*w)/(u*v*w*z) := by
    field_simp [hu,hv,hw,hz]
  unfold foldedKernel
  rw [key _ _ _ _ h₁ h₂ h₃ h₄,hp,hm]
  congr 1 <;> ring

/-- The positive four drift denominators justify the tariff comparison. -/
lemma foldedKernel_lower (b h s c : ℝ) (hb : 0 < b) (hh : 0 ≤ h)
    (h₁ : 0 < b-s*(1+h*c)) (h₂ : 0 < b-s*(1-h*c))
    (h₃ : 0 < b+s*(1-h*c)) (h₄ : 0 < b+s*(1+h*c)) :
    8*h*s^2*c^2 / b^3 ≤ foldedKernel b h s c := by
  let P := (b-s)^2-h^2*s^2*c^2
  let Q := (b+s)^2-h^2*s^2*c^2
  have hp : P = (b-s*(1+h*c))*(b-s*(1-h*c)) := by dsimp [P]; ring
  have hq : Q = (b+s*(1-h*c))*(b+s*(1+h*c)) := by dsimp [Q]; ring
  have hp0 : 0 < P := hp.symm ▸ mul_pos h₁ h₂
  have hq0 : 0 < Q := hq.symm ▸ mul_pos h₃ h₄
  have hnp : 0 ≤ h^2*s^2*c^2 := by positivity
  have hdiff : 0 ≤ b^2-s^2 := by
    have hs : 0 < b-s := by linarith [h₁,h₂]
    have ht : 0 < b+s := by linarith [h₃,h₄]
    nlinarith [mul_pos hs ht]
  have hPQ : P*Q ≤ b^4 := calc
    P*Q ≤ (b-s)^2*(b+s)^2 := mul_le_mul (by dsimp [P]; linarith)
      (by dsimp [Q]; linarith) hq0.le (sq_nonneg _)
    _ = (b^2-s^2)^2 := by ring
    _ ≤ (b^2)^2 := pow_le_pow_left₀ hdiff (by linarith [sq_nonneg s]) 2
    _ = b^4 := by ring
  rw [foldedKernel_eq b h s c h₁.ne' h₂.ne' h₃.ne' h₄.ne']
  change 8*h*s^2*c^2/b^3 ≤ 8*h*b*s^2*c^2/(P*Q)
  calc
    _ = 8*h*b*s^2*c^2/b^4 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (mul_pos hp0 hq0) hPQ

/-- Evaluate each quadrant with the same sine and cosine data. -/
lemma fold_transverse (b h t : ℝ) :
    transverseIntegrand b h t + transverseIntegrand b h (Real.pi-t) +
      transverseIntegrand b h (t+Real.pi) + transverseIntegrand b h (2*Real.pi-t) =
      foldedKernel b h (Real.sin t) (Real.cos t) := by
  unfold transverseIntegrand slipDrift foldedKernel
  rw [Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_add_pi, Real.cos_add_pi,
    Real.sin_two_pi_sub, Real.cos_two_pi_sub]
  simp only [sub_eq_add_neg, mul_neg, neg_mul, neg_neg, neg_div]

lemma fold_transverse_lower (b h t : ℝ) (hb : 0 < b) (hh : 0 ≤ h)
    (hd : ∀ u, 0 < slipDrift b h u) :
    8*h*Real.sin t^2*Real.cos t^2/b^3 ≤
      transverseIntegrand b h t + transverseIntegrand b h (Real.pi-t) +
      transverseIntegrand b h (t+Real.pi) + transverseIntegrand b h (2*Real.pi-t) := by
  rw [fold_transverse]
  apply foldedKernel_lower b h _ _ hb hh
  · exact hd t
  · have hz := hd (Real.pi-t)
    unfold slipDrift at hz
    rw [Real.sin_pi_sub,Real.cos_pi_sub] at hz
    convert hz using 1
    ring
  · have hz := hd (t+Real.pi)
    unfold slipDrift at hz
    rw [Real.sin_add_pi,Real.cos_add_pi] at hz
    convert hz using 1
    ring
  · have hz := hd (2*Real.pi-t)
    unfold slipDrift at hz
    rw [Real.sin_two_pi_sub,Real.cos_two_pi_sub] at hz
    convert hz using 1
    ring

/-!
## C. The one-turn integral
-/

/-- The integrated transverse coefficient on the drifting symmetric circle. -/
noncomputable def transverseIntegral (b h : ℝ) : ℝ :=
  ∫ t in 0..2*Real.pi, transverseIntegrand b h t

/-- The integrating-factor multiplier for the scalar transverse linear equation. -/
noncomputable def linearMultiplier (b h : ℝ) : ℝ := Real.exp (-3 * transverseIntegral b h)

lemma transverseIntegrand_continuous (b h : ℝ) (hd : ∀ u, 0 < slipDrift b h u) :
    Continuous (transverseIntegrand b h) := by
  unfold transverseIntegrand
  exact Real.continuous_cos.div (by unfold slipDrift; fun_prop) (fun t => (hd t).ne')

lemma transverseIntegral_fold (b h : ℝ) (hd : ∀ u, 0 < slipDrift b h u) :
    transverseIntegral b h = ∫ t in 0..Real.pi/2,
      (transverseIntegrand b h t + transverseIntegrand b h (Real.pi-t) +
      transverseIntegrand b h (t+Real.pi) + transverseIntegrand b h (2*Real.pi-t)) := by
  let f := transverseIntegrand b h
  have hc : Continuous f := transverseIntegrand_continuous b h hd
  have hc₁ : Continuous (fun t => f (Real.pi-t)) := hc.comp (by fun_prop)
  have hc₂ : Continuous (fun t => f (t+Real.pi)) := hc.comp (by fun_prop)
  have hc₃ : Continuous (fun t => f (2*Real.pi-t)) := hc.comp (by fun_prop)
  change (∫ t in 0..2*Real.pi, f t) = ∫ t in 0..Real.pi/2,
    (f t + f (Real.pi-t) + f (t+Real.pi) + f (2*Real.pi-t))
  have hi₀ : IntervalIntegrable f volume 0 (Real.pi/2) := hc.intervalIntegrable _ _
  have hi₁ : IntervalIntegrable (fun t => f (Real.pi-t)) volume 0 (Real.pi/2) :=
    hc₁.intervalIntegrable _ _
  have hi₂ : IntervalIntegrable (fun t => f (t+Real.pi)) volume 0 (Real.pi/2) :=
    hc₂.intervalIntegrable _ _
  have hi₃ : IntervalIntegrable (fun t => f (2*Real.pi-t)) volume 0 (Real.pi/2) :=
    hc₃.intervalIntegrable _ _
  have hi₀₁ : IntervalIntegrable (fun t => f t + f (Real.pi-t)) volume 0 (Real.pi/2) :=
    hi₀.add hi₁
  have hi₀₁₂ : IntervalIntegrable (fun t => f t + f (Real.pi-t) + f (t+Real.pi)) volume
      0 (Real.pi/2) := hi₀₁.add hi₂
  rw [intervalIntegral.integral_add hi₀₁₂ hi₃,
    intervalIntegral.integral_add hi₀₁ hi₂, intervalIntegral.integral_add hi₀ hi₁]
  rw [intervalIntegral.integral_comp_sub_left, intervalIntegral.integral_comp_sub_left,
    intervalIntegral.integral_comp_add_right]
  rw [show Real.pi-Real.pi/2=Real.pi/2 by ring, sub_zero,
    show 2*Real.pi-Real.pi/2=3*Real.pi/2 by ring, sub_zero,
    zero_add, show Real.pi/2+Real.pi=3*Real.pi/2 by ring]
  rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]

lemma integral_sin_sq_cos_sq :
    (∫ t in 0..Real.pi/2, Real.sin t^2*Real.cos t^2) = Real.pi/16 := by
  have hd (t : ℝ) : HasDerivAt
      (fun x : ℝ => x/8-Real.sin (4*x)/32) (Real.sin t^2*Real.cos t^2) t := by
    have hs := (Real.hasDerivAt_sin (4*t)).comp t ((hasDerivAt_id t).const_mul (4:ℝ))
    have h := ((hasDerivAt_id t).const_mul (1/8:ℝ)).sub (hs.const_mul (1/32:ℝ))
    convert h using 1
    · funext x
      simp only [Function.comp_apply, id_eq, Pi.sub_apply]
      ring
    · rw [show 4*t=2*(2*t) by ring, Real.cos_two_mul, Real.cos_two_mul]
      nlinarith [congrArg (fun z : ℝ => z*Real.cos t^2) (Real.sin_sq_add_cos_sq t)]
  have hc : Continuous (fun t : ℝ => Real.sin t^2*Real.cos t^2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _)]
  rw [show 4*(Real.pi/2)=2*Real.pi by ring, Real.sin_two_pi]
  simp
  ring

/-- Positive outer-edge coupling supplies the quantitative lower bound on the
integrated transverse coefficient, throughout the positive-drift regime. -/
lemma transverseIntegral_lower (b h : ℝ) (hb : 0 < b) (hh : 0 ≤ h)
    (hd : ∀ u, 0 < slipDrift b h u) :
    h*Real.pi/(2*b^3) ≤ transverseIntegral b h := by
  rw [transverseIntegral_fold b h hd]
  have hc := transverseIntegrand_continuous b h hd
  have hfc : Continuous (fun t : ℝ => (8*h/b^3)*(Real.sin t^2*Real.cos t^2)) := by fun_prop
  have hgc : Continuous (fun t : ℝ => transverseIntegrand b h t +
      transverseIntegrand b h (Real.pi-t) + transverseIntegrand b h (t+Real.pi) +
      transverseIntegrand b h (2*Real.pi-t)) :=
    ((hc.add (hc.comp (by fun_prop))).add (hc.comp (by fun_prop))).add (hc.comp (by fun_prop))
  have hfi : IntervalIntegrable
      (fun t : ℝ => (8*h/b^3)*(Real.sin t^2*Real.cos t^2)) volume 0 (Real.pi/2) :=
    hfc.intervalIntegrable _ _
  have hgi : IntervalIntegrable (fun t : ℝ => transverseIntegrand b h t +
      transverseIntegrand b h (Real.pi-t) + transverseIntegrand b h (t+Real.pi) +
      transverseIntegrand b h (2*Real.pi-t)) volume 0 (Real.pi/2) := hgc.intervalIntegrable _ _
  have hi := intervalIntegral.integral_mono_on (by positivity : 0 ≤ Real.pi/2) hfi hgi
    (fun t _ => by
      have z := fold_transverse_lower b h t hb hh hd
      convert z using 1
      ring)
  rw [intervalIntegral.integral_const_mul, integral_sin_sq_cos_sq] at hi
  convert hi using 1
  ring

/-- Strict contraction of the scalar transverse integrating factor, not a
claim about the nonlinear return map. -/
lemma linearMultiplier_lt_one (b h : ℝ) (hb : 0 < b) (hh : 0 < h)
    (hd : ∀ u, 0 < slipDrift b h u) :
    0 < linearMultiplier b h ∧
    linearMultiplier b h ≤ Real.exp (-3*h*Real.pi/(2*b^3)) ∧
    Real.exp (-3*h*Real.pi/(2*b^3)) < 1 := by
  unfold linearMultiplier
  refine ⟨Real.exp_pos _,Real.exp_le_exp.mpr ?_,?_⟩
  · have z := transverseIntegral_lower b h hb hh.le hd
    have hz := mul_le_mul_of_nonpos_left z (by norm_num : (-3:ℝ) ≤ 0)
    convert hz using 1
    ring
  · rw [← Real.exp_zero]
    apply Real.exp_lt_exp.mpr
    have z : 0 < 3*h*Real.pi/(2*b^3) := by positivity
    convert neg_neg_of_pos z using 1
    ring

/-- Removing the outer edge annuls the folded coefficient even though both
spokes remain: strict linear contraction cannot follow from connectivity alone. -/
lemma linearMultiplier_zero (b : ℝ) (hd : ∀ u, 0 < slipDrift b 0 u) :
    linearMultiplier b 0 = 1 := by
  have hfold (t : ℝ) : foldedKernel b 0 (Real.sin t) (Real.cos t) = 0 := by
    simp [foldedKernel]
  unfold linearMultiplier
  rw [transverseIntegral_fold b 0 hd]
  simp_rw [fold_transverse,hfold]
  simp

/-- The actual equal-edge triangle has positive angular drift above its already
certified exact stationary threshold. -/
lemma equal_triangle_positive (b : ℝ) (hb : lockAmplitude < b) (t : ℝ) :
    0 < slipDrift b 2 t := by
  have hcos : |1+2*Real.cos t| ≤ 1+2*|Real.cos t| := by
    simpa [abs_mul] using abs_add_le (1:ℝ) (2*Real.cos t)
  have hz : Real.sin t*(1+2*Real.cos t) ≤ lockAmplitude := calc
    _ ≤ |Real.sin t*(1+2*Real.cos t)| := le_abs_self _
    _ = |Real.sin t| * |1+2*Real.cos t| := abs_mul _ _
    _ ≤ |Real.sin t| * (1+2*|Real.cos t|) :=
      mul_le_mul_of_nonneg_left hcos (abs_nonneg _)
    _ ≤ lockAmplitude := trig_amplitude_le t
  unfold slipDrift
  linarith

/-- Strict linear contraction immediately above the exact equal-edge locking threshold. -/
lemma equal_triangle_linearMultiplier_lt_one (b : ℝ) (hb : lockAmplitude < b) :
    linearMultiplier b 2 < 1 := by
  have z := linearMultiplier_lt_one b 2 (lockAmplitude_nonneg.trans_lt hb) (by norm_num)
    (equal_triangle_positive b hb)
  exact z.2.1.trans_lt z.2.2

/-!
## D. Actual transverse linear equation
-/

/-- Dividing the centered mean velocity by the centered half-difference velocity
gives the local equation with the slipping angle as independent variable. -/
noncomputable def transverseField (b h m d : ℝ) : ℝ :=
  (-Real.cos d * Real.sin (3*m)) / (b-Real.sin d*(Real.cos (3*m)+h*Real.cos d))

/-- Linearizing the actual centered quotient at the symmetric circle produces
the coefficient that was integrated above. -/
lemma transverseField_hasDerivAt_zero (b h d : ℝ) (hd : 0 < slipDrift b h d) :
    HasDerivAt (fun m => transverseField b h m d) (-3 * transverseIntegrand b h d) 0 := by
  have hs : HasDerivAt (fun m : ℝ => Real.sin (3*m)) 3 0 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (3*0)).comp (0:ℝ)
      ((hasDerivAt_id (0:ℝ)).const_mul (3:ℝ))
  have hc : HasDerivAt (fun m : ℝ => Real.cos (3*m)) 0 0 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (3*0)).comp (0:ℝ)
      ((hasDerivAt_id (0:ℝ)).const_mul (3:ℝ))
  have hn := hs.const_mul (-Real.cos d)
  have hden : HasDerivAt (fun m : ℝ =>
      b - Real.sin d*(Real.cos (3*m)+h*Real.cos d)) 0 0 := by
    convert (hasDerivAt_const (0:ℝ) b).sub
      ((hc.add_const (h*Real.cos d)).const_mul (Real.sin d)) using 1
    all_goals first | rfl | norm_num
  have hne : b - Real.sin d*(Real.cos (3*0)+h*Real.cos d) ≠ 0 := by
    simpa [slipDrift] using hd.ne'
  have hh := hn.div hden hne
  convert hh using 1
  · rfl
  · simp only [transverseIntegrand, slipDrift, mul_zero, Real.sin_zero, Real.cos_zero,
      sub_zero]
    have hz : b - Real.sin d*(1+h*Real.cos d) ≠ 0 := hd.ne'
    field_simp [hz]

/-- The explicit solution of the scalar transverse first-variation equation. -/
noncomputable def transverseLinearSolution (b h z d : ℝ) : ℝ :=
  z * Real.exp (-3 * ∫ t in 0..d, transverseIntegrand b h t)

lemma transverseLinearSolution_hasDerivAt (b h z d : ℝ) (hd : ∀ t, 0 < slipDrift b h t) :
    HasDerivAt (transverseLinearSolution b h z)
      ((-3 * transverseIntegrand b h d) * transverseLinearSolution b h z d) d := by
  have hc := transverseIntegrand_continuous b h hd
  have hi := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 d)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hh := ((hi.const_mul (-3:ℝ)).exp).const_mul z
  convert hh using 1
  · rfl
  · unfold transverseLinearSolution
    ring

lemma transverseLinearSolution_initial (b h z : ℝ) : transverseLinearSolution b h z 0 = z := by
  simp [transverseLinearSolution]

lemma transverseLinearSolution_turn (b h z : ℝ) :
    transverseLinearSolution b h z (2*Real.pi) = z * linearMultiplier b h := rfl

/-- One full angular turn shrinks every scalar linearized transverse displacement by
at least the certified factor. The statement is not a nonlinear attraction theorem. -/
lemma transverseLinearSolution_turn_bound (b h z : ℝ) (hb : 0 < b) (hh : 0 < h)
    (hd : ∀ t, 0 < slipDrift b h t) :
    |transverseLinearSolution b h z (2*Real.pi)| ≤
      |z| * Real.exp (-3*h*Real.pi/(2*b^3)) := by
  have hz := linearMultiplier_lt_one b h hb hh hd
  rw [transverseLinearSolution_turn, abs_mul, abs_of_pos hz.1]
  exact mul_le_mul_of_nonneg_left hz.2.1 (abs_nonneg _)

end ClassicalMechanics.KuramotoTriangle
