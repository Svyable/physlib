/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.ClassicalMechanics.Kuramoto.TriangleSlip
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Local return in angular-progress coordinates of the Kuramoto triangle

## i. Overview

A globally protected denominator permits a genuine Picard–Lindelöf
solution over a whole turn. Grönwall keeps sufficiently small initial
transverse displacements in the strip where the protected vector field
is exactly the physical angular-progress quotient.

## ii. Key results

- `protectedField_lipschitz`: globally Lipschitz regularized quotient.
- `protected_exists`: actual one-turn solution from arbitrary initial data.
- `localReturn_exists`: existence in the unmodified quotient for small data.
- `localReturn_unique`: uniqueness among strip trajectories.
- `localReturn_contracting`: the actual nonlinear tangent return bound.

## iii. Table of contents

- A. Positive denominator extension
- B. Existence and strip control
- C. Uniqueness and the nonlinear tangent return

## iv. References

* Chiba and Pazó, Physica D (2009), [arXiv:0903.4840](https://arxiv.org/abs/0903.4840),
  section 4.1.
-/

@[expose] public section

open Set Metric MeasureTheory
open scoped NNReal Topology
namespace ClassicalMechanics.KuramotoTriangle

/-!
## A. Positive denominator extension
-/

/-- Full angular drift in the actual centered two-coordinate system. -/
noncomputable def fullSlipDrift (b h m d : ℝ) : ℝ :=
  b-Real.sin d*(Real.cos (3*m)+h*Real.cos d)

@[simp]
lemma fullSlipDrift_zero (b h d : ℝ) : fullSlipDrift b h 0 d = slipDrift b h d := by
  simp [fullSlipDrift,slipDrift]

lemma fullSlipDrift_lipschitz (b h d : ℝ) :
    LipschitzWith 3 (fun m => fullSlipDrift b h m d) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, NNReal.coe_ofNat]
  rw [show fullSlipDrift b h x d - fullSlipDrift b h y d =
    -Real.sin d*(Real.cos (3*x)-Real.cos (3*y)) by unfold fullSlipDrift; ring,
    abs_mul,abs_neg]
  calc
    _ ≤ 1 * |3*x-3*y| := mul_le_mul (Real.abs_sin_le_one d)
      (Real.abs_cos_sub_cos_le _ _) (abs_nonneg _) (by norm_num)
    _ = 3*|x-y| := by rw [one_mul,show 3*x-3*y=3*(x-y) by ring,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤3)]

/-- Regularized positive denominator, used only for the ODE existence proof. -/
noncomputable def protectedDen (b h ρ d m : ℝ) : ℝ := max ρ (fullSlipDrift b h m d)

/-- It agrees with the actual angular-progress quotient wherever the drift is at least ρ. -/
noncomputable def protectedField (b h ρ d m : ℝ) : ℝ :=
  (-Real.cos d*Real.sin (3*m)) / protectedDen b h ρ d m

lemma protectedField_eq (b h ρ d m : ℝ) (hm : ρ ≤ fullSlipDrift b h m d) :
    protectedField b h ρ d m = transverseField b h m d := by
  unfold protectedField protectedDen
  rw [max_eq_right hm]
  rfl

lemma protectedDen_lipschitz (b h ρ d : ℝ) :
    LipschitzWith 3 (protectedDen b h ρ d) :=
  (fullSlipDrift_lipschitz b h d).const_max ρ

lemma protectedNum_lipschitz (d : ℝ) :
    LipschitzWith 3 (fun m : ℝ => -Real.cos d*Real.sin (3*m)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, NNReal.coe_ofNat]
  rw [show -Real.cos d*Real.sin (3*x) - (-Real.cos d*Real.sin (3*y)) =
      -Real.cos d*(Real.sin (3*x)-Real.sin (3*y)) by ring,abs_mul,abs_neg]
  calc
    _ ≤ 1*|3*x-3*y| := mul_le_mul (Real.abs_cos_le_one d)
      (Real.abs_sin_sub_sin_le _ _) (abs_nonneg _) (by norm_num)
    _ = 3*|x-y| := by rw [one_mul,show 3*x-3*y=3*(x-y) by ring,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤3)]

lemma protectedField_bounded (b h ρ d m : ℝ) (hρ : 0<ρ) :
    ‖protectedField b h ρ d m‖ ≤ 1/ρ := by
  have hden : ρ ≤ protectedDen b h ρ d m := le_max_left _ _
  have hp : 0 < protectedDen b h ρ d m := hρ.trans_le hden
  rw [Real.norm_eq_abs,protectedField,abs_div,abs_of_pos hp,abs_mul,abs_neg]
  exact (div_le_div_of_nonneg_right
    (mul_le_mul (Real.abs_cos_le_one d) (Real.abs_sin_le_one (3*m)) (abs_nonneg _) (by norm_num))
    hp.le).trans (by simpa using div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) hρ hden)

lemma protectedField_growth (b h ρ d m : ℝ) (hρ : 0<ρ) :
    ‖protectedField b h ρ d m‖ ≤ (3/ρ)*‖m‖ := by
  have hden : ρ ≤ protectedDen b h ρ d m := le_max_left _ _
  have hp : 0 < protectedDen b h ρ d m := hρ.trans_le hden
  rw [Real.norm_eq_abs,Real.norm_eq_abs,protectedField,abs_div,abs_of_pos hp,abs_mul,abs_neg]
  calc
    _ ≤ (1*|3*m|)/protectedDen b h ρ d m := div_le_div_of_nonneg_right
      (mul_le_mul (Real.abs_cos_le_one d) Real.abs_sin_le_abs (abs_nonneg _) (by norm_num)) hp.le
    _ ≤ (1*|3*m|)/ρ := div_le_div_of_nonneg_left (by positivity) hρ hden
    _ = (3/ρ)*|m| := by rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤3)]; ring

/-- Explicit global Lipschitz bound; dividing by a positive maximum is legitimate. -/
lemma protectedField_lipschitz (b h ρ d : ℝ) (hρ : 0<ρ) :
    LipschitzWith ⟨3/ρ+3/ρ^2,by positivity⟩ (protectedField b h ρ d) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let A := protectedDen b h ρ d x
  let B := protectedDen b h ρ d y
  let U := -Real.cos d*Real.sin (3*x)
  let V := -Real.cos d*Real.sin (3*y)
  have hA : ρ ≤ A := le_max_left _ _
  have hB : ρ ≤ B := le_max_left _ _
  have hAp : 0 < A := hρ.trans_le hA
  have hBp : 0 < B := hρ.trans_le hB
  have hab : ρ^2 ≤ A*B := by rw [pow_two]; exact mul_le_mul hA hB hρ.le hAp.le
  have huv : |U-V| ≤ 3*|x-y| := by
    have hh := (protectedNum_lipschitz d).dist_le_mul x y
    rw [Real.dist_eq,Real.dist_eq] at hh
    exact hh
  have hd : |B-A| ≤ 3*|x-y| := by
    simpa [A,B,Real.dist_eq,abs_sub_comm] using (protectedDen_lipschitz b h ρ d).dist_le_mul y x
  have hv : |V|≤1 := by
    dsimp [V]
    rw [abs_mul,abs_neg]
    calc
      _ ≤ 1*1 := mul_le_mul (Real.abs_cos_le_one _) (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have key : U/A-V/B=(U-V)/A+V*(B-A)/(A*B) := by field_simp [hAp.ne',hBp.ne']; ring
  rw [Real.dist_eq,Real.dist_eq]
  change |U/A-V/B| ≤ (3/ρ+3/ρ^2)*|x-y|
  rw [key]
  calc
    _ ≤ |(U-V)/A|+|V*(B-A)/(A*B)| := abs_add_le _ _
    _ = |U-V| / A+|V| * |B-A| / (A*B) := by
      rw [abs_div,abs_of_pos hAp,abs_div,abs_mul,abs_of_pos (mul_pos hAp hBp)]
    _ ≤ (3*|x-y|)/ρ+(3*|x-y|)/ρ^2 := by
      apply add_le_add
      · exact (div_le_div_of_nonneg_right huv hAp.le).trans
          (div_le_div_of_nonneg_left (by positivity) hρ hA)
      · have hh := mul_le_mul hv hd (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
        rw [one_mul] at hh
        exact (div_le_div_of_nonneg_right hh (mul_pos hAp hBp).le).trans
          (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hρ) hab)
    _ = _ := by ring

lemma protectedField_time_continuous (b h ρ m : ℝ) (hρ : 0<ρ) :
    Continuous (fun d => protectedField b h ρ d m) := by
  unfold protectedField protectedDen fullSlipDrift
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro d
  exact (hρ.trans_le (le_max_left _ _)).ne'

/-!
## B. Existence and strip control
-/

/-- The protected ODE has an actual solution over any prescribed positive finite turn.
Global regularization is why the Picard ball can be chosen large enough. -/
lemma protected_exists (b h ρ T m₀ : ℝ) (hρ : 0<ρ) (hT : 0≤T) :
    ∃ m : ℝ → ℝ, m 0 = m₀ ∧ ∀ t ∈ Icc 0 T,
      HasDerivWithinAt m (protectedField b h ρ t (m t)) (Icc 0 T) t := by
  let t₀ : Icc (0:ℝ) T := ⟨0,le_rfl,hT⟩
  let L : ℝ≥0 := ⟨1/ρ,by positivity⟩
  let K : ℝ≥0 := ⟨3/ρ+3/ρ^2,by positivity⟩
  let r : ℝ≥0 := ⟨|m₀|,abs_nonneg _⟩
  let a : ℝ≥0 := ⟨(L:ℝ)*T+r,by positivity⟩
  have hf : IsPicardLindelof (protectedField b h ρ) t₀ (0:ℝ) a r L K := by
    constructor
    · intro t _
      exact (protectedField_lipschitz b h ρ t hρ).lipschitzOnWith
    · intro x _
      exact (protectedField_time_continuous b h ρ x hρ).continuousOn
    · intro t _ x _
      exact protectedField_bounded b h ρ t x hρ
    · change (1/ρ)*max (T-0) (0-0) ≤ (1/ρ*T+|m₀|)-|m₀|
      rw [sub_zero,sub_self,max_eq_left hT]
      ring_nf
      exact le_rfl
  have hx : m₀ ∈ closedBall (0:ℝ) r := by
    change dist m₀ 0 ≤ |m₀|
    rw [Real.dist_eq,sub_zero]
  exact hf.exists_eq_forall_mem_Icc_hasDerivWithinAt hx

lemma derivWithinAt_right_of_mem_Ico {m : ℝ → ℝ} {T t v : ℝ}
    (ht : t∈Ico 0 T) (hm : HasDerivWithinAt m v (Icc 0 T) t) :
    HasDerivWithinAt m v (Ici t) t := by
  apply hm.mono_of_mem_nhdsWithin
  apply Filter.mem_of_superset
    (Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)))
  intro y hy
  exact ⟨ht.1.trans hy.1,hy.2.le⟩

/-- Every protected solution satisfies the Grönwall envelope. -/
lemma protected_growth_bound (b h ρ T : ℝ) (hρ : 0<ρ) {m : ℝ → ℝ}
    (hm : ∀ t∈Icc 0 T, HasDerivWithinAt m (protectedField b h ρ t (m t)) (Icc 0 T) t)
    (t : ℝ) (ht : t∈Icc 0 T) :
    |m t| ≤ |m 0| * Real.exp ((3/ρ)*t) := by
  have hc : ContinuousOn m (Icc 0 T) := fun t ht => (hm t ht).continuousWithinAt
  have hright (d : ℝ) (hd : d∈Ico 0 T) :
      HasDerivWithinAt m (protectedField b h ρ d (m d)) (Ici d) d :=
    derivWithinAt_right_of_mem_Ico hd (hm d ⟨hd.1,hd.2.le⟩)
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le (K:=3/ρ) (ε:=0) hc hright
    (le_refl ‖m 0‖) (fun d hd => by
      simpa using protectedField_growth b h ρ d (m d) hρ) t ht
  simpa [gronwallBound_ε0,Real.norm_eq_abs] using hg

/-- A full-turn solution to the actual, unmodified angular-progress quotient
exists if the initial displacement is small enough relative to the drift margin. -/
lemma localReturn_exists (b h ρ δ : ℝ) (hρ : 0<ρ) (hδ : 0≤δ)
    (hstrip : 3*δ≤ρ) (hbase : ∀ d, 2*ρ≤slipDrift b h d)
    (m₀ : ℝ) (hsmall : |m₀|≤δ*Real.exp (-(3/ρ)*(2*Real.pi))) :
    ∃ m : ℝ → ℝ, m 0=m₀ ∧
      (∀ t∈Icc 0 (2*Real.pi), |m t|≤δ) ∧
      (∀ t∈Icc 0 (2*Real.pi),
        HasDerivWithinAt m (transverseField b h (m t) t) (Icc 0 (2*Real.pi)) t) := by
  obtain ⟨m,h0,hm⟩ := protected_exists b h ρ (2*Real.pi) m₀ hρ (by positivity)
  have hs (t : ℝ) (ht : t∈Icc 0 (2*Real.pi)) : |m t|≤δ := by
    have hg := protected_growth_bound b h ρ (2*Real.pi) hρ hm t ht
    rw [h0] at hg
    calc
      _ ≤ |m₀| * Real.exp ((3/ρ)*t) := hg
      _ ≤ (δ*Real.exp (-(3/ρ)*(2*Real.pi)))*Real.exp ((3/ρ)*(2*Real.pi)) :=
        mul_le_mul hsmall (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity)))
          (Real.exp_pos _).le (by positivity)
      _ = δ := by
        rw [mul_assoc,←Real.exp_add,
          show -(3/ρ)*(2*Real.pi)+(3/ρ)*(2*Real.pi)=0 by ring,Real.exp_zero,mul_one]
  refine ⟨m,h0,hs,fun t ht => ?_⟩
  have hh := (fullSlipDrift_lipschitz b h t).dist_le_mul (m t) 0
  simp only [Real.dist_eq,sub_zero,fullSlipDrift_zero,NNReal.coe_ofNat] at hh
  have hl := (abs_le.mp hh).1
  have hx := hs t ht
  have hden : ρ ≤ fullSlipDrift b h (m t) t := by linarith [hbase t]
  simpa only [protectedField_eq b h ρ t (m t) hden] using hm t ht

/-!
## C. Uniqueness and the nonlinear tangent return
-/

lemma fullSlipDrift_of_strip (b h ρ δ m d : ℝ) (hstrip : 3*δ≤ρ)
    (hbase : 2*ρ≤slipDrift b h d) (hm : |m|≤δ) : ρ≤fullSlipDrift b h m d := by
  have hh := (fullSlipDrift_lipschitz b h d).dist_le_mul m 0
  simp only [Real.dist_eq,sub_zero,fullSlipDrift_zero,NNReal.coe_ofNat] at hh
  linarith [(abs_le.mp hh).1]

/-- The return is independent of the chosen local solution in the prescribed strip. -/
lemma localReturn_unique (b h ρ δ : ℝ) (hρ : 0<ρ) (hstrip : 3*δ≤ρ)
    (hbase : ∀ d, 2*ρ≤slipDrift b h d)
    {m n : ℝ→ℝ} (h0 : m 0=n 0)
    (hms : ∀ t∈Icc 0 (2*Real.pi), |m t|≤δ)
    (hns : ∀ t∈Icc 0 (2*Real.pi), |n t|≤δ)
    (hm : ∀ t∈Icc 0 (2*Real.pi),
      HasDerivWithinAt m (transverseField b h (m t) t) (Icc 0 (2*Real.pi)) t)
    (hn : ∀ t∈Icc 0 (2*Real.pi),
      HasDerivWithinAt n (transverseField b h (n t) t) (Icc 0 (2*Real.pi)) t) :
    EqOn m n (Icc 0 (2*Real.pi)) := by
  have hmc : ContinuousOn m (Icc 0 (2*Real.pi)) := fun t ht => (hm t ht).continuousWithinAt
  have hnc : ContinuousOn n (Icc 0 (2*Real.pi)) := fun t ht => (hn t ht).continuousWithinAt
  have hmr (t : ℝ) (ht : t∈Ico 0 (2*Real.pi)) :
      HasDerivWithinAt m (protectedField b h ρ t (m t)) (Ici t) t := by
    have ht' : t∈Icc 0 (2*Real.pi) := ⟨ht.1,ht.2.le⟩
    have hd := fullSlipDrift_of_strip b h ρ δ (m t) t hstrip (hbase t) (hms t ht')
    rw [protectedField_eq b h ρ t (m t) hd]
    exact derivWithinAt_right_of_mem_Ico ht (hm t ht')
  have hnr (t : ℝ) (ht : t∈Ico 0 (2*Real.pi)) :
      HasDerivWithinAt n (protectedField b h ρ t (n t)) (Ici t) t := by
    have ht' : t∈Icc 0 (2*Real.pi) := ⟨ht.1,ht.2.le⟩
    have hd := fullSlipDrift_of_strip b h ρ δ (n t) t hstrip (hbase t) (hns t ht')
    rw [protectedField_eq b h ρ t (n t) hd]
    exact derivWithinAt_right_of_mem_Ico ht (hn t ht')
  exact ODE_solution_unique_of_mem_Icc_right (s:=fun _ => (univ : Set ℝ))
    (fun t _ => (protectedField_lipschitz b h ρ t hρ).lipschitzOnWith)
    hmc hmr (fun _ _ => mem_univ _) hnc hnr (fun _ _ => mem_univ _) h0

/-- Extend the continuous path to the real line by projecting onto its turn interval. -/
noncomputable def turnClip (T t : ℝ) : ℝ := max 0 (min T t)

lemma turnClip_mem (T t : ℝ) (hT : 0≤T) : turnClip T t∈Icc 0 T :=
  ⟨le_max_left _ _,max_le hT (min_le_left _ _)⟩

lemma turnClip_eq {T t : ℝ} (ht : t∈Icc 0 T) : turnClip T t=t := by
  unfold turnClip
  rw [min_eq_right ht.2,max_eq_right ht.1]

/-- The true transverse denominator along the (extended) nonlinear path. -/
noncomputable def nonlinearIntegrand (b h ρ T : ℝ) (m : ℝ→ℝ) (t : ℝ) : ℝ :=
  Real.cos t/protectedDen b h ρ t (m (turnClip T t))

lemma nonlinearIntegrand_continuous (b h ρ T : ℝ) (hρ : 0<ρ) (hT : 0≤T)
    {m : ℝ→ℝ} (hm : ContinuousOn m (Icc 0 T)) :
    Continuous (nonlinearIntegrand b h ρ T m) := by
  have hc : Continuous (fun t => m (turnClip T t)) := by
    rw [← continuousOn_univ]
    exact hm.comp (by unfold turnClip; fun_prop) (fun t _ => turnClip_mem T t hT)
  unfold nonlinearIntegrand protectedDen fullSlipDrift
  have h3 : Continuous (fun t : ℝ => 3*m (turnClip T t)) := continuous_const.mul hc
  have hd : Continuous (fun t => b - Real.sin t*(Real.cos (3*m (turnClip T t))+h*Real.cos t)) :=
    continuous_const.sub (Real.continuous_sin.mul
      ((Real.continuous_cos.comp h3).add (continuous_const.mul Real.continuous_cos)))
  apply Real.continuous_cos.div (continuous_const.max hd)
  intro t
  exact (hρ.trans_le (le_max_left _ _)).ne'

lemma nonlinearIntegrand_eq_on (b h ρ δ T : ℝ) (hstrip : 3*δ≤ρ)
    (hbase : ∀ d, 2*ρ≤slipDrift b h d) (m : ℝ→ℝ)
    (hms : ∀ t∈Icc 0 T, |m t|≤δ) (t : ℝ) (ht : t∈Icc 0 T) :
    nonlinearIntegrand b h ρ T m t = Real.cos t/fullSlipDrift b h (m t) t := by
  unfold nonlinearIntegrand protectedDen
  rw [turnClip_eq ht,max_eq_right (fullSlipDrift_of_strip b h ρ δ (m t) t hstrip
    (hbase t) (hms t ht))]

/-- This avoids a logarithm or a sign/nonvanishing requirement on m itself. -/
lemma tan_hasDerivAt_of_cos_pos (x : ℝ) (hx : 0<Real.cos x) :
    HasDerivAt Real.tan (1/Real.cos x^2) x := by
  convert (Real.hasDerivAt_sin x).div (Real.hasDerivAt_cos x) hx.ne' using 1
  · funext x
    exact Real.tan_eq_sin_div_cos x
  · congr 1
    nlinarith [Real.sin_sq_add_cos_sq x]

lemma nonlinear_tan_derivative (b h ρ δ T : ℝ) (hρ : 0<ρ) (hδ : δ<Real.pi/6)
    (hstrip : 3*δ≤ρ) (hbase : ∀ d, 2*ρ≤slipDrift b h d) (m : ℝ→ℝ)
    (hms : ∀ t∈Icc 0 T, |m t|≤δ)
    (hm : ∀ t∈Icc 0 T, HasDerivWithinAt m (transverseField b h (m t) t) (Icc 0 T) t)
    (t : ℝ) (ht : t∈Icc 0 T) :
    HasDerivWithinAt (fun d => Real.tan ((3/2)*m d))
      (-3*nonlinearIntegrand b h ρ T m t*Real.tan ((3/2)*m t)) (Icc 0 T) t := by
  have hs := abs_le.mp (hms t ht)
  have hc : 0<Real.cos ((3/2)*m t) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hs.1,Real.pi_pos],by linarith [hs.2,Real.pi_pos]⟩
  have hden := hρ.trans_le (fullSlipDrift_of_strip b h ρ δ (m t) t hstrip
    (hbase t) (hms t ht))
  have hd := (tan_hasDerivAt_of_cos_pos ((3/2)*m t) hc).comp_hasDerivWithinAt t
    ((hm t ht).const_mul (3/2:ℝ))
  convert hd using 1
  · rfl
  · rw [nonlinearIntegrand_eq_on b h ρ δ T hstrip hbase m hms t ht,Real.tan_eq_sin_div_cos]
    change -3*(Real.cos t/fullSlipDrift b h (m t) t) *
        (Real.sin ((3/2)*m t)/Real.cos ((3/2)*m t)) =
      1/Real.cos ((3/2)*m t)^2 *
        ((3/2)*(-Real.cos t*Real.sin (3*m t)/fullSlipDrift b h (m t) t))
    rw [show 3*m t=2*((3/2)*m t) by ring,Real.sin_two_mul]
    field_simp [hc.ne',hden.ne']

/-- The actual nonlinear tangent displacement satisfies an exact one-turn integrating-factor
identity with the coefficient evaluated along its own path. -/
lemma nonlinear_tan_return (b h ρ δ T : ℝ) (hρ : 0<ρ) (hT : 0≤T) (hδ : δ<Real.pi/6)
    (hstrip : 3*δ≤ρ) (hbase : ∀ d, 2*ρ≤slipDrift b h d) (m : ℝ→ℝ)
    (hms : ∀ t∈Icc 0 T, |m t|≤δ)
    (hm : ∀ t∈Icc 0 T, HasDerivWithinAt m (transverseField b h (m t) t) (Icc 0 T) t) :
    Real.tan ((3/2)*m T) = Real.tan ((3/2)*m 0) *
      Real.exp (-3 * ∫ t in 0..T, nonlinearIntegrand b h ρ T m t) := by
  let F := nonlinearIntegrand b h ρ T m
  let J := fun t : ℝ => ∫ u in 0..t, F u
  let Y := fun t : ℝ => Real.tan ((3/2)*m t)
  let P := fun t : ℝ => Y t*Real.exp (3*J t)
  have hmc : ContinuousOn m (Icc 0 T) := fun t ht => (hm t ht).continuousWithinAt
  have hF : Continuous F := nonlinearIntegrand_continuous b h ρ T hρ hT hmc
  have hJ (t : ℝ) : HasDerivAt J (F t) t :=
    intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable 0 t)
      hF.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
  have hP (t : ℝ) (ht : t∈Icc 0 T) : HasDerivWithinAt P 0 (Icc 0 T) t := by
    have hy := nonlinear_tan_derivative b h ρ δ T hρ hδ hstrip hbase m hms hm t ht
    have he := (((hJ t).const_mul (3:ℝ)).exp).hasDerivWithinAt (s:=Icc 0 T)
    convert hy.mul he using 1
    dsimp [F]
    ring
  have hconst := constant_of_has_deriv_right_zero
    (fun t ht => (hP t ht).continuousWithinAt)
    (fun t ht => derivWithinAt_right_of_mem_Ico ht (hP t ⟨ht.1,ht.2.le⟩))
    T ⟨hT,le_rfl⟩
  have hJ0 : J 0=0 := by simp [J]
  have hy : Y T*Real.exp (3*J T)=Y 0 := by
    change Y T*Real.exp (3*J T)=Y 0*Real.exp (3*J 0) at hconst
    simpa [hJ0] using hconst
  change Y T=Y 0*Real.exp (-3*J T)
  calc
    _ = Y T*(Real.exp (3*J T)*Real.exp (-3*J T)) := by
      rw [←Real.exp_add,show 3*J T + -3*J T=0 by ring,Real.exp_zero,mul_one]
    _ = _ := by rw [←mul_assoc,hy]

/-- At zero direct-edge coupling the actual nonlinear field is reversed by
reflection across the midpoint of the first angular semicircle. -/
lemma transverseField_reflect_zero (b m d : ℝ) :
    transverseField b 0 m (Real.pi-d) = -transverseField b 0 m d := by
  simp [transverseField,Real.sin_pi_sub,Real.cos_pi_sub,neg_div]

/-- The analogous reversal across the midpoint of the second angular semicircle. -/
lemma transverseField_reflect_zero_second (b m d : ℝ) :
    transverseField b 0 m (3*Real.pi-d) = -transverseField b 0 m d := by
  rw [show 3*Real.pi-d=(Real.pi-d)+2*Real.pi by ring]
  simp [transverseField,Real.sin_add_two_pi,Real.cos_add_two_pi,Real.sin_pi_sub,Real.cos_pi_sub,neg_div]

/-- The nonlinear path's coefficient differs uniformly from the symmetric circle's
coefficient. The regularized denominator is inactive throughout the strip. -/
lemma nonlinearIntegrand_diff_le (b h ρ δ T : ℝ) (hρ : 0<ρ) (hδ : 0≤δ)
    (hstrip : 3*δ≤ρ) (hbase : ∀ d, 2*ρ≤slipDrift b h d) (m : ℝ→ℝ)
    (hms : ∀ t∈Icc 0 T, |m t|≤δ) (t : ℝ) (ht : t∈Icc 0 T) :
    |nonlinearIntegrand b h ρ T m t-transverseIntegrand b h t| ≤ 3*δ/(2*ρ^2) := by
  rw [nonlinearIntegrand_eq_on b h ρ δ T hstrip hbase m hms t ht]
  unfold transverseIntegrand
  let A := fullSlipDrift b h (m t) t
  let B := slipDrift b h t
  have hA : ρ ≤ A := fullSlipDrift_of_strip b h ρ δ (m t) t hstrip (hbase t) (hms t ht)
  have hB : 2*ρ ≤ B := hbase t
  have hAp : 0<A := hρ.trans_le hA
  have hBp : 0<B := (by positivity : 0<2*ρ).trans_le hB
  have hab : 2*ρ^2 ≤ A*B := calc
    _ = ρ*(2*ρ) := by ring
    _ ≤ _ := mul_le_mul hA hB (by positivity) hAp.le
  have hd := (fullSlipDrift_lipschitz b h t).dist_le_mul (m t) 0
  simp only [Real.dist_eq,sub_zero,fullSlipDrift_zero,NNReal.coe_ofNat] at hd
  have hD : |B-A| ≤ 3*δ := by
    rw [abs_sub_comm]
    exact hd.trans (mul_le_mul_of_nonneg_left (hms t ht) (by norm_num))
  change |Real.cos t/A-Real.cos t/B|≤3*δ/(2*ρ^2)
  have hk : Real.cos t/A-Real.cos t/B=Real.cos t*(B-A)/(A*B) := by
    field_simp [hAp.ne',hBp.ne']
  rw [hk,abs_div,abs_mul,abs_of_pos (mul_pos hAp hBp)]
  have hn : |Real.cos t| * |B-A| ≤ 3*δ := by
    have hh := mul_le_mul (Real.abs_cos_le_one t) hD (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
    simpa only [one_mul] using hh
  exact (div_le_div_of_nonneg_right hn (mul_pos hAp hBp).le).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hab)

/-- The quantitative strip requirement ensures that at most half of the
certified linear tariff can be lost along an actual nonlinear path. -/
lemma nonlinearIntegral_lower (b h ρ δ : ℝ) (hb : 0<b) (hh : 0<h) (hρ : 0<ρ)
    (hδ : 0≤δ) (hstrip : 3*δ≤ρ) (hbudget : δ≤h*ρ^2/(12*b^3))
    (hbase : ∀ d, 2*ρ≤slipDrift b h d) (m : ℝ→ℝ)
    (hms : ∀ t∈Icc 0 (2*Real.pi), |m t|≤δ)
    (hm : ∀ t∈Icc 0 (2*Real.pi),
      HasDerivWithinAt m (transverseField b h (m t) t) (Icc 0 (2*Real.pi)) t) :
    h*Real.pi/(4*b^3) ≤ ∫ t in 0..2*Real.pi, nonlinearIntegrand b h ρ (2*Real.pi) m t := by
  let F := transverseIntegrand b h
  let G := nonlinearIntegrand b h ρ (2*Real.pi) m
  let C := 3*δ/(2*ρ^2)
  have hd (t : ℝ) : 0 < slipDrift b h t := (by positivity : 0<2*ρ).trans_le (hbase t)
  have hf : Continuous F := transverseIntegrand_continuous b h hd
  have hmc : ContinuousOn m (Icc 0 (2*Real.pi)) := fun t ht => (hm t ht).continuousWithinAt
  have hg : Continuous G := nonlinearIntegrand_continuous b h ρ _ hρ (by positivity) hmc
  have hi₁ : IntervalIntegrable F volume 0 (2*Real.pi) := hf.intervalIntegrable _ _
  have hi₂ : IntervalIntegrable (fun _ : ℝ => C) volume 0 (2*Real.pi) :=
    continuous_const.intervalIntegrable _ _
  have hi₃ : IntervalIntegrable G volume 0 (2*Real.pi) := hg.intervalIntegrable _ _
  have hi₄ : IntervalIntegrable (fun t => F t-C) volume 0 (2*Real.pi) := hi₁.sub hi₂
  have hpoint (t : ℝ) (ht : t∈Icc 0 (2*Real.pi)) : F t-C ≤ G t := by
    have hz := (abs_le.mp (nonlinearIntegrand_diff_le b h ρ δ (2*Real.pi)
      hρ hδ hstrip hbase m hms t ht)).1
    change -C ≤ G t-F t at hz
    linarith
  have hi := intervalIntegral.integral_mono_on (by positivity : 0≤2*Real.pi) hi₄ hi₃ hpoint
  rw [intervalIntegral.integral_sub hi₁ hi₂,intervalIntegral.integral_const] at hi
  simp only [sub_zero,smul_eq_mul] at hi
  change transverseIntegral b h-(2*Real.pi)*C ≤ ∫ t in 0..2*Real.pi,G t at hi
  have hΔ : (2*Real.pi)*C ≤ h*Real.pi/(4*b^3) := calc
    _ = (3*Real.pi/ρ^2)*δ := by dsimp [C]; ring
    _ ≤ (3*Real.pi/ρ^2)*(h*ρ^2/(12*b^3)) := mul_le_mul_of_nonneg_left hbudget (by positivity)
    _ = _ := by field_simp; ring
  calc
    _ = h*Real.pi/(2*b^3)-h*Real.pi/(4*b^3) := by ring
    _ ≤ transverseIntegral b h-(2*Real.pi)*C :=
      sub_le_sub (transverseIntegral_lower b h hb hh.le hd) hΔ
    _ ≤ _ := hi

/-- A genuine local nonlinear solution with an exponentially contracted tangent
coordinate after one angular turn. Its endpoint is unique among strip solutions.
This is a local angular-progress return, not a global physical-time flow theorem. -/
lemma localReturn_contracting (b h ρ δ : ℝ) (hb : 0<b) (hh : 0<h) (hρ : 0<ρ)
    (hδ : 0≤δ) (hδsmall : δ<Real.pi/6) (hstrip : 3*δ≤ρ)
    (hbudget : δ≤h*ρ^2/(12*b^3)) (hbase : ∀ d, 2*ρ≤slipDrift b h d)
    (m₀ : ℝ) (hsmall : |m₀|≤δ*Real.exp (-(3/ρ)*(2*Real.pi))) :
    ∃ m : ℝ→ℝ, m 0=m₀ ∧
      (∀ t∈Icc 0 (2*Real.pi), |m t|≤δ) ∧
      (∀ t∈Icc 0 (2*Real.pi),
        HasDerivWithinAt m (transverseField b h (m t) t) (Icc 0 (2*Real.pi)) t) ∧
      |Real.tan ((3/2)*m (2*Real.pi))| ≤
        |Real.tan ((3/2)*m₀)| * Real.exp (-3*h*Real.pi/(4*b^3)) := by
  obtain ⟨m,h0,hs,hm⟩ := localReturn_exists b h ρ δ hρ hδ hstrip hbase m₀ hsmall
  refine ⟨m,h0,hs,hm,?_⟩
  rw [nonlinear_tan_return b h ρ δ (2*Real.pi) hρ (by positivity) hδsmall hstrip hbase m hs hm,
    h0,abs_mul,abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply Real.exp_le_exp.mpr
  have hz := nonlinearIntegral_lower b h ρ δ hb hh hρ hδ hstrip hbudget hbase m hs hm
  have hq := mul_le_mul_of_nonpos_left hz (by norm_num : (-3:ℝ)≤0)
  convert hq using 1
  ring

end ClassicalMechanics.KuramotoTriangle
