/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.ClassicalMechanics.Kuramoto.TriangleSlip
public import Mathlib.Analysis.ODE.ExistUnique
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

## iii. Table of contents

- A. Positive denominator extension
- B. Existence and strip control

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

end ClassicalMechanics.KuramotoTriangle
