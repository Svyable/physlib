/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.BallisticZero
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Kinetic realization of a drifting field zero
An affine velocity label produces nonnegative solutions of the planar transport equation.

## i. Overview

The distribution is constant along characteristics. Its velocity integrals
give the expanding sheet density, current and momentum flux. A differentiable
compactly supported profile realizes drift with no singular velocity masses.
The initial velocity shifts are uniformly small even though the zeros separate.
Space is unbounded and the total mass on the spatial line is infinite.

## ii. Key results

* `transport` proves the pointwise Vlasov equation.
* `moments` recovers the first three velocity moments.
* `kineticDrift` supplies a velocity distribution for the drifting field zero.

## iii. Table of contents

- A. Transport
- B. Velocity moments
- C. Profile existence and drift
- D. Uniform initial perturbations

## iv. References

The expanding field and moving zero are defined in BallisticZero.
-/

@[expose] public section
noncomputable section
namespace TwoStream.FieldZero.Ballistic.Kinetic
open Set Real MeasureTheory Filter
open scoped Topology

/-! ## A. Transport -/

/-- Velocity label rescaled by the expansion factor. -/
def label (V t x v : ℝ) := scale t * (v-V) - t*(x-center V t)

/-- Transport a profile on the velocity label. -/
def distribution (F : ℝ → ℝ) (V t x v : ℝ) := F (label V t x v)

variable {F : ℝ → ℝ} (V t x v : ℝ)

/-- The label is invariant along paths satisfying the characteristic equations. -/
lemma invariant {q w : ℝ → ℝ} (hq : HasDerivAt q (w t) t)
    (hw : HasDerivAt w (field V t (q t)) t) :
    HasDerivAt (fun u => label V u (q u) (w u)) 0 t := by
  have e := ((ds t).mul (hw.sub_const V)).fun_sub
    ((hasDerivAt_id' t).mul (hq.fun_sub (dc V t)))
  have hs := pos t
  convert e using 1
  · rfl
  unfold field
  field_simp
  ring

/-- Pointwise transport for any differentiable profile. -/
lemma transport (h : Differentiable ℝ F) :
    deriv (fun u => distribution F V u x v) t +
      v*deriv (fun y => distribution F V t y v) x +
      field V t x * deriv (distribution F V t x) v = 0 := by
  have dt := ((ds t).mul_const (v-V)).fun_sub
    ((hasDerivAt_id' t).mul ((dc V t).const_sub x))
  have dx := (((hasDerivAt_id' x).sub_const (center V t)).const_mul t).const_sub
    (scale t*(v-V))
  have dv := (((hasDerivAt_id' v).sub_const V).const_mul (scale t)).sub_const
    (t*(x-center V t))
  have f := (h (label V t x v)).hasDerivAt
  have a := (f.comp t dt).deriv
  have b := (f.comp x dx).deriv
  have c := (f.comp v dv).deriv
  simp only [Function.comp_def, Pi.mul_apply, label] at a b c
  unfold distribution label
  rw [a,b,c]
  have hs := pos t
  unfold field
  field_simp
  ring

/-! ## B. Velocity moments -/

/-- Arbitrary velocity weight pulled back to the reference distribution. -/
lemma integral (F g : ℝ → ℝ) :
    (∫ v, g v * distribution F V t x v) =
    density t * ∫ z, g (bulk V t x + density t*z) * F z := by
  let H := fun z => g (bulk V t x + density t*z) * F z
  let b := -(scale t * V) - t*(x-center V t)
  have shift : (∫ y, H (y+b)) = ∫ y, H y :=
    (measurePreserving_add_right volume b).integral_comp
      (MeasurableEquiv.addRight b).measurableEmbedding H
  have eq : (fun w => g w * distribution F V t x w) =
      fun w => H (scale t*w+b) := by
    funext w
    have hs := pos t
    have e : bulk V t x + density t*(scale t*w+b) = w := by
      unfold bulk field density b
      field_simp
      ring
    dsimp only [H]
    rw [e, show scale t*w+b = label V t x w by unfold b label; ring]
    rfl
  have r := Measure.integral_comp_mul_left (fun y => H (y+b)) (scale t)
  rw [shift, abs_of_pos (inv_pos.mpr (pos t)), smul_eq_mul] at r
  rw [eq,r]
  simp only [H,density,one_div]

/-- Compact support makes the first three moments finite. -/
structure Profile (F : ℝ → ℝ) : Prop where
  smooth : Differentiable ℝ F
  compact : HasCompactSupport F
  positive : ∀ u, 0 ≤ F u
  unit : (∫ u, F u) = 1
  centered : (∫ u, u*F u) = 0

/-- Reference second moment. -/
def variance (F : ℝ → ℝ) := ∫ z, z^2 * F z

/-- Every continuous velocity weight is integrable against each spatial slice. -/
lemma finite (h : Profile F) (g : ℝ → ℝ) (hg : Continuous g) :
    Integrable (fun u => g u * distribution F V t x u) := by
  let φ := ((Homeomorph.subRight V).trans (Homeomorph.mulLeft₀ (scale t) (pos t).ne')).trans
    (Homeomorph.subRight (t*(x-center V t)))
  have hc : HasCompactSupport (distribution F V t x) := h.compact.comp_homeomorph φ
  have hf : Continuous (distribution F V t x) := h.smooth.continuous.comp φ.continuous
  exact (hg.mul hf).integrable_of_hasCompactSupport hc.mul_left

lemma weighted (h : Profile F) (g : ℝ → ℝ) (hg : Continuous g) :
    Integrable (fun u => g u * F u) :=
  (hg.mul h.smooth.continuous).integrable_of_hasCompactSupport h.compact.mul_left

lemma linear (h : Profile F) (a b : ℝ) :
    (∫ z, (a+b*z)*F z) = a := by
  have i := h.smooth.continuous.integrable_of_hasCompactSupport (μ := volume) h.compact
  have j := weighted h (fun z => z) continuous_id
  simp_rw [add_mul, mul_assoc b]
  rw [integral_add (i.const_mul a) (j.const_mul b), integral_const_mul, integral_const_mul,
    h.unit, h.centered, mul_one, mul_zero, add_zero]

lemma quadratic (h : Profile F) (a b : ℝ) :
    (∫ z, (a+b*z)^2*F z) = a^2 + b^2*variance F := by
  have eq (z : ℝ) : (a+b*z)^2*F z =
      (a^2+(2*a*b)*z)*F z + b^2*(z^2*F z) := by ring
  simp_rw [eq]
  have i := weighted h (fun z => a^2+(2*a*b)*z)
    (continuous_const.add (continuous_const.mul continuous_id))
  have j := weighted h (fun z => z^2) (continuous_id.pow 2)
  rw [integral_add i (j.const_mul (b^2)), linear h, integral_const_mul, variance]

/-- The zeroth moment also certifies Gauss with the actual velocity integral. -/
lemma moments (h : Profile F) :
    let f := distribution F V t x
    let m := model V (variance F)
    (∫ u, f u) = m.ρ t x ∧ (∫ u, u*f u) = m.J t x ∧
      (∫ u, u^2*f u) = m.P t x ∧ HasDerivAt (m.E t) (∫ u, f u) x := by
  have m0 := integral V t x F (fun _ => 1)
  simp only [one_mul,h.unit,mul_one] at m0
  have m1 := integral V t x F (fun u => u)
  have m2 := integral V t x F (fun u => u^2)
  rw [linear h] at m1
  rw [quadratic h] at m2
  refine ⟨m0,m1,?_,m0.symm ▸ gauss V t x⟩
  change (∫ u, u^2 * distribution F V t x u) =
    density t * bulk V t x ^ 2 + variance F * density t ^ 3
  rw [m2]
  ring

/-! ## C. Profile existence and drift -/

/-- A differentiable positive-part square. -/
def cut (y : ℝ) := y * max y 0

lemma cutSmooth : Differentiable ℝ cut := by
  intro y
  rcases lt_trichotomy y 0 with h|h|h
  · apply (differentiableAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with z hz
    simp [cut, max_eq_right hz.le]
  · subst y
    suffices HasDerivAt cut 0 0 from this.differentiableAt
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have t : Tendsto (fun z : ℝ => max z 0) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((continuous_id.max continuous_const :
        Continuous (fun z : ℝ => max z 0)).continuousWithinAt
          (x := 0) (s := {(0:ℝ)}ᶜ)).tendsto
    apply t.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hn : z ≠ 0 := hz
    simp [cut, smul_eq_mul, inv_mul_cancel_left₀ hn]
  · apply (differentiableAt_id.mul differentiableAt_id).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with z hz
    simp [cut, max_eq_left hz.le]

/-- An explicit even profile before normalization. -/
def bump (u : ℝ) := cut (1-u^2)

lemma existsProfile : ∃ F : ℝ → ℝ, Profile F := by
  have h : Differentiable ℝ bump :=
    cutSmooth.comp (differentiable_const (1:ℝ) |>.sub (differentiable_id.pow 2))
  have hc : HasCompactSupport bump := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := 1))
    intro z hz
    have h1 : 0 < 1-z^2 := by
      by_contra! e
      exact hz (by simp [bump, cut, max_eq_right e])
    constructor <;> nlinarith
  have hn : 0 ≤ bump := by
    intro u
    change 0 ≤ (1-u^2)*max (1-u^2) 0
    rcases le_total (1-u^2) 0 with a|a
    · rw [max_eq_right a, mul_zero]
    · exact mul_nonneg a (le_max_right _ _)
  let Z := ∫ z, bump z
  have hp : 0 < Z := h.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (x := 0) hc hn (by norm_num [bump, cut])
  let F := fun z => bump z / Z
  have e : (∫ z, z*F z) = 0 := by
    have eq := Measure.integral_comp_mul_left (fun z => z * F z) (-1)
    have ev (z : ℝ) : F (-z) = F z := by simp [F,bump]
    simp only [one_mul, ev, neg_mul, integral_neg, inv_neg, inv_one, abs_neg,
      abs_one, one_smul] at eq
    linarith
  refine ⟨F, h.div_const Z, ?_, fun u => div_nonneg (hn u) hp.le, ?_, e⟩
  · simp only [F, div_eq_mul_inv]
    exact hc.mul_right
  · unfold F
    rw [integral_div]
    exact div_self hp.ne'

/-- Nonnegative kinetic solutions of Vlasov and Gauss with a uniquely
determined drifting field zero and arbitrarily small initial drift. -/
lemma kineticDrift {δ : ℝ} (hδ : 0 < δ) :
    ∃ (F : ℝ → ℝ) (V T : ℝ), Profile F ∧
      (∀ t x v, 0 ≤ distribution F V t x v) ∧
      (∀ t x v, deriv (fun u => distribution F V u x v) t +
        v*deriv (fun y => distribution F V t y v) x +
        field V t x * deriv (distribution F V t x) v = 0) ∧
      (∀ t x, HasDerivAt (field V t) (∫ v, distribution F V t x v) x) ∧
      Track (model V (variance F)) (center V) ∧
      center V 0 = 1/2 ∧ 0 < deriv (center V) 0 ∧ deriv (center V) 0 < δ ∧
      0 < T ∧ (∀ u ∈ Icc 0 T, center V u ∈ Ioo (0:ℝ) 1) ∧ center V T = 3/4 := by
  obtain ⟨G,hG⟩ := existsProfile
  obtain ⟨W,T,hw⟩ := drift (variance G) hδ
  exact ⟨G,W,T,hG,fun _ _ _ => hG.positive _,fun u y z => transport W u y z hG.smooth,
    fun u y => (moments W u y hG).2.2.2,hw⟩

/-! ## D. Uniform initial perturbations -/

/-- The reference solution also expands. The comparison is with its stationary
field zero. Smallness is measured in uniform phase space norm at time zero. -/
lemma separation (h : Profile F) {ε : ℝ} (he : 0 < ε) :
    ∃ V T : ℝ, 0 < V ∧ V < ε ∧ 0 < T ∧
      (∀ x, field V 0 x = field 0 0 x) ∧
      (∀ x v, |distribution F V 0 x v - distribution F 0 0 x v| < ε) ∧
      (∀ u ∈ Icc 0 T, center V u ∈ Ioo (0:ℝ) 1) ∧
      center V T - center 0 T = 1/4 ∧
      (∀ x, field 0 T x - field V T x = density T / 4) := by
  have hu := h.compact.uniformContinuous_of_continuous h.smooth.continuous
  obtain ⟨δ,hd,hh⟩ := Metric.uniformContinuous_iff.mp hu ε he
  obtain ⟨W,T,_,_,hv,hw,ht,inside,final⟩ :=
    drift (variance F) (lt_min he hd)
  rw [(dc W 0).deriv] at hv hw
  refine ⟨W,T,hv,lt_of_lt_of_le hw (min_le_left _ _),ht,?_,?_,inside,?_,?_⟩
  · intro y
    simp [field,center]
  · intro y w
    have hδ : dist (w-W) w < δ := by
      rw [Real.dist_eq, sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos hv]
      exact lt_of_lt_of_le hw (min_le_right _ _)
    simpa [distribution, label, scale, Real.dist_eq] using hh hδ
  · rw [final, center]
    ring
  · intro y
    rw [field,field,final,density,center]
    ring

end TwoStream.FieldZero.Ballistic.Kinetic
