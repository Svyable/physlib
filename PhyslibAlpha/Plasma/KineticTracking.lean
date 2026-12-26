/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.SingularTracking
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Common voltage stability for planar kinetic transport
The initial uniform error controls the electric field throughout a finite time slab.

## i. Overview

On a bounded velocity window compare classical distributions with common inflow,
matching velocity edges and common voltage. A weighted maximum argument uses
only a straight line tangent to the transport direction at the maximum.
The density is the velocity integral and Gauss is used in integrated form.

## ii. Key results

* `stability` propagates initial data using one velocity gradient bound.
* `tracking` controls zero displacement with a reference density floor.

## iii. Table of contents

- A. One sided maximum principle
- B. Common voltage
- C. Transport stability

## iv. References

See SingularTracking for the spatial estimate and VoltageTracking for the regular case.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Kinetic
open Set Filter MeasureTheory Real Topology

/-! ## A. One sided maximum principle -/

variable {t x v T d V L ε c : ℝ}

/-- A right maximum constrains the full derivative at the endpoint. -/
lemma endpoint {f : ℝ → ℝ} {a : ℝ} (df : HasDerivAt f a 0)
    (h : ∀ᶠ u in 𝓝[>] (0:ℝ), f u ≤ f 0) : a ≤ 0 := by
  apply le_of_tendsto (df.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0))
  filter_upwards [h, self_mem_nhdsWithin] with u hu hp
  rw [zero_add, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt hp)) (sub_nonpos.mpr hu)

/-- Exponential weighting bounds the possible growth at a nonzero maximum. -/
lemma barrier {f : ℝ → ℝ} {a : ℝ} (df : HasDerivAt f a 0)
    (h : ∀ᶠ u in 𝓝[>] (0:ℝ), |f u| * exp (-(c*(t-u))) ≤ |f 0| * exp (-(c*t))) :
    c * |f 0| ≤ |a| := by
  have w := (((hasDerivAt_id' (0:ℝ)).const_sub t).const_mul (-c)).exp
  have aux (g : ℝ → ℝ) (b : ℝ) (dg : HasDerivAt g b 0)
      (hg : ∀ u, |g u| = |f u|) (e : g 0 = |f 0|) : c * |f 0| ≤ -b := by
    have z := endpoint (dg.fun_mul w) (by
      filter_upwards [h] with u hu
      simp only [sub_zero, neg_mul, e]
      exact (mul_le_mul_of_nonneg_right ((le_abs_self _).trans_eq (hg u))
        (exp_pos _).le).trans hu)
    rw [sub_zero, e] at z
    apply le_of_mul_le_mul_right _ (exp_pos (-c*t))
    linarith
  rcases le_total 0 (f 0) with l | l
  · exact (aux f a df (fun _ => rfl) (abs_of_nonneg l).symm).trans (neg_le_abs _)
  · have z := aux (fun u => -f u) (-a) df.neg (fun _ => abs_neg _) (abs_of_nonpos l).symm
    rw [neg_neg] at z
    exact z.trans (le_abs_self _)

/-- Spatial inflow. Tangential rays are allowed to stay on the edge. -/
def incoming (d x v : ℝ) := (x = 0 ∧ 0 < v) ∨ (x = d ∧ v < 0)

lemma inside (hx : x ∈ Icc 0 d) (h : ¬incoming d x v) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), x - v*u ∈ Icc 0 d := by
  have z : Tendsto (fun u : ℝ => x - v*u) (𝓝[>] 0) (𝓝 x) := by
    simpa only [id_eq, mul_zero, sub_zero] using
      (tendsto_const_nhds (x := x) |>.sub (tendsto_const_nhds (x := v) |>.mul
        (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0)))))
  apply Eventually.and
  · rcases hx.1.eq_or_lt with e | l
    · have hv : v ≤ 0 := le_of_not_gt (fun a => h (.inl ⟨e.symm,a⟩))
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg hv (le_of_lt hu)).trans hx.1)
    · exact z.eventually (eventually_ge_nhds l)
  · rcases hx.2.eq_or_lt with e | l
    · have hv : 0 ≤ v := le_of_not_gt (fun a => h (.inr ⟨e,a⟩))
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (sub_le_self _ (mul_nonneg hv (le_of_lt hu))).trans hx.2
    · exact z.eventually (eventually_le_nhds l)

/-! ## B. Common voltage -/

/-- Time, position and velocity coordinates for the planar kinetic distribution. -/
abbrev Phase := ℝ × ℝ × ℝ

/-- Number density on the chosen velocity window. -/
def mass (f : Phase → ℝ) (V t x : ℝ) := ∫ v in -V..V, f (t,x,v)

/-- The local Vlasov law in backward directions with arbitrary trial acceleration.
The coefficient of the acceleration discrepancy is the velocity derivative. -/
structure Solution (T d V : ℝ) (f : Phase → ℝ) (E : ℝ → ℝ → ℝ) : Prop where
  cont : Continuous f
  field : ∀ t ∈ Icc 0 T, Continuous (E t)
  density : ∀ t ∈ Icc 0 T, IntervalIntegrable (mass f V t) volume 0 d
  gauss : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 d, ∀ y ∈ Icc 0 d, x ≤ y →
    E t y - E t x = ∫ z in x..y, mass f V t z
  transport : ∀ t ∈ Ioc 0 T, ∀ x ∈ Icc 0 d, ∀ v ∈ Ioo (-V) V, ¬incoming d x v →
    ∀ A : ℝ, HasDerivAt (fun u => f (t-u,x-v*u,v-A*u))
      ((E t x-A) * deriv (fun w => f (t,x,w)) v) 0

variable {f g : Phase → ℝ} {E H : ℝ → ℝ → ℝ}

lemma integralBound {a b M : ℝ} {p : ℝ → ℝ} (l : a ≤ b)
    (ip : IntervalIntegrable p volume a b) (bound : ∀ z ∈ Icc a b, |p z| ≤ M) :
    (∫ z in a..b, |p z|) ≤ (b-a)*M := by
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using
    intervalIntegral.integral_mono_on l ip.abs (intervalIntegrable_const (c := M)) bound

lemma massBound (a : Continuous f) (b : Continuous g) (hv : 0 < V)
    (err : ∀ v ∈ Icc (-V) V, |f (t,x,v) - g (t,x,v)| ≤ ε) :
    |mass f V t x - mass g V t x| ≤ 2*V*ε := by
  have cf : Continuous (fun v => f (t,x,v)) :=
    a.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have cg : Continuous (fun v => g (t,x,v)) :=
    b.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have l : -V ≤ V := by linarith
  unfold mass
  rw [← intervalIntegral.integral_sub (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _)]
  refine (intervalIntegral.abs_integral_le_integral_abs l).trans ?_
  simpa only [Pi.sub_apply, show V - -V = 2*V by ring] using
    integralBound l ((cf.sub cg).intervalIntegrable _ _) err

/-- The field estimate uses no velocity derivatives. -/
lemma field (a : Solution T d V f E) (b : Solution T d V g H)
    (hd : 0 < d) (hv : 0 < V) (ht : t ∈ Icc 0 T)
    (eq : (∫ z in (0:ℝ)..d, E t z) = ∫ z in (0:ℝ)..d, H t z)
    (err : ∀ y ∈ Icc 0 d, ∀ w ∈ Icc (-V) V, |f (t,y,w) - g (t,y,w)| ≤ ε)
    (hx : x ∈ Icc 0 d) : |E t x - H t x| ≤ d*(2*V*ε) := by
  have i := a.density t ht
  have j := b.density t ht
  have cf := a.field t ht
  have cg := b.field t ht
  apply le_trans (Singular.fieldBound hd (cf.sub cg) ?_ (i.sub j) ?_ hx)
  · simpa only [sub_zero] using integralBound hd.le (i.sub j)
      (fun y hy => massBound a.cont b.cont hv (err y hy))
  · simp only [Pi.sub_apply]
    rw [intervalIntegral.integral_sub (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _),
      eq,sub_self]
  · intro u hu w hw l
    have sub : uIcc u w ⊆ uIcc 0 d := by
      rw [uIcc_of_le l,uIcc_of_le hd.le]
      exact Icc_subset_Icc hu.1 hw.2
    rw [intervalIntegral.integral_sub (i.mono_set sub) (j.mono_set sub),
      ← a.gauss t ht u hu w hw l, ← b.gauss t ht u hu w hw l]
    simp only [Pi.sub_apply]
    ring

/-! ## C. Transport stability -/

/-- Identical boundary inputs and a derivative bound for the second solution. -/
structure Comparison (T d V L : ℝ) (f g : Phase → ℝ) (E H : ℝ → ℝ → ℝ) : Prop where
  first : Solution T d V f E
  second : Solution T d V g H
  voltage : ∀ t ∈ Icc 0 T, (∫ z in (0:ℝ)..d, E t z) = ∫ z in (0:ℝ)..d, H t z
  inflow : ∀ t ∈ Ioc 0 T, ∀ x ∈ Icc 0 d, ∀ v ∈ Icc (-V) V,
    incoming d x v ∨ v = -V ∨ v = V → f (t,x,v) = g (t,x,v)
  gradient : ∀ t ∈ Ioc 0 T, ∀ x ∈ Icc 0 d, ∀ v ∈ Ioo (-V) V,
    |deriv (fun w => g (t,x,w)) v| ≤ L

/-- A strict exponential supersolution controls the whole closed slab. -/
lemma weighted (h : Comparison T d V L f g E H) (hd : 0 < d) (hv : 0 < V)
    (hc : d*(2*V)*L < c) (he : 0 ≤ ε)
    (initial : ∀ x ∈ Icc 0 d, ∀ v ∈ Icc (-V) V, |f (0,x,v)-g (0,x,v)| ≤ ε)
    {s y w : ℝ} (hs : s ∈ Icc 0 T) (hy : y ∈ Icc 0 d) (hw : w ∈ Icc (-V) V) :
    |f (s,y,w)-g (s,y,w)| * exp (-(c*s)) ≤ ε := by
  let F := fun z : Phase => |f z-g z| * exp (-(c*z.1))
  have cf : Continuous F := ((h.first.cont.sub h.second.cont).abs).mul
    (Real.continuous_exp.comp ((continuous_const (y := c)).mul continuous_fst).neg)
  let B := Icc (0:ℝ) T ×ˢ (Icc (0:ℝ) d ×ˢ Icc (-V) V)
  have compact : IsCompact B := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have mem : (s,y,w) ∈ B := ⟨hs,hy,hw⟩
  obtain ⟨⟨t,x,v⟩,⟨ht,hx,hu⟩,mx⟩ := compact.exists_isMaxOn ⟨_,mem⟩ cf.continuousOn
  refine (show F (s,y,w) ≤ F (t,x,v) from mx mem).trans ?_
  by_contra! big
  change ε < |f (t,x,v)-g (t,x,v)| * exp (-(c*t)) at big
  have pos := pos_of_mul_pos_left (he.trans_lt big) (exp_pos _).le
  have ht' : t ∈ Ioc 0 T := by
    refine ⟨ht.1.lt_of_ne ?_,ht.2⟩
    rintro rfl
    exact (initial x hx v hu).not_gt (by simpa using big)
  have off : ¬(incoming d x v ∨ v = -V ∨ v = V) := by
    intro bad
    simp [h.inflow t ht' x hx v hu bad] at pos
  push Not at off
  have vi : v ∈ Ioo (-V) V := ⟨hu.1.lt_of_ne (Ne.symm off.2.1),hu.2.lt_of_ne off.2.2⟩
  have err (z) (hz : z ∈ Icc 0 d) (p) (hp : p ∈ Icc (-V) V) :
      |f (t,z,p)-g (t,z,p)| ≤ |f (t,x,v)-g (t,x,v)| :=
    le_of_mul_le_mul_right (show F (t,z,p) ≤ F (t,x,v) from
      mx (show (t,z,p) ∈ B from ⟨ht,hz,hp⟩)) (exp_pos _)
  have e := field h.first h.second hd hv ht (h.voltage t ht) err hx
  let A := E t x
  have df := (h.first.transport t ht' x hx v vi off.1 A).fun_sub
    (h.second.transport t ht' x hx v vi off.1 A)
  have z : Tendsto (fun u : ℝ => v - A*u) (𝓝[>] 0) (𝓝 v) := by
    simpa only [id_eq,mul_zero,sub_zero] using
      (tendsto_const_nhds (x := v) |>.sub (tendsto_const_nhds (x := A) |>.mul
        (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0)))))
  have bound := barrier (c := c) (t := t) df (by
    filter_upwards [Ioc_mem_nhdsGT ht'.1, inside hx off.1,
      z.eventually (Ioo_mem_nhds vi.1 vi.2)] with u ut ux uv
    simp only [mul_zero,sub_zero]
    exact mx (show (t-u,x-v*u,v-A*u) ∈ B from
      ⟨⟨sub_nonneg.mpr ut.2,(sub_le_self _ ut.1.le).trans ht.2⟩,ux,Ioo_subset_Icc_self uv⟩))
  simp only [A,mul_zero,sub_zero,sub_self,zero_mul,zero_sub,abs_neg,abs_mul,
    abs_sub_comm (H t x)] at bound
  apply (mul_lt_mul_of_pos_right hc pos).not_ge
  refine bound.trans ((mul_le_mul e (h.gradient t ht' x hx v vi)
    (abs_nonneg _) ((abs_nonneg _).trans e)).trans_eq ?_)
  ring

/-- Closing the strict barrier by continuity removes the rate slack. -/
lemma stability (h : Comparison T d V L f g E H) (hd : 0 < d) (hv : 0 < V)
    (he : 0 ≤ ε)
    (initial : ∀ x ∈ Icc 0 d, ∀ v ∈ Icc (-V) V, |f (0,x,v)-g (0,x,v)| ≤ ε)
    (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 d) (hu : v ∈ Icc (-V) V) :
    |f (t,x,v)-g (t,x,v)| ≤ ε * exp (d*(2*V)*L*t) := by
  let r := d*(2*V)*L
  have z : Tendsto (fun c : ℝ => ε * exp (c*t)) (𝓝[>] r) (𝓝 (ε * exp (r*t))) :=
    tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_id.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds))
  apply ge_of_tendsto z
  filter_upwards [self_mem_nhdsWithin] with c hc
  have e := weighted h hd hv (show r < c from hc) he initial ht hx hu
  rw [exp_neg, ← div_eq_mul_inv] at e
  exact (div_le_iff₀ (exp_pos _)).mp e

/-- A zero initial discrepancy propagates exactly. -/
lemma uniqueness (h : Comparison T d V L f g E H) (hd : 0 < d) (hv : 0 < V)
    (initial : ∀ x ∈ Icc 0 d, ∀ v ∈ Icc (-V) V, f (0,x,v) = g (0,x,v))
    (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 d) (hu : v ∈ Icc (-V) V) :
    f (t,x,v) = g (t,x,v) := by
  simpa [sub_eq_zero] using stability h hd hv (le_refl 0)
    (fun x hx v hu => by simp [initial x hx v hu]) ht hx hu

/-- A one-sided density floor suffices at the observation time. -/
lemma lower (a : Solution T d V f E) (ht : t ∈ Icc 0 T)
    {q r μ : ℝ} (hq : q ∈ Icc 0 d) (hr : r ∈ Icc 0 d) (l : q ≤ r)
    (floor : ∀ z ∈ Icc q r, μ ≤ mass f V t z) : μ*(r-q) ≤ E t r - E t q := by
  rw [a.gauss t ht q hq r hr l,mul_comm]
  have sub : uIcc q r ⊆ uIcc 0 d := by
    rw [uIcc_of_le l,uIcc_of_le (hq.1.trans hq.2)]
    exact Icc_subset_Icc hq.1 hr.2
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using
    intervalIntegral.integral_mono_on l (intervalIntegrable_const (c := μ))
      ((a.density t ht).mono_set sub) floor

/-- Common voltage controls any two zeros from the initial distribution error. -/
lemma tracking (h : Comparison T d V L f g E H) (hd : 0 < d) (hv : 0 < V)
    (he : 0 ≤ ε)
    (initial : ∀ x ∈ Icc 0 d, ∀ v ∈ Icc (-V) V, |f (0,x,v)-g (0,x,v)| ≤ ε)
    (ht : t ∈ Icc 0 T) {q r μ : ℝ} (hq : q ∈ Icc 0 d) (hr : r ∈ Icc 0 d)
    (eq : E t q = 0) (er : H t r = 0)
    (floor : ∀ z ∈ uIcc q r, μ ≤ mass f V t z) :
    μ*|r-q| ≤ d*(2*V*(ε * exp (d*(2*V)*L*t))) := by
  have z := field h.first h.second hd hv ht (h.voltage t ht)
    (fun x hx v hu => stability h hd hv he initial ht hx hu) hr
  rw [er,sub_zero] at z
  apply le_trans _ z
  rcases le_total q r with l | l
  · rw [uIcc_of_le l] at floor
    rw [abs_of_nonneg (sub_nonneg.mpr l)]
    have e := lower h.first ht hq hr l floor
    rw [eq,sub_zero] at e
    exact e.trans (le_abs_self _)
  · rw [uIcc_comm,uIcc_of_le l] at floor
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr l)]
    have e := lower h.first ht hr hq l floor
    rw [eq,zero_sub] at e
    exact e.trans (neg_le_abs _)

end TwoStream.Kinetic
