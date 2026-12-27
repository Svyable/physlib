/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.VoltageOffset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Common voltage propagation without matching zero labels
A uniform exponential estimate controls trajectories with different field offsets.

## i. Overview

Take a common compact label interval covering the gap for both flows.
The charge per gap width is bounded by the square of a rate c.
Maximize the exponentially weighted position error. Common voltage
controls the acceleration by this maximum. Subtract the exponential
envelope twice to recover an estimate from initial data.

## ii. Key results

* `transport` bounds matched positions without identifying the offsets.
* `forceBound` bounds the difference in the zero labels.
* `tracking` and `linearBound` control singular zero displacement.

## iii. Table of contents

- A. Scalar comparison
- B. Covering flows
- C. Uniform propagation
- D. Singular zeros

## iv. References

VoltageOffset supplies the spatial estimate.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Rank
open Set Real

/-! ## A. Scalar comparison -/

variable {t T c M p v : ℝ}

lemma ceiling {f g : ℝ → ℝ} (ht : 0 ≤ t)
    (df : ∀ u ∈ Icc 0 t, HasDerivAt f (g u) u)
    (bound : ∀ u ∈ Icc 0 t, g u ≤ v) : f t - f 0 ≤ t*v := by
  rcases ht.eq_or_lt with e | l
  · simp [← e]
  obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope f g l
    (fun u hu => (df u hu).continuousAt.continuousWithinAt)
    (fun u hu => df u (Ioo_subset_Icc_self hu))
  rw [sub_zero] at e
  rw [mul_comm]
  exact (div_le_iff₀ l).mp (e.symm.trans_le (bound u (Ioo_subset_Icc_self hu)))

lemma compare {f g A : ℝ → ℝ} (ht : 0 ≤ t)
    (df : ∀ u ∈ Icc 0 t, HasDerivAt f (g u) u)
    (dg : ∀ u ∈ Icc 0 t, HasDerivAt g (A u) u)
    (acc : ∀ u ∈ Icc 0 t, A u ≤ c^2*(M*exp (c*u))) :
    f t - M*exp (c*t) ≤ f 0 - M + t*(g 0-M*c) := by
  have de (u : ℝ) := ((hasDerivAt_id' u).const_mul c).exp
  have vel (s : ℝ) (hs : s ∈ Icc 0 t) :
      g s - M*c*exp (c*s) ≤ g 0-M*c := by
    have w := ceiling (t := s) (f := fun u => g u - M*c*exp (c*u))
      (g := fun u => A u - M*c*(exp (c*u)*(c*1))) (v := 0) hs.1
      (fun u hu => (dg u ⟨hu.1,hu.2.trans hs.2⟩).fun_sub ((de u).const_mul (M*c)))
      (fun u hu => by linarith [acc u ⟨hu.1,hu.2.trans hs.2⟩])
    simpa only [mul_zero,exp_zero,mul_one,sub_nonpos] using w
  have w := ceiling (t := t) (f := fun u => f u - M*exp (c*u))
    (g := fun u => g u - M*(exp (c*u)*(c*1))) (v := g 0-M*c) ht
    (fun u hu => (df u hu).fun_sub ((de u).const_mul M))
    (fun u hu => by linarith [vel u hu])
  rw [mul_zero,exp_zero,mul_one] at w
  linarith

/-! ## B. Covering flows -/

variable {l b d : ℝ} {r s : ℝ → ℝ} {X Y V W E H : ℝ → ℝ → ℝ}

/-- A fixed interval of particles contains all labels occupying the gap. -/
structure Slab (l b d T : ℝ) (r : ℝ → ℝ) (X V E : ℝ → ℝ → ℝ) : Prop where
  flow : Flow (Icc l b) T r X V E
  cover : ∀ t ∈ Icc 0 T, Cover l b d (r t) (fun i => X i t) (E t)
  joint : ContinuousOn (fun z : ℝ × ℝ => X z.2 z.1) (Icc 0 T ×ˢ Icc l b)

/-- Time dependent voltage may vary, provided the two drives agree. -/
def sameDrive (d T : ℝ) (E H : ℝ → ℝ → ℝ) :=
  ∀ t ∈ Icc 0 T, (∫ x in (0:ℝ)..d, E t x) = ∫ x in (0:ℝ)..d, H t x

variable (f : Slab l b d T r X V E) (g : Slab l b d T s Y W H)
    (hd : 0 < d) (drive : sameDrive d T E H)
    (rate : 2*(b-l)/d ≤ c^2)
    (hp : ∀ i ∈ Icc l b, |X i 0 - Y i 0| ≤ p)
    (hv : ∀ i ∈ Icc l b, |V i 0 - W i 0| ≤ v)

include f g hd drive rate hp hv

lemma upper (ht : t ∈ Icc 0 T) (hc : 0 ≤ c) (hm : 0 ≤ M)
    (env : ∀ u ∈ Icc 0 t, ∀ i ∈ Icc l b, |X i u - Y i u| ≤ M*exp (c*u))
    {j : ℝ} (hj : j ∈ Icc l b) :
    X j t - Y j t - M*exp (c*t) ≤ p - M + t*v := by
  have sub : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have a (u) (hu : u ∈ Icc 0 t) :
      E u (X j u) - H u (Y j u) ≤ c^2*(M*exp (c*u)) := by
    have z := acceleration hd (by positivity : 0 ≤ M*exp (c*u)) (f.cover u (sub hu))
      (g.cover u (sub hu)) (drive u (sub hu)) (env u hu) hj
    exact (le_abs_self _).trans (z.trans (mul_le_mul_of_nonneg_right rate (by positivity)))
  have z := compare (f := fun u => X j u - Y j u) (g := fun u => V j u - W j u)
    ht.1 (fun u hu => (f.flow.motion u (sub hu) j hj).fun_sub (g.flow.motion u (sub hu) j hj))
    (fun u hu => (f.flow.force u (sub hu) j hj).fun_sub (g.flow.force u (sub hu) j hj)) a
  linarith [(abs_le.mp (hp j hj)).2,mul_le_mul_of_nonneg_left (abs_le.mp (hv j hj)).2
    ht.1,mul_nonneg ht.1 (mul_nonneg hm hc)]

/-! ## C. Uniform propagation -/

lemma transport (ht : t ∈ Icc 0 T) (hc : 0 ≤ c) {i : ℝ} (hi : i ∈ Icc l b) :
    |X i t - Y i t| ≤ (p+t*v)*exp (c*t) := by
  let B := Icc (0:ℝ) t ×ˢ Icc l b
  let F := fun z : ℝ × ℝ => |X z.2 z.1 - Y z.2 z.1| / exp (c*z.1)
  have sub : B ⊆ Icc (0:ℝ) T ×ˢ Icc l b :=
    fun _ h => ⟨⟨h.1.1,h.1.2.trans ht.2⟩,h.2⟩
  have cf : ContinuousOn F B := ((f.joint.mono sub).sub (g.joint.mono sub)).abs.div
    (continuous_exp.comp ((continuous_const (y := c)).mul continuous_fst)).continuousOn
    (fun _ _ => (exp_pos _).ne')
  have mem : (t,i) ∈ B := ⟨right_mem_Icc.mpr ht.1,hi⟩
  have compact : IsCompact B := isCompact_Icc.prod isCompact_Icc
  obtain ⟨⟨u,j⟩,⟨hu,hj⟩,mx⟩ := compact.exists_isMaxOn ⟨_,mem⟩ cf
  let m := F (u,j)
  have hm : 0 ≤ m := div_nonneg (abs_nonneg _) (exp_pos _).le
  have env (w) (hw : w ∈ Icc 0 u) (k) (hk : k ∈ Icc l b) :
      |X k w - Y k w| ≤ m*exp (c*w) :=
    (div_le_iff₀ (exp_pos _)).mp
      (mx (show (w,k) ∈ B from ⟨⟨hw.1,hw.2.trans hu.2⟩,hk⟩))
  have hu' : u ∈ Icc 0 T := ⟨hu.1,hu.2.trans ht.2⟩
  have a := upper f g hd drive rate hp hv hu' hc hm env hj
  have z := upper g f hd (fun w hw => (drive w hw).symm) rate
    (fun k hk => (abs_sub_comm _ _).trans_le (hp k hk))
    (fun k hk => (abs_sub_comm _ _).trans_le (hv k hk)) hu' hc hm
    (fun w hw k hk => (abs_sub_comm _ _).trans_le (env w hw k hk)) hj
  have eq : m * exp (c*u) = |X j u - Y j u| := div_mul_cancel₀ _ (exp_pos _).ne'
  have le : m ≤ p+t*v := by
    have l := mul_le_mul_of_nonneg_right hu.2 ((abs_nonneg _).trans (hv i hi))
    rcases le_total (Y j u) (X j u) with q | q
    · rw [abs_of_nonneg (sub_nonneg.mpr q)] at eq
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr q)] at eq
      linarith
  exact (div_le_iff₀ (exp_pos _)).mp ((show F (t,i) ≤ m from mx mem).trans le)

lemma forceBound (ht : t ∈ Icc 0 T) (hc : 0 ≤ c) :
    |2*(r t-s t)| ≤ c^2*((p+t*v)*exp (c*t)) := by
  obtain ⟨i,hi,_⟩ := (f.cover t ht).full 0 (left_mem_Icc.mpr hd.le)
  have m {j : ℝ} (hj : j ∈ Icc l b) := transport f g hd drive rate hp hv ht hc hj
  have z := acceleration hd ((abs_nonneg _).trans (m hi))
    (f.cover t ht) (g.cover t ht) (drive t ht) (fun _ hj => m hj) hi
  rw [f.flow.gauss t ht i hi,g.flow.gauss t ht i hi,abs_sub_comm,
    show 2*(i-s t)-2*(i-r t) = 2*(r t-s t) by ring] at z
  exact z.trans (mul_le_mul_of_nonneg_right rate ((abs_nonneg _).trans (m hi)))

/-! ## D. Singular zeros -/

open VirtualCathode

omit f g hd drive rate hp hv in
lemma project {A : ℝ → ℝ} (mono : Monotone A) {q w z R : ℝ}
    (hq : q ∈ Icc 0 d) (zero : A q = 0) (hw : w ∈ Icc 0 d) (move : |z-w| ≤ R) :
    ∃ u ∈ Icc 0 d, |u-w| ≤ R ∧ |A u| ≤ |A z| := by
  by_cases h : z < 0
  · have l : A 0 ≤ 0 := (mono hq.1).trans_eq zero
    refine ⟨0,⟨le_rfl,hw.1.trans hw.2⟩,?_,?_⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr hw.1)]
      linarith [(abs_le.mp move).1]
    · rw [abs_of_nonpos l]
      exact (neg_le_neg (mono h.le)).trans (neg_le_abs _)
  by_cases k : d < z
  · have l : 0 ≤ A d := zero.symm.trans_le (mono hq.2)
    refine ⟨d,⟨hw.1.trans hw.2,le_rfl⟩,?_,?_⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr hw.2)]
      linarith [(abs_le.mp move).2]
    · rw [abs_of_nonneg l]
      exact (mono k.le).trans (le_abs_self _)
  exact ⟨z,⟨le_of_not_gt h,le_of_not_gt k⟩,move,le_rfl⟩

variable {σ : Shape} {k w : ℝ} {x a y B : ℝ → ℝ}

/-- The leading coefficient of the transport radius is one, with a cubic
correction for the unmatched electrode offsets. -/
lemma tracking (ht : t ∈ Icc 0 T) (hc : 0 ≤ c)
    (ref : Charge.Reference σ k d x a y B (E t))
    (hw : w ∈ Icc 0 d) (zero : H t w = 0) :
    6*k^4*(|w-x σ.l| - (p+t*v)*exp (c*t)) ≤ (c^2*((p+t*v)*exp (c*t)))^3 := by
  obtain ⟨i,hi,e⟩ := (g.cover t ht).full w hw
  have m := transport f g hd drive rate hp hv ht hc hi
  rw [e] at m
  have hj : x σ.l ∈ Icc 0 d :=
    ⟨ref.join.location.2.2.1.le,ref.join.location.2.2.2.le⟩
  have zj := ref.left 0 (left_mem_Icc.mpr σ.hl.le)
  rw [ref.join.left.origin,sub_zero,ref.join.traces.1,neg_zero] at zj
  obtain ⟨u,hu,near,le⟩ := project (f.cover t ht).mono hj zj hw m
  have j := (Rank.zero g.flow ht hi).mp (e ▸ zero)
  rw [f.flow.gauss t ht i hi,j,show 2*(s t-r t) = -(2*(r t-s t)) by ring,abs_neg] at le
  have a₁ := le.trans (forceBound f g hd drive rate hp hv ht hc)
  refine le_trans ?_ ((Charge.inverse ref hu).trans (pow_le_pow_left₀ (abs_nonneg _) a₁ 3))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [abs_sub_comm] at near
  linarith [abs_sub_le w u (x σ.l)]

/-- Global linear bound. For radius above one use the diameter of the gap. -/
lemma linearBound (ht : t ∈ Icc 0 T) (hc : 0 ≤ c)
    (ref : Charge.Reference σ k d x a y B (E t))
    (hw : w ∈ Icc 0 d) (zero : H t w = 0) :
    |w-x σ.l| ≤ max d (1+c^6/(6*k^4)) * ((p+t*v)*exp (c*t)) := by
  let R := (p+t*v)*exp (c*t)
  have hk := ref.join.right.amplitude
  have hj : x σ.l ∈ Icc 0 d :=
    ⟨ref.join.location.2.2.1.le,ref.join.location.2.2.2.le⟩
  obtain ⟨i,hi,_⟩ := (g.cover t ht).full w hw
  have pos : 0 ≤ R := (abs_nonneg _).trans (transport f g hd drive rate hp hv ht hc hi)
  rcases le_total 1 R with l | l
  · have z : |w-x σ.l| ≤ d := abs_le.mpr
      ⟨by linarith [hw.1,hj.2],by linarith [hw.2,hj.1]⟩
    exact z.trans ((le_mul_of_one_le_right hd.le l).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) pos))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) pos)
  have z := tracking f g hd drive rate hp hv ht hc ref hw zero
  change 6*k^4*(|w-x σ.l| - R) ≤ (c^2*R)^3 at z
  have m : R^3 ≤ R := by nlinarith [mul_nonneg (sq_nonneg R) (sub_nonneg.mpr l)]
  rw [add_mul,one_mul,div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left m (show 0 ≤ c^6 by positivity)]

end TwoStream.Rank
