/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.FreeOffset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transport with injection and escape

## i. Overview

The active charge interval can change at every time. Only particles
currently in the gap satisfy Newton's equations. Compare each pair
back to its initial or incoming trace. A bounded supremum replaces the
compact rectangle of labels and times used for closed trajectories.

## ii. Key results

* `OpenFlow` describes dynamics on a moving interval.
* `propagate` controls every surviving particle from its entry data.

## iii. Table of contents

- A. Moving labels
- B. Comparison from entry
- C. Propagation

## iv. References

FreeOffset supplies the scalar exponential comparison.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Rank
open Set Real

/-! ## A. Moving labels -/

variable {d T t c p v M : ℝ} {L U r s : ℝ → ℝ} {X Y V W E H : ℝ → ℝ → ℝ}

/-- Charge labels run from the left electrode to the right electrode.
There is no dynamical constraint on labels outside this interval. -/
structure OpenFlow (L U : ℝ → ℝ) (d T : ℝ) (r : ℝ → ℝ) (X V E : ℝ → ℝ → ℝ) : Prop where
  cover : ∀ t ∈ Icc 0 T, Cover (L t) (U t) d (r t) (fun i => X i t) (E t)
  inside : ∀ t ∈ Icc 0 T, ∀ i ∈ Icc (L t) (U t), X i t ∈ Icc 0 d
  motion : ∀ t ∈ Icc 0 T, ∀ i ∈ Icc (L t) (U t), HasDerivAt (X i) (V i t) t
  force : ∀ t ∈ Icc 0 T, ∀ i ∈ Icc (L t) (U t), HasDerivAt (V i) (E t (X i t)) t

/-- Every active label can be traced within the gap to initial time
or a common electrode. Only the errors at that trace are prescribed. -/
def Traces (L U : ℝ → ℝ) (d T p v : ℝ) (X V Y W : ℝ → ℝ → ℝ) :=
  ∀ t ∈ Icc 0 T, ∀ i ∈ Icc (L t) (U t), ∃ a ∈ Icc 0 t,
    (∀ u ∈ Icc a t, i ∈ Icc (L u) (U u)) ∧
    (a = 0 ∨ (X i a = 0 ∧ Y i a = 0) ∨ (X i a = d ∧ Y i a = d)) ∧
    |X i a - Y i a| ≤ p ∧ |V i a - W i a| ≤ v

/-! ## B. Comparison from entry -/

lemma entryBound {a : ℝ} {f g A : ℝ → ℝ} (ha : 0 ≤ a) (ht : a ≤ t)
    (hc : 0 ≤ c) (hm : 0 ≤ M)
    (df : ∀ u ∈ Icc a t, HasDerivAt f (g u) u)
    (dg : ∀ u ∈ Icc a t, HasDerivAt g (A u) u)
    (acc : ∀ u ∈ Icc a t, A u ≤ c^2*(M*exp (c*u))) :
    f t - M*exp (c*t) ≤ f a - M + (t-a)*g a := by
  have sub (u : ℝ) (hu : u ∈ Icc 0 (t-a)) : u+a ∈ Icc a t :=
    ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have w := compare (f := fun u => f (u+a)) (g := fun u => g (u+a))
    (A := fun u => A (u+a)) (M := M*exp (c*a)) (c := c) (sub_nonneg.mpr ht)
    (fun u hu => by
      simpa [Function.comp_def] using (df _ (sub u hu)).comp u ((hasDerivAt_id' u).add_const a))
    (fun u hu => by
      simpa [Function.comp_def] using (dg _ (sub u hu)).comp u ((hasDerivAt_id' u).add_const a))
    (fun u hu => by
      have z := acc _ (sub u hu)
      rw [mul_add,exp_add] at z
      linarith)
  rw [sub_add_cancel,zero_add,show c*(t-a) = c*t-c*a by ring,exp_sub,
    show M*exp (c*a)*(exp (c*t)/exp (c*a)) = M*exp (c*t) by
      rw [mul_assoc,mul_div_cancel₀ _ (exp_pos _).ne']] at w
  have m := mul_le_mul_of_nonneg_left (one_le_exp (mul_nonneg hc ha)) hm
  linarith [mul_nonneg (sub_nonneg.mpr ht) (mul_nonneg (mul_nonneg hm (exp_pos (c*a)).le) hc)]

/-! ## C. Propagation -/

variable (f : OpenFlow L U d T r X V E) (g : OpenFlow L U d T s Y W H)
    (hd : 0 < d) (drive : sameDrive d T E H) (rate : ∀ u ∈ Icc 0 T, 2*(U u-L u)/d ≤ c^2)
    (data : Traces L U d T p v X V Y W)

include f g hd drive rate data

lemma propagate (ht : t ∈ Icc 0 T) (hc : 0 ≤ c) {i : ℝ} (hi : i ∈ Icc (L t) (U t)) :
    |X i t - Y i t| ≤ (p+t*v)*exp (c*t) := by
  let S := {z : ℝ | ∃ u ∈ Icc 0 t, ∃ j ∈ Icc (L u) (U u),
    z = |X j u - Y j u| / exp (c*u)}
  let m := sSup S
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have b : BddAbove S := by
    refine ⟨d,?_⟩
    rintro _ ⟨u,hu,j,hj,rfl⟩
    have x := f.inside u (sub hu) j hj
    have y := g.inside u (sub hu) j hj
    apply (div_le_iff₀ (exp_pos _)).mpr
    have k := mul_le_mul_of_nonneg_left (one_le_exp (mul_nonneg hc hu.1)) hd.le
    rw [abs_le]
    constructor <;> linarith [x.1,x.2,y.1,y.2]
  have mem : |X i t - Y i t| / exp (c*t) ∈ S := ⟨t,right_mem_Icc.mpr ht.1,i,hi,rfl⟩
  have hm : 0 ≤ m := (div_nonneg (abs_nonneg _) (exp_pos _).le).trans (le_csSup b mem)
  have env (u) (hu : u ∈ Icc 0 t) (j) (hj : j ∈ Icc (L u) (U u)) :
      |X j u - Y j u| ≤ m*exp (c*u) :=
    (div_le_iff₀ (exp_pos _)).mp (le_csSup b ⟨u,hu,j,hj,rfl⟩)
  have step (u) (hu : u ∈ Icc 0 t) (j) (hj : j ∈ Icc (L u) (U u)) :
      |X j u - Y j u| ≤ m*exp (c*u) - m + (p+t*v) := by
    obtain ⟨a,ha,live,_,pos,vel⟩ := data u (sub hu) j hj
    have h (w : ℝ) (hw : w ∈ Icc a u) : w ∈ Icc 0 t :=
      ⟨ha.1.trans hw.1,hw.2.trans hu.2⟩
    have acc (w : ℝ) (hw : w ∈ Icc a u) :
        |E w (X j w) - H w (Y j w)| ≤ c^2*(m*exp (c*w)) := by
      have z := sub (h w hw)
      have n : 0 ≤ m*exp (c*w) := by positivity
      exact (acceleration hd n (f.cover w z) (g.cover w z) (drive w z)
        (env w (h w hw)) (live w hw)).trans (mul_le_mul_of_nonneg_right (rate w z) n)
    have e := entryBound (f := fun w => X j w - Y j w) (g := fun w => V j w - W j w)
      (A := fun w => E w (X j w) - H w (Y j w)) ha.1 ha.2 hc hm
      (fun w hw => (f.motion w (sub (h w hw)) j (live w hw)).fun_sub
        (g.motion w (sub (h w hw)) j (live w hw)))
      (fun w hw => (f.force w (sub (h w hw)) j (live w hw)).fun_sub
        (g.force w (sub (h w hw)) j (live w hw)))
      (fun w hw => (abs_le.mp (acc w hw)).2)
    have z := entryBound (f := fun w => Y j w - X j w) (g := fun w => W j w - V j w)
      (A := fun w => H w (Y j w) - E w (X j w)) ha.1 ha.2 hc hm
      (fun w hw => (g.motion w (sub (h w hw)) j (live w hw)).fun_sub
        (f.motion w (sub (h w hw)) j (live w hw)))
      (fun w hw => (g.force w (sub (h w hw)) j (live w hw)).fun_sub
        (f.force w (sub (h w hw)) j (live w hw)))
      (fun w hw => by linarith [(abs_le.mp (acc w hw)).1])
    have mv := mul_le_mul (show u-a ≤ t by linarith [ha.1,hu.2]) vel
      (abs_nonneg _) ht.1
    have av := mul_le_mul_of_nonneg_left (le_abs_self (V j a - W j a)) (sub_nonneg.mpr ha.2)
    have bv := mul_le_mul_of_nonneg_left (neg_le_abs (V j a - W j a)) (sub_nonneg.mpr ha.2)
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp pos).1,(abs_le.mp pos).2]
  have bound : m ≤ p+t*v := by
    by_contra! bad
    have inc : m ≤ m - (m-(p+t*v))/exp (c*t) := by
      apply csSup_le ⟨_,mem⟩
      rintro _ ⟨u,hu,j,hj,rfl⟩
      apply (div_le_iff₀ (exp_pos _)).mpr
      have loss := mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hu.2 hc)) (div_nonneg (sub_nonneg.mpr bad.le) (exp_pos (c*t)).le)
      rw [div_mul_cancel₀ _ (exp_pos _).ne'] at loss
      linarith [step u hu j hj]
    exact (sub_lt_self m (div_pos (sub_pos.mpr bad) (exp_pos _))).not_ge inc
  exact (env t (right_mem_Icc.mpr ht.1) i hi).trans
    (mul_le_mul_of_nonneg_right bound (exp_pos _).le)

end TwoStream.Rank
