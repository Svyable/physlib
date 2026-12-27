/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear displacement in ordered charge coordinates
Matched field offsets cancel the acceleration difference along each common label.

## i. Overview

Use two units of charge per unit label. The offset fixes the zero label
at each time. Only labels in a common interval are followed. They must
stay in the flow throughout the observation slab. Equal voltage by itself
does not prescribe equal offsets. No positive lower bound on the spatial
Jacobian is needed.

## ii. Key results

* `displacement` identifies the exact label controlling a pair of field zeros.
* `linear` needs initial bounds only on labels reached by the zero.
* `currentIdentity` converts velocity error to current and Jacobian errors.

## iii. Table of contents

- A. Ordered trajectories
- B. Zero comparison
- C. Current traces

## iv. References

The normalization agrees with the pulse trajectories in ColdPulse.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Rank
open Set

/-! ## A. Ordered trajectories -/

/-- The field offset is specified by the charge label r of its zero.
Position and velocity take the label first and time second. -/
structure Flow (S : Set ℝ) (T : ℝ) (r : ℝ → ℝ) (X V E : ℝ → ℝ → ℝ) : Prop where
  order : ∀ t ∈ Icc 0 T, StrictMonoOn (fun a => X a t) S
  gauss : ∀ t ∈ Icc 0 T, ∀ a ∈ S, E t (X a t) = 2*(a-r t)
  motion : ∀ t ∈ Icc 0 T, ∀ a ∈ S, HasDerivAt (X a) (V a t) t
  force : ∀ t ∈ Icc 0 T, ∀ a ∈ S, HasDerivAt (V a) (E t (X a t)) t

variable {S : Set ℝ} {T t a p v : ℝ} {r : ℝ → ℝ} {X V E Y W H : ℝ → ℝ → ℝ}

lemma affine {f : ℝ → ℝ} {c : ℝ} (ht : t ∈ Icc 0 T)
    (df : ∀ u ∈ Icc 0 T, HasDerivAt f c u) : f t - f 0 = t*c := by
  rcases ht.1.eq_or_lt with l | l
  · simp [← l]
  have h (u) (hu : u ∈ Icc 0 t) := df u ⟨hu.1,hu.2.trans ht.2⟩
  obtain ⟨u,_,e⟩ := exists_hasDerivAt_eq_slope f (fun _ => c) l
    (fun u hu => (h u hu).continuousAt.continuousWithinAt)
    (fun u hu => h u (Ioo_subset_Icc_self hu))
  rw [sub_zero] at e
  exact ((eq_div_iff l.ne').mp e).symm.trans (mul_comm _ _)

variable (f : Flow S T r X V E) (g : Flow S T r Y W H)

include f in
lemma zero (ht : t ∈ Icc 0 T) (ha : a ∈ S) :
    E t (X a t) = 0 ↔ a = r t := by
  rw [f.gauss t ht a ha]
  simp [sub_eq_zero]

include f g

lemma velocity (ht : t ∈ Icc 0 T) (ha : a ∈ S) :
    V a t - W a t = V a 0 - W a 0 := by
  have e := affine (f := fun u => V a u - W a u) (c := 0) ht (by
    intro u hu
    have z := (f.force u hu a ha).fun_sub (g.force u hu a ha)
    rw [f.gauss u hu a ha,g.gauss u hu a ha,sub_self] at z
    exact z)
  linarith

lemma position (ht : t ∈ Icc 0 T) (ha : a ∈ S) :
    X a t - Y a t = X a 0 - Y a 0 + t*(V a 0 - W a 0) := by
  have e := affine (f := fun u => X a u - Y a u) (c := V a 0 - W a 0) ht (by
    intro u hu
    rw [← velocity f g hu ha]
    exact (f.motion u hu a ha).fun_sub (g.motion u hu a ha))
  linarith

/-! ## B. Zero comparison -/

/-- Any two zeros in the tracked images select the very same label. -/
lemma displacement (ht : t ∈ Icc 0 T) {q w : ℝ}
    (hq : ∃ i ∈ S, X i t = q) (hw : ∃ i ∈ S, Y i t = w)
    (eq : E t q = 0) (ew : H t w = 0) :
    q-w = X (r t) 0 - Y (r t) 0 + t*(V (r t) 0 - W (r t) 0) := by
  obtain ⟨i,hi,rfl⟩ := hq
  obtain ⟨j,hj,rfl⟩ := hw
  rw [(zero f ht hi).mp eq,(zero g ht hj).mp ew]
  exact position f g ht ((zero f ht hi).mp eq ▸ hi)

lemma linear (ht : t ∈ Icc 0 T) (hr : r t ∈ S)
    (hp : |X (r t) 0 - Y (r t) 0| ≤ p) (hv : |V (r t) 0 - W (r t) 0| ≤ v) :
    |X (r t) t - Y (r t) t| ≤ p + t*v := by
  rw [position f g ht hr]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg ht.1]
  exact add_le_add hp (mul_le_mul_of_nonneg_left hv ht.1)

/-! ## C. Current traces -/

/-- J times the spatial Jacobian equals twice the velocity.
This cross multiplied law permits a vanishing Jacobian. -/
lemma currentIdentity (ht : t ∈ Icc 0 T) (hr : r t ∈ S) {j k u w : ℝ}
    (hj : j*u = 2*V (r t) 0) (hk : k*w = 2*W (r t) 0) :
    X (r t) t - Y (r t) t = X (r t) 0 - Y (r t) 0 +
      t/2 * (u*(j-k) + k*(u-w)) := by
  rw [position f g ht hr,show V (r t) 0 - W (r t) 0 =
    (u*(j-k) + k*(u-w))/2 by linarith]
  ring

/-- At the cubic reference with identical initial positions the current
error at the selected label gives the exact displacement. -/
lemma cubicCurrent (ht : t ∈ Icc 0 T) (hr : r t ∈ S) (rank : r t = -t)
    (same : X (r t) 0 = Y (r t) 0) {j k : ℝ}
    (hj : j*(r t)^2 = 2*V (r t) 0) (hk : k*(r t)^2 = 2*W (r t) 0) :
    |X (r t) t - Y (r t) t| = t^3/2 * |j-k| := by
  rw [currentIdentity f g ht hr hj hk,same,rank,
    show Y (-t) 0 - Y (-t) 0 + t/2*((-t)^2*(j-k)+k*((-t)^2-(-t)^2)) =
      t^3/2*(j-k) by ring,abs_mul,abs_of_nonneg (div_nonneg (pow_nonneg ht.1 _) two_pos.le)]

/-- With a common initial charge map, an initial current bound implies
linear stability even at a degenerate spatial Jacobian. -/
lemma currentBound (ht : t ∈ Icc 0 T) (hr : r t ∈ S) (rank : r t = -t)
    (same : X (r t) 0 = Y (r t) 0) {j k ε : ℝ}
    (hj : j*(r t)^2 = 2*V (r t) 0) (hk : k*(r t)^2 = 2*W (r t) 0)
    (bound : |j-k| ≤ ε) :
    |X (r t) t - Y (r t) t| ≤ t^3/2 * ε := by
  rw [cubicCurrent f g ht hr rank same hj hk]
  exact mul_le_mul_of_nonneg_left bound (div_nonneg (pow_nonneg ht.1 _) two_pos.le)

omit g in
/-- Translation and a uniform boost preserve the charge law. The field is
translated too, so this symmetry does not impose fixed electrode data. -/
lemma boost (p v : ℝ) : Flow S T r
    (fun a t => X a t + (p+t*v)) (fun a t => V a t + v)
    (fun t x => E t (x-(p+t*v))) := by
  constructor
  · intro u hu a ha b hb l
    exact add_lt_add_left (f.order u hu ha hb l) _
  · intro u hu a ha
    rw [add_sub_cancel_right,f.gauss u hu a ha]
  · intro u hu a ha
    simpa only [one_mul] using! (f.motion u hu a ha).fun_add
      (((hasDerivAt_id' u).mul_const v).const_add p)
  · intro u hu a ha
    rw [add_sub_cancel_right]
    exact (f.force u hu a ha).add_const v

omit g in
lemma attained (ht : t ∈ Icc 0 T) (hr : r t ∈ S) (hp : 0 ≤ p) (hv : 0 ≤ v) :
    ∃ Y W H, Flow S T r Y W H ∧
      (∀ i ∈ S, |Y i 0-X i 0| = p ∧ |W i 0-V i 0| = v) ∧
      H t (Y (r t) t) = 0 ∧ |Y (r t) t-X (r t) t| = p+t*v := by
  refine ⟨_,_,_,boost f p v,?_,(zero (boost f p v) ht hr).mpr rfl,?_⟩
  · intro i _
    simp [abs_of_nonneg hp,abs_of_nonneg hv]
  · rw [add_sub_cancel_left,abs_of_nonneg (add_nonneg hp (mul_nonneg ht.1 hv))]

end TwoStream.Rank
