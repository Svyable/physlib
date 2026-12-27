/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.EscapeTurning
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cold reference bounds for electrode loss
The two cold branches supply the boundary mass estimate for absorbing dynamics.

## i. Overview

On the outer half of each speed coordinate the slow speed has a positive
lower bound. Integrated Gauss then gives a linear window estimate up to
the electrode. For larger windows total charge suffices. This avoids any
assumption of finite density at the singular join.

## ii. Key results

* `Reference.windows` bounds both lost tails by an explicit coefficient.
* `EscapeFlow.cold` controls total loss and turning displacement from initial errors.

## iii. Table of contents

- A. Outer branch
- B. Electrode windows
- C. Stability from initial errors

## iv. References

TwoStream supplies the branch equations and EscapeTurning gives the comparison principle.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Charge
open Set VirtualCathode Real

/-! ## A. Outer branch -/

variable {p : Profile} {k T M d U z : ℝ} {x a y b E G Y : ℝ → ℝ} {s : Shape}

/-- Density ceiling on the outer half of the speed coordinate. -/
def ceiling (p : Profile) (k T : ℝ) := k^2 / (T/2)^2 + p.r*k^2 / (T/2)^2

private lemma edgeRate (h : Branch p k T x a) {u : ℝ} (hu : u ∈ Ioo (T/2) T) :
    deriv a u ≤ ceiling p k T * deriv x u := by
  have ht := h.span
  have l : 0 < T/2 := by positivity
  have j : u ∈ Ioo 0 T := ⟨l.trans hu.1,hu.2⟩
  have dx : 0 < deriv x u := by
    apply pos_of_mul_pos_right _ (h.sign u j).le
    rw [h.work u j]
    exact mul_pos (mul_pos two_pos j.1) (p.slow_pos j.1)
  have slow : (T/2)^2 ≤ p.slow u :=
    (pow_le_pow_left₀ l.le hu.1.le 2).trans (le_add_of_nonneg_left p.hm)
  have fast : p.slow u ≤ p.fast u := by
    nlinarith [p.fast_sq u,p.hc,p.fast_pos u]
  rw [h.density j]
  exact mul_le_mul_of_nonneg_right (add_le_add
    (div_le_div_of_nonneg_left (sq_nonneg k) (sq_pos_of_pos l) slow)
    (div_le_div_of_nonneg_left (mul_nonneg p.hr (sq_nonneg k))
      (sq_pos_of_pos l) (slow.trans fast))) dx.le

lemma outer (h : Branch p k T x a) {u : ℝ} (hu : u ∈ Icc (T/2) T) :
    a T - a u ≤ ceiling p k T * (x T - x u) := by
  rcases hu.2.eq_or_lt with e | e
  · simp [e]
  have sub : Icc u T ⊆ Icc 0 T := Icc_subset_Icc (by linarith [hu.1,h.span]) le_rfl
  let f := fun v => ceiling p k T * x v - a v
  obtain ⟨v,hv,eq⟩ := exists_hasDerivAt_eq_slope f
    (fun v => ceiling p k T * deriv x v - deriv a v) e
    (((h.cx.const_mul _).sub h.ca).mono sub) (by
      intro v hv
      have j : v ∈ Ioo 0 T := ⟨by linarith [hv.1,hu.1,h.span],hv.2⟩
      exact ((h.dx v j).hasDerivAt.const_mul _).fun_sub (h.da v j).hasDerivAt)
  have ge := sub_nonneg.mpr (edgeRate h (show v ∈ Ioo (T/2) T from
    ⟨hu.1.trans_lt hv.1,hv.2⟩))
  rw [eq, le_div_iff₀ (sub_pos.mpr e)] at ge
  unfold f at ge
  linarith

/-! ## B. Electrode windows -/

/-- The total mass estimate takes over beyond the outer region. -/
def edgeCost (p : Profile) (k T M : ℝ) (x : ℝ → ℝ) :=
  max (ceiling p k T) (M / (x T - x (T/2)))

private lemma edge (h : Branch p k T x a) (nonneg : 0 ≤ M) (hz : 0 ≤ z)
    {m : ℝ} (cap : m ≤ M)
    (law : ∀ u ∈ Icc 0 T, x T - x u = z → m = a T - a u) :
    m ≤ edgeCost p k T M x * z := by
  have ht := h.span
  have j : T/2 ∈ Icc 0 T := ⟨by linarith,by linarith⟩
  have width := sub_pos.mpr (h.ordered j (right_mem_Icc.mpr ht.le) (by linarith))
  rcases le_total z (x T - x (T/2)) with l | l
  · have sub : Icc (T/2) T ⊆ Icc 0 T := Icc_subset_Icc j.1 le_rfl
    obtain ⟨u,hu,e⟩ := intermediate_value_Icc j.2 (h.cx.mono sub)
      (show x T - z ∈ Icc (x (T/2)) (x T) from ⟨by linarith,by linarith⟩)
    have q : x T - x u = z := by linarith
    rw [law u (sub hu) q]
    have b := outer h hu
    rw [q] at b
    exact b.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hz)
  · exact cap.trans ((le_of_eq (div_mul_cancel₀ M width.ne').symm).trans
      (mul_le_mul (le_max_right _ _) l width.le
        (le_max_of_le_right (div_nonneg nonneg width.le))))

/-- Combined charge per unit window at the two electrodes. -/
def windowCost (s : Shape) (k M : ℝ) (x y : ℝ → ℝ) :=
  edgeCost s.left (s.q*k) s.l M x + edgeCost s.right k s.u M y

lemma Reference.windows (ref : Reference s k d x a y b E) (c : GaussData M d U G Y E)
    (hd : 0 < d) (z : ℝ) (hz : 0 ≤ z) :
    G z + (M - G (d-z)) ≤ windowCost s k M x y * z := by
  have hm := (c.rank.bounds 0).1.trans (c.rank.bounds 0).2
  have left := ref.join.left
  have right := ref.join.right
  have gap := ref.join.gap
  obtain ⟨_,_,lo,hi⟩ := ref.join.location
  unfold windowCost
  rw [add_mul]
  apply add_le_add
  · apply edge left hm hz (c.rank.bounds z).2
    intro u hu e
    have xu := left.ordered.monotoneOn (left_mem_Icc.mpr s.hl.le) hu hu.1
    rw [left.origin] at xu
    have v := ref.left u hu
    rw [e,c.gauss z ⟨hz,by linarith⟩] at v
    have w := ref.left s.l (right_mem_Icc.mpr s.hl.le)
    rw [sub_self] at w
    linarith
  · apply edge right hm hz (sub_le_self M (c.rank.bounds _).1)
    intro u hu e
    have yu := right.ordered.monotoneOn (left_mem_Icc.mpr s.hu.le) hu hu.1
    rw [right.origin] at yu
    have v := ref.right u hu
    rw [show x s.l + y u = d-z by linarith,c.gauss _ ⟨by linarith,by linarith⟩] at v
    have w := ref.right s.u (right_mem_Icc.mpr s.hu.le)
    rw [gap,c.gauss _ (right_mem_Icc.mpr hd.le),c.full] at w
    linarith

/-! ## C. Stability from initial errors -/

variable {r e v : ℝ} {u l h : ℝ → ℝ} {A P V J F Q W K : ℝ → ℝ → ℝ}
    (f : EscapeFlow M d T u l h A P V J) (g : PlanarFlow M d T u F Q W K)
    (hd : 0 < d) (ht : 0 ≤ T) (hr : 0 < r) (freq : r^2 = M/d)
    (pos : ∀ i ∈ Icc 0 M, |P 0 i - Q 0 i| ≤ e)
    (vel : ∀ i ∈ Icc 0 M, |V 0 i - W 0 i| ≤ v)
    (ref : Reference s k d x a y b (K T))
    (small : 0 < r^2 - windowCost s k M x y * (cosh (r*T)-1))

/-- Upper bound on total lost charge divided by the squared comparison rate. -/
def allowance (C r T e v : ℝ) :=
  C * radius r e v T / (r^2 - C*(cosh (r*T)-1))

include f g hd ht hr freq pos vel ref small

/-- Lost charge and both physical electrode errors are controlled entirely
by initial errors, the comparison rate and the cold reference. -/
lemma EscapeFlow.cold :
    let D := allowance (windowCost s k M x y) r T e v
    let m := r^2 * (radius r (e+D) v T + D)
    l T + (M - h T) ≤ r^2 * D ∧ |J T 0 - K T 0| ≤ m ∧ |J T d - K T d| ≤ m := by
  let D := allowance (windowCost s k M x y) r T e v
  let δ := (l T + (M - h T)) / r^2
  have loss : r^2 * δ = l T + (M - h T) := mul_div_cancel₀ _ (sq_pos_of_pos hr).ne'
  have et := right_mem_Icc.mpr ht
  have o := f.data T et
  have c := g.data T et
  have fr : (h T - l T)/d ≤ r^2 := by
    rw [freq]
    exact div_le_div_of_nonneg_right (by linarith [o.cap,o.nonneg]) hd.le
  have px := fun i (hi : i ∈ Icc (l T) (h T)) => pos i (f.labels ht hi)
  have vx := fun i (hi : i ∈ Icc (l T) (h T)) => vel i (f.labels ht hi)
  have le : δ ≤ D := f.loss_control g hd ht hr fr loss px vx (ref.windows c hd) small
  have total := mul_le_mul_of_nonneg_left le (sq_nonneg r)
  rw [loss] at total
  have err := o.offset_bound c hd o.nonneg o.live o.cap
    (fun _ hj => f.stability g hd ht hr fr loss px vx et hj)
  have hp := (abs_nonneg _).trans (f.stability g hd ht hr fr loss px vx et
    (left_mem_Icc.mpr o.live))
  have upper : radius r (e+δ) v T ≤ radius r (e+D) v T := by
    unfold radius
    linarith [mul_le_mul_of_nonneg_right le (cosh_pos (r*T)).le]
  have cost : |J T 0 - l T - K T 0| ≤ r^2 * radius r (e+D) v T := by
    refine err.trans ?_
    linarith [mul_le_mul_of_nonneg_right fr hp, mul_le_mul_of_nonneg_left upper (sq_nonneg r)]
  change _ ≤ r^2 * D ∧ |J T 0 - K T 0| ≤ r^2 * (radius r (e+D) v T + D) ∧
    |J T d - K T d| ≤ r^2 * (radius r (e+D) v T + D)
  rw [o.trace,c.gauss d (right_mem_Icc.mpr hd.le),c.full]
  obtain ⟨a₁,a₂⟩ := abs_le.mp cost
  exact ⟨total,abs_le.mpr ⟨by linarith [o.cap,o.nonneg],by linarith [o.cap]⟩,
    abs_le.mpr ⟨by linarith [o.nonneg],by linarith [o.cap,o.nonneg]⟩⟩

/-- Under explicit reference margins an interior zero exists and every such
zero satisfies the linear estimate. There is no loss parameter in the inputs. -/
lemma EscapeFlow.cold_turn (ch : ContinuousOn (J T) (Icc 0 d))
    (margin : let D := allowance (windowCost s k M x y) r T e v
              r^2 * (radius r (e+D) v T + D) < min (-(K T 0)) (K T d)) :
    (∃ w ∈ Ioo 0 d, J T w = 0) ∧
    ∀ w ∈ Ioo 0 d, J T w = 0 →
      6*k^4*|w - x s.l| ≤ (6*k^4 + M^2*r^2) *
        (1 + windowCost s k M x y * cosh (r*T) /
          (r^2 - windowCost s k M x y * (cosh (r*T)-1))) * radius r e v T := by
  obtain ⟨_,a₁,a₂⟩ := f.cold g hd ht hr freq pos vel ref small
  have lo : J T 0 < 0 := by linarith [(abs_le.mp a₁).2,(lt_min_iff.mp margin).1]
  have hi : 0 < J T d := by linarith [(abs_le.mp a₂).1,(lt_min_iff.mp margin).2]
  constructor
  · obtain ⟨w,hw,z⟩ := intermediate_value_Icc hd.le ch
      (show (0:ℝ) ∈ Icc (J T 0) (J T d) from ⟨lo.le,hi.le⟩)
    exact ⟨w,⟨hw.1.lt_of_ne (fun q => lo.ne (q ▸ z)),
      hw.2.lt_of_ne (fun q => hi.ne' (q ▸ z))⟩,z⟩
  intro w hw z
  have et := right_mem_Icc.mpr ht
  have o := f.data T et
  have fr : (h T - l T)/d ≤ r^2 := by
    rw [freq]
    exact div_le_div_of_nonneg_right (by linarith [o.cap,o.nonneg]) hd.le
  exact f.initial_turn g hd ht hr fr (mul_div_cancel₀ _ (sq_pos_of_pos hr).ne')
    (fun i hi => pos i (f.labels ht hi)) (fun i hi => vel i (f.labels ht hi))
    (ref.windows (g.data T et) hd) small ref lo hi hw z

end TwoStream.Charge
