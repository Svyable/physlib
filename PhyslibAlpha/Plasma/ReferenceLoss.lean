/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.InitialLoss
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One reference profile controls both boundary losses
Only common voltage is required. Its magnitude need not be bounded.

## i. Overview

With record error below the gap length, the larger boundary discrepancy
is exactly a label width on the free reference profile. Its absolute
position gap is at most the record error plus two free transport errors.
The reference labels need not survive, so the profile may fold.

## ii. Key results

* `Absorbing.loss_witness` exhibits the label pair.
* `Absorbing.reference_loss` bounds both discrepancies from one initial profile.
* `Absorbing.loss_power` transfers any positive integer separation order.

## iii. Table of contents

- A. Reference intervals
- B. Matching labels
- C. Inverse estimates

## iv. References

InitialLoss supplies the surviving strips and AbsorbedMotion the record estimate.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Charge
open Set

/-! ## A. Reference intervals -/

/-- The largest label width unresolved at spatial scale S on a single profile. -/
def resolution (M S : ℝ) (Z : ℝ → ℝ) :=
  sSup {w : ℝ | ∃ i j, 0 ≤ i ∧ i ≤ j ∧ j ≤ M ∧ |Z j-Z i| ≤ S ∧ w = j-i}

/-- Each endpoint incurs one free transport error. -/
def lossScale (r p v t : ℝ) := radius r p v t + 2*(p+t*v)

variable {M d T t r p v C : ℝ} {u l h m n : ℝ → ℝ}
    {A P V J G Q W K : ℝ → ℝ → ℝ}
    (f : Absorbing M d T u l h A P V J) (g : Absorbing M d T u m n G Q W K)
    (hd : 0 < d) (ht : 0 ≤ T) (hr : 0 < r) (freq : r^2 = M/d)
    (pos : ∀ j ∈ Icc 0 M, |P 0 j - Q 0 j| ≤ p)
    (vel : ∀ j ∈ Icc 0 M, |V 0 j - W 0 j| ≤ v)
    (st : t ∈ Icc 0 T) (small : radius r p v t < d)

include pos vel st in
private lemma close {i : ℝ} (hi : i ∈ Icc 0 M) :
    |profile (P 0) (V 0) t i - profile (Q 0) (W 0) t i| ≤ p+t*v := by
  unfold profile
  rw [add_sub_add_right_eq_sub,add_sub_add_comm,← mul_sub]
  exact (abs_add_le _ _).trans (add_le_add (pos i hi) (by
    rw [abs_mul,abs_of_nonneg st.1]
    exact mul_le_mul_of_nonneg_left (vel i hi) st.1))

/-! ## B. Matching labels -/

include f g hd ht hr freq pos vel st small

/-- The larger absolute loss error is attained by an interval of the reference
profile computed from initial positions and velocities alone. -/
lemma Absorbing.loss_witness :
    ∃ i j, 0 ≤ i ∧ i ≤ j ∧ j ≤ M ∧
      |profile (Q 0) (W 0) t j - profile (Q 0) (W 0) t i| ≤ lossScale r p v t ∧
      max |l t-m t| |h t-n t| = j-i := by
  let Z := profile (Q 0) (W 0) t
  let Good := fun w : ℝ => ∃ i j, 0 ≤ i ∧ i ≤ j ∧ j ≤ M ∧
    |Z j-Z i| ≤ lossScale r p v t ∧ w = j-i
  have a := f t st
  have b := g t st
  have move := fun i hi => f.records g hd ht hr freq pos vel st (i := i) hi
  have o := a.data t (right_mem_Icc.mpr st.1)
  have hm := o.nonneg.trans (o.live.trans o.cap)
  have z := left_mem_Icc.mpr hm
  have np := (abs_nonneg _).trans (close pos vel st z)
  have nd := (abs_nonneg _).trans (move 0 z)
  have zero : Good 0 := by
    refine ⟨0,0,le_rfl,le_rfl,hm,?_,(sub_self _).symm⟩
    rw [sub_self,abs_zero]
    unfold lossScale
    linarith
  obtain ⟨al,ar⟩ := a.strips b st.1 small move (Good := Good) (by
    intro i j hi hj ij gap _
    have x := a.labels st.1 hi
    have y := a.labels st.1 hj
    refine ⟨i,j,x.1,ij.le,y.2,?_,rfl⟩
    have ei := abs_le.mp (close pos vel st x)
    have ej := abs_le.mp (close pos vel st y)
    unfold Z lossScale
    exact abs_le.mpr ⟨by linarith [gap.1],by linarith [gap.2]⟩)
  obtain ⟨bl,br⟩ := b.strips a st.1 small
    (fun i hi => (abs_sub_comm _ _).le.trans (move i hi)) (Good := Good) (by
      intro i j hi hj ij gap _
      refine ⟨i,j,(b.labels st.1 hi).1,ij.le,(b.labels st.1 hj).2,?_,rfl⟩
      unfold Z lossScale
      rw [abs_of_pos gap.1]
      linarith [gap.2])
  have both (x y : ℝ) (u : y ≤ x ∨ Good (y-x)) (w : x ≤ y ∨ Good (x-y)) :
      Good |x-y| := by
    rcases lt_trichotomy x y with lt | eq | gt
    · rw [abs_sub_comm,abs_of_pos (sub_pos.mpr lt)]
      exact u.resolve_left lt.not_ge
    · rw [eq,sub_self,abs_zero]
      exact zero
    · rw [abs_of_pos (sub_pos.mpr gt)]
      exact w.resolve_left gt.not_ge
  change Good (max |l t-m t| |h t-n t|)
  rcases max_choice |l t-m t| |h t-n t| with e | e
  · rw [e]; exact both _ _ al bl
  · rw [e]; exact both _ _ br ar

/-! ## C. Inverse estimates -/

omit small in
/-- A voltage-independent bound computed on the reference alone. -/
lemma Absorbing.reference_loss :
    max |l t-m t| |h t-n t| ≤
      if radius r p v t < d then resolution M (lossScale r p v t) (profile (Q 0) (W 0) t)
      else M := by
  split
  case isFalse =>
    have a := (f t st).data t (right_mem_Icc.mpr st.1)
    have b := (g t st).data t (right_mem_Icc.mpr st.1)
    apply max_le <;> apply abs_le.mpr <;> constructor <;>
      linarith [a.nonneg,a.live,a.cap,b.nonneg,b.live,b.cap]
  rename_i lt
  have e := f.loss_witness g hd ht hr freq pos vel st lt
  refine le_csSup (s := {w : ℝ | ∃ i j, 0 ≤ i ∧ i ≤ j ∧ j ≤ M ∧
    |profile (Q 0) (W 0) t j - profile (Q 0) (W 0) t i| ≤ lossScale r p v t ∧
    w = j-i}) ?_ e
  refine ⟨M,?_⟩
  rintro w ⟨i,j,hi,_,hj,_,rfl⟩
  exact (sub_le_self _ hi).trans hj

/-- Order one gives linear charge stability. Order three allows cubic flattening. -/
lemma Absorbing.loss_power {k : ℕ} (nc : 0 ≤ C)
    (spacing : ∀ i j, 0 ≤ i → i < j → j ≤ M →
      (j-i)^(k+1) ≤ C*|profile (Q 0) (W 0) t j - profile (Q 0) (W 0) t i|) :
    (max |l t-m t| |h t-n t|)^(k+1) ≤ C*lossScale r p v t := by
  obtain ⟨i,j,hi,ij,hj,gap,e⟩ := f.loss_witness g hd ht hr freq pos vel st small
  rw [e]
  rcases ij.eq_or_lt with eq | lt
  · rw [eq,sub_self,zero_pow (Nat.succ_ne_zero k)]
    exact mul_nonneg nc ((abs_nonneg _).trans gap)
  exact (spacing _ _ hi lt hj).trans (mul_le_mul_of_nonneg_left gap nc)

/-- A translated cubic profile may be flat inside the label interval.
The factor four covers pairs that straddle its center. -/
lemma Absorbing.cubic_loss {a b c : ℝ} (ha : 0 < a)
    (shape : ∀ i ∈ Icc 0 M, profile (Q 0) (W 0) t i = b + a*(i-c)^3) :
    a*(max |l t-m t| |h t-n t|)^3 ≤ 4*lossScale r p v t := by
  obtain ⟨i,j,hi,ij,hj,gap,e⟩ := f.loss_witness g hd ht hr freq pos vel st small
  rw [e]
  rw [shape j ⟨hi.trans ij,hj⟩,shape i ⟨hi,ij.trans hj⟩] at gap
  have correction := mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr ij))
    (sq_nonneg (j+i-2*c))
  linarith [(abs_le.mp gap).2]

end TwoStream.Charge
