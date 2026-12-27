/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.TwoEndFeedback
public import PhyslibAlpha.Plasma.MovingSharpness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absorbing flows with two moving boundaries
Construct the Gauss field and prove the dynamics up to each exit.

## i. Overview

A rising edge supplies right escapes without moving the left cubic contact.
Any trajectory reaching the right plate has strictly outward speed from then on.

## ii. Key results

* `Motion.run` realizes the common-voltage equations.
* `right_contact` identifies the last surviving label.

## iii. Table of contents

- A. Moving boundaries
- B. Common voltage
- C. Trajectories

## iv. References

See TwoEndFeedback for the underlying comparison estimates.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Charge.Moving.Both
open Set Real MeasureTheory Mirror

local notation "τ" => (1/2 : ℝ)
local notation "I" => Icc (0:ℝ) τ

/-! ## A. Moving boundaries -/

/-- Left cutoff in the original labels. -/
def left (h : ℝ) (b : ℝ → ℝ) (t : ℝ) := cut (path h b t) 0

/-- Right cutoff in the original labels. -/
def right (h : ℝ) (b : ℝ → ℝ) (t : ℝ) := cut (path h b t) 2

variable {h p t : ℝ} {b v : ℝ → ℝ} (y : Motion h p b v)
    (hh : h ∈ Ioc (0:ℝ) (1/4)) (hp : p ∈ Icc (0:ℝ) (h^3/16))

lemma small_cube (hh : h ∈ Ioc (0:ℝ) (1/4)) : h^3 ≤ 1/64 := by
  linarith [pow_le_pow_left₀ hh.1.le hh.2 3]

lemma edge_mono (h : ℝ) : Monotone (liftEdge h) :=
  fun _ _ le => max_le_max le_rfl (sub_le_sub le le_rfl)

lemma cont (h : ℝ) (b : ℝ → ℝ) (t : ℝ) : Continuous (path h b t) := by
  unfold path shape base liftEdge
  fun_prop

lemma order (h : ℝ) (b : ℝ → ℝ) (ht : t ∈ I) : StrictMonoOn (path h b t) (Icc 0 2) := by
  intro i _ j _ lt
  unfold path shape base
  linarith [mul_lt_mul_of_pos_right ((Odd.strictMono_pow (by decide : Odd 3)) lt)
    (show 0 < 1/2+t by linarith [ht.1]),mul_le_mul_of_nonneg_left lt.le (sq_nonneg (1/2-t)),
    edge_mono h lt.le]

private lemma atLeft (h : ℝ) (b : ℝ → ℝ) (ht : t ∈ I) :
    left h b t ∈ Icc (0:ℝ) 2 ∧ (left h b t = 0 ∨ path h b t (left h b t) ≤ 0) ∧
    (0 ≤ path h b t 2 → 0 ≤ path h b t (left h b t)) ∧
    ∀ i ∈ Ioc (0:ℝ) 2, path h b t i ≤ 0 ↔ i ≤ left h b t :=
  threshold (cont h b t) (order h b ht) 0

private lemma atRight (h : ℝ) (b : ℝ → ℝ) (ht : t ∈ I) :
    right h b t ∈ Icc (0:ℝ) 2 ∧ (right h b t = 0 ∨ path h b t (right h b t) ≤ 2) ∧
    (2 ≤ path h b t 2 → 2 ≤ path h b t (right h b t)) ∧
    ∀ i ∈ Ioc (0:ℝ) 2, path h b t i ≤ 2 ↔ i ≤ right h b t :=
  threshold (cont h b t) (order h b ht) 2

include y hh hp

private lemma middle (ht : t ∈ I) : path h b t 1 ∈ Ioo (0:ℝ) 2 := by
  have a := y.bounds hp.1 t ht
  unfold path shape base
  rw [edge_zero hh (by linarith [hh.2] : 1 ≤ 2-h)]
  constructor <;> nlinarith [ht.1,ht.2,hp.1,hp.2,small_cube hh]

lemma low (ht : t ∈ I) : left h b t < 1 := by
  by_contra! le
  exact (middle y hh hp ht).1.not_ge
    (((atLeft h b ht).2.2.2 1 (by constructor <;> norm_num)).mpr le)

lemma high (ht : t ∈ I) : 2-h^3 ≤ right h b t := by
  have j : 2-h^3 ∈ Ioc (0:ℝ) 2 :=
    ⟨by linarith [small_cube hh],by linarith [pow_pos hh.1 3]⟩
  apply ((atRight h b ht).2.2.2 _ j).mp
  unfold path shape liftEdge
  rw [sub_self,max_self]
  linarith [upper_base ht (Ioc_subset_Icc_self j),j.2,ht.2,(y.bounds hp.1 _ ht).1,hp.1]

private lemma interval (ht : t ∈ I) : left h b t ≤ right h b t := by
  linarith [low y hh hp ht,high y hh hp ht,small_cube hh]

lemma live (ht : t ∈ I) {i : ℝ} (hi : i ∈ Icc (left h b t) (right h b t)) :
    clip (path h b t) i = path h b t i := by
  have a := atLeft h b ht
  have r := atRight h b ht
  have k : i ∈ Icc (0:ℝ) 2 := ⟨a.1.1.trans hi.1,hi.2.trans r.1.2⟩
  have z := (middle y hh hp ht).1.le.trans ((order h b ht).monotoneOn
    (show (1:ℝ) ∈ Icc 0 2 by constructor <;> norm_num)
    (right_mem_Icc.mpr two_pos.le) (by norm_num))
  have u := r.2.1.resolve_left (by linarith [high y hh hp ht,small_cube hh])
  rw [clip,min_eq_right (((order h b ht).monotoneOn k r.1 hi.2).trans u),
    max_eq_right ((a.2.2.1 z).trans ((order h b ht).monotoneOn a.1 k hi.1))]

private lemma grow : MonotoneOn (left h b) I := by
  intro s hs t ht st
  have k := atLeft h b hs
  rcases k.1.1.eq_or_lt with z | z
  · exact z.ge.trans (atLeft h b ht).1.1
  have j := low y hh hp hs
  apply ((atLeft h b ht).2.2.2 (left h b s) ⟨z,k.1.2⟩).mp
  have w : path h b s (left h b s) ≤ 0 := k.2.1.resolve_left z.ne'
  have a := pow_le_pow_left₀ z.le j.le 3
  have d : (1/2-t)^2 ≤ (1/2-s)^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr ht.2) (sub_le_sub_left st _) 2
  unfold path shape base at w ⊢
  linarith [y.mono hp.1 hs ht st,mul_le_mul_of_nonneg_right a (sub_nonneg.mpr st),
    mul_le_mul_of_nonneg_right d z.le]


private lemma late {i : ℝ} (ht : t ∈ I) (hi : i ∈ Icc (0:ℝ) 2)
    (hit : 2 ≤ path h b t i) : 15/8 ≤ i ∧ 7/16 ≤ t := by
  have a : liftEdge h i ≤ h^3 :=
    max_le (pow_nonneg hh.1.le _) (by linarith [hi.2])
  unfold path shape at hit
  constructor <;> linarith [upper_base ht hi,ht.2,hi.2,(y.bounds hp.1 t ht).1,hp.1,
    small_cube hh]

omit hh hp in
private lemma deriv (i : ℝ) (ht : t ∈ I) :
    HasDerivWithinAt (fun s => path h b s i) (speed v t i) I t ∧
    HasDerivWithinAt (fun s => speed v s i) (i-fieldShift h t (b t)) I t := by
  have a := hasDerivAt_id' t
  have z := a.const_sub (1/2)
  constructor
  · unfold path shape base speed
    convert ((((((a.const_add (1/2)).const_mul (i^3/4)).fun_add z).fun_add
      (((z.pow 2).div_const 2).mul_const i)).add_const (liftEdge h i)).hasDerivWithinAt.fun_sub
      (y.motion t ht)) using 1
    ring
  · unfold speed
    simpa only [one_mul] using ((((a.sub_const (1/2)).mul_const i).const_add
      (i^3/4-1)).hasDerivWithinAt.fun_sub (y.accel t ht))

private lemma outward {s i : ℝ} (hs : s ∈ I) (ht : t ∈ I) (st : s ≤ t)
    (hi : i ∈ Icc (0:ℝ) 2) (hit : 2 < path h b s i) : 2 < path h b t i := by
  obtain ⟨a,c⟩ := late y hh hp hs hi hit.le
  have sub : Icc s t ⊆ I := Icc_subset_Icc hs.1 ht.2
  have m : MonotoneOn (fun z => path h b z i) (Icc s t) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun z => speed v z i)
      (convex_Icc _ _) (fun z hz =>
        ((deriv y i (sub hz)).1.mono sub).continuousWithinAt)
      (fun z hz => (deriv y i (sub (interior_subset hz))).1.mono
        (interior_subset.trans sub))
    intro z hz
    have u := interior_subset hz
    unfold speed
    linarith [pow_le_pow_left₀ (by norm_num) a 3,small_cube hh,hp.2,
      (abs_le.mp (y.bounds hp.1 z (sub u)).2.2).2,hi.2,
      mul_le_mul_of_nonneg_right (c.trans u.1) hi.1]
  exact hit.trans_le (m (left_mem_Icc.mpr st) (right_mem_Icc.mpr st) st)

private lemma shrink : AntitoneOn (right h b) I := by
  intro s hs t ht st
  have j : right h b t ∈ Ioc (0:ℝ) 2 :=
    ⟨by linarith [high y hh hp ht,small_cube hh],(atRight h b ht).1.2⟩
  apply ((atRight h b hs).2.2.2 _ j).mp
  by_contra! hit
  exact (outward y hh hp hs ht st (Ioc_subset_Icc_self j) hit).not_ge
    (((atRight h b ht).2.2.2 _ j).mpr le_rfl)

lemma right_contact : right h b τ < 2 ∧ path h b τ (right h b τ) = 2 := by
  have e := right_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ τ)
  have a := atRight h b e
  have z : 2 < path h b τ 2 := by
    unfold path shape base liftEdge
    linarith [le_max_right (0:ℝ) (2-(2-h^3)),(y.bounds hp.1 τ e).2.1,hp.2,pow_pos hh.1 3]
  have w := a.2.1.resolve_left (by linarith [high y hh hp e,small_cube hh])
  exact ⟨a.1.2.lt_of_ne (fun j => by rw [j] at w; exact z.not_ge w),le_antisymm w (a.2.2.1 z.le)⟩

/-! ## B. Common voltage -/

/-- Voltage generated by the clipped reference, shared by every translation. -/
def voltage (h t : ℝ) := 4 - ∫ i in (0:ℝ)..2, clip (shape h t) i

/-- Use the last surviving label for the right trace. -/
def electric (h : ℝ) (b : ℝ → ℝ) (t z : ℝ) :=
  (if z = 2 then right h b t else rank (path h b t) z)-fieldShift h t (b t)

private lemma sheet (ht : t ∈ I) :
    Escape 2 2 (voltage h t) (left h b t) (right h b t) (rank (path h b t))
      (clip (path h b t)) (electric h b t) := by
  have r := ranked (cont h b t) (order h b ht)
  have c : Continuous (clip (path h b t)) :=
    continuous_const.max (continuous_const.min (cont h b t))
  have inside : MapsTo (clip (path h b t)) (Icc 0 2) (Icc 0 2) := fun _ _ =>
    ⟨le_max_left _ _,max_le two_pos.le (min_le_left _ _)⟩
  have z : rank (path h b t) 0 = left h b t := by norm_num [rank,left]
  have a := atRight h b ht
  refine ⟨r,c.measurable,inside,z,interval y hh hp ht,a.1.2,?_,?_,?_,?_⟩
  · intro i hi
    have g := lt_of_not_ge (fun w => hi.1.not_ge
      ((a.2.2.2 i ⟨a.1.1.trans_lt hi.1,hi.2⟩).mp w))
    rw [clip,min_eq_left g.le,max_eq_right two_pos.le]
  · intro i hi
    simp only [electric,ite_eq_right hi.2.ne,ite_eq_right (by norm_num : (0:ℝ) ≠ 2),z]
    ring
  · norm_num [electric,z]; ring
  have eq : (∫ i in (0:ℝ)..2, electric h b t i) =
      ∫ i in (0:ℝ)..2, rank (path h b t) i-fieldShift h t (b t) := by
    rw [intervalIntegral.integral_of_le two_pos.le,intervalIntegral.integral_of_le two_pos.le,
      ← integral_Ico_eq_integral_Ioc,← integral_Ico_eq_integral_Ioc]
    apply setIntegral_congr_fun measurableSet_Ico
    intro i hi
    simp only [electric,ite_eq_right hi.2.ne]
  have d : Continuous (clip (shape h t)) := by unfold clip shape base liftEdge; fun_prop
  have j : fieldShift h t (b t) = ((∫ i in (0:ℝ)..2, clip (shape h t) i) -
      ∫ i in (0:ℝ)..2, clip (path h b t) i)/2 := by
    rw [← intervalIntegral.integral_sub (d.intervalIntegrable _ _) (c.intervalIntegrable _ _)]
    rfl
  rw [eq,intervalIntegral.integral_sub r.mono.intervalIntegrable intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul,r.area two_pos.le c.measurable inside,j,voltage]
  ring


/-! ## C. Trajectories -/

private lemma initial : left h b 0 = 0 ∧ right h b 0 = 2 := by
  have t := left_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ τ)
  have k := atLeft h b t
  constructor
  · refine le_antisymm (le_of_not_gt fun z => ?_) k.1.1
    have a := k.2.1.resolve_left z.ne'
    have w := (order h b t) (left_mem_Icc.mpr two_pos.le) k.1 z
    have e : path h b 0 0 < 0 := w.trans_le a
    unfold path shape base liftEdge at e
    linarith [y.start,hp.2,small_cube hh,le_max_left (0:ℝ) (0-(2-h^3))]
  have r := atRight h b t
  refine le_antisymm r.1.2 ((r.2.2.2 2 ⟨two_pos,le_rfl⟩).mp ?_)
  unfold path shape base liftEdge
  rw [max_def]
  split <;> linarith [hp.1,y.start,small_cube hh]

private lemma flow : Absorbing 2 2 τ (voltage h) (left h b) (right h b)
    (fun t => rank (path h b t)) (fun t => clip (path h b t)) (speed v) (electric h b) := by
  intro T hT
  have sub := Icc_subset_Icc (le_refl (0:ℝ)) hT.2
  have j (i : ℝ) (hi : i ∈ Icc (left h b T) (right h b T)) (s : ℝ) (hs : s ∈ Icc 0 T) :
      i ∈ Icc (left h b s) (right h b s) :=
    ⟨(grow y hh hp (sub hs) hT hs.2).trans hi.1,hi.2.trans (shrink y hh hp (sub hs) hT hs.2)⟩
  have o (s : ℝ) (hs : s ∈ I) :
      StrictMonoOn (clip (path h b s)) (Icc (left h b s) (right h b s)) := by
    intro i hi k hk lt
    rw [live y hh hp hs hi,live y hh hp hs hk]
    have u := Icc_subset_Icc (atLeft h b hs).1.1 (atRight h b hs).1.2
    exact order h b hs (u hi) (u hk) lt
  refine ⟨fun _ ht => sheet y hh hp (sub ht),(grow y hh hp).mono sub,
    (shrink y hh hp).mono sub,fun _ ht => o _ (sub ht),?_,?_,?_⟩
  · have c : ContinuousOn b I := fun s hs => (y.motion s hs).continuousWithinAt
    have d : ContinuousOn (fun z : ℝ × ℝ => b z.1) (Icc 0 T ×ˢ Icc (0:ℝ) 2) :=
      c.comp continuous_fst.continuousOn (fun _ hz => sub hz.1)
    have a : Continuous (fun z : ℝ × ℝ => shape h z.1 z.2) := by
      unfold shape base liftEdge
      fun_prop
    have k : Continuous (fun i : ℝ => max 0 (min 2 i)) := by fun_prop
    exact k.comp_continuousOn (a.continuousOn.fun_sub d)
  · intro i hi t ht
    exact (((deriv y i (sub ht)).1).mono sub).congr
      (fun s hs => live y hh hp (sub hs) (j i hi s hs)) (live y hh hp (sub ht) (j i hi t ht))
  intro i hi t ht
  rw [(sheet y hh hp (sub ht)).field (o t (sub ht)) (j i hi t ht)]
  have z : electric h b t 0 = left h b t-fieldShift h t (b t) := by
    norm_num [electric,rank,left]
  rw [z,show left h b t-fieldShift h t (b t)-left h b t+i = i-fieldShift h t (b t) by ring]
  exact (deriv y i (sub ht)).2.mono sub

lemma startPos {i : ℝ} (hi : i ∈ Icc (0:ℝ) 2) :
    clip (path h b 0) i = shape h 0 i-p := by
  obtain ⟨l,r⟩ := initial y hh hp
  rw [live y hh hp (left_mem_Icc.mpr (by norm_num)) (by rwa [l,r]),path,y.start]

/-- The actual recorded trajectories satisfy the same prescribed voltage law. -/
lemma Motion.run : Run (voltage h) (left h b) (right h b)
    (fun t => clip (path h b t)) (speed v) := by
  refine ⟨⟨_,_,flow y hh hp⟩,initial y hh hp,?_⟩
  intro i j hi ij hj
  unfold profile
  rw [startPos y hh hp ⟨hi,ij.le.trans hj⟩,startPos y hh hp ⟨hi.trans ij.le,hj⟩]
  unfold speed shape base
  rw [y.rest]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℝ) ≤ 4))
  linarith [mul_nonneg (mul_nonneg hi (hi.trans ij.le)) (sub_nonneg.mpr ij.le),edge_mono h ij.le]

lemma Motion.center : StrictAntiOn (fun t => clip (path h b t) 1) I := by
  have e (t : ℝ) (ht : t ∈ I) := live y hh hp ht
    (show (1:ℝ) ∈ Icc (left h b t) (right h b t) from
      ⟨(low y hh hp ht).le,by linarith [high y hh hp ht,small_cube hh]⟩)
  intro s hs t ht st
  dsimp only
  rw [e t ht,e s hs]
  unfold path shape base
  linarith [y.mono hp.1 hs ht st.le,
    pow_le_pow_left₀ (sub_nonneg.mpr ht.2) (sub_le_sub_left st.le _) 2]

lemma left_contact : (left h b τ)^3 = 4*b τ := by
  have t := right_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ τ)
  have k := atLeft h b t
  have c := live y hh hp t (left_mem_Icc.mpr (interval y hh hp t))
  have w : 0 ≤ path h b τ (left h b τ) := c ▸ le_max_left _ _
  have a : path h b τ (left h b τ) ≤ 0 := by
    rcases k.2.1 with z | z
    · rw [z,path,shape,edge_zero hh (by linarith [hh.2]),base]
      linarith [(y.bounds hp.1 _ t).1,hp.1]
    exact z
  unfold path shape base at a w
  rw [edge_zero hh (by linarith [hh.2,low y hh hp t] : left h b τ ≤ 2-h)] at a w
  linarith

end TwoStream.Charge.Moving.Both
