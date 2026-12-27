/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.ShiftEquation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp asymmetric loss under common voltage
Moving centers amplify the normalized cubic loss constant.

## i. Overview

Translate a cubic profile toward the left electrode by the solution of the
clipped feedback equation. The reference never loses charge, while the
translated sheet loses charge only on the left.

## ii. Key results

* `Shift.run` constructs common-voltage absorbing flows.
* `sharp` gives the unattained supremum of the cubed loss ratio.

## iii. Table of contents

- A. One-sided escape
- B. Dynamics
- C. Sharpness

## iv. References

See ShiftEquation for the preceding comparison results.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Charge.Moving
open Set Real MeasureTheory

open Mirror
local notation "τ" => (1/2 : ℝ)
local notation "I" => Icc (0:ℝ) τ

/-! ## A. One-sided escape -/

/-- Free translation before recording the electrode. -/
def path (b : ℝ → ℝ) (t i : ℝ) := base t i-b t

/-- Left charge removed from the moving sheet. -/
def loss (b : ℝ → ℝ) (t : ℝ) := cut (path b t) 0

/-- Incoming velocity of the translated profile. -/
def speed (v : ℝ → ℝ) (t i : ℝ) := i^3/4-1+(t-1/2)*i-v t

/-- Voltage prescribed by the unshifted profile. -/
def drive (t : ℝ) := 4 - ∫ i in (0:ℝ)..2, base t i

/-- Electric field with the translated origin. -/
def electric (b : ℝ → ℝ) (t z : ℝ) := rank (path b t) z-force t (b t)

variable {b v : ℝ → ℝ} {p t : ℝ} (y : Shift p b v) (hp : p ∈ Icc (0:ℝ) (1/16))

private lemma cont (b : ℝ → ℝ) (t : ℝ) : Continuous (path b t) := by
  unfold path base
  fun_prop

private lemma order (b : ℝ → ℝ) (ht : t ∈ I) : StrictMonoOn (path b t) (Icc 0 2) := by
  intro i _ j _ lt
  unfold path base
  linarith [mul_lt_mul_of_pos_right ((Odd.strictMono_pow (by decide : Odd 3)) lt)
    (show 0 < 1/2+t by linarith [ht.1]),mul_le_mul_of_nonneg_left lt.le (sq_nonneg (1/2-t))]

private lemma atLoss (b : ℝ → ℝ) (ht : t ∈ I) :
    loss b t ∈ Icc (0:ℝ) 2 ∧ (loss b t = 0 ∨ path b t (loss b t) ≤ 0) ∧
    (0 ≤ path b t 2 → 0 ≤ path b t (loss b t)) ∧
    ∀ i ∈ Ioc (0:ℝ) 2, path b t i ≤ 0 ↔ i ≤ loss b t :=
  threshold (cont b t) (order b ht) 0

include y hp

private lemma high (ht : t ∈ I) : 0 < path b t 1 := by
  unfold path base
  linarith [ht.2,(y.bounds hp.1 t ht).2,hp.2,sq_nonneg (1/2-t)]

private lemma cap (ht : t ∈ I) {i : ℝ} (hi : i ∈ Icc (0:ℝ) 2) : path b t i ≤ 2 := by
  apply ((order b ht).monotoneOn hi (right_mem_Icc.mpr two_pos.le) hi.2).trans
  unfold path base
  nlinarith [ht.1,ht.2,hp.1,(y.bounds hp.1 t ht).1]

private lemma low (ht : t ∈ I) : loss b t < 1 := by
  by_contra! le
  exact (high y hp ht).not_ge ((atLoss b ht).2.2.2 1 (by constructor <;> norm_num) |>.mpr le)

private lemma live (ht : t ∈ I) {i : ℝ} (hi : i ∈ Icc (loss b t) 2) :
    clip (path b t) i = path b t i := by
  have a := atLoss b ht
  have k : i ∈ Icc (0:ℝ) 2 := ⟨a.1.1.trans hi.1,hi.2⟩
  have z := (high y hp ht).le.trans ((order b ht).monotoneOn
    (show (1:ℝ) ∈ Icc 0 2 by constructor <;> norm_num)
    (right_mem_Icc.mpr two_pos.le) (by norm_num))
  rw [clip,min_eq_right (cap y hp ht k),
    max_eq_right ((a.2.2.1 z).trans ((order b ht).monotoneOn a.1 k hi.1))]

private lemma grow : MonotoneOn (loss b) I := by
  intro s hs t ht st
  have k := atLoss b hs
  rcases k.1.1.eq_or_lt with z | z
  · exact z.ge.trans (atLoss b ht).1.1
  have j := low y hp hs
  apply ((atLoss b ht).2.2.2 (loss b s) ⟨z,k.1.2⟩).mp
  have w : path b s (loss b s) ≤ 0 := k.2.1.resolve_left z.ne'
  have h := pow_le_pow_left₀ (show 0 ≤ loss b s from z.le) j.le 3
  have a : (1/2-t)^2 ≤ (1/2-s)^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr ht.2) (sub_le_sub_left st _) 2
  unfold path base at w ⊢
  linarith [y.mono hp.1 hs ht st,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr st),
    mul_le_mul_of_nonneg_right a (show 0 ≤ loss b s from z.le)]

private lemma sheet (ht : t ∈ I) :
    Escape 2 2 (drive t) (loss b t) 2 (rank (path b t)) (clip (path b t)) (electric b t) := by
  have r := ranked (cont b t) (order b ht)
  have c : Continuous (clip (path b t)) := continuous_const.max (continuous_const.min (cont b t))
  have inside : MapsTo (clip (path b t)) (Icc 0 2) (Icc 0 2) := fun _ _ =>
    ⟨le_max_left _ _,max_le two_pos.le (min_le_left _ _)⟩
  have z : rank (path b t) 0 = loss b t := by norm_num [rank,loss]
  refine ⟨r,c.measurable,inside,z,(atLoss b ht).1.2,le_rfl,fun i hi =>
    (hi.1.not_ge hi.2).elim,?_,?_,?_⟩
  · intro i _
    unfold electric
    rw [z]
    ring
  · unfold electric
    rw [z,show rank (path b t) 2 = 2 by norm_num [rank]]
    ring
  have a : Continuous (base t) := by unfold base; fun_prop
  have e : (∫ i in (0:ℝ)..2, min (b t) (base t i)) =
      (∫ i in (0:ℝ)..2, base t i) - ∫ i in (0:ℝ)..2, clip (path b t) i := by
    rw [← intervalIntegral.integral_sub (a.intervalIntegrable _ _) (c.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le two_pos.le]
    intro i hi
    change min (b t) (base t i) = base t i - clip (path b t) i
    rw [clip,min_eq_right (cap y hp ht hi),path,min_def,max_def]
    split_ifs <;> linarith
  unfold electric drive
  rw [intervalIntegral.integral_sub r.mono.intervalIntegrable intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul,r.area two_pos.le c.measurable inside,force,e]
  ring


/-! ## B. Dynamics -/

private lemma initial : loss b 0 = 0 := by
  have t := left_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ τ)
  have k := atLoss b t
  refine le_antisymm (le_of_not_gt fun h => ?_) k.1.1
  have a := k.2.1.resolve_left h.ne'
  have w := (order b t) (left_mem_Icc.mpr two_pos.le) k.1 h
  have e : path b 0 0 < 0 := w.trans_le a
  unfold path base at e
  linarith [y.start,hp.2]

omit hp in
private lemma deriv (i : ℝ) (ht : t ∈ I) :
    HasDerivWithinAt (fun s => path b s i) (speed v t i) I t ∧
    HasDerivWithinAt (fun s => speed v s i) (i-force t (b t)) I t := by
  have a := hasDerivAt_id' t
  have z := a.const_sub (1/2)
  constructor
  · unfold path base speed
    convert (((((a.const_add (1/2)).const_mul (i^3/4)).fun_add z).fun_add
      (((z.pow 2).div_const 2).mul_const i)).hasDerivWithinAt.fun_sub (y.motion t ht)) using 1
    ring
  · unfold speed
    simpa only [one_mul] using ((((a.sub_const (1/2)).mul_const i).const_add
      (i^3/4-1)).hasDerivWithinAt.fun_sub (y.accel t ht))

private lemma flow : Absorbing 2 2 τ drive (loss b) (fun _ => 2)
    (fun t => rank (path b t)) (fun t => clip (path b t)) (speed v) (electric b) := by
  intro T hT
  have sub := Icc_subset_Icc (le_refl (0:ℝ)) hT.2
  have j (i : ℝ) (hi : i ∈ Icc (loss b T) 2) (s : ℝ) (hs : s ∈ Icc 0 T) :
      i ∈ Icc (loss b s) 2 := ⟨(grow y hp (sub hs) hT hs.2).trans hi.1,hi.2⟩
  have o (s : ℝ) (hs : s ∈ I) : StrictMonoOn (clip (path b s)) (Icc (loss b s) 2) := by
    intro i hi k hk lt
    rw [live y hp hs hi,live y hp hs hk]
    have u := Icc_subset_Icc (atLoss b hs).1.1 (le_refl (2:ℝ))
    exact order b hs (u hi) (u hk) lt
  refine ⟨fun _ ht => sheet y hp (sub ht),(grow y hp).mono sub,fun _ _ _ _ _ => le_rfl,
    fun _ ht => o _ (sub ht),?_,?_,?_⟩
  · have c : ContinuousOn b I := fun s hs => (y.motion s hs).continuousWithinAt
    have d : ContinuousOn (fun z : ℝ × ℝ => b z.1) (Icc 0 T ×ˢ Icc (0:ℝ) 2) :=
      c.comp continuous_fst.continuousOn (fun _ hz => sub hz.1)
    have a : Continuous (fun z : ℝ × ℝ => base z.1 z.2) := by unfold base; fun_prop
    have k : Continuous (fun i : ℝ => max 0 (min 2 i)) := by fun_prop
    exact k.comp_continuousOn (a.continuousOn.fun_sub d)
  · intro i hi t ht
    exact (((deriv y i (sub ht)).1).mono sub).congr
      (fun s hs => live y hp (sub hs) (j i hi s hs)) (live y hp (sub ht) (j i hi t ht))
  intro i hi t ht
  rw [(sheet y hp (sub ht)).field (o t (sub ht)) (j i hi t ht)]
  have z : electric b t 0 = loss b t-force t (b t) := by norm_num [electric,rank,loss]
  rw [z,show loss b t-force t (b t)-loss b t+i = i-force t (b t) by ring]
  exact (deriv y i (sub ht)).2.mono sub

lemma startProfile {i : ℝ} (hi : i ∈ Icc (0:ℝ) 2) : clip (path b 0) i = base 0 i-p := by
  rw [live y hp (left_mem_Icc.mpr (by norm_num)) (by rwa [initial y hp]),path,y.start]

/-- Both the reference and every shifted sheet solve the same voltage problem. -/
lemma Shift.run : Run drive (loss b) (fun _ => 2) (fun t => clip (path b t)) (speed v) := by
  refine ⟨⟨_,_,flow y hp⟩,⟨initial y hp,rfl⟩,?_⟩
  intro i j hi ij hj
  unfold profile
  rw [startProfile y hp ⟨hi,ij.le.trans hj⟩,startProfile y hp ⟨hi.trans ij.le,hj⟩]
  unfold speed base
  rw [y.rest]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℝ) ≤ 4))
  linarith [mul_nonneg (mul_nonneg hi (hi.trans ij.le)) (sub_nonneg.mpr ij.le)]

lemma cutoff : (loss b τ)^3 = 4*b τ := by
  have t := right_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ τ)
  have k := atLoss b t
  have c := live y hp t (left_mem_Icc.mpr k.1.2)
  have w : 0 ≤ path b τ (loss b τ) := c ▸ le_max_left _ _
  have a : path b τ (loss b τ) ≤ 0 := by
    rcases k.2.1 with z | z
    · rw [z,path,base]
      linarith [(y.bounds hp.1 _ t).1,hp.1]
    exact z
  unfold path base at a w
  linarith

omit y hp in
lemma reference : Shift 0 (fun _ => 0) (fun _ => 0) := by
  refine ⟨rfl,rfl,fun t _ => (hasDerivAt_const t (0:ℝ)).hasDerivWithinAt,?_⟩
  intro t ht
  rw [force_zero ht]
  exact (hasDerivAt_const t (0:ℝ)).hasDerivWithinAt

/-! ## C. Sharpness -/

/-- The center moves strictly left even in the unshifted reference. -/
lemma center_moves : clip (path b τ) 1 < clip (path b 0) 1 := by
  have e := right_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ τ)
  rw [startProfile y hp (by constructor <;> norm_num),
    live y hp e ⟨(low y hp e).le,by norm_num⟩,path,base,base]
  linarith [hp.1,hp.2,(y.bounds hp.1 _ e).1]

omit y hp

/-- Ratios at positive initial distances up to a prescribed scale. -/
def ratios (ε : ℝ) : Set ℝ :=
  {z | ∃ (u l h m n : ℝ → ℝ) (P V Q W : ℝ → ℝ → ℝ) (d : ℝ),
    Run u l h P V ∧ Run u m n Q W ∧ V 0 = W 0 ∧ d ∈ Ioc (0:ℝ) ε ∧
    IsGreatest ((fun i => |P 0 i-Q 0 i|) '' Icc (0:ℝ) 2) d ∧
    z = (max |l τ-m τ| |h τ-n τ|)^3/d}

private lemma upper {ε z : ℝ} (hz : z ∈ ratios ε) : z < 4*cosh τ := by
  obtain ⟨u,l,h,m,n,P,V,Q,W,d,f,g,vel,hd,k,rfl⟩ := hz
  exact (div_lt_iff₀ hd.1).mpr
    (Run.strict (fun i hi => k.2 ⟨i,hi,rfl⟩) vel f g hd.1)

/-- One-sided absorption realizes a ratio within four times the label scale
of the supremum, with identical initial velocities and moving centers. -/
lemma approach {h ε : ℝ} (hh : h ∈ Ioc (0:ℝ) 1) (small : h^3/16 ≤ ε) :
    ∃ b v, Shift (h^3/16) b v ∧ 0 < loss b τ ∧
      (loss b τ)^3/(h^3/16) ∈ ratios ε ∧
      4*cosh τ-4*h ≤ (loss b τ)^3/(h^3/16) := by
  let p := h^3/16
  have a : 0 < p := div_pos (pow_pos hh.1 _) (by norm_num)
  have hp : p ∈ Icc (0:ℝ) (1/16) :=
    ⟨a.le,by unfold p; linarith [pow_le_pow_left₀ hh.1.le hh.2 3]⟩
  have hz : (0:ℝ) ∈ Icc 0 (1/16) := by constructor <;> norm_num
  obtain ⟨b,v,y⟩ := solve p
  have c := cutoff y hp
  have q : loss (fun _ => 0) τ = 0 := by
    have z := cutoff reference hz
    exact (Odd.strictMono_pow (by decide : Odd 3)).injective (by simpa using z)
  have lt : 0 < loss b τ := (Odd.strictMono_pow (by decide : Odd 3)).lt_iff_lt.mp
    (by linarith [(y.bounds a.le τ (right_mem_Icc.mpr (by norm_num))).1])
  refine ⟨b,v,y,lt,?_,?_⟩
  · have e (i : ℝ) (hi : i ∈ Icc (0:ℝ) 2) :
        |clip (path b 0) i-clip (path (fun _ => 0) 0) i| = p := by
      rw [startProfile y hp hi,startProfile reference hz hi,sub_zero,sub_right_comm,
        sub_self,zero_sub,abs_neg,abs_of_pos a]
    refine ⟨_,_,_,_,_,_,_,_,_,p,y.run hp,reference.run hz,?_,⟨a,small⟩,?_,?_⟩
    · funext i
      simp [speed,y.rest]
    · refine ⟨⟨0,left_mem_Icc.mpr two_pos.le,e _ (left_mem_Icc.mpr two_pos.le)⟩,?_⟩
      rintro _ ⟨i,hi,rfl⟩
      exact (e i hi).le
    simp only [q,sub_zero,abs_of_pos lt,sub_self,abs_zero,max_eq_left lt.le,p]
  rw [le_div_iff₀ a,c]
  linarith [y.near a.le hh rfl]

/-- At every positive error scale the optimal cubed constant is a strict
supremum. No common-voltage pair realizes equality. -/
lemma sharp {ε : ℝ} (he : 0 < ε) :
    IsLUB (ratios ε) (4*cosh τ) ∧ 4*cosh τ ∉ ratios ε := by
  refine ⟨⟨fun _ hz => (upper hz).le,?_⟩,fun h => (upper h).false⟩
  intro z hz
  by_contra! lt
  let h := min (min ε 1) ((4*cosh τ-z)/8)
  have hh : h ∈ Ioc (0:ℝ) 1 :=
    ⟨lt_min (lt_min he one_pos) (by linarith),(min_le_left _ _).trans (min_le_right _ _)⟩
  have small : h^3/16 ≤ ε := by
    have k := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.1.le hh.2 2) hh.1.le
    linarith [show h ≤ ε from (min_le_left _ _).trans (min_le_left _ _),hh.1]
  obtain ⟨b,v,_,_,a,w⟩ := approach hh small
  linarith [hz a,show h ≤ (4*cosh τ-z)/8 from min_le_right _ _]

end TwoStream.Charge.Moving
