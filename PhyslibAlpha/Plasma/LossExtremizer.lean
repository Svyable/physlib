/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.LossConstant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Attaining the cubic loss constant
Two zero-voltage solutions saturate the centered estimate at every small scale.

## i. Overview

Place the stationary inflection of a cubic at label one quarter.
Two opposite displacements put the exit cutoffs on either side of it.
A taper joins each half to the fixed middle label without changing
the perturbation near either electrode.

## ii. Key results

* `solution` verifies the normalized centered hypotheses.
* `equality` attains the cubed prefactor four.

## iii. Table of contents

- A. Free positions
- B. Stopped motion
- C. Spacing
- D. Equality

## iv. References

MirrorSheet provides the electrostatics. LossConstant gives the upper bound.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Charge.Mirror.Extremal
open Set

/-! ## A. Free positions -/

/-- Constant near the electrode and linear toward the center. -/
def taper (i : ℝ) := min 1 (2*(1-i))

/-- Left half in centered coordinates. -/
def arm (e t i : ℝ) :=
  (i-1/4)^3 - 27/64 + (e-37/64+(1/2-t)/2)*taper i + (t-1/2)^2/2*(i-1)

/-- Two reflected halves of the free sheet. -/
def path (e t i : ℝ) := 1 + arm e t (min i 1) - arm e t (min (2-i) 1)

/-- Velocity on a left half. -/
def drift (t i : ℝ) := -taper i/2 + (t-1/2)*(i-1)

/-- Incoming velocity, identical in both experiments. -/
def speed (t i : ℝ) := drift t (min i 1) - drift t (min (2-i) 1)

/-- Charge recorded on each electrode. -/
def loss (e t : ℝ) := cut (path e t) 0

variable {e t i j : ℝ}

private lemma joint (e : ℝ) : Continuous (fun z : ℝ × ℝ => path e z.1 z.2) := by
  unfold path arm taper
  fun_prop

private lemma lower (e t : ℝ) (hi : i ≤ 1) : path e t i = 1+arm e t i := by
  rw [path,min_eq_left hi,min_eq_right (by linarith : 1 ≤ 2-i)]
  have z : arm e t 1 = 0 := by norm_num [arm,taper]
  rw [z,sub_zero]

private lemma reflect (e t i : ℝ) : path e t (2-i) = 2-path e t i := by
  rw [path,sub_sub_cancel,path]
  ring

private lemma gap (he : |e| ≤ 1/512) (ht : 0 ≤ t) (ij : i ≤ j) (hj : j ≤ 1) :
    (j-i)^3 ≤ 4*(path e t j-path e t i) := by
  have c := mul_nonneg (sub_nonneg.mpr ij) (sq_nonneg (i+j-1/2))
  have a : taper j ≤ taper i := min_le_min_left _ (by linarith)
  have b := mul_nonneg (show 0 ≤ -(e-37/64+(1/2-t)/2) by linarith [abs_le.mp he])
    (sub_nonneg.mpr a)
  have w := mul_nonneg (sq_nonneg (t-1/2)) (sub_nonneg.mpr ij)
  rw [lower e t hj,lower e t (ij.trans hj)]
  unfold arm
  linarith

private lemma ordered (he : |e| ≤ 1/512) (ht : 0 ≤ t) :
    StrictMonoOn (path e t) (Icc 0 2) := by
  have left (i j : ℝ) (lt : i < j) (h : j ≤ 1) : path e t i < path e t j := by
    linarith [gap he ht lt.le h,pow_pos (sub_pos.mpr lt) 3]
  have right (i j : ℝ) (lt : i < j) (h : 1 ≤ i) : path e t i < path e t j := by
    have a := left (2-j) (2-i) (by linarith) (by linarith)
    rw [reflect,reflect] at a
    linarith
  intro i _ j _ lt
  rcases le_or_gt j 1 with a | a
  · exact left _ _ lt a
  rcases le_or_gt 1 i with b | b
  · exact right _ _ lt b
  exact (left _ _ b le_rfl).trans (right _ _ a le_rfl)

lemma free (he : |e| ≤ 1/512) (ht : 0 ≤ t) : Free (path e t) :=
  ⟨by unfold path arm taper; fun_prop,ordered he ht,reflect e t⟩

private lemma outward {s : ℝ} (hi : i ∈ Icc (0:ℝ) 1) (hs : 0 ≤ s) (st : s ≤ t) :
    path e t i ≤ path e s i := by
  rw [lower e t hi.2,lower e s hi.2]
  have a : 1-i ≤ taper i := le_min (by linarith [hi.1]) (by linarith [hi.2])
  have b := mul_nonneg (sub_nonneg.mpr st) (sub_nonneg.mpr a)
  have c := mul_nonneg (mul_nonneg (sub_nonneg.mpr st) (add_nonneg hs (hs.trans st)))
    (sub_nonneg.mpr hi.2)
  unfold arm
  linarith

/-! ## B. Stopped motion -/

lemma increasing {s : ℝ} (he : |e| ≤ 1/512) (hs : 0 ≤ s) (st : s ≤ t) : loss e s ≤ loss e t := by
  obtain ⟨a,b⟩ := bounds (free he hs)
  rcases a.eq_or_lt with eq | lt
  · exact eq.ge.trans (bounds (free he (hs.trans st))).1
  have j := show cut (path e s) 0 ∈ Ioc (0:ℝ) 2 from ⟨lt,by linarith⟩
  exact (at_cut (free he (hs.trans st)) j).mp
    ((outward ⟨a,b.le⟩ hs st).trans ((at_cut (free he hs) j).mpr le_rfl))

private lemma armDeriv (e t i : ℝ) : HasDerivAt (fun s => arm e s i) (drift t i) t := by
  have h := hasDerivAt_id' t
  unfold arm drift
  convert (((((h.const_sub (1/2)).div_const 2).const_add (e-37/64)).mul_const
    (taper i)).const_add ((i-1/4)^3-27/64)).fun_add
    ((((h.sub_const (1/2)).pow 2).div_const 2).mul_const (i-1)) using 1
  simp only [one_div, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, mul_div_cancel_left₀, add_left_inj]
  ring

private lemma pathDeriv (e t i : ℝ) : HasDerivAt (fun s => path e s i) (speed t i) t := by
  have h := ((armDeriv e t (min i 1)).const_add 1).fun_sub (armDeriv e t (min (2-i) 1))
  exact h

private lemma speedDeriv (t i : ℝ) :
    HasDerivAt (fun s => speed s i) (i-1) t := by
  have a (j : ℝ) : HasDerivAt (fun s => drift s j) (j-1) t := by
    have h := (((hasDerivAt_id' t).sub_const (1/2)).mul_const (j-1)).const_add (-taper j/2)
    rw [one_mul] at h
    exact h
  have b := (a (min i 1)).fun_sub (a (min (2-i) 1))
  have eq : min i 1 - 1 - (min (2-i) 1 - 1) = i-1 := by
    rcases le_total i 1 with h | h
    · rw [min_eq_left h,min_eq_right (by linarith : 1 ≤ 2-i)]
      ring
    rw [min_eq_right h,min_eq_left (by linarith : 2-i ≤ 1)]
    ring
  rw [eq] at b
  exact b

lemma strict (he : |e| ≤ 1/512) (ht : 0 ≤ t) :
    StrictMonoOn (clip (path e t)) (Icc (loss e t) (2-loss e t)) := by
  have a := free he ht
  have b : 0 ≤ loss e t := (bounds a).1
  intro i hi j hj lt
  rw [live a hi,live a hj]
  exact a.order ⟨b.trans hi.1,by linarith [hi.2]⟩ ⟨b.trans hj.1,by linarith [hj.2]⟩ lt

/-- The stopped family satisfies the prefix equations including the incoming velocity. -/
lemma flow (he : |e| ≤ 1/512) :
    Absorbing 2 2 (1/2) (fun _ => 0) (loss e) (fun t => 2-loss e t)
      (fun t => rank (path e t)) (fun t => clip (path e t)) speed
      (fun t => field (path e t)) := by
  intro T hT
  have sub (j : ℝ) (hj : j ∈ Icc (loss e T) (2-loss e T)) (s : ℝ) (hs : s ∈ Icc 0 T) :
      j ∈ Icc (loss e s) (2-loss e s) :=
    ⟨(increasing he hs.1 hs.2).trans hj.1,
      hj.2.trans (sub_le_sub_left (increasing he hs.1 hs.2) _)⟩
  refine ⟨fun _ ht => sheet (free he ht.1),fun _ ha _ _ le => increasing he ha.1 le,
    fun _ ha _ _ le => sub_le_sub_left (increasing he ha.1 le) _,
    fun _ ht => strict he ht.1,
    (continuous_const.max (continuous_const.min (joint e))).continuousOn,?_,?_⟩
  · intro i hi t ht
    exact (pathDeriv e t i).hasDerivWithinAt.congr
      (fun s hs => live (free he hs.1) (sub i hi s hs)) (live (free he ht.1) (sub i hi t ht))
  · intro i hi t ht
    have f := free he ht.1
    have z : field (path e t) 0 = loss e t-1 := by norm_num [field,rank,loss]
    rw [(sheet f).field (strict he ht.1) (sub i hi t ht),z]
    unfold loss
    convert (speedDeriv t i).hasDerivWithinAt using 1
    ring

/-! ## C. Spacing -/

private lemma initial (he : |e| ≤ 1/512) : loss e 0 = 0 := by
  have f := free he (le_refl (0:ℝ))
  obtain ⟨a,b⟩ := bounds f
  refine le_antisymm (le_of_not_gt fun lt => ?_) a
  have j : cut (path e 0) 0 ∈ Ioc (0:ℝ) 2 := ⟨lt,by linarith⟩
  have x := (at_cut f j).mpr le_rfl
  have y := f.order (left_mem_Icc.mpr (by norm_num)) ⟨a,j.2⟩ lt
  rw [lower e 0 zero_le_one] at y
  norm_num [arm,taper] at y
  linarith [abs_le.mp he]

private lemma start (he : |e| ≤ 1/512) (hi : i ∈ Icc (0:ℝ) 2) :
    clip (path e 0) i = path e 0 i := by
  apply live (free he le_rfl)
  change i ∈ Icc (loss e 0) (2-loss e 0)
  rw [initial he,sub_zero]
  exact hi

private lemma freeProfile (he : |e| ≤ 1/512) (hi : i ∈ Icc (0:ℝ) 2) :
    profile (clip (path e 0)) (speed 0) (1/2) i = path e (1/2) i + 1/8 := by
  rw [profile,start he hi]
  unfold path arm speed drift
  rcases le_total i 1 with h | h
  · rw [min_eq_left h,min_eq_right (by linarith : 1 ≤ 2-i)]
    ring
  rw [min_eq_right h,min_eq_left (by linarith : 2-i ≤ 1)]
  ring

private lemma middle (he : |e| ≤ 1/512) (hi : i ∈ Icc (0:ℝ) 1) :
    (1-i)^3 ≤ 1-path e (1/2) i := by
  rw [lower e _ hi.2,arm,taper]
  rcases le_total i (1/2) with a | a
  · rw [min_eq_left (by linarith : 1 ≤ 2*(1-i))]
    linarith [mul_nonneg hi.1 (show 0 ≤ 5/4-i by linarith),abs_le.mp he]
  rw [min_eq_right (by linarith : 2*(1-i) ≤ 1)]
  have b := pow_le_pow_left₀ (show 0 ≤ i-1/4 by linarith)
    (show i-1/4 ≤ 3/4 by linarith [hi.2]) 3
  have c := mul_nonneg (sub_nonneg.mpr hi.2)
    (show 0 ≤ 37/64-e-1/2 by linarith [abs_le.mp he])
  have d := pow_le_one₀ (sub_nonneg.mpr hi.2) (sub_le_self 1 hi.1) (n := 2)
  linarith [mul_le_mul_of_nonneg_left d (sub_nonneg.mpr hi.2)]

private lemma fullGap (he : |e| ≤ 1/512) (hi : 0 ≤ i) (ij : i < j) (hj : j ≤ 2) :
    (j-i)^3 ≤ 4*(path e (1/2) j-path e (1/2) i) := by
  have t : (0:ℝ) ≤ 1/2 := by norm_num
  rcases le_total j 1 with a | a
  · exact gap he t ij.le a
  rcases le_total 1 i with b | b
  · have u := gap he t (sub_le_sub_left ij.le 2) (show 2-i ≤ 1 by linarith)
    rw [reflect,reflect] at u
    linarith
  have u := middle he (show 2-j ∈ Icc (0:ℝ) 1 from ⟨by linarith,by linarith⟩)
  rw [reflect] at u
  linarith [middle he ⟨hi,b⟩,mul_nonneg (sub_nonneg.mpr ij.le) (sq_nonneg (2-i-j))]

/-- A centered absorbing solution with the required spacing on the whole gap. -/
lemma solution (he : |e| ≤ 1/512) :
    Run (loss e) (fun t => clip (path e t)) speed := by
  refine ⟨⟨_,_,flow he⟩,initial he,?_,?_⟩
  · intro t ht
    norm_num [clip,center (free he ht.1),speed]
  intro i j hi ij hj
  rw [freeProfile he ⟨hi.trans ij.le,hj⟩,freeProfile he ⟨hi,ij.le.trans hj⟩,
    add_sub_add_right_eq_sub]
  exact (fullGap he hi ij hj).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))

/-! ## D. Equality -/

private lemma root (he : |e| ≤ 1/512) (hi : i ∈ Ioc (0:ℝ) (1/2))
    (eq : (i-1/4)^3+e = 0) : loss e (1/2) = i := by
  have f := free he (by norm_num : (0:ℝ) ≤ 1/2)
  have z : path e (1/2) i = 0 := by
    rw [lower e _ (by linarith [hi.2] : i ≤ 1),arm,taper,
      min_eq_left (by linarith [hi.2] : 1 ≤ 2*(1-i))]
    linarith
  have j : i ∈ Ioc (0:ℝ) 2 := ⟨hi.1,by linarith [hi.2]⟩
  have l := (at_cut f j).mp z.le
  have k : cut (path e (1/2)) 0 ∈ Ioc (0:ℝ) 2 :=
    ⟨hi.1.trans_le l,by linarith [(bounds f).2]⟩
  exact le_antisymm ((f.order.le_iff_le ⟨k.1.le,k.2⟩ ⟨hi.1.le,j.2⟩).mp
    (((at_cut f k).mpr le_rfl).trans_eq z.symm)) l

/-- Exact maximum of the initial position error, attained on the electrode side. -/
lemma distance {a : ℝ} (ha : a ∈ Icc (0:ℝ) (1/512)) :
    IsGreatest ((fun i => |clip (path a 0) i-clip (path (-a) 0) i|) ''
      Icc (0:ℝ) 2) (2*a) := by
  have p : |a| ≤ 1/512 := (abs_of_nonneg ha.1).le.trans ha.2
  have q : |-a| ≤ 1/512 := by rwa [abs_neg]
  have eq (i : ℝ) (hi : i ∈ Icc (0:ℝ) 2) :
      clip (path a 0) i-clip (path (-a) 0) i =
        2*a*(taper (min i 1)-taper (min (2-i) 1)) := by
    rw [start p hi,start q hi]
    unfold path arm
    ring
  constructor
  · have z := left_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ 2)
    refine ⟨0,z,?_⟩
    dsimp only
    rw [eq 0 z]
    norm_num [taper,abs_of_nonneg ha.1]
  rintro _ ⟨i,hi,rfl⟩
  dsimp only
  rw [eq i hi,abs_mul,abs_of_nonneg (mul_nonneg zero_le_two ha.1)]
  apply mul_le_of_le_one_right (mul_nonneg zero_le_two ha.1)
  have b (x : ℝ) : taper (min x 1) ∈ Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one (mul_nonneg zero_le_two (sub_nonneg.mpr (min_le_right _ _))),
      min_le_left _ _⟩
  obtain ⟨u,v⟩ := b i
  obtain ⟨w,y⟩ := b (2-i)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- For any small positive scale, both populations start full and lose positive
charge at both electrodes. Their common velocity and exact sup error saturate
the upper bound in Run.bound. -/
lemma equality {h : ℝ} (hh : h ∈ Ioc (0:ℝ) (1/8)) :
    Run (loss (h^3)) (fun t => clip (path (h^3) t)) speed ∧
    Run (loss (-(h^3))) (fun t => clip (path (-(h^3)) t)) speed ∧
    loss (h^3) (1/2) = 1/4-h ∧ loss (-(h^3)) (1/2) = 1/4+h ∧
    IsGreatest ((fun i => |clip (path (h^3) 0) i-clip (path (-(h^3)) 0) i|) ''
      Icc (0:ℝ) 2) (2*h^3) ∧
    |loss (h^3) (1/2)-loss (-(h^3)) (1/2)|^3 = 4*(2*h^3) := by
  have a : h^3 ∈ Icc (0:ℝ) (1/512) :=
    ⟨pow_nonneg hh.1.le _,by linarith [pow_le_pow_left₀ hh.1.le hh.2 3]⟩
  have p : |h^3| ≤ 1/512 := (abs_of_nonneg a.1).le.trans a.2
  have q : |-(h^3)| ≤ 1/512 := by rwa [abs_neg]
  have x := root p (show 1/4-h ∈ Ioc (0:ℝ) (1/2) by constructor <;> linarith [hh.1,hh.2])
    (by ring)
  have y := root q (show 1/4+h ∈ Ioc (0:ℝ) (1/2) by constructor <;> linarith [hh.1,hh.2])
    (by ring)
  refine ⟨solution p,solution q,x,y,distance a,?_⟩
  rw [x,y,abs_of_neg (by linarith [hh.1] : 1/4-h-(1/4+h) < 0)]
  ring


/-- The largest cubed loss per unit of initial sup distance among centered
runs with equal initial velocity is exactly four. -/
lemma sharp :
    IsGreatest {z : ℝ | ∃ (l m : ℝ → ℝ) (P Q V W : ℝ → ℝ → ℝ) (p : ℝ),
      Run l P V ∧ Run m Q W ∧ V 0 = W 0 ∧ 0 < p ∧
      IsGreatest ((fun i => |P 0 i-Q 0 i|) '' Icc (0:ℝ) 2) p ∧
      z = |l (1/2)-m (1/2)|^3 / p} 4 := by
  constructor
  · obtain ⟨f,g,_,_,p,e⟩ := equality (right_mem_Ioc.mpr (by norm_num : (0:ℝ) < 1/8))
    refine ⟨_,_,_,_,_,_,_,f,g,rfl,by norm_num,p,?_⟩
    rw [e]
    norm_num
  rintro z ⟨l,m,P,Q,V,W,p,f,g,v,hp,b,rfl⟩
  exact (div_le_iff₀ hp).mpr (f.bound g (fun i hi => b.2 ⟨i,hi,rfl⟩) v)

end TwoStream.Charge.Mirror.Extremal
