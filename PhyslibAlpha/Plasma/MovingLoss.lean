/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.LossExtremizer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict loss bounds with moving centers
Both electrodes obey a common voltage estimate without reflection symmetry.

## i. Overview

Saturating the displacement envelope forces saturation of the mean field.
An absorbed strip contradicts spatially constant saturation.

## ii. Key results

* `Run.strict` bounds the larger discrepancy at the two electrodes.

## iii. Table of contents

- A. Equality in the displacement estimate
- B. Overlap
- C. Loss at either electrode

## iv. References

See LossExtremizer for the preceding comparison results.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Charge.Moving
open Set Real MeasureTheory

/-! ## A. Equality in the displacement estimate -/

/-- Initially full normalized sheets with cubic inverse spacing at observation. -/
structure Run (u l h : ℝ → ℝ) (P V : ℝ → ℝ → ℝ) : Prop where
  law : ∃ A J, Absorbing 2 2 (1/2) u l h A P V J
  start : l 0 = 0 ∧ h 0 = 2
  space : ∀ i j, 0 ≤ i → i < j → j ≤ 2 →
    (j-i)^3 ≤ 4*|profile (P 0) (V 0) (1/2) j - profile (P 0) (V 0) (1/2) i|

local notation "τ" => (1/2 : ℝ)
local notation "I" => Icc (0:ℝ) τ

lemma increasing {x v : ℝ → ℝ} (a : ∀ t ∈ I, HasDerivWithinAt x (v t) I t)
    (b : ∀ t ∈ I, 0 ≤ v t) : MonotoneOn x I :=
  monotoneOn_of_hasDerivWithinAt_nonneg (f' := v) (convex_Icc _ _)
    (fun t ht => (a t ht).continuousWithinAt)
    (fun t ht => (a t (interior_subset ht)).mono interior_subset)
    (fun t ht => b t (interior_subset ht))

private lemma flat {x v : ℝ → ℝ} (a : ∀ t ∈ I, HasDerivWithinAt x (v t) I t)
    (zero : ∀ t ∈ I, x t = 0) (t : ℝ) (ht : t ∈ I) : v t = 0 :=
  (uniqueDiffOn_Icc (by norm_num : (0:ℝ) < τ) t ht).eq_deriv I (a t ht)
    ((hasDerivAt_const t (0:ℝ)).hasDerivWithinAt.congr zero (zero t ht))

private lemma rigid {x v a : ℝ → ℝ} (dx : ∀ t ∈ I, HasDerivWithinAt x (v t) I t)
    (dv : ∀ t ∈ I, HasDerivWithinAt v (a t) I t) (acc : ∀ t ∈ I, 0 ≤ a t)
    (start : 0 ≤ x 0) (rest : v 0 = 0) (last : x τ ≤ 0) : a τ = 0 := by
  have z := left_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ τ)
  have e := right_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ τ)
  have m := increasing dx (fun t ht => rest.ge.trans (increasing dv acc z ht ht.1))
  exact flat dv (flat dx (fun t ht =>
    le_antisymm ((m ht e ht.2).trans last) (start.trans (m z ht ht.1)))) _ e

variable {u l h m n : ℝ → ℝ} {P Q V W A J G K : ℝ → ℝ → ℝ} {p : ℝ}
    (f : Absorbing 2 2 τ u l h A P V J) (g : Absorbing 2 2 τ u m n G Q W K)
    (pos : ∀ i ∈ Icc (0:ℝ) 2, |P 0 i-Q 0 i| ≤ p) (vel : V 0 = W 0)

include f g pos vel

private lemma move {t i : ℝ} (ht : t ∈ I) (hi : i ∈ Icc (0:ℝ) 2) :
    |P t i-Q t i| ≤ p*cosh t := by
  simpa [radius] using f.records g two_pos (by norm_num) one_pos (by norm_num) pos
    (v := 0) (by simp [vel]) ht hi

private lemma saturated {i : ℝ} (hi : i ∈ Icc (l τ) (h τ)) (ki : i ∈ Icc (m τ) (n τ))
    (eq : p*cosh τ ≤ P τ i-Q τ i) :
    p*cosh τ = J τ 0-l τ-(K τ 0-m τ) := by
  have e := right_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ τ)
  have a := f _ e
  have b := g _ e
  have law (t : ℝ) (ht : t ∈ I) :
      HasDerivWithinAt (fun s => rate 1 p 0 s - (V s i-W s i))
        (1^2*radius 1 p 0 t - (J t 0-l t-(K t 0-m t))) I t := by
    have x := (envelopes one_pos p 0 t).2.hasDerivWithinAt (s := I)
    have y := a.newton i hi t ht
    have z := b.newton i ki t ht
    rw [(a.data t ht).field (a.order t ht)
      ⟨(a.left ht e ht.2).trans hi.1,hi.2.trans (a.right ht e ht.2)⟩] at y
    rw [(b.data t ht).field (b.order t ht)
      ⟨(b.left ht e ht.2).trans ki.1,ki.2.trans (b.right ht e ht.2)⟩] at z
    simpa only [add_sub_add_right_eq_sub] using x.fun_sub (y.fun_sub z)
  have c := rigid (fun t ht => (envelopes one_pos p 0 t).1.hasDerivWithinAt.fun_sub
    ((a.motion i hi t ht).fun_sub (b.motion i ki t ht))) law
    (fun t ht => sub_nonneg.mpr ((le_abs_self _).trans
      (f.feedback g two_pos (by norm_num) one_pos (by norm_num) pos
        (v := 0) (by simp [vel]) ht)))
    (by simpa [radius] using (le_abs_self _).trans (pos i (a.labels e.1 hi)))
    (by simp [rate,vel]) (by simpa [radius] using eq)
  simpa [radius] using sub_eq_zero.mp c

private lemma uniform {i : ℝ} (hi : i ∈ Icc (l τ) (h τ)) (ki : i ∈ Icc (m τ) (n τ))
    (eq : p*cosh τ ≤ P τ i-Q τ i) (j : ℝ) (hj : j ∈ Icc (0:ℝ) 2) :
    p*cosh τ ≤ P τ j-Q τ j := by
  have e := right_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ τ)
  have a := f _ e
  have b := g _ e
  have c : ContinuousOn (P τ) (Icc (0:ℝ) 2) :=
    a.cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hz => ⟨e,hz⟩)
  have d : ContinuousOn (Q τ) (Icc (0:ℝ) 2) :=
    b.cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hz => ⟨e,hz⟩)
  have y := saturated f g pos vel hi ki eq
  rw [(a.data _ e).offset two_pos,(b.data _ e).offset two_pos] at y
  by_contra! lt
  have r := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    two_pos (c.fun_sub d) (continuousOn_const (c := p*cosh τ))
    (fun x hx => (le_abs_self _).trans (move f g pos vel e (Ioc_subset_Icc_self hx)))
    ⟨j,hj,lt⟩
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_sub
    (c.intervalIntegrable_of_Icc two_pos.le) (d.intervalIntegrable_of_Icc two_pos.le)] at r
  linarith


/-! ## B. Overlap -/

omit f g pos vel in
private lemma growth {s : ℝ} (hs : s ∈ Ico (0:ℝ) τ) : cosh s < cosh τ := by
  obtain ⟨x,hx,y⟩ := exists_hasDerivAt_eq_slope (radius 1 1 0) (rate 1 1 0) hs.2
    (fun z _ => (envelopes one_pos 1 0 z).1.continuousAt.continuousWithinAt)
    (fun z _ => (envelopes one_pos 1 0 z).1)
  have p : 0 < sinh x := by
    rw [sinh_eq]
    exact div_pos (sub_pos.mpr (exp_lt_exp.mpr (by linarith [hs.1,hx.1]))) two_pos
  have a : 0 < rate 1 1 0 x := by simpa [rate] using p
  rw [y,lt_div_iff₀ (sub_pos.mpr hs.2)] at a
  simpa [radius] using a

private lemma earlier (hp : 0 < p) (small : p*cosh τ ≤ 2)
    {s : ℝ} (hs : s ∈ Ico (0:ℝ) τ) : m s ≤ h s := by
  by_contra! lt
  have t := Ico_subset_Icc_self hs
  have a := (f s t).data s (right_mem_Icc.mpr t.1)
  have b := (g s t).data s (right_mem_Icc.mpr t.1)
  have y := b.live.trans b.cap
  have e := move f g pos vel t ⟨b.nonneg,y⟩
  rw [a.right _ ⟨lt,y⟩,b.left_pin ((a.nonneg.trans a.live).trans_lt lt)] at e
  linarith [le_abs_self ((2:ℝ)-0),mul_lt_mul_of_pos_left (growth hs) hp]

omit f g pos vel in
private lemma gap (r : Run u l h P V) {a b : ℝ} (ha : 0 ≤ a) (ab : a < b)
    (hb : b ≤ 2) (eq : P τ a = P τ b) :
    profile (P 0) (V 0) τ b-profile (P 0) (V 0) τ a ≠ P τ b-P τ a := by
  intro w
  have j := r.space a b ha ab hb
  rw [w,eq,sub_self,abs_zero] at j
  linarith [pow_pos (sub_pos.mpr ab) 3]

private lemma overlap (r : Run u l h P V) (q : Run u m n Q W)
    (hp : 0 < p) (small : p*cosh τ ≤ 2) : m τ ≤ h τ := by
  by_contra! lt
  obtain ⟨b,hb,bm⟩ := exists_between lt
  obtain ⟨a,ha,ab⟩ := exists_between hb
  obtain ⟨c,bc,cm⟩ := exists_between bm
  have e := right_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ τ)
  have x := f _ e
  have y := g _ e
  have o := x.data _ e
  have v := y.data _ e
  have za := (o.nonneg.trans o.live).trans_lt ha
  have ct := cm.trans_le (v.live.trans v.cap)
  let D (P V : ℝ → ℝ → ℝ) (i j s : ℝ) :=
    profile (P 0) (V 0) s j-profile (P 0) (V 0) s i-(P s j-P s i)
  have cont {L R A P V J} (w : LivePrefix 2 2 τ u L R A P V J)
      {i j : ℝ} (hi : i ∈ Icc (0:ℝ) 2) (hj : j ∈ Icc (0:ℝ) 2) :
      ContinuousOn (D P V i j) I := by
    have z (k : ℝ) (hk : k ∈ Icc (0:ℝ) 2) : ContinuousOn (fun s => P s k) I :=
      w.cont.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht,hk⟩)
    exact ContinuousOn.sub (by unfold profile; fun_prop) ((z _ hj).sub (z _ hi))
  have eq : EqOn (fun s => D P V a b s * D Q W b c s) (fun _ => 0) (Ico 0 τ) := by
    intro s hs
    have t := Ico_subset_Icc_self hs
    have j := (x.left t e t.2).trans (o.live.trans ha.le)
    have k := cm.le.trans (v.live.trans (y.right t e t.2))
    rcases le_total b (h s) with z | z
    · exact mul_eq_zero_of_left (sub_eq_zero.mpr
        ((f s t).profile_gap t.1 ⟨j,ab.le.trans z⟩ ⟨j.trans ab.le,z⟩)) _
    have w := (earlier f g pos vel hp small hs).trans z
    exact mul_eq_zero_of_right _ (sub_eq_zero.mpr
      ((g s t).profile_gap t.1 ⟨w,bc.le.trans k⟩ ⟨w.trans bc.le,k⟩))
  have bj : b ∈ Icc (0:ℝ) 2 := ⟨za.le.trans ab.le,bc.le.trans ct.le⟩
  have d := eq.of_subset_closure ((cont x ⟨za.le,ab.le.trans bj.2⟩ bj).mul
    (cont y bj ⟨bj.1.trans bc.le,ct.le⟩)) continuousOn_const Ico_subset_Icc_self
    (by rw [closure_Ico (by norm_num : (0:ℝ) ≠ τ)]) e
  have pin (i : ℝ) (hi : 0 < i) (im : i < m τ) : Q τ i ≤ 0 :=
    (v.rank.cut _ hi (im.le.trans (v.live.trans v.cap)) 0).mpr (by rw [v.left]; exact im.le)
  exact mul_ne_zero (sub_ne_zero.mpr (gap r za.le ab bj.2
    ((o.right _ ⟨ha,ab.le.trans bj.2⟩).trans (o.right _ ⟨hb,bj.2⟩).symm)))
    (sub_ne_zero.mpr (gap q bj.1 bc ct.le (by
      linarith [pin b (za.trans ab) bm,pin c (za.trans (ab.trans bc)) cm,
        (v.inside bj).1,(v.inside ⟨bj.1.trans bc.le,ct.le⟩).1]))) d


/-! ## C. Loss at either electrode -/

private lemma side (r : Run u l h P V) (q : Run u m n Q W) (hp : 0 < p) :
    (m τ-l τ)^3 < 4*(p*cosh τ) ∧ (n τ-h τ)^3 < 4*(p*cosh τ) := by
  have e := right_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ τ)
  have x := f _ e
  have y := g _ e
  have o := x.data _ e
  have v := y.data _ e
  have nz := mul_pos hp (cosh_pos τ)
  rcases lt_or_ge 2 (p*cosh τ) with big | small
  · have z (a : ℝ) (ha : a ≤ 2) := (Odd.strictMono_pow (by decide : Odd 3)).monotone ha
    constructor <;> linarith [z (m τ-l τ) (by linarith [v.live,v.cap,o.nonneg]),
      z (n τ-h τ) (by linarith [v.cap,o.nonneg,o.live])]
  have w := overlap f g pos vel r q hp small
  have neg (a : ℝ) (ha : a ≤ 0) : a^3 < 4*(p*cosh τ) := by
    linarith [(Odd.strictMono_pow (by decide : Odd 3)).monotone ha]
  constructor
  · rcases lt_or_ge (l τ) (m τ) with lt | le
    · have i := left_mem_Icc.mpr o.live
      have j : m τ ∈ Icc (l τ) (h τ) := ⟨lt.le,w⟩
      have s := r.space _ _ o.nonneg lt (v.live.trans v.cap)
      rw [x.profile_gap e.1 i j,abs_of_pos (sub_pos.mpr (x.order _ e i j lt))] at s
      by_contra! bad
      have u := uniform f g pos vel j (left_mem_Icc.mpr v.live)
        (by linarith [v.left_pin (o.nonneg.trans_lt lt),(o.inside (x.labels e.1 i)).1])
        _ (x.labels e.1 i)
      linarith [(v.inside (x.labels e.1 i)).1,x.order _ e i j lt,
        (abs_le.mp (move f g pos vel e (x.labels e.1 j))).2,v.left_pin (o.nonneg.trans_lt lt)]
    exact neg _ (sub_nonpos.mpr le)
  rcases lt_or_ge (h τ) (n τ) with lt | le
  · have j := right_mem_Icc.mpr v.live
    have i : h τ ∈ Icc (m τ) (n τ) := ⟨w,lt.le⟩
    have s := q.space _ _ (o.nonneg.trans o.live) lt v.cap
    rw [y.profile_gap e.1 i j,abs_of_pos (sub_pos.mpr (y.order _ e i j lt))] at s
    by_contra! bad
    have pin := o.right_pin (x.cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hz => ⟨e,hz⟩)) (lt.trans_le v.cap)
    have u := uniform f g pos vel (right_mem_Icc.mpr o.live) i
      (by linarith [(v.inside (y.labels e.1 j)).2]) _ (y.labels e.1 j)
    linarith [(o.inside (y.labels e.1 j)).2,y.order _ e i j lt,
      (abs_le.mp (move f g pos vel e (y.labels e.1 i))).2]
  exact neg _ (sub_nonpos.mpr le)

omit f g in
/-- Independent left and right losses have a strict cubed bound at every positive scale. -/
lemma Run.strict (r : Run u l h P V) (q : Run u m n Q W) (hp : 0 < p) :
    (max |l τ-m τ| |h τ-n τ|)^3 < 4*cosh τ*p := by
  obtain ⟨A,J,a⟩ := r.law
  obtain ⟨G,K,b⟩ := q.law
  obtain ⟨s,t⟩ := side a b pos vel r q hp
  obtain ⟨v,w⟩ := side b a (p := p) (fun i hi => (abs_sub_comm _ _).le.trans (pos i hi))
    vel.symm q r hp
  rw [show 4*cosh τ*p = 4*(p*cosh τ) by ring]
  rcases max_choice |l τ-m τ| |h τ-n τ| with z | z <;> rw [z]
  · cases le_total (l τ) (m τ) with
    | inl h => rwa [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    | inr h => rwa [abs_of_nonneg (sub_nonneg.mpr h)]
  cases le_total (h τ) (n τ) with
  | inl h => rwa [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
  | inr h => rwa [abs_of_nonneg (sub_nonneg.mpr h)]

end TwoStream.Charge.Moving
