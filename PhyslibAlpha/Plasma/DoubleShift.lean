/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.MovingSharpness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp loss for two asymmetrically absorbing populations
The optimal prefactor persists when both populations lose positive charge.

## i. Overview

Use two positive translations at label scales h and h² under the same fixed
voltage. Both centers move strictly left throughout the experiment. The smaller
loss changes the cubed ratio by at most a term of order h.

## ii. Key results

* `double_approach` gives quantitative near maximizers with two positive losses.
* `double_sharp` gives the exact supremum in cubic-root units.

## iii. Table of contents

- A. Two scales
- B. Common voltage
- C. Optimal prefactor

## iv. References

See MovingSharpness for the preceding comparison results.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Charge.Moving
open Set Real MeasureTheory

open Mirror
local notation "τ" => (1/2 : ℝ)
local notation "I" => Icc (0:ℝ) τ

/-! ## A. Two scales -/

variable {p h : ℝ} {b v : ℝ → ℝ}

private lemma middle (y : Shift p b v) (hp : p ∈ Icc (0:ℝ) (1/16)) {t : ℝ} (ht : t ∈ I) :
    clip (path b t) 1 = base t 1-b t := by
  have z := y.bounds hp.1 t ht
  have w : path b t 1 ∈ Icc (0:ℝ) 2 := by
    unfold path base
    constructor <;> nlinarith [ht.1,ht.2,hp.1,hp.2]
  rw [clip,min_eq_right w.2,max_eq_right w.1,path]

/-- The middle label moves strictly left throughout, even after absorption begins. -/
lemma Shift.center_strict (y : Shift p b v) (hp : p ∈ Icc (0:ℝ) (1/16)) :
    StrictAntiOn (fun t => clip (path b t) 1) I := by
  intro s hs t ht st
  dsimp only
  rw [middle y hp ht,middle y hp hs]
  unfold base
  linarith [y.mono hp.1 hs ht st.le,
    pow_le_pow_left₀ (sub_nonneg.mpr ht.2) (sub_le_sub_left st.le _) 2]

private lemma scale_mem (hh : h ∈ Ioc (0:ℝ) 1) : h^3/16 ∈ Icc (0:ℝ) (1/16) :=
  ⟨div_nonneg (pow_nonneg hh.1.le _) (by norm_num),
    by linarith [pow_le_pow_left₀ hh.1.le hh.2 3]⟩

private lemma size (hh : h ∈ Ioc (0:ℝ) 1) (y : Shift (h^3/16) b v) :
    h/2 ≤ loss b τ ∧ loss b τ ≤ h := by
  have c := cutoff y (scale_mem hh)
  have a := y.bounds (scale_mem hh).1 τ (right_mem_Icc.mpr (by norm_num))
  have m : StrictMono (fun x : ℝ => x^3) := (Odd.strictMono_pow (by decide : Odd 3))
  constructor <;> apply m.le_iff_le.mp <;> linarith [pow_pos hh.1 3]

private lemma loss_cost {x z : ℝ} (hz : 0 < z)
    (zx : z < x) (hx : x ≤ h) (small : z ≤ h^2) :
    x^3 - 3*h^4 ≤ (x-z)^3 := by
  have a := mul_le_mul (pow_le_pow_left₀ (hz.trans zx).le hx 2) small hz.le (sq_nonneg h)
  linarith [mul_nonneg (sq_nonneg z) (show 0 ≤ 3*x-z by linarith)]

/-! ## B. Common voltage -/

/-- Loss ratios with a single prescribed voltage, positive unequal left losses,
no right losses and two strictly decreasing center paths. -/
def twoLoss (ε : ℝ) : Set ℝ :=
  {z | ∃ (l m : ℝ → ℝ) (P V Q W : ℝ → ℝ → ℝ) (d : ℝ),
    Run drive l (fun _ => 2) P V ∧ Run drive m (fun _ => 2) Q W ∧
    StrictAntiOn (fun t => P t 1) I ∧ StrictAntiOn (fun t => Q t 1) I ∧
    0 < m τ ∧ m τ < l τ ∧ V 0 = W 0 ∧ d ∈ Ioc (0:ℝ) ε ∧
    IsGreatest ((fun i => |P 0 i-Q 0 i|) '' Icc (0:ℝ) 2) d ∧
    z = (l τ-m τ)/d^((3:ℝ)⁻¹)}

private lemma pair {q ε : ℝ} {c w : ℝ → ℝ}
    (y : Shift p b v) (r : Shift q c w)
    (hp : p ∈ Icc (0:ℝ) (1/16)) (hq : q ∈ Icc (0:ℝ) (1/16))
    (hd : p-q ∈ Ioc (0:ℝ) ε) (pos : 0 < loss c τ) (lt : loss c τ < loss b τ) :
    (loss b τ-loss c τ)/(p-q)^((3:ℝ)⁻¹) ∈ twoLoss ε := by
  have e (i : ℝ) (hi : i ∈ Icc (0:ℝ) 2) :
      |clip (path b 0) i-clip (path c 0) i| = p-q := by
    rw [startProfile y hp hi,startProfile r hq hi,abs_sub_comm,
      show base 0 i-q-(base 0 i-p) = p-q by ring,abs_of_pos hd.1]
  refine ⟨_,_,_,_,_,_,p-q,y.run hp,r.run hq,y.center_strict hp,r.center_strict hq,
    pos,lt,?_,hd,?_,rfl⟩
  · funext i
    simp [speed,y.rest,r.rest]
  refine ⟨⟨0,left_mem_Icc.mpr two_pos.le,e _ (left_mem_Icc.mpr two_pos.le)⟩,?_⟩
  rintro _ ⟨i,hi,rfl⟩
  exact (e i hi).le

private lemma cube (x : ℝ) (hx : 0 ≤ x) : (x^((3:ℝ)⁻¹))^3 = x := by
  simpa using Real.rpow_inv_natCast_pow hx (by decide : 3 ≠ 0)


/-- Translate by h³/16 and h⁶/16. The two losses are positive and distinct,
and the cubed ratio misses the optimal constant by at most 52h. -/
lemma double_approach {ε : ℝ} (hh : h ∈ Ioc (0:ℝ) (1/4)) (small : h^3/16 ≤ ε) :
    ∃ z ∈ twoLoss ε, 4*cosh τ-52*h ≤ z^3 := by
  have a : h ∈ Ioc (0:ℝ) 1 := ⟨hh.1,by linarith [hh.2]⟩
  have k : h^2 < h/2 := by nlinarith [hh.1,hh.2]
  have s : h^2 ∈ Ioc (0:ℝ) 1 := ⟨pow_pos hh.1 _,by linarith [a.2]⟩
  let p := h^3/16
  let q := (h^2)^3/16
  have hp : 0 < p := div_pos (pow_pos hh.1 _) (by norm_num)
  have hd : p-q ∈ Ioc (0:ℝ) ε := by
    refine ⟨sub_pos.mpr (div_lt_div_of_pos_right
      ((Odd.strictMono_pow (by decide : Odd 3)) (show h^2 < h by linarith [hh.1]))
      (by norm_num)),(sub_le_self p (scale_mem s).1).trans small⟩
  obtain ⟨b,v,y⟩ := solve p
  obtain ⟨c,w,r⟩ := solve q
  obtain ⟨u,j⟩ := size a y
  obtain ⟨i,l⟩ := size s r
  have pos : 0 < loss c τ := by linarith [s.1]
  have lt := l.trans_lt (k.trans_le u)
  refine ⟨_,pair y r (scale_mem a) (scale_mem s) hd pos lt,?_⟩
  rw [div_pow,cube _ hd.1.le]
  apply le_trans _ (div_le_div_of_nonneg_left (pow_nonneg (sub_nonneg.mpr lt.le) 3)
    hd.1 (sub_le_self p (scale_mem s).1))
  rw [le_div_iff₀ hp]
  have e := loss_cost pos lt j l
  have near := y.near hp.le a rfl
  have eq := cutoff y (scale_mem a)
  unfold p at *
  linarith

/-! ## C. Optimal prefactor -/

/-- The cubic-root constant in the normalized moving problem. -/
def prefactor := (4*cosh τ)^((3:ℝ)⁻¹)

lemma prefactor_cube : prefactor^3 = 4*cosh τ :=
  cube _ (mul_nonneg (by norm_num) (cosh_pos _).le)

/-- The bound in root units holds for arbitrary common voltage and either electrode. -/
lemma Run.root_bound {u l m n k : ℝ → ℝ} {P V Q W : ℝ → ℝ → ℝ}
    (f : Run u l k P V) (g : Run u m n Q W) (hp : 0 < p)
    (pos : ∀ i ∈ Icc (0:ℝ) 2, |P 0 i-Q 0 i| ≤ p) (vel : V 0 = W 0) :
    max |l τ-m τ| |k τ-n τ| / p^((3:ℝ)⁻¹) < prefactor := by
  apply (Odd.strictMono_pow (by decide : Odd 3)).lt_iff_lt.mp
  rw [div_pow,cube _ hp.le,prefactor_cube,div_lt_iff₀ hp]
  exact Run.strict pos vel f g hp

private lemma strict {ε z : ℝ} (hz : z ∈ twoLoss ε) : z < prefactor := by
  obtain ⟨l,m,P,V,Q,W,d,f,g,_,_,_,lt,vel,hd,e,rfl⟩ := hz
  have x := f.root_bound g hd.1 (fun i hi => e.2 ⟨i,hi,rfl⟩) vel
  simpa only [sub_self,abs_zero,max_eq_left (sub_nonneg.mpr lt.le),
    abs_of_pos (sub_pos.mpr lt)] using x

/-- Even at a fixed drive with both centers strictly moving and both populations
losing charge, every positive distance ceiling gives the same unattained supremum. -/
lemma double_sharp {ε : ℝ} (he : 0 < ε) :
    IsLUB (twoLoss ε) prefactor ∧ prefactor ∉ twoLoss ε := by
  refine ⟨⟨fun _ hz => (strict hz).le,?_⟩,fun h => (strict h).false⟩
  intro z hz
  by_contra! lt
  have m : StrictMono (fun x : ℝ => x^3) := Odd.strictMono_pow (by decide : Odd 3)
  have gap : z^3 < 4*cosh τ := (m lt).trans_eq prefactor_cube
  let h := min (min ε (1/4)) ((4*cosh τ-z^3)/104)
  have hh : h ∈ Ioc (0:ℝ) (1/4) :=
    ⟨lt_min (lt_min he (by norm_num)) (by linarith),(min_le_left _ _).trans (min_le_right _ _)⟩
  have small : h^3/16 ≤ ε := by
    have w := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.1.le hh.2 2) hh.1.le
    linarith [show h ≤ ε from (min_le_left _ _).trans (min_le_left _ _),hh.1]
  obtain ⟨x,hx,a⟩ := double_approach hh small
  have j : x^3 ≤ z^3 := m.monotone (hz hx)
  linarith [show h ≤ (4*cosh τ-z^3)/104 from min_le_right _ _]

end TwoStream.Charge.Moving
