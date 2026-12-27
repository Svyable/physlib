/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.TwoEndFlow
public import PhyslibAlpha.Plasma.DoubleShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp loss with four positive exits
Both sheets lose charge at both electrodes and their loss rankings reverse.

## i. Overview

The right edge is common to two translates at scales h and h². Its width h³
is smaller than either left loss. A larger left displacement gives a larger
right cutoff, hence a smaller right loss.

## ii. Key results

* `approach` quantifies the shortfall for the two-ended family.
* `sharp` identifies the exact unattained prefactor.

## iii. Table of contents

- A. Opposite rankings
- B. Extremizing family
- C. Supremum

## iv. References

See TwoEndFlow for the underlying comparison estimates.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Charge.Moving.Both
open Set Real MeasureTheory Mirror

local notation "τ" => (1/2 : ℝ)
local notation "I" => Icc (0:ℝ) τ

/-! ## A. Opposite rankings -/

/-- The left losses dominate the right losses. Both electrodes see unequal
positive losses, with opposite rankings, and both centers move strictly left. -/
def ratios (ε : ℝ) : Set ℝ :=
  {z | ∃ (u l k m n : ℝ → ℝ) (P V Q W : ℝ → ℝ → ℝ) (d : ℝ),
    Run u l k P V ∧ Run u m n Q W ∧
    StrictAntiOn (fun t => P t 1) I ∧ StrictAntiOn (fun t => Q t 1) I ∧
    0 < 2-k τ ∧ 2-k τ < 2-n τ ∧ 2-n τ < m τ ∧ m τ < l τ ∧
    V 0 = W 0 ∧ d ∈ Ioc (0:ℝ) ε ∧
    IsGreatest ((fun i => |P 0 i-Q 0 i|) '' Icc (0:ℝ) 2) d ∧
    z = (max |l τ-m τ| |k τ-n τ|)/d^((3:ℝ)⁻¹)}

variable {h p q ε : ℝ} {b v c w : ℝ → ℝ}
    (y : Motion h p b v) (r : Motion h q c w) (hh : h ∈ Ioc (0:ℝ) (1/4))
    (hp : p ∈ Icc (0:ℝ) (h^3/16)) (hq : q ∈ Icc (0:ℝ) (h^3/16))

include y hh hp in
private lemma size {a : ℝ} (eq : p = a^3/16) :
    a/2 ≤ left h b τ ∧ left h b τ ≤ a := by
  have z := left_contact y hh hp
  have k := y.bounds hp.1 τ (right_mem_Icc.mpr (by norm_num))
  have m : StrictMono (fun x : ℝ => x^3) := Odd.strictMono_pow (by decide : Odd 3)
  constructor <;> apply m.le_iff_le.mp <;> linarith [hp.1]

include y r hh hp hq

private lemma reverse (lt : left h c τ < left h b τ) : right h c τ < right h b τ := by
  have e := right_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ τ)
  have x := right_contact y hh hp
  have z := right_contact r hh hq
  have j := (Odd.strictMono_pow (by decide : Odd 3)) lt
  dsimp only at j
  rw [left_contact y hh hp,left_contact r hh hq] at j
  have i : right h c τ ∈ Icc (0:ℝ) 2 :=
    ⟨by linarith [high r hh hq e,small_cube hh],z.1.le⟩
  have k : right h b τ ∈ Icc (0:ℝ) 2 :=
    ⟨by linarith [high y hh hp e,small_cube hh],x.1.le⟩
  apply ((order h b e).lt_iff_lt i k).mp
  rw [x.2]
  have a := z.2
  unfold path at a ⊢
  linarith

private lemma pair (hd : p-q ∈ Ioc (0:ℝ) ε) (gap : h^3 < left h c τ)
    (lt : left h c τ < left h b τ) :
    ∃ z ∈ ratios ε, (left h b τ-left h c τ)^3/(p-q) ≤ z^3 := by
  have e (i : ℝ) (hi : i ∈ Icc (0:ℝ) 2) :
      |clip (path h b 0) i-clip (path h c 0) i| = p-q := by
    rw [startPos y hh hp hi,startPos r hh hq hi,abs_sub_comm,
      show shape h 0 i-q-(shape h 0 i-p) = p-q by ring,abs_of_pos hd.1]
  let D := max |left h b τ-left h c τ| |right h b τ-right h c τ|
  refine ⟨D/(p-q)^((3:ℝ)⁻¹),⟨_,_,_,_,_,_,_,_,_,p-q,y.run hh hp,r.run hh hq,
    y.center hh hp,r.center hh hq,sub_pos.mpr (right_contact y hh hp).1,
    sub_lt_sub_left (reverse y r hh hp hq lt) _,?_,lt,?_,hd,?_,rfl⟩,?_⟩
  · linarith [high r hh hq (right_mem_Icc.mpr (by norm_num))]
  · funext i
    simp [speed,y.rest,r.rest]
  · refine ⟨⟨0,left_mem_Icc.mpr two_pos.le,e _ (left_mem_Icc.mpr two_pos.le)⟩,?_⟩
    rintro _ ⟨i,hi,rfl⟩
    exact (e i hi).le
  have a : ((p-q)^((3:ℝ)⁻¹))^3 = p-q := by
    simpa using Real.rpow_inv_natCast_pow hd.1.le (by decide : 3 ≠ 0)
  rw [div_pow,a]
  exact div_le_div_of_nonneg_right
    ((Odd.strictMono_pow (by decide : Odd 3)).monotone
      ((le_abs_self _).trans (le_max_left _ _))) hd.1.le

omit y r hh hp hq

/-! ## B. Extremizing family -/

/-- For all positive small h, the loss ratio cubed is within 56h of the limit. -/
lemma approach (hh : h ∈ Ioc (0:ℝ) (1/4)) (small : h^3/16 ≤ ε) :
    ∃ z ∈ ratios ε, 4*cosh τ-56*h ≤ z^3 := by
  have k : h^2 < h/2 := by nlinarith [hh.1,hh.2]
  let p := h^3/16
  let q := (h^2)^3/16
  have hp : 0 < p := div_pos (pow_pos hh.1 _) (by norm_num)
  have q0 : 0 ≤ q := div_nonneg (pow_nonneg (sq_nonneg h) _) (by norm_num)
  have hd : p-q ∈ Ioc (0:ℝ) ε := by
    refine ⟨sub_pos.mpr (div_lt_div_of_pos_right
      ((Odd.strictMono_pow (by decide : Odd 3)) (show h^2 < h by linarith [hh.1]))
      (by norm_num)),(sub_le_self p q0).trans small⟩
  have a : p ∈ Icc (0:ℝ) (h^3/16) := ⟨hp.le,le_rfl⟩
  have s : q ∈ Icc (0:ℝ) (h^3/16) := ⟨q0,(sub_pos.mp hd.1).le⟩
  obtain ⟨b,v,y⟩ := solve h p
  obtain ⟨c,w,r⟩ := solve h q
  obtain ⟨u,j⟩ := size y hh a (a := h) rfl
  obtain ⟨i,l⟩ := size r hh s (a := h^2) rfl
  have gap : h^3 < left h c τ := by
    linarith [mul_le_mul_of_nonneg_right hh.2 (sq_nonneg h),pow_pos hh.1 2]
  have lt := l.trans_lt (k.trans_le u)
  obtain ⟨z,hz,g⟩ := pair y r hh a s hd gap lt
  refine ⟨z,hz,le_trans ?_ g⟩
  apply le_trans _ (div_le_div_of_nonneg_left (pow_nonneg (sub_nonneg.mpr lt.le) 3)
    hd.1 (sub_le_self p q0))
  rw [le_div_iff₀ hp]
  have e := loss_cost ((pow_pos hh.1 3).trans gap) lt j l
  have near := y.near hp.le hh rfl
  have eq := left_contact y hh a
  unfold p at *
  linarith

/-! ## C. Supremum -/

private lemma strict {z : ℝ} (hz : z ∈ ratios ε) : z < prefactor := by
  obtain ⟨u,l,k,m,n,P,V,Q,W,d,f,g,_,_,_,_,_,_,vel,hd,e,rfl⟩ := hz
  exact f.root_bound g hd.1 (fun i hi => e.2 ⟨i,hi,rfl⟩) vel

/-- Four positive losses still give the same unattained cubic-root prefactor. -/
lemma sharp (he : 0 < ε) :
    IsLUB (ratios ε) prefactor ∧ prefactor ∉ ratios ε := by
  refine ⟨⟨fun _ hz => (strict hz).le,?_⟩,fun h => (strict h).false⟩
  intro z hz
  by_contra! lt
  have m : StrictMono (fun x : ℝ => x^3) := Odd.strictMono_pow (by decide : Odd 3)
  have gap : z^3 < 4*cosh τ := (m lt).trans_eq prefactor_cube
  let h := min (min ε (1/4)) ((4*cosh τ-z^3)/112)
  have hh : h ∈ Ioc (0:ℝ) (1/4) :=
    ⟨lt_min (lt_min he (by norm_num)) (by linarith),(min_le_left _ _).trans (min_le_right _ _)⟩
  have small : h^3/16 ≤ ε := by
    have w := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.1.le hh.2 2) hh.1.le
    linarith [show h ≤ ε from (min_le_left _ _).trans (min_le_left _ _),hh.1]
  obtain ⟨x,hx,a⟩ := approach hh small
  have j : x^3 ≤ z^3 := m.monotone (hz hx)
  linarith [show h ≤ (4*cosh τ-z^3)/112 from min_le_right _ _]

end TwoStream.Charge.Moving.Both
