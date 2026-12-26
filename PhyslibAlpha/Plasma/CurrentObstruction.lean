/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.OrderedExpansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Failure of extremal current control under particle ordering
Equal voltage and identical initial charge permit unbounded relative current response.

## i. Overview

Compare initial velocity slopes zero and b in the ordered expansion family.
There is no incoming population. Every positive time has distinct strict
field error extrema at the two electrodes. The current difference between
them starts positive while the initial interval charge error vanishes.
The initial velocities differ, and both field zeros remain at the midpoint.

## ii. Key results

* `sharpRate` identifies the exact instantaneous feedback coefficient.
* `violation` gives failure at positive times on every time slab.
* `obstruction` rules out the trace certificate of CurrentExtrema.

## iii. Table of contents

- A. Comparison data
- B. Strict extrema
- C. Failure of finite feedback

## iv. References

OrderedExpansion proves the particle equations and boundary properties.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Expansion
open Set Filter Topology

/-! ## A. Comparison data -/

/-- Field difference relative to the faster expansion. -/
def gap (b t x : ℝ) := field 0 t x - field b t x

/-- Current in the same orientation as the field difference. -/
def flux (b t x : ℝ) := current 0 t x - current b t x

lemma start (b x : ℝ) : gap b 0 x = 0 ∧ flux b 0 x = -b*(x-1) := by
  simp only [gap,flux,current,density,speed,field,scale]
  constructor <;> ring

lemma common (b t : ℝ) :
    (∫ x in (0:ℝ)..2, field 0 t x) = ∫ x in (0:ℝ)..2, field b t x := by
  rw [voltage,voltage]

lemma sameZero (b t x : ℝ) (hb : b ∈ Icc (0:ℝ) 1) :
    field b t x = 0 ↔ x = 1 := by
  rw [field,div_eq_zero_iff,or_iff_left (positive hb t).ne',sub_eq_zero]

lemma initialSpeed (b : ℝ) (hb : 0 ≤ b) {a : ℝ} (ha : a ∈ Icc (-1:ℝ) 1) :
    |speed b a 0 - speed 0 a 0| ≤ b := by
  simp only [speed,add_zero,zero_mul,sub_zero,abs_mul,abs_of_nonneg hb]
  exact mul_le_of_le_one_right hb (abs_le.mpr ha)

lemma base : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩

variable {b t T : ℝ} (hb : b ∈ Ioc (0:ℝ) 1)
include hb

lemma continuousGap : Continuous (fun z : ℝ × ℝ => gap b z.1 z.2) := by
  have c (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      Continuous (fun z : ℝ × ℝ => field r z.1 z.2) := by
    have cs : Continuous (scale r) :=
      continuous_iff_continuousAt.mpr fun t => (rate r t).continuousAt
    exact (continuous_snd.sub continuous_const).div (cs.comp continuous_fst)
      (fun z => (positive hr z.1).ne')
  exact (c 0 base).sub (c b (Ioc_subset_Icc_self hb))

lemma interval (t x y : ℝ) :
    HasDerivAt (fun u => gap b u y - gap b u x) (flux b t x - flux b t y) t := by
  have e (z : ℝ) := (discharge base t z).fun_sub (discharge (Ioc_subset_Icc_self hb) t z)
  unfold gap
  convert (e y).fun_sub (e x) using 1
  unfold flux
  ring

/-! ## B. Strict extrema -/

lemma strictGap (ht : 0 < t) : StrictMono (gap b t) := by
  have h := positive base t
  have k := positive (Ioc_subset_Icc_self hb) t
  have l : scale 0 t < scale b t := by
    unfold scale
    linarith [mul_pos hb.1 ht]
  intro x y hxy
  unfold gap field
  field_simp
  nlinarith [mul_pos (sub_pos.mpr hxy) (sub_pos.mpr l)]

/-- The instantaneous ratio is a pole plus two bounded corrections. -/
lemma sharpRate (ht : 0 < t) :
    (flux b t 0 - flux b t 2) / (gap b t 2 - gap b t 0) =
      1/t - t/scale 0 t - (b+t)/scale b t := by
  have pos := sub_pos.mpr (strictGap hb ht (show (0:ℝ) < 2 by norm_num))
  rw [div_eq_iff pos.ne']
  have h := positive base t
  have k := positive (Ioc_subset_Icc_self hb) t
  unfold flux gap current density speed field
  field_simp
  unfold scale
  ring

/-! ## C. Failure of finite feedback -/

lemma violation (hT : 0 < T) (L : ℝ) :
    ∃ t ∈ Ioc 0 T, StrictMono (gap b t) ∧
      L * (gap b t 2 - gap b t 0) < flux b t 0 - flux b t 2 := by
  have cf (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) (x : ℝ) :
      Continuous (fun t => current r t x) := by
    have cs : Continuous (scale r) :=
      continuous_iff_continuousAt.mpr fun t => (rate r t).continuousAt
    have ne := fun t => (positive hr t).ne'
    exact (continuous_const.div cs ne).mul ((continuous_const.add continuous_id').mul
      (continuous_const.div cs ne))
  have cg (x : ℝ) : Continuous (fun u => gap b u x) :=
    (continuousGap hb).comp (continuous_id'.prodMk continuous_const)
  have cj (x : ℝ) : Continuous (fun u => flux b u x) :=
    (cf 0 base x).sub (cf b (Ioc_subset_Icc_self hb) x)
  have lo : Continuous (fun u => L * (gap b u 2 - gap b u 0)) :=
    continuous_const.mul ((cg 2).sub (cg 0))
  have hi : Continuous (fun u => flux b u 0 - flux b u 2) := (cj 0).sub (cj 2)
  have atZero : L * (gap b 0 2 - gap b 0 0) < flux b 0 0 - flux b 0 2 := by
    rw [(start b 2).1,(start b 0).1,(start b 0).2,(start b 2).2]
    linarith [hb.1]
  have ev : ∀ᶠ u in 𝓝[>] (0:ℝ),
      L * (gap b u 2 - gap b u 0) < flux b u 0 - flux b u 2 :=
    (lo.continuousAt.eventually_lt hi.continuousAt atZero).filter_mono nhdsWithin_le_nhds
  obtain ⟨u,hu,e⟩ := ((show ∀ᶠ u in 𝓝[>] (0:ℝ), u ∈ Ioc 0 T from
    Ioc_mem_nhdsGT hT).and ev).exists
  exact ⟨u,hu,strictGap hb hu.1,e⟩

lemma obstruction (hT : 0 < T) (L : ℝ) :
    ¬Charge.Traces (gap b) (flux b) T 2 L := by
  obtain ⟨u,hu,inc,lt⟩ := violation hb hT L
  intro cert
  exact lt.not_ge (cert.feedback u hu 0 (by constructor <;> norm_num) 2
    (by constructor <;> norm_num) (fun _ hz => inc.monotone hz.1)
    (fun _ hz => inc.monotone hz.2))

end TwoStream.Expansion
