/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module


public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.CoupledStability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Stable plasma operation in a temperature window

Two endpoint comparisons locate a unique stable run under explicit slope bounds.

## i. Overview

Fix an interval of positive temperatures and bound the secants of the fuel
reactivity there. Rationalizing the radiation law gives two explicit bounds on
the cooling slope. The return slope accounts for recirculation, saturation
and heater efficiency. A window wholly above the space-charge threshold
has no incremental direct return.

When the lower cooling slope exceeds the return bound and the time step
resolves the upper cooling slope, the balance residual increases strictly.
A sign change gives a unique interior equilibrium, with stability under both
temperature and power perturbations. The sign test is exact under the stated
hypotheses. The slope and time step restrictions are sufficient conditions.

## ii. Key results

- `cooling_band` propagates a reactivity band through the heat balance.
- `return_bound` controls the converter across both clipping thresholds.
- `burn_window_iff` tests for a unique stable operating temperature.

## iii. Table of contents

- A. Net cooling
- B. Electrical feedback
- C. Equilibrium and stability
- D. Plasma and plant

## iv. References

* The uniform reaction and radiation model is documented in `PlasmaResponse`.
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.DirectConverter

open Set

variable {l u x y m M a b S L : ℝ}

/-!

## A. Net cooling

-/

/-- The secant formula also supplies a valid coefficient at coincident temperatures. -/
lemma radiation_band (hl : 0 < l) (u : ℝ) :
    SlopeBand Real.sqrt l u (1 / (2 * Real.sqrt u)) (1 / (2 * Real.sqrt l)) := by
  intro x hx y hy
  have hp : 0 < 2 * Real.sqrt l := mul_pos zero_lt_two (Real.sqrt_pos.mpr hl)
  have h₁ : 2 * Real.sqrt l ≤ Real.sqrt x + Real.sqrt y := by
    linarith [Real.sqrt_le_sqrt hx.1, Real.sqrt_le_sqrt hy.1]
  have h₂ : Real.sqrt x + Real.sqrt y ≤ 2 * Real.sqrt u := by
    linarith [Real.sqrt_le_sqrt hx.2, Real.sqrt_le_sqrt hy.2]
  refine ⟨_, ⟨one_div_le_one_div_of_le (hp.trans_le h₁) h₂,
    one_div_le_one_div_of_le hp h₁⟩, ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff (hp.trans_le h₁).ne']
  linarith [Real.sq_sqrt (hl.le.trans hx.1), Real.sq_sqrt (hl.le.trans hy.1)]

/-- Bound for cooling slope using a radiation endpoint and a reactivity slope. -/
def coolingSlope (B : Burn) (G T d : ℝ) : ℝ :=
  B.capacity / B.confinement + G + B.radiation * (1 / (2 * Real.sqrt T)) - B.fuel * d

variable (B : Burn)

lemma cooling_band (G : ℝ) (hl : 0 < l) (hr : 0 ≤ B.radiation) (hf : 0 ≤ B.fuel)
    (hd : SlopeBand B.reactivity l u m M) :
    SlopeBand (cooling B G) l u (coolingSlope B G u M) (coolingSlope B G l m) := by
  intro x hx y hy
  obtain ⟨d, ⟨d₁, d₂⟩, he⟩ := hd x hx y hy
  obtain ⟨r, ⟨r₁, r₂⟩, hs⟩ := radiation_band hl u x hx y hy
  refine ⟨B.capacity / B.confinement + G + B.radiation * r - B.fuel * d,
    ⟨sub_le_sub (add_le_add_right (mul_le_mul_of_nonneg_left r₁ hr) _)
      (mul_le_mul_of_nonneg_left d₂ hf),
    sub_le_sub (add_le_add_right (mul_le_mul_of_nonneg_left r₂ hr) _)
      (mul_le_mul_of_nonneg_left d₁ hf)⟩, ?_⟩
  rw [cooling, cooling, sub_eq_iff_eq_add.mp he, sub_eq_iff_eq_add.mp hs]
  ring

/-!

## B. Electrical feedback

-/

/-- Bound on additional electrical power per unit temperature. -/
def returnSlope (a b S l : ℝ) : ℝ := if S ≤ l then a else a + b

lemma return_bound (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : l ≤ x) (hy : l ≤ y) (S L : ℝ) :
    |heaterStep a b S L x - heaterStep a b S L y| ≤ returnSlope a b S l * |x - y| := by
  rw [heaterStep, heaterStep, max_comm 0, max_comm 0]
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [sub_sub_sub_cancel_right, returnSlope]
  split
  next h =>
    rw [min_eq_right (h.trans hx), min_eq_right (h.trans hy), add_sub_add_right_eq_sub,
      ← mul_sub, abs_mul, abs_of_nonneg ha]
  next =>
    have hmin : |min x S - min y S| ≤ |x - y| := by
      simpa using abs_min_sub_min_le_max x S y S
    rw [add_sub_add_comm, ← mul_sub, ← mul_sub, add_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hmin hb)

/-!

## C. Equilibrium and stability

-/

variable {D F : ℝ → ℝ} {h : ℝ}

lemma residual_increases (hd : SlopeBand D l u m M)
    (hf : ∀ x ∈ Icc l u, ∀ y ∈ Icc l u, |F x - F y| ≤ a * |x - y|) (ham : a < m) :
    StrictMonoOn (fun T => D T - F T) (Icc l u) := by
  intro x hx y hy hxy
  obtain ⟨d, hdm, he⟩ := hd y hy x hx
  have hp := mul_lt_mul_of_pos_right (ham.trans_le hdm.1) (sub_pos.mpr hxy)
  have hr := (le_abs_self _).trans (hf y hy x hx)
  rw [abs_of_pos (sub_pos.mpr hxy)] at hr
  dsimp
  linarith

/-- Exact endpoint criterion under an incremental gain margin. Uniqueness ranges
over all fixed points in the closed interval, including any that might be unstable. -/
lemma thermal_window_iff (hlu : l < u) (hc : ContinuousOn (fun T => D T - F T) (Icc l u))
    (hd : SlopeBand D l u m M)
    (hf : ∀ x ∈ Icc l u, ∀ y ∈ Icc l u, |F x - F y| ≤ a * |x - y|)
    (ha : 0 ≤ a) (ham : a < m) (hh : 0 < h) (hs : h * M ≤ 1) :
    (∃ T ∈ Ioo l u, CoupledStable (thermalStep D F h) (T, F T) ∧
      ∀ x ∈ Icc l u, ∀ P, thermalStep D F h (x, P) = (x, P) → (x, P) = (T, F T)) ↔
      D l < F l ∧ F u < D u := by
  have hmono := residual_increases hd hf ham
  constructor
  · rintro ⟨T, ht, hst, _⟩
    have he := ((thermal_fixed_iff _ _ hh _ _).mp hst.1).1
    have h₁ := hmono (left_mem_Icc.mpr hlu.le) (Ioo_subset_Icc_self ht) ht.1
    have h₂ := hmono (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr hlu.le) ht.2
    dsimp at h₁ h₂
    constructor <;> linarith
  · rintro ⟨hl, hu⟩
    obtain ⟨T, ht, he⟩ := intermediate_value_Icc hlu.le hc
      (show (0 : ℝ) ∈ Icc (D l - F l) (D u - F u) from
        ⟨(sub_neg.mpr hl).le, (sub_pos.mpr hu).le⟩)
    have hbal := sub_eq_zero.mp he
    have hi : T ∈ Ioo l u := ⟨ht.1.lt_of_ne (by rintro rfl; exact hl.ne hbal),
      ht.2.lt_of_ne (by rintro rfl; exact hu.ne hbal.symm)⟩
    have hb := fun x hx => hf x hx T ht
    refine ⟨T, hi, thermal_stable hd hb hi hbal rfl ha ham hh hs, ?_⟩
    intro x hx P hfix
    obtain ⟨h₁, h₂⟩ := (thermal_fixed_iff _ _ hh _ _).mp hfix
    have hxt := thermal_unique hd hb ham ht hbal hx (h₁.trans h₂.symm)
    rw [hxt] at h₂ ⊢
    rw [h₂]

/-!

## D. Plasma and plant

-/

lemma heaterStep_continuous (a b S L : ℝ) : Continuous (heaterStep a b S L) :=
  continuous_const.max (((continuous_const.mul continuous_id).add
    (continuous_const.mul (continuous_id.min continuous_const))).sub continuous_const)

/-- A positive electrical return at the cold end stays positive for hotter plasma. -/
lemma heaterStep_pos (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : l ≤ x)
    (hp : 0 < heaterStep a b S L l) : 0 < heaterStep a b S L x :=
  hp.trans_le (max_le_max le_rfl (sub_le_sub (add_le_add
    (mul_le_mul_of_nonneg_left hx ha)
    (mul_le_mul_of_nonneg_left (min_le_min hx (le_refl S)) hb)) le_rfl))

variable {ι : Type*} [Fintype ι] (U I : ι → ℝ) (A : Plant) (k : ℕ)
  (s : Finset ℝ) (J E dt : ℝ)

/-- Under a cooling margin, endpoint comparisons decide whether the actual plant
has a positive, locally asymptotically stable equilibrium in the open window.
The last clause excludes every other fixed point in the closed window. -/
lemma burn_window_iff (hl : 0 < l) (hlu : l < u) (hc : 0 < B.capacity)
    (hd : 0 < dt) (he : 0 < B.efficiency) (hr : 0 ≤ B.radiation) (hf : 0 ≤ B.fuel)
    (hρ : ContinuousOn B.reactivity (Icc l u)) (hb : SlopeBand B.reactivity l u m M)
    (ha : 0 ≤ A.heat * sourceGain U I) (hg : 0 ≤ margin A * strictPower U I s)
    (hp : 0 < heaterCycle U I A k s J E l)
    (hgap : B.efficiency * returnSlope (A.heat * sourceGain U I)
      (margin A * strictPower U I s) (saturationDrive I J) l < coolingSlope B (sourceGain U I) u M)
    (hstep : dt / B.capacity * coolingSlope B (sourceGain U I) l m ≤ 1) :
    (∃ T ∈ Ioo l u, ∃ P : ℝ, 0 < P ∧ CoupledStable (plasmaCycle B U I A k s J E dt) (T, P) ∧
      ∀ x ∈ Icc l u, ∀ Q, plasmaCycle B U I A k s J E dt (x, Q) = (x, Q) → (x, Q) = (T, P)) ↔
      cooling B (sourceGain U I) l < B.efficiency * heaterCycle U I A k s J E l ∧
      B.efficiency * heaterCycle U I A k s J E u < cooling B (sourceGain U I) u := by
  rw [heaterCycle_eq] at hp
  rw [plasmaCycle_eq B U I A k s J E dt hc, heaterCycle_eq]
  let a := A.heat * sourceGain U I
  let b := margin A * strictPower U I s
  let S := saturationDrive I J
  let F := fun t => B.efficiency * heaterStep a b S (demand A k E) t
  have hF : Continuous F := continuous_const.mul (heaterStep_continuous _ _ _ _)
  have hD : ContinuousOn (cooling B (sourceGain U I)) (Icc l u) :=
    ((continuousOn_id.const_mul _).add (continuousOn_id.sqrt.const_mul _)).sub
      (hρ.const_mul _)
  have hbound (x : ℝ) (hx : x ∈ Icc l u) (y : ℝ) (hy : y ∈ Icc l u) :
      |F x - F y| ≤ B.efficiency * returnSlope a b S l * |x - y| := by
    dsimp only [F]
    rw [← mul_sub, abs_mul, abs_of_pos he, mul_assoc]
    exact mul_le_mul_of_nonneg_left (return_bound ha hg hx.1 hy.1 _ _) he.le
  have h₀ : 0 ≤ returnSlope a b S l := by
    unfold returnSlope
    split
    · exact ha
    · exact add_nonneg ha hg
  have hh := div_pos hd hc
  rw [← thermal_window_iff hlu (hD.sub hF.continuousOn)
    (cooling_band B _ hl hr hf hb) hbound (mul_nonneg he.le h₀) hgap hh hstep]
  constructor
  · rintro ⟨T, ht, P, _, hs, hu⟩
    have heq := ((thermal_fixed_iff _ _ hh _ _).mp hs.1).2
    subst P
    exact ⟨T, ht, hs, hu⟩
  · rintro ⟨T, ht, hs, hu⟩
    exact ⟨T, ht, F T, mul_pos he (heaterStep_pos ha hg ht.1.le hp), hs, hu⟩

end ClassicalMechanics.DirectConverter
