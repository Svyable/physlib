/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.ResetSearch

/-!
# Rate bounds from spectral brackets
The stationarity equation encloses the rate by two rational quotients.

## i. Overview
Use the monotonicity of the odds and bound every positive factor separately.

## ii. Key results
* `odds_rate` identifies the value at contact.
* `enclose_sound` transfers a spectral interval into a rate interval.

## iii. Table of contents
* A. Odds identity
* B. Interval arithmetic

## iv. References
Uses the rational log bounds from ResetLog.
-/

@[expose] public section
open Real Filter Topology
namespace QuantumRelaxation.UniformReset

/-! ## A. Odds identity -/

/-- Ratio of the large and small eigenvalues. -/
def ratioQ (u a : ℚ) := a*(1-u)/(u*(1-a))

/-- Real version used in the stationarity equation. -/
noncomputable def ratioR (u a : ℝ) := a*(1-u)/(u*(1-a))

lemma ratio_cast (u a : ℚ) : (ratioQ u a : ℝ) = ratioR u a := by
  simp [ratioQ,ratioR]

lemma ratio_one {u x : ℝ} (hu : 0 < u) (hx : u < x) (hx' : x < 1) :
    1 < ratioR u x :=
  (one_lt_div (mul_pos hu (sub_pos.mpr hx'))).mpr (by linarith)

lemma ratio_mono {u x y : ℝ} (hu : 0 < u) (hx : u < x) (hy : x ≤ y) (hz : y < 1) :
    ratioR u x ≤ ratioR u y := by
  have hp := hu.trans hx
  have hv := sub_pos.mpr (hx.trans_le hy |>.trans hz)
  have hw := sub_pos.mpr hz
  have hq := hp.trans_le hy
  unfold ratioR
  gcongr

lemma odds_rate {u t x : ℝ} (hu : 0 < u) (h : Contact u t x) :
    1 + (x-u)/(x*(1-x)*log (ratioR u x)) = t := by
  obtain ⟨_,hx,hx',_,hm⟩ := h
  have hp := hu.trans hx
  have hv := sub_pos.mpr (hx.trans hx')
  have hw := sub_pos.mpr hx'
  have hl := log_pos (ratio_one hu hx hx')
  have he : log (ratioR u x) = log (x/u) - log ((1-x)/(1-u)) := by
    rw [ratioR,log_div (mul_pos hp hv).ne' (mul_pos hu hw).ne',
      log_mul hp.ne' hv.ne',log_mul hu.ne' hw.ne',log_div hp.ne' hu.ne',log_div hw.ne' hv.ne']
    ring
  have hi : (1-u)/(1-x)-u/x = (x-u)/(x*(1-x)) := by field_simp; ring
  have hk : (x-u)/(x*(1-x)) = (t-1)*log (ratioR u x) := by
    rw [← hi,he]
    unfold marginal slope at hm
    linarith only [hm]
  rw [← div_div,hk,mul_div_cancel_right₀ _ hl.ne']
  ring

/-! ## B. Interval arithmetic -/

variable {u : ℚ} {t x : ℝ}

/-- Positivity conditions needed for division in the upper bound. -/
def ready (u a b : ℚ) (n : ℕ) : Bool :=
  decide (u < a ∧ b < 1 ∧ 0 < logLo (ratioQ u a) n)

/-- The two quotients at precision n. Require `ready` before using them. -/
def enclose (u a b : ℚ) (n : ℕ) : ℚ × ℚ :=
  (1+(a-u)/(b*(1-a)*logHi (ratioQ u b) n),
   1+(b-u)/(a*(1-b)*logLo (ratioQ u a) n))

lemma enclose_sound (hu : 0 < u) (h : Contact u t x) {a b : ℚ}
    (ha : (a:ℝ) ≤ x) (hb : x ≤ (b:ℝ)) {n : ℕ} (hr : ready u a b n = true) :
    ((enclose u a b n).1 : ℝ) ≤ t ∧ t ≤ ((enclose u a b n).2 : ℝ) := by
  rw [ready,decide_eq_true_eq] at hr
  obtain ⟨hl,hv,hw⟩ := hr
  have hp : (0:ℝ) < u := by exact_mod_cast hu
  have h₁ : (u:ℝ) < a := by exact_mod_cast hl
  have h₂ : (b:ℝ) < 1 := by exact_mod_cast hv
  have h₃ : (0:ℝ) < logLo (ratioQ u a) n := by exact_mod_cast hw
  have h₄ := hp.trans h₁
  have h₅ := sub_pos.mpr h₂
  have h₆ := h₁.trans_le ha
  have h₇ := hb.trans_lt h₂
  have hlo : 1 ≤ ratioQ u a := by
    unfold ratioQ
    exact (one_lt_div (mul_pos hu (sub_pos.mpr (show a < 1 by exact_mod_cast ha.trans_lt h₇)))).mpr
      (by linarith) |>.le
  have hhi : 1 ≤ ratioQ u b :=
    ((one_lt_div (mul_pos hu (sub_pos.mpr hv))).mpr (by
      have : u < b := by exact_mod_cast h₆.trans_le hb
      linarith)).le
  have hla := (log_bounds hlo n).2.1
  have hlb := (log_bounds hhi n).2.2
  rw [ratio_cast] at hla hlb
  have hgr := hla.trans (log_le_log (zero_lt_one.trans (ratio_one hp h₁ (ha.trans_lt h₇)))
    (ratio_mono hp h₁ ha h₇))
  have hgs := (log_le_log (zero_lt_one.trans (ratio_one hp h₆ h₇))
    (ratio_mono hp h₆ hb h₂)).trans hlb
  have hx := hp.trans h₆
  have hy := sub_pos.mpr h₇
  have hz := h₃.trans_le hgr
  have hb' := hx.trans_le hb
  have ha' := sub_pos.mpr (ha.trans_lt h₇)
  have hbu := sub_pos.mpr (h₆.trans_le hb)
  rw [← odds_rate hp h]
  dsimp only [enclose]
  push_cast
  constructor
  · gcongr
  · gcongr

end QuantumRelaxation.UniformReset
