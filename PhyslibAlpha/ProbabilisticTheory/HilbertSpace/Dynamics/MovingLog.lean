/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.ResetOdds

/-!
# Logarithms on shrinking reset windows
Both rational bounds converge along moving arguments.

## i. Overview
A fixed geometric series dominates all sufficiently late tails. This
permits simultaneous increases of truncation depth and search depth.

## ii. Key results
* `moving_log` treats converging sequences of rational ratios.
* `window_limits` proves that the rational endpoints have a common limit.

## iii. Table of contents
* A. Geometric domination
* B. Spectral endpoints

## iv. References
Uses ResetLog and the contraction theorem in ResetSearch.
-/

@[expose] public section
open Real Filter Topology
namespace QuantumRelaxation.UniformReset

/-! ## A. Geometric domination -/

lemma moving_power {f : ℕ → ℝ} {z : ℝ} (hz : 0 < z) (hz' : z < 1)
    (h : Tendsto f atTop (𝓝 z)) :
    Tendsto (fun n => f n ^ (2*n+1)) atTop (𝓝 0) := by
  obtain ⟨r,hr,hr'⟩ := exists_between hz'
  have ht : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2*n+1; omega) tendsto_id
  have hu := (tendsto_pow_atTop_nhds_zero_of_lt_one (hz.trans hr).le hr').comp ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [h.eventually (lt_mem_nhds hz)] with n hn
    exact pow_nonneg (le_of_lt hn) _
  filter_upwards [h.eventually (lt_mem_nhds hz),h.eventually (gt_mem_nhds hr)] with n hn hk
  exact pow_le_pow_left₀ (le_of_lt hn) (le_of_lt hk) _

lemma moving_log {q : ℕ → ℚ} {r : ℝ} (hr : 1 < r)
    (h : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 r)) :
    Tendsto (fun n => (logLo (q n) n : ℝ)) atTop (𝓝 (log r)) ∧
    Tendsto (fun n => (logHi (q n) n : ℝ)) atTop (𝓝 (log r)) := by
  have hp : 0 < r+1 := by linarith
  let z := (r-1)/(r+1)
  have hz : 0 < z := div_pos (sub_pos.mpr hr) hp
  have hz' : z < 1 := (div_lt_one hp).mpr (by linarith)
  have hv : Tendsto (fun n => (cayley (q n) : ℝ)) atTop (𝓝 z) := by
    simpa [cayley,z,Pi.div_def] using (h.sub_const 1).div (h.add_const 1) hp.ne'
  have hd : 0 < 1-z^2 := by nlinarith
  have he : Tendsto (fun n => (logHi (q n) n : ℝ) - logLo (q n) n) atTop (𝓝 0) := by
    have ht := ((moving_power hz hz' hv).const_mul (2:ℝ)).div
      ((hv.pow 2).const_sub 1) hd.ne'
    simpa [logHi,Pi.div_def] using ht
  have hl := h.log (zero_lt_one.trans hr).ne'
  have hs := hl.sub he
  rw [sub_zero] at hs
  have ha : Tendsto (fun n => (logLo (q n) n : ℝ)) atTop (𝓝 (log r)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hs hl
    · filter_upwards [h.eventually (lt_mem_nhds hr)] with n hn
      have hq : 1 ≤ q n := by exact_mod_cast (le_of_lt (show (1:ℝ) < q n from hn))
      linarith only [(log_bounds hq n).2.2]
    filter_upwards [h.eventually (lt_mem_nhds hr)] with n hn
    have hq : 1 ≤ q n := by exact_mod_cast (le_of_lt (show (1:ℝ) < q n from hn))
    exact (log_bounds hq n).2.1
  exact ⟨ha,by simpa using he.add ha⟩

/-! ## B. Spectral endpoints -/

variable {u : ℚ} {t x : ℝ}

lemma window_limits (hu : Searchable u) (h : Contact u t x) :
    Tendsto (fun n => ((locate hu n).lo : ℝ)) atTop (𝓝 x) ∧
    Tendsto (fun n => ((locate hu n).hi : ℝ)) atTop (𝓝 x) := by
  have hw := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2/3)
    (by norm_num)).const_mul (1-(u:ℝ))
  rw [mul_zero] at hw
  have hd : Tendsto (fun n => ((locate hu n).hi:ℝ) - (locate hu n).lo) atTop (𝓝 0) := by
    apply hw.congr
    intro n
    have he := congrArg (fun z : ℚ => (z:ℝ)) (locate_spec hu h n).2
    push_cast at he
    exact he.symm
  have hl := (tendsto_const_nhds (x := x)).sub hd
  rw [sub_zero] at hl
  have ha : Tendsto (fun n => ((locate hu n).lo : ℝ)) atTop (𝓝 x) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    · intro n
      dsimp
      linarith only [(locate_spec hu h n).1.2]
    exact fun n => (locate_spec hu h n).1.1
  exact ⟨ha,by simpa using hd.add ha⟩

end QuantumRelaxation.UniformReset
