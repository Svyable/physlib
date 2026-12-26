/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.ProductRelaxation

/-!
# A spectral-weight constraint beyond product geometry

A pair of distinct columns uses at most unit mass in a row. Applying
this to the logarithmic kernel bounds the diagonal cost by the sum
of the other entries of its row, in every finite dimension.
-/

@[expose] public section
open Finset Real
namespace QuantumRelaxation.Grid
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section
variable {ι : Type*} [Fintype ι] {e : OrthonormalBasis ι ℂ H} {u : ℝ}
local notation "Q" => (fun _ : ι => u)

set_option maxHeartbeats 1200000 in
lemma diagonal_budget (hu : 0 < u) (x : Trial e Q) (i : ι) :
    2 * cost x (i,i) ≤ ∑ j, cost x (i,j) := by
  classical
  let w := weights e x.val
  let p := fun a => x.val.p a / u
  let K := fun a b => u * ((p a-p b)*(log (p a)-log (p b))) / 2 / relative e x.val Q
  have hp (a) : 0 < p a := div_pos (x.property.1 a) hu
  have hk (a b) : 0 ≤ K a b := by
    refine div_nonneg (div_nonneg (mul_nonneg hu.le ?_) (by norm_num)) x.property.2.le
    rcases le_total (p a) (p b) with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (sub_nonpos.mpr (log_le_log (hp a) h))
    exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (log_le_log (hp b) h))
  have hc (r s) : cost x (r,s) = ∑ a, ∑ b, w r a*w s b*K a b := by
    simp only [cost_kernel,Finset.sum_div]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    unfold K p w logRatio
    ring
  have hw (a) : ∑ j, w j a = 1 := cols e x.val a
  have hr : ∑ j, cost x (i,j) = ∑ a, ∑ b, w i a*K a b := by
    simp_rw [hc]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [← sum_mul,← mul_sum,hw,mul_one]
  have hs : ∑ j, cost x (i,j) = ∑ a, ∑ b, w i b*K a b := by
    simp_rw [cost_symmetric x i,hc]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [← sum_mul,← sum_mul,hw,one_mul]
  have ht : 4 * cost x (i,i) ≤ (∑ a, ∑ b, w i a*K a b) + ∑ a, ∑ b, w i b*K a b := by
    rw [hc]
    simp only [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    by_cases hab : a = b
    · subst b
      simp [K]
    have h : w i a + w i b ≤ 1 := by
      rw [← sum_pair hab,← rows e x.val i]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => weights_nonneg e x.val i j
    have hn : 0 ≤ w i a + w i b :=
      add_nonneg (weights_nonneg e x.val i a) (weights_nonneg e x.val i b)
    rw [← mul_assoc,← add_mul]
    apply mul_le_mul_of_nonneg_right _ (hk a b)
    nlinarith only [mul_le_mul_of_nonneg_left h hn,sq_nonneg (w i a-w i b)]
  rw [← hr,← hs] at ht
  linarith only [ht]

end

variable {e : OrthonormalBasis (Fin 3) ℂ H}
local notation "Q" => (fun _ : Fin 3 => (1:ℝ)/3)

open PosPoly

def rowRules : Rules (Fin 6) :=
  [(var 0, pairP 3 5), (var 1, pairP 3 4), (var 2, pairP 4 5)] ++ productRules

lemma row_models_iff (y : Fin 6 → ℝ) :
    models rowRules y ↔ y 0 ≤ y 3+y 5 ∧ y 1 ≤ y 3+y 4 ∧ y 2 ≤ y 4+y 5 ∧
      models productRules y := by
  simp [models,rowRules,pairP,evalR]

lemma physical_rows (x : Trial e Q) : models rowRules (six x) := by
  have h := diagonal_budget (by norm_num : (0:ℝ) < 1/3) x
  have a := h 0
  have b := h 1
  have c := h 2
  norm_num [Fin.sum_univ_succ] at a b c
  rw [row_models_iff]
  refine ⟨?_,?_,?_,six_models x⟩ <;> norm_num [six,edgeSix] <;>
    linarith only [a,b,c,cost_symmetric x 1 0,cost_symmetric x 2 0,cost_symmetric x 2 1]

lemma row_sound {b : Fin 6 → ℚ} {n : ℕ} (h : excluded rowRules b n = true)
    (x : Trial e Q) : ¬ six x ≤ fun i => (b i : ℝ) :=
  fun hx => subdivision_iff.mp ⟨n,h⟩ ⟨six x,⟨six_nonneg x,hx⟩,physical_rows x⟩

/-- Allow a single large diagonal. All other entries share a cap. -/
def spike (t : ℚ) : Fin 6 → ℚ := ![6,t,t,t,t,t]

lemma spike_survives {t : ℚ} (ht : 0 ≤ t) :
    ¬ ∃ n, excluded productRules (spike t) n = true := by
  intro h
  apply subdivision_iff.mp h
  refine ⟨![6,0,0,0,0,0],⟨?_,?_⟩,?_⟩
  · intro i
    fin_cases i <;> norm_num
  · have hr : (0:ℝ) ≤ t := by exact_mod_cast ht
    intro i
    fin_cases i <;> norm_num [spike,hr]
  intro p hp
  simp [productRules] at hp
  rcases hp with rfl|rfl
  · norm_num [massRule,sumP,twiceP,evalR]
  apply (productRule_iff _).mpr
  exact ⟨1,0,-6,0,by norm_num,by norm_num,by norm_num⟩

lemma spike_budget {t : ℚ} {y : Fin 6 → ℝ} (hy : y ≤ fun i => (spike t i : ℝ))
    (h : y 0 ≤ y 3+y 5) :
    y 0+y 1+y 2+(2*y 3+2*y 4+2*y 5) ≤ 10*(t : ℝ) := by
  have a := hy 1
  have b := hy 2
  have c := hy 3
  have d := hy 4
  have f := hy 5
  norm_num [spike] at a b c d f
  linarith only [a,b,c,d,f,h]

lemma spike_threshold (t : ℚ) :
    (∃ n, excluded rowRules (spike t) n = true) ↔ t < 21/50 := by
  rw [subdivision_iff]
  constructor
  · intro h
    by_contra! ht
    have hr := (Rat.cast_le.mpr ht : ((21/50 : ℚ) : ℝ) ≤ t)
    push_cast at hr
    apply h
    refine ⟨![42/50,21/50,21/50,21/50,21/50,21/50],⟨?_,?_⟩,?_⟩
    · intro i
      fin_cases i <;> norm_num
    · intro i
      fin_cases i <;> norm_num [spike] <;> linarith only [hr]
    rw [row_models_iff]
    refine ⟨by norm_num,by norm_num,by norm_num,?_⟩
    intro p hp
    simp [productRules] at hp
    rcases hp with rfl|rfl
    · norm_num [massRule,sumP,twiceP,evalR]
    apply (productRule_iff _).mpr
    exact ⟨1,0,-21/50,0,by norm_num,by norm_num,by norm_num⟩
  rintro ht ⟨y,hy,hm⟩
  obtain ⟨h,_,_,hp⟩ := (row_models_iff y).mp hm
  have hc := hp massRule (by simp [productRules])
  norm_num [massRule,sumP,twiceP,evalR] at hc
  have hr := (Rat.cast_lt.mpr ht : (t : ℝ) < ((21/50 : ℚ) : ℝ))
  push_cast at hr
  linarith only [spike_budget hy.2 h,hc,hr]

open UniformReset

/-- A rational power majorant of three gives a mass floor without
evaluating a logarithm in the certificate. -/
lemma powered_mass (x : Trial e Q) {b : ℝ} {m : ℕ}
    (hb : 1 < b) (hm : 0 < m) (hle : 3 ≤ b^m) :
    3*(1+1/((m:ℝ)*(b-1)+1)) ≤ ∑ k : Fin 3 × Fin 3, cost x k := by
  have hu : (0:ℝ) < 1/3 := by norm_num
  have hn : ∑ _i : Fin 3, (1:ℝ)/3 = 1 := by norm_num
  have ht : 0 < (m:ℝ)*(b-1) := mul_pos (by exact_mod_cast hm) (sub_pos.mpr hb)
  have hc (i) : log (x.val.p i / (1/3)) ≤ (m:ℝ)*(b-1) := by
    have hx := eigen_le x.val i
    have hp := x.property.1 i
    have h := log_le_log (show 0 < x.val.p i / (1/3) by positivity)
      (show x.val.p i / (1/3) ≤ b^m by linarith only [hx,hle])
    rw [log_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (zero_lt_one.trans hb)) (Nat.cast_nonneg _))
  have h : 1+1/((m:ℝ)*(b-1)+1) ≤ score (refresh Q) x := by
    rw [score,le_div_iff₀ x.property.2]
    obtain ⟨hd,hi⟩ := spectral e hu hn x.val x.property.1
    rw [hd,hi]
    linarith only [local_bound hu hn _ x.property.1 x.val.norm ht hc]
  rw [score_sum] at h
  change 1+1/((m:ℝ)*(b-1)+1) ≤ ∑ k : Fin 3 × Fin 3, 1/3 * cost x k at h
  rw [← mul_sum] at h
  linarith only [h]

lemma improved_mass (x : Trial e Q) :
    30/7 ≤ ∑ k : Fin 3 × Fin 3, cost x k := by
  have h := powered_mass x (b := 4/3) (m := 4) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  exact h

lemma physical_spike (x : Trial e Q) {t : ℚ}
    (hx : six x ≤ fun i => (spike t i : ℝ)) : 3/7 ≤ t := by
  have hb := spike_budget hx ((row_models_iff _).mp (physical_rows x)).1
  have hm := improved_mass x
  rw [Fintype.sum_prod_type] at hm
  norm_num [Fin.sum_univ_succ] at hm
  norm_num [six,edgeSix] at hb
  have hr : (3:ℝ)/7 ≤ t := by
    linarith only [hb,hm,cost_symmetric x 1 0,cost_symmetric x 2 0,cost_symmetric x 2 1]
  have hh : ((3/7 : ℚ) : ℝ) ≤ t := by push_cast; exact hr
  exact Rat.cast_le.mp hh

/-- The row relaxation is still incomplete, even for a closed box with slack. -/
lemma row_incomplete (g : OrthonormalBasis (Fin 3) ℂ H) :
    (¬ ∃ n, excluded rowRules (spike (17/40)) n = true) ∧
    ¬ ∃ x : Trial g Q, six x ≤ fun i => (spike (17/40) i : ℝ) := by
  constructor
  · rw [spike_threshold]
    norm_num
  rintro ⟨x,hx⟩
  have h := physical_spike x hx
  norm_num at h

end QuantumRelaxation.Grid
