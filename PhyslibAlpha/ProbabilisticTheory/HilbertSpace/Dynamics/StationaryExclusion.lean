/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.QutritRate
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.QutritHierarchy

/-!
# Qutrit exclusion from the stationary reset floor

Bound the total by six affine expressions, one per product case.
The comparison with the strict irrational floor uses rational arithmetic.
-/

@[expose] public section
open Finset Real
namespace QuantumRelaxation.Grid
open UniformReset
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {e : OrthonormalBasis (Fin 3) ℂ H}
local notation "Q" => (fun _ : Fin 3 => (1:ℝ)/3)

lemma stationary_mass (x : Trial e Q) :
    3 + sqrt 8 < ∑ k : Fin 3 × Fin 3, cost x k := by
  have hu : (0:ℝ) < 1/3 := by norm_num
  have hn : ∑ _i : Fin 3, (1:ℝ)/3 = 1 := by norm_num
  have h := reset_floor e hu hn (by simp) (c := sqrt 8/3) (by positivity)
    (by rw [div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 8)]; norm_num)
  have hr := reset_network hu (fun _ : Fin 3 => le_rfl) hn
  have ht := h.trans_le (score_bound hr.positive hr.rates x)
  rw [score_sum] at ht
  change 1+sqrt 8/3 < ∑ k : Fin 3 × Fin 3, 1/3 * cost x k at ht
  rw [← mul_sum] at ht
  linarith only [ht]

noncomputable def totalSix (y : Fin 6 → ℝ) :=
  y 0+y 1+y 2+2*(y 3+y 4+y 5)

lemma stationary_six (x : Trial e Q) : 3 + sqrt 8 < totalSix (six x) := by
  have hm := stationary_mass x
  rw [Fintype.sum_prod_type] at hm
  norm_num [Fin.sum_univ_succ] at hm
  norm_num [totalSix,six,edgeSix]
  linarith only [hm,cost_symmetric x 1 0,cost_symmetric x 2 0,cost_symmetric x 2 1]

def ceilingSix (b : Fin 6 → ℚ) : ℚ :=
  b 0+b 1+b 2+
    max (b 0+b 1+2*(b 4+b 5))
    (max (b 1+b 2+2*(b 3+b 5))
    (max (b 0+b 2+2*(b 3+b 4))
    (max (4*b 5+2*b 1)
    (max (4*b 4+2*b 0) (4*b 3+2*b 2)))))

set_option maxHeartbeats 1200000 in
lemma product_ceiling {y : Fin 6 → ℝ} {b : Fin 6 → ℚ}
    (hy : y ≤ fun i => (b i : ℝ)) (hm : models productRules y) :
    totalSix y ≤ ceilingSix b := by
  obtain ⟨a,d,c,f,h1,h2,h3⟩ := (productRule_iff y).mp
    (hm productRule (by simp [productRules]))
  have h := product_obstruction a d c f
  rw [← h1,← h2,← h3] at h
  have h0 := hy 0
  have hu := hy 1
  have hv := hy 2
  have hw := hy 3
  have hr := hy 4
  have hs := hy 5
  unfold totalSix ceilingSix
  push_cast
  rw [← sub_le_iff_le_add',le_max_iff,le_max_iff,le_max_iff,le_max_iff,le_max_iff]
  rcases h with h|h|h|h|h|h
  · left
    linarith only [h,h0,hu,hv,hr,hs]
  · right; left
    linarith only [h,h0,hu,hv,hw,hs]
  · right; right; left
    linarith only [h,h0,hu,hv,hw,hr]
  · right; right; right; left
    linarith only [h,h0,hu,hv,hs]
  · right; right; right; right; left
    linarith only [h,h0,hu,hv,hr]
  · right; right; right; right; right
    linarith only [h,h0,hu,hv,hw]

def rejectsSix (b : Fin 6 → ℚ) : Bool :=
  decide (ceilingSix b ≤ 3 ∨ (ceilingSix b - 3)^2 ≤ 8)

lemma rejectsSix_iff (b : Fin 6 → ℚ) :
    rejectsSix b = true ↔ (ceilingSix b : ℝ) ≤ 3 + sqrt 8 := by
  rw [rejectsSix,decide_eq_true_eq]
  have hs := sq_sqrt (by norm_num : (0:ℝ) ≤ 8)
  have hp := sqrt_nonneg (8:ℝ)
  constructor
  · rintro (h|h)
    · have hh : (ceilingSix b : ℝ) ≤ 3 := by exact_mod_cast h
      linarith
    have hh : ((ceilingSix b : ℝ)-3)^2 ≤ 8 := by exact_mod_cast h
    nlinarith
  intro h
  by_cases hb : ceilingSix b ≤ 3
  · exact Or.inl hb
  right
  have hh : (3:ℝ) < ceilingSix b := by exact_mod_cast lt_of_not_ge hb
  have he : ((ceilingSix b : ℝ)-3)^2 ≤ 8 := by nlinarith
  exact_mod_cast he

lemma rejectsSix_sound {b : Fin 6 → ℚ} (h : rejectsSix b = true)
    (x : Trial e Q) : ¬ six x ≤ fun i => (b i : ℝ) := by
  intro hx
  exact (stationary_six x).not_ge ((product_ceiling hx (six_models x)).trans
    ((rejectsSix_iff b).mp h))

lemma rejects_caps (D O : ℚ) :
    rejectsSix (caps D O) = true ↔ 4*(O:ℝ)+5*(D:ℝ) ≤ 3+sqrt 8 := by
  rw [rejectsSix_iff]
  have h : ceilingSix (caps D O) = 4*O+5*D := by
    norm_num [ceilingSix,caps]
    ring_nf
    simp
    ring
  rw [h]
  push_cast
  rfl

/-- Even the entire family of power majorants misses a common box. -/
lemma power_ceiling {b : ℝ} {m : ℕ} (hb : 1 < b) (hle : 3 ≤ b^m) :
    3*(1+1/((m:ℝ)*(b-1)+1)) ≤ 24/5 := by
  have hp := zero_lt_one.trans hb
  have hl := log_le_log (by norm_num : (0:ℝ) < 3) hle
  rw [log_pow] at hl
  have hu := hl.trans (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp)
    (Nat.cast_nonneg m))
  have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3⁻¹)
  rw [log_inv] at hh
  have ht : 2/3 ≤ (m:ℝ)*(b-1) := by linarith only [hu,hh]
  have hd : 0 < (m:ℝ)*(b-1)+1 := by linarith only [ht]
  have hx : 1/((m:ℝ)*(b-1)+1) ≤ 3/5 :=
    (div_le_iff₀ hd).mpr (by linarith only [ht])
  linarith only [hx]

lemma all_powers_miss :
    (∃ y ∈ Set.Icc 0 (fun i => (caps (8/15) (8/15) i : ℝ)),
      models tightRules y ∧ ∀ (b : ℝ) (m : ℕ), 1 < b → 3 ≤ b^m →
        3*(1+1/((m:ℝ)*(b-1)+1)) ≤ totalSix y) ∧
    rejectsSix (caps (8/15) (8/15)) = true := by
  constructor
  · refine ⟨fun _ => 8/15,⟨?_,?_⟩,?_,?_⟩
    · intro i
      norm_num
    · intro i
      fin_cases i <;> norm_num [caps]
    · rw [tight_models_iff,row_models_iff]
      refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
      intro p hp
      simp [productRules] at hp
      rcases hp with rfl|rfl
      · norm_num [massRule,sumP,twiceP,evalR]
      apply (productRule_iff _).mpr
      exact ⟨0,0,0,0,by norm_num,by norm_num,by norm_num⟩
    intro b m hb hle
    exact (power_ceiling hb hle).trans (by norm_num [totalSix])
  rw [rejectsSix_iff]
  norm_num [ceilingSix,caps]
  nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 8),sqrt_nonneg (8:ℝ)]

/-- Compare the six-case upper bound to three times the certified reset floor. -/
def rejectsSharp (b : Fin 6 → ℚ) : Bool :=
  decide (ceilingSix b ≤ 3 * 1.9616491473608920)

/-- Every physical trial defeats the total-cost cap of a rejected box. -/
lemma rejectsSharp_sound {b : Fin 6 → ℚ} (h : rejectsSharp b = true)
    (x : Trial e Q) : ¬ six x ≤ fun i => (b i : ℝ) := by
  intro hx
  rw [rejectsSharp,decide_eq_true_eq] at h
  have hc := (Rat.cast_le.mpr h :
    (ceilingSix b : ℝ) ≤ ((3 * 1.9616491473608920 : ℚ) : ℝ))
  norm_num at hc
  have hm := (product_ceiling hx (six_models x)).trans hc
  have hu : (0:ℝ) < 1/3 := by norm_num
  have hn : ∑ _i : Fin 3, (1:ℝ)/3 = 1 := by norm_num
  have hr := reset_network hu (fun _ : Fin 3 => le_rfl) hn
  have ht := (qutrit_rate e).1.trans_le (score_bound hr.positive hr.rates x)
  rw [score_sum] at ht
  change 1.9616491473608920 < ∑ k : Fin 3 × Fin 3, 1/3 * cost x k at ht
  rw [← mul_sum,Fintype.sum_prod_type] at ht
  norm_num [Fin.sum_univ_succ] at ht
  norm_num [totalSix,six,edgeSix] at hm
  linarith only [hm,ht,cost_symmetric x 1 0,cost_symmetric x 2 0,cost_symmetric x 2 1]

end QuantumRelaxation.Grid
