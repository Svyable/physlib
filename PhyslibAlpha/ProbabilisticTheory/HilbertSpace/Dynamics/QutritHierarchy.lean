/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.WeightExclusion

/-!
# Qutrit certificates with a sharp two-cap threshold

Strengthening the mass rule gives a strict gap on the earlier box
invisible to linear separation. For nonnegative diagonal cap D at
most the exchange cap O we compute exactly when subdivision will
succeed. The matching witness is a relaxation point.
-/

@[expose] public section
namespace QuantumRelaxation.Grid
open PosPoly

def tightMass : P6 × P6 :=
  (num 30, PosPoly.times (num 7) (plus (sumP (var 0) (var 1) (var 2))
    (sumP (twiceP 3) (twiceP 4) (twiceP 5))))

def tightRules := tightMass :: rowRules

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {e : OrthonormalBasis (Fin 3) ℂ H}
local notation "Q" => (fun _ : Fin 3 => (1:ℝ)/3)

lemma tight_models_iff (y : Fin 6 → ℝ) :
    models tightRules y ↔
      30 ≤ 7*(y 0+y 1+y 2+(2*y 3+2*y 4+2*y 5)) ∧ models rowRules y := by
  simp [models,tightRules,tightMass,sumP,twiceP,evalR]

lemma physical_tight (x : Trial e Q) : models tightRules (six x) := by
  rw [tight_models_iff]
  refine ⟨?_,physical_rows x⟩
  have hm := improved_mass x
  rw [Fintype.sum_prod_type] at hm
  norm_num [Fin.sum_univ_succ] at hm
  norm_num [six,edgeSix]
  linarith only [hm,cost_symmetric x 1 0,cost_symmetric x 2 0,cost_symmetric x 2 1]

lemma tight_sound {b : Fin 6 → ℚ} {n : ℕ} (h : excluded tightRules b n = true)
    (x : Trial e Q) : ¬ six x ≤ fun i => (b i : ℝ) :=
  fun hx => subdivision_iff.mp ⟨n,h⟩ ⟨six x,⟨six_nonneg x,hx⟩,physical_tight x⟩

lemma tight_spike {t : ℚ} (ht : t < 3/7) :
    ∃ n, excluded tightRules (spike t) n = true := by
  rw [subdivision_iff]
  rintro ⟨y,hy,hm⟩
  obtain ⟨ha,hb⟩ := (tight_models_iff y).mp hm
  have hc := spike_budget hy.2 ((row_models_iff y).mp hb).1
  have hr := (Rat.cast_lt.mpr ht : (t : ℝ) < ((3/7 : ℚ) : ℝ))
  push_cast at hr
  linarith only [hr,ha,hc]

def caps (D O : ℚ) : Fin 6 → ℚ := ![D,D,D,O,O,O]

set_option maxHeartbeats 1200000 in
lemma caps_exact {D O : ℚ} (hd : 0 ≤ D) (ho : D ≤ O) :
    (∃ n, excluded tightRules (caps D O) n = true) ↔ 4*O+5*D < 30/7 := by
  rw [subdivision_iff]
  constructor
  · intro h
    by_contra! ht
    have hr := (Rat.cast_le.mpr ht : ((30/7 : ℚ) : ℝ) ≤ ((4*O+5*D : ℚ) : ℝ))
    push_cast at hr
    have hd' : (0:ℝ) ≤ D := by exact_mod_cast hd
    have ho' : (D : ℝ) ≤ O := Rat.cast_le.mpr ho
    apply h
    refine ⟨![(D:ℝ),D,D,D,O,O],⟨?_,?_⟩,?_⟩
    · intro i
      fin_cases i <;> norm_num <;> linarith only [hd,ho,hd',ho']
    · intro i
      fin_cases i <;> norm_num [caps] <;> linarith only [ho,ho']
    rw [tight_models_iff,row_models_iff]
    refine ⟨?_,?_,?_,?_,?_⟩
    · norm_num
      linarith only [hr]
    · norm_num
      linarith only [hd,ho,hd',ho']
    · norm_num
      linarith only [hd,ho,hd',ho']
    · norm_num
      linarith only [hd,ho,hd',ho']
    intro p hp
    simp [productRules] at hp
    rcases hp with rfl|rfl
    · norm_num [massRule,sumP,twiceP,evalR]
      linarith only [hr]
    apply (productRule_iff _).mpr
    refine ⟨0,1,0,2*(O:ℝ)-2*(D:ℝ),?_,?_,?_⟩ <;> norm_num <;> ring
  rintro ht ⟨y,hy,hm⟩
  obtain ⟨ha,hb⟩ := (tight_models_iff y).mp hm
  have hp := ((row_models_iff y).mp hb).2.2.2 productRule (by simp [productRules])
  obtain ⟨a,b,c,d,h1,h2,h3⟩ := (productRule_iff y).mp hp
  have h := product_obstruction a b c d
  rw [← h1,← h2,← h3] at h
  have hr := (Rat.cast_lt.mpr ht : ((4*O+5*D : ℚ) : ℝ) < ((30/7 : ℚ) : ℝ))
  push_cast at hr
  have u := hy.2 0
  have v := hy.2 1
  have w := hy.2 2
  have r := hy.2 3
  have s := hy.2 4
  have t := hy.2 5
  norm_num [caps] at u v w r s t
  rcases h with h|h|h|h|h|h <;> linarith only [ha,h,hr,u,v,w,r,s,t]

lemma hidden_subdivision (g : OrthonormalBasis (Fin 3) ℂ H) :
    (∃ n, excluded tightRules (caps (1/25) 1) n = true) ∧
      ¬ SeparatesCosts g Q (face (1/25) 1) :=
  ⟨(caps_exact (by norm_num) (by norm_num)).mpr (by norm_num),(qutrit_failure g).2⟩


/-- The exact relaxation cutoff still misses this physically empty
closed box. The fifth power certificate improves the fourth. -/
lemma tight_incomplete (g : OrthonormalBasis (Fin 3) ℂ H) :
    (¬ ∃ n, excluded tightRules (caps (12/25) (12/25)) n = true) ∧
      ¬ ∃ x : Trial g Q, ∀ k, cost x k ≤ 12/25 := by
  constructor
  · rw [caps_exact (by norm_num) le_rfl]
    norm_num
  rintro ⟨x,hx⟩
  have h := powered_mass x (b := 5/4) (m := 5) (by norm_num) (by norm_num) (by norm_num)
  have hh := h.trans (Finset.sum_le_sum (s := Finset.univ) (fun k _ => hx k))
  norm_num at hh

end QuantumRelaxation.Grid
