/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.AdaptiveWidth

/-!
# Sharp spectral width thresholds for reversible networks

For each budget take the infimum of production divided by entropy over
matched rational probes of positive entropy. The empty infimum is infinity.
This convention also covers budgets zero and one. A strict drop between
successive thresholds is exactly the condition for the larger width to be
the eventual minimum at some rational rate.
-/

@[expose] public section
noncomputable section
open Finset Filter
namespace QuantumRelaxation.Grid
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (e : OrthonormalBasis ι ℂ H) (q : ι → ℚ) (r : ι → ι → ℚ)

/-- The variational spectrum for probes within a given mismatch budget. -/
def probeScores (k : ℕ) : Set EReal :=
  {x | ∃ (w : Matched ι) (j : ℕ), w.1 ∈ tests ι j ∧ mismatch q w ≤ k ∧
    0 < relative e (state e w.1) (fun i => q i) ∧
    x = ((dissipation e (state e w.1) (fun i => q i) (fun i l => r i l) /
      relative e (state e w.1) (fun i => q i) : ℝ) : EReal)}

/-- A width with no informative probes has infinite threshold. -/
def critical (k : ℕ) := sInf (probeScores e q r k)

lemma critical_antitone : Antitone (critical e q r) := by
  intro i j hij
  apply sInf_le_sInf
  rintro x ⟨w,n,hw,hm,hp,he⟩
  exact ⟨w,n,hw,hm.trans hij,hp,he⟩

omit [DecidableEq ι] in
/-- Two normalized vectors cannot differ in exactly one coordinate. -/
lemma mismatch_ne_one (hn : ∑ i, q i = 1) (w : Matched ι) : mismatch q w ≠ 1 := by
  have hp (i) : 0 < positive (w.1.2 i) := by unfold positive; split <;> linarith
  have hs : ∑ i, probability w.1 i = 1 := by
    unfold probability
    rw [← sum_div,div_self (sum_pos (fun i _ => hp i) univ_nonempty).ne']
  intro h
  obtain ⟨i,hi⟩ := card_eq_one.mp h
  have he (j) : probability w.1 j ≠ q (w.2 j) ↔ j = i := by
    simpa only [mem_filter,mem_univ,true_and,mem_singleton] using
      (show j ∈ univ.filter (fun k => probability w.1 k ≠ q (w.2 k)) ↔ j ∈ ({i} : Finset ι)
        by rw [hi])
  apply (he i).mpr rfl
  apply sub_eq_zero.mp
  have hz : ∑ j, (probability w.1 j - q (w.2 j)) = 0 := by
    rw [sum_sub_distrib,hs,Equiv.sum_comp w.2 q,hn,sub_self]
  rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hj =>
    sub_eq_zero.mpr (not_ne_iff.mp (mt (he j).mp hj)))] at hz
  exact hz

lemma first_plateau (hn : ∑ i, q i = 1) : critical e q r 1 = critical e q r 0 := by
  refine le_antisymm (critical_antitone e q r (by decide : 0 ≤ 1)) ?_
  apply sInf_le_sInf
  rintro x ⟨w,n,hw,hm,hp,he⟩
  have := mismatch_ne_one q hn w
  exact ⟨w,n,hw,by omega,hp,he⟩

variable {q r} {k : ℕ}
variable (hq : ∀ i, 0 < q i) (hn : ∑ i, q i = 1)
variable (hr : ∀ i j, 0 ≤ r i j) (hb : ∀ i j, q i * r i j = q j * r j i)

include hq hn hr in
lemma optimum_le_critical (k : ℕ) :
    (optimum e (fun i => q i) (fun i j => r i j) : EReal) ≤ critical e q r k := by
  have hp (i) : 0 < (q i : ℝ) := by exact_mod_cast hq i
  have hs : ∑ i, (q i : ℝ) = 1 := by exact_mod_cast hn
  have hu (i j) : 0 ≤ (r i j : ℝ) := by exact_mod_cast hr i j
  apply le_sInf
  rintro x ⟨w,_,_,_,hd,rfl⟩
  exact EReal.coe_le_coe_iff.mpr ((le_div_iff₀ hd).mpr
    ((sharp_constant e hp hs hu).1 _ (state_pos e w.1)))

include hq hn hr hb
lemma critical_lt (hk : k ≤ Fintype.card ι) (t : ℚ) :
    critical e q r k < ((t : ℝ) : EReal) ↔ ∃ n, best q r t n ≤ k := by
  rw [critical,sInf_lt_iff]
  constructor
  · rintro ⟨x,⟨w,j,hw,hm,hd,rfl⟩,hx⟩
    refine ⟨j,(best_le_iff hk).mpr ⟨w,failure_iff.mpr ⟨⟨j,le_rfl,hw⟩,?_⟩,hm⟩⟩
    rw [← Bool.not_eq_true,passes_iff e _ _ _ _ hq hb,not_le]
    exact (div_lt_iff₀ hd).mp (EReal.coe_lt_coe_iff.mp hx)
  rintro ⟨n,h⟩
  obtain ⟨w,hw,hm⟩ := (best_le_iff hk).mp h
  obtain ⟨⟨j,_,hj⟩,hf⟩ := failure_iff.mp hw
  rw [← Bool.not_eq_true,passes_iff e _ _ _ _ hq hb,not_le] at hf
  have hp (i) : 0 < (q i : ℝ) := by exact_mod_cast hq i
  have hs : ∑ i, (q i : ℝ) = 1 := by exact_mod_cast hn
  have hu (i l) : 0 ≤ (r i l : ℝ) := by exact_mod_cast hr i l
  have hd : 0 ≤ relative e (state e w.1) (fun i => q i) :=
    sub_nonneg.mpr (tangent (state e w.1) ⟨e,_,fun i => (hp i).le,hs⟩ hp)
  rcases hd.eq_or_lt with hz | hd
  · have he := (sharp_constant e hp hs hu).1 _ (state_pos e w.1)
    rw [← hz,mul_zero] at hf he
    exact (hf.not_ge he).elim
  exact ⟨_,⟨w,j,hj,hm,hd,rfl⟩,EReal.coe_lt_coe_iff.mpr ((div_lt_iff₀ hd).mpr hf)⟩

lemma critical_full :
    critical e q r (Fintype.card ι) =
      (optimum e (fun i => q i) (fun i j => r i j) : EReal) := by
  refine le_antisymm (le_of_not_gt fun h => ?_) (optimum_le_critical e hq hn hr _)
  obtain ⟨x,hx,hy⟩ := EReal.exists_between_coe_real h
  obtain ⟨t,ht,hu⟩ := exists_rat_btwn (EReal.coe_lt_coe_iff.mp hx)
  obtain ⟨n,hw⟩ := (search_complete e hq hn hr hb t).mpr ht
  exact hy.not_ge (((critical_lt e hq hn hr hb le_rfl t).mpr
    ⟨n,winners_iff.mp hw⟩).trans (EReal.coe_lt_coe_iff.mpr hu)).le

lemma exact_width (hk : k + 1 ≤ Fintype.card ι) (t : ℚ) :
    (∀ᶠ n in atTop, best q r t n = k + 1) ↔
      critical e q r (k+1) < ((t : ℝ) : EReal) ∧ ((t : ℝ) : EReal) ≤ critical e q r k := by
  rw [critical_lt e hq hn hr hb hk,← not_lt,critical_lt e hq hn hr hb (by omega : k ≤ _)]
  constructor
  · intro h
    obtain ⟨n,hn'⟩ := h.exists
    refine ⟨⟨n,hn'.le⟩,?_⟩
    rintro ⟨j,hj⟩
    obtain ⟨m,hm,hjm⟩ := (h.and (eventually_ge_atTop j)).exists
    have := (best_antitone q r t hjm).trans hj
    omega
  rintro ⟨⟨n,hu⟩,hl⟩
  filter_upwards [eventually_ge_atTop n] with j hj
  have hupper := (best_antitone q r t hj).trans hu
  have : ¬ best q r t j ≤ k := fun h => hl ⟨j,h⟩
  omega

lemma width_occurs (hk : k + 1 ≤ Fintype.card ι) :
    (∃ t : ℚ, ∀ᶠ n in atTop, best q r t n = k + 1) ↔
      critical e q r (k+1) < critical e q r k := by
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨hl,hu⟩ := (exact_width e hq hn hr hb hk t).mp ht
    exact hl.trans_le hu
  intro h
  obtain ⟨x,hx,hy⟩ := EReal.exists_between_coe_real h
  obtain ⟨y,hy',hz⟩ := EReal.exists_between_coe_real hy
  obtain ⟨t,ht,hu⟩ := exists_rat_btwn (EReal.coe_lt_coe_iff.mp hy')
  exact ⟨t,(exact_width e hq hn hr hb hk t).mpr
    ⟨hx.trans (EReal.coe_lt_coe_iff.mpr ht),((EReal.coe_lt_coe_iff.mpr hu).trans hz).le⟩⟩

end QuantumRelaxation.Grid
