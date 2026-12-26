/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.CutStopping

/-!
# Explicit witnesses above arbitrary cut scores

Every nontrivial cut has a rational probe at every query above its score.
Unequal side masses use a single swap for all queries. Equal side masses
use a query-dependent tilt. No spectral gap or connectivity is needed.
-/

@[expose] public section
open Finset Real ReversibleFlow ReversibleFlow.Overlap
namespace QuantumRelaxation.Grid
variable {ι H : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (e : OrthonormalBasis ι ℂ H)

/-- Equilibrium mass of one side. -/
def sideMass (q : ι → ℚ) (s : ι → Bool) (b : Bool) :=
  ∑ i ∈ Cut.side s b, q i

/-- The directed crossing flow divided by the product of the masses. -/
def cutRate (q : ι → ℚ) (r : ι → ι → ℚ) (s : ι → Bool) :=
  Cut.flux q r s / (sideMass q s true * sideMass q s false)

/-- Unbalanced cuts need no query-dependent tilt. -/
def cutCode (q : ι → ℚ) (r : ι → ι → ℚ) (s : ι → Bool) (t : ℚ) : Code ι :=
  let P := sideMass q s true
  let T := sideMass q s false
  ([],if P = T then Cut.trial q r s t else fun i => q i * (if s i then T/P else P/T))

variable {q : ι → ℚ} {r : ι → ι → ℚ} {s : ι → Bool} {t : ℚ}
local notation "Q" => (fun i => (q i : ℝ))
local notation "R" => (fun i j => (r i j : ℝ))
variable (hq : ∀ i, 0 < q i) (hb : ∀ i j, q i * r i j = q j * r j i)

include e hq hb in
lemma diagonal_balance (p : ι → ℚ)
    (hp : ∀ i, 0 < (p i : ℝ)) (hn : ∑ i, (p i : ℝ) = 1) (t : ℚ) :
    passes q r t ([],p) = true ↔
      t * classicalD Q (fun i => p i) ≤ classicalI Q R (fun i => p i) := by
  have hq' (i) : 0 < Q i := by dsimp only; exact_mod_cast hq i
  have hb' (i j) : Q i * R i j = Q j * R j i := by dsimp only; exact_mod_cast hb i j
  rw [passes_iff e _ _ _ _ hq hb]
  let τ := state e ([],p)
  have hp' (i) : 0 < p i := by dsimp only; exact_mod_cast hp i
  have he : τ.p = fun i => (p i : ℝ) := by
    funext i
    simp [τ,state,positive,hp',hn]
  have hr : read e τ = fun i => (p i : ℝ) := (funext (read_self τ)).trans he
  have hw (i j) : weights e τ i j = if i = j then 1 else 0 := by
    simp [weights,τ,state,frame,orthonormal_iff_ite.mp e.orthonormal,apply_ite]
  have hf (i) : forwardGap e τ i = 0 := by simp [forwardGap,hr,hw,ite_mul,he]
  rw [entropy_split e τ hq' (state_pos e _)]
  simp only [hf,hr,sum_const_zero,add_zero]
  have heq := Cut.population_form hb' hq' (fun i => (p i : ℝ) / Q i)
  simp only [mul_div_cancel₀ _ (hq' _).ne'] at heq
  rw [heq]
  have hi : dissipation e τ Q R =
      production (fun i j => Q i * R i j) (fun i => (p i : ℝ) / Q i)
        (fun i => log ((p i : ℝ) / Q i)) := by
    simp [dissipation,production,conductance,edge,Fintype.sum_prod_type,hw,
      ite_mul,mul_ite,ratio,he]
  rw [hi]

variable (hn : ∑ i, q i = 1) (hr : ∀ i j, 0 ≤ r i j)
include e hq hb hn hr

lemma cut_reject (hp : 0 < sideMass q s true) (ht : 0 < sideMass q s false)
    (hu : cutRate q r s < t) : passes q r t (cutCode q r s t) = false := by
  let P : ℝ := sideMass q s true
  let T : ℝ := sideMass q s false
  have hP : 0 < P := by unfold P; exact_mod_cast hp
  have hT : 0 < T := by unfold T; exact_mod_cast ht
  have hs : ∑ i ∈ Cut.side s true, Q i = P := by simp [P,sideMass]
  have hs' : ∑ i ∈ Cut.side s false, Q i = T := by simp [T,sideMass]
  have hq' (i) : 0 < Q i := by dsimp only; exact_mod_cast hq i
  have hb' (i j) : Q i * R i j = Q j * R j i := by dsimp only; exact_mod_cast hb i j
  have hn' : ∑ i, Q i = 1 := by dsimp only; exact_mod_cast hn
  have hr' (i j) : 0 ≤ R i j := by dsimp only; exact_mod_cast hr i j
  have ha : Cut.crossing Q R s / (P*T) < (t : ℝ) := by
    rw [← Cut.cast_flux]
    unfold P T
    unfold cutRate at hu
    exact_mod_cast hu
  rw [← Bool.not_eq_true]
  intro hh
  by_cases he : sideMass q s true = sideMass q s false
  · have he' : P = T := by unfold P T; exact_mod_cast he
    have hsum := (Cut.sides_add s Q).trans hn'
    rw [hs,hs'] at hsum
    have hbal : Cut.Balanced Q s := by intro b; cases b <;> linarith
    have hf : 4 * Cut.crossing Q R s < (t : ℝ) := by
      rw [show P = 1/2 by linarith,show T = 1/2 by linarith] at ha
      convert ha using 1
      ring_nf
    let p := fun i => (Cut.trial q r s t i : ℝ)
    have htest : (∀ i, 0 < p i) ∧ ∑ i, p i = 1 ∧
        classicalI Q R p < t * classicalD Q p := by
      simpa [p,Cut.trial,Cut.tilt,Cut.bias,apply_ite Rat.cast,Cut.cast_flux] using
        Cut.cut_witness_of_balance hq' hb' hr' hbal hf
    simp only [cutCode,he,ite_true] at hh
    exact htest.2.2.not_ge ((diagonal_balance e hq hb _ htest.1 htest.2.1 t).mp hh)
  have he' : P ≠ T := by unfold P T; exact_mod_cast he
  have hd : 0 < (T-P)*(log T-log P) := by
    rcases lt_or_gt_of_ne he' with h | h
    · exact mul_pos (sub_pos.mpr h) (sub_pos.mpr (log_lt_log hP h))
    exact mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (log_lt_log hT h))
  let p := fun i => ((cutCode q r s t).2 i : ℝ)
  have heq : p = fun i => Q i * Cut.ratio s P T i := by
    funext i
    simp [p,cutCode,he,Cut.ratio,P,T,apply_ite Rat.cast]
  obtain ⟨hx,hy,hD,hI⟩ := Cut.swap_test_of_balance hq' hb' hn' hs hs' hP hT
  rw [← heq] at hx hy hD hI
  have hl := (diagonal_balance e hq hb (cutCode q r s t).2 hx hy t).mp hh
  change (t : ℝ) * classicalD Q p ≤ classicalI Q R p at hl
  rw [hD,hI] at hl
  exact (mul_lt_mul_of_pos_right ha hd).not_ge hl

lemma cut_depth (hp : 0 < sideMass q s true) (ht : 0 < sideMass q s false)
    (hu : cutRate q r s < t) {n : ℕ} (hd : probeHeight (cutCode q r s t) ≤ n) :
    level q r t n = false := by
  rw [← Bool.not_eq_true,level,decide_eq_true_eq]
  intro h
  exact Bool.false_ne_true ((cut_reject e hq hb hn hr hp ht hu).symm.trans
    (h _ (mem_at_height _ (by simp [cutCode]) hd)))

end QuantumRelaxation.Grid
