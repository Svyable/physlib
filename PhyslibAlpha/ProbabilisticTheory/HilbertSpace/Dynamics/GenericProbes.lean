/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.ExactEntropyTest

/-!
# Completeness of simple spectra avoiding equilibrium

## i. Overview

Perturb the normalized probabilities of a rational probe along a zero-sum
direction with distinct nonzero entries. The gate word is retained. The
perturbed spectra eventually avoid every stationary weight and every
eigenvalue collision. Every strict violation survives this perturbation.

## ii. Key results

- `perturb_limit` retains the basis and approximates the original state.
- `generic_complete` permits the restricted grid on arbitrary reversible networks.

## iii. Table of contents

- A. Trace-preserving direction
- B. Perturbations
- C. Filtered grids

## iv. References

Uses the rational state interpreter and continuity at faithful states.
-/

@[expose] public section
open Finset Filter Topology
namespace QuantumRelaxation.Grid
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

/-! ## A. Trace-preserving direction -/

private lemma direction (ι : Type*) [Fintype ι] [DecidableEq ι] [Nontrivial ι] :
    ∃ d : ι → ℚ, ∑ j, d j = 0 ∧ (∀ j, d j ≠ 0) ∧ Function.Injective d := by
  obtain ⟨i,k,hik⟩ := exists_pair_ne ι
  let f := fun j => (((Fintype.equivFin ι j).val : ℚ) + 1)
  let d := fun j => f j - if j = i then ∑ a, f a else 0
  have hp (j) : 0 < f j := by unfold f; positivity
  have hi : d i < 0 := by
    simp only [d,ite_true,sub_neg]
    have h : (∑ j : ι, if j = i then f j else 0) < ∑ j, f j := by
      refine sum_lt_sum (fun j _ => ?_) ⟨k,mem_univ _,by simp [Ne.symm hik,hp k]⟩
      split <;> first | exact le_rfl | exact (hp j).le
    simpa using h
  have hj (j) (h : j ≠ i) : 0 < d j := by simpa [d,h] using hp j
  refine ⟨d,by simp [d,sum_sub_distrib],?_,?_⟩
  · intro j
    by_cases h : j = i
    · exact h.symm ▸ hi.ne
    exact (hj j h).ne'
  intro a b hab
  by_cases ha : a = i
  · subst a
    by_contra h
    exact (hi.trans (hj b (Ne.symm h))).ne hab
  by_cases hb : b = i
  · subst b
    exact ((hi.trans (hj a ha)).ne hab.symm).elim
  simp only [d,ha,hb,↓reduceIte,sub_zero,f,add_left_inj,Nat.cast_inj] at hab
  exact (Fintype.equivFin ι).injective (Fin.ext hab)

private lemma apart {a b x y : ℚ} (h : x ≠ y) :
    ∀ᶠ n : ℕ in atTop, a + x / (n+1 : ℚ) ≠ b + y / (n+1 : ℚ) := by
  have hh : ∀ n m : ℕ, a + x / (n+1 : ℚ) = b + y / (n+1 : ℚ) →
      a + x / (m+1 : ℚ) = b + y / (m+1 : ℚ) → n = m := by
    intro n m hn hm
    field_simp at hn hm
    have he : a ≠ b := by
      intro he
      subst a
      apply h
      linarith
    have hf : (a-b) * ((n:ℚ)-m) = 0 := by linarith
    exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr he))
  by_cases he : ∃ m : ℕ, a + x / (m+1 : ℚ) = b + y / (m+1 : ℚ)
  · obtain ⟨m,hm⟩ := he
    filter_upwards [eventually_gt_atTop m] with n hn
    exact fun h' => hn.ne (hh m n hm h')
  exact Eventually.of_forall fun n hn => he ⟨n,hn⟩

/-! ## B. Perturbations -/

/-- Trace-preserving rational perturbation before the interpreter normalizes. -/
def perturb (c : Code ι) (d : ι → ℚ) (n : ℕ) : Code ι :=
  (c.1, fun i => probability c i + d i / (n+1 : ℚ))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (e : OrthonormalBasis ι ℂ H)

omit [DecidableEq ι] in
lemma perturb_limit (c : Code ι) (d : ι → ℚ) (hd : ∑ i, d i = 0) :
    Resolves (fun n => state e (perturb c d n)) (state e c) ∧
      ∀ᶠ n in atTop, ∀ i, probability (perturb c d n) i = (perturb c d n).2 i := by
  have hl (i) : Tendsto (fun n => ((perturb c d n).2 i : ℝ)) atTop
      (𝓝 ((state e c).p i)) := by
    have hh := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (d i : ℝ)
    simpa [perturb,probability_correct e,div_eq_mul_inv] using
      hh.const_add (probability c i : ℝ)
  have hp : ∀ᶠ n in atTop, ∀ i, 0 < (perturb c d n).2 i := by
    apply eventually_all.mpr
    intro i
    filter_upwards [(hl i).eventually (lt_mem_nhds (state_pos e c i))] with n hn
    exact_mod_cast hn
  have hn : ∑ i, probability c i = 1 := by
    have hh := (state e c).norm
    simp only [← probability_correct e,← Rat.cast_sum] at hh
    exact_mod_cast hh
  have he : ∀ᶠ n in atTop, ∀ i, probability (perturb c d n) i = (perturb c d n).2 i := by
    filter_upwards [hp] with n hn'
    have hs : ∑ i, (perturb c d n).2 i = 1 := by
      simp only [perturb,sum_add_distrib,← sum_div,hn,hd,zero_div,add_zero]
    intro i
    simp [probability,positive,hn',hs]
  refine ⟨⟨fun _ => tendsto_const_nhds,fun i => (hl i).congr' ?_⟩,he⟩
  filter_upwards [he] with n hh
  rw [← probability_correct e,hh]

/-! ## C. Filtered grids -/

/-- Discard every collision and every stationary eigenvalue. -/
def genericLevel (q : ι → ℚ) (r : ι → ι → ℚ) (t : ℚ) (n : ℕ) :=
  decide (∀ c ∈ tests ι n, (∀ i j, i ≠ j → probability c i ≠ probability c j) →
    (∀ i j, probability c i ≠ q j) → passes q r t c = true)

omit [Nontrivial ι] [DecidableEq ι] in
private lemma word_length {s : Finset (Gate ι)} {k : ℕ} {w : List (Gate ι)}
    (hw : w ∈ words s k) : w.length ≤ k := by
  induction k generalizing w with
  | zero => simp_all [words]
  | succ k ih =>
    rw [words,mem_insert] at hw
    rcases hw with rfl | hw
    · simp
    obtain ⟨⟨g,v⟩,hh,rfl⟩ := mem_image.mp hw
    exact Nat.succ_le_succ (ih (mem_product.mp hh).2)

include e in
lemma generic_complete (q : ι → ℚ) (r : ι → ι → ℚ) (t : ℚ)
    (hq : ∀ i, 0 < q i) (hb : ∀ i j, q i * r i j = q j * r j i) :
    (∀ n, genericLevel q r t n = true) ↔ Admissible e (fun i => q i) (fun i j => r i j) t := by
  refine ⟨fun h => ?_,fun h n => ?_⟩
  · rw [complete_tests e (fun i => by exact_mod_cast hq i)]
    intro n c hc
    obtain ⟨d,hd,hz,hi⟩ := direction ι
    obtain ⟨hx,he⟩ := perturb_limit e c d hd
    refine le_of_tendsto_of_tendsto ((entropy_limit hx).const_mul (t:ℝ))
      (dissipation_limit hx (fun i => by exact_mod_cast hq i) (state_pos e c)) ?_
    have hu : ∀ᶠ m in atTop, ∀ i j, i ≠ j →
        (perturb c d m).2 i ≠ (perturb c d m).2 j := by
      apply eventually_all.mpr
      intro i
      apply eventually_all.mpr
      intro j
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ hh => (hh hij).elim
      exact (apart (a := probability c i) (b := probability c j) (hi.ne hij)).mono fun _ hm _ => hm
    have hv : ∀ᶠ m in atTop, ∀ i j, (perturb c d m).2 i ≠ q j := by
      apply eventually_all.mpr
      intro i
      apply eventually_all.mpr
      intro j
      simpa [perturb] using (apart (a := probability c i) (b := q j) (hz i))
    filter_upwards [he,hu,hv] with m hm hu' hv'
    have hl : c.1.length ≤ Fintype.card ι := by
      have hw := (mem_product.mp hc).1
      exact word_length hw
    obtain ⟨l,hl'⟩ := (exhausts (perturb c d m) hl).exists
    apply (passes_iff e q r t _ hq hb).mp
    have hs := h l
    rw [genericLevel,decide_eq_true_eq] at hs
    exact hs _ hl' (by simp only [hm]; exact hu') (by simp only [hm]; exact hv')
  rw [genericLevel,decide_eq_true_eq]
  exact fun c _ _ _ => (passes_iff e q r t _ hq hb).mpr (h _ (state_pos e c))

include e in
/-- A false query eventually fails every filtered grid level, even when the
stationary distribution has repeated entries. -/
lemma eventual_refutation (q : ι → ℚ) (r : ι → ι → ℚ) (t : ℚ)
    (hq : ∀ i, 0 < q i) (hb : ∀ i j, q i * r i j = q j * r j i) :
    (∀ᶠ n in atTop, genericLevel q r t n = false) ↔
      ¬ Admissible e (fun i => q i) (fun i j => r i j) t := by
  rw [← generic_complete e q r t hq hb]
  constructor
  · intro h ht
    obtain ⟨n,hn⟩ := h.exists
    simp [ht n] at hn
  intro h
  obtain ⟨n,hn⟩ := not_forall.mp h
  rw [genericLevel,decide_eq_true_eq] at hn
  obtain ⟨c,hh⟩ := not_forall.mp hn
  obtain ⟨hc,hfail⟩ := not_imp.mp hh
  filter_upwards [exhausts c (word_length (mem_product.mp hc).1)] with k hk
  rw [← Bool.not_eq_true,genericLevel,decide_eq_true_eq]
  exact fun hpass => hfail (hpass c hk)

end QuantumRelaxation.Grid
