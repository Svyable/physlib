/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.ExactEntropyTest
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.ResetWidth

/-!
# A dimension-dependent obstruction to adaptive state testing

## i. Overview

A half mixture of equilibrium with a single site has a closed entropy
production quotient. At a suitable rational rate this witness fails while
every probe changing a bounded number of eigenvalues passes, even if the
basis, spectrum and number of probes depend on the query.

## ii. Key results

- `spike_fails` compares the quotient to the width-dependent rate.
- `adaptive_obstruction` applies to the executable rational checker.

## iii. Table of contents

- A. A spectral witness
- B. Executable codes
- C. Adaptive obstruction

## iv. References

Uses the bounded likelihood ratio comparison in ResetWidth.
-/

@[expose] public section
open Finset Real
namespace QuantumRelaxation.UniformReset
open Grid
variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ## A. A spectral witness -/

/-- Mix equilibrium with the pure state at i in equal proportions. -/
noncomputable def spike (u : ℝ) (i j : ι) := u/2 + if j = i then 1/2 else 0

lemma spike_norm {u : ℝ} (hn : ∑ _i : ι, u = 1) (i : ι) :
    ∑ j, spike u i j = 1 := by
  simp only [spike,sum_add_distrib,← sum_div,hn]
  simp
  norm_num

lemma spike_fails {u : ℝ} (hu : 0 < u) (hn : ∑ _i : ι, u = 1) (i : ι)
    {b : ℕ} (hn' : 2^(2*b+5) ≤ Fintype.card ι + 1) :
    loss u (spike u i) < target b * entropy u (spike u i) := by
  let n : ℝ := Fintype.card ι
  have hnu : n*u = 1 := by simpa [n,nsmul_eq_mul] using hn
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hl : (2*(b:ℝ)+5)*log 2 ≤ log (n+1) := by
    have ha : (2:ℝ)^(2*b+5) ≤ n+1 := by unfold n; exact_mod_cast hn'
    have hh := log_le_log (by positivity) ha
    rw [log_pow] at hh
    push_cast at hh
    exact hh
  have hg : 0 < log (n+1) := lt_of_lt_of_le (by positivity) hl
  have he (j : ι) : log (spike u i j/u) =
      (if j = i then log (n+1) else 0) - log 2 := by
    by_cases hj : j = i
    · subst j
      rw [show spike u i i/u = (n+1)/2 by
        rw [div_eq_iff hu.ne']
        simp only [spike,ite_true]
        linarith,log_div (by positivity) (by norm_num)]
      simp
    rw [show spike u i j/u = 2⁻¹ by simp [spike,hj]; field_simp,log_inv]
    simp [hj]
  have hd : entropy u (spike u i) = (u/2+1/2)*log (n+1) - log 2 := by
    simp only [entropy,he,mul_sub,sum_sub_distrib,← sum_mul,spike_norm hn,mul_ite,mul_zero]
    simp [spike]
  have hi : loss u (spike u i) = (1/2-u/2)*log (n+1) := by
    simp only [loss,he,mul_sub,sum_sub_distrib,← sum_mul,spike_norm hn,hn,
      mul_ite,mul_zero]
    simp only [sum_ite_eq',mem_univ,ite_true,spike]
    ring
  rw [hd,hi,target]
  field_simp
  nlinarith only [hl,h2,mul_pos hu hg,mul_nonneg (Nat.cast_nonneg b) (mul_pos hu hg).le]

/-! ## B. Executable codes -/

/-- Uniform stationary distribution, computed in the rationals. -/
def base (ι : Type*) [Fintype ι] (_ : ι) : ℚ := 1 / Fintype.card ι

/-- A rational version of the target. -/
def query (b : ℕ) : ℚ := 1 + 1 / ((b : ℚ)+1)

/-- An empty unitary word suffices. -/
def witness (i : ι) : Code ι :=
  ([],fun j => base ι j/2 + if j = i then 1/2 else 0)

variable [Nonempty ι] (e : OrthonormalBasis ι ℂ H)

omit [DecidableEq ι] in
lemma base_pos (i : ι) : 0 < base ι i := by
  unfold base
  positivity

omit [DecidableEq ι] in
lemma base_norm : ∑ _i : ι, (1 / (Fintype.card ι : ℝ)) = 1 := by
  have h := Fintype.card_pos (α := ι)
  simp [nsmul_eq_mul,ne_of_gt h]

lemma witness_spectrum (i : ι) :
    (state e (witness i)).p = spike (1/Fintype.card ι) i := by
  have hh (j : ι) : (positive ((witness i).2 j) : ℝ) = spike (1/Fintype.card ι) i j := by
    have hp := base_pos j
    have ht : 0 < (witness i).2 j := by
      unfold witness
      dsimp only
      split <;> positivity
    simp only [positive,ht,↓reduceIte]
    simp only [witness,spike,base]
    split <;> push_cast <;> rfl
  funext j
  simp only [state,hh,spike_norm base_norm,div_one]

include e in
lemma check_iff (c : Code ι) (b : ℕ) :
    passes (base ι) (fun _ => base ι) (query b) c = true ↔
      target b * relative e (state e c) (fun _ => 1/Fintype.card ι) ≤
      dissipation e (state e c) (fun _ => 1/Fintype.card ι)
        (refresh fun _ => 1/Fintype.card ι) := by
  rw [passes_iff e _ _ _ _ base_pos (fun i j => mul_comm _ _)]
  simp [query,target,base]
  rfl

/-! ## C. Adaptive obstruction -/

lemma adaptive_obstruction (i : ι) {b : ℕ} (hn : 2^(2*b+5) ≤ Fintype.card ι + 1) :
    passes (base ι) (fun _ => base ι) (query b) (witness i) = false ∧
    (∀ c : Code ι, ∀ S : Finset ι, S.card ≤ 2^b →
      Localized (1/Fintype.card ι) (state e c).p S →
      passes (base ι) (fun _ => base ι) (query b) c = true) := by
  have hu : 0 < (1:ℝ)/Fintype.card ι := by positivity
  constructor
  · rw [← Bool.not_eq_true,check_iff e]
    obtain ⟨hd,hi⟩ := spectral e hu base_norm _ (state_pos e (witness i))
    rw [hd,hi,witness_spectrum]
    exact (spike_fails hu base_norm i hn).not_ge
  intro c S hs hl
  exact (check_iff e c b).mpr (narrow_pass e hu base_norm _ (state_pos e c) hl hs)

end QuantumRelaxation.UniformReset
