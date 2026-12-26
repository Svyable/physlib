/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.ProbeHeight

/-!
# Exact zero-width stopping on nonuniform networks

A transposition of unequal equilibrium masses leaves the spectral multiset
unchanged. Its two nonzero diagonal log terms are opposite. Cancelling their
common magnitude yields a rational rate ceiling. Above this ceiling the
optimal width is already attained at the height of the equilibrium vector.
-/

@[expose] public section
open Finset Real
namespace QuantumRelaxation.Grid
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (q : ι → ℚ) (r : ι → ι → ℚ) (i j : ι)

/-- Swap the masses in the energy basis and match them back. -/
def transposed : Matched ι := (([],fun k => q (Equiv.swap i j k)),Equiv.swap i j)

/-- Divide the difference of the two production coefficients by the mass gap. -/
def swapCeiling :=
  let c := (transposed q i j).1
  (coefficient q r 0 c (i,i) - coefficient q r 0 c (j,j)) / (q j - q i)

/-- One height works simultaneously for all transpositions. -/
def massHeight := univ.sup fun k => digitHeight (q k)

variable {q i j} (hq : ∀ k, 0 < q k) (hn : ∑ k, q k = 1)
include hq hn

lemma transposed_probability (i j k : ι) :
    probability (transposed q i j).1 k = q (Equiv.swap i j k) := by
  have hs : ∑ a, q (Equiv.swap i j a) = 1 := (Equiv.sum_comp (Equiv.swap i j) q).trans hn
  simp [probability,transposed,positive,hq,hs]

lemma transposed_width (i j : ι) : mismatch q (transposed q i j) = 0 := by
  simp only [mismatch,transposed_probability hq hn]
  simp [transposed]

lemma swap_iff (hij : q i < q j) (t : ℚ) :
    passes q r t (transposed q i j).1 = true ↔ t ≤ swapCeiling q r i j := by
  let c := (transposed q i j).1
  let A := coefficient q r t c
  have hne : i ≠ j := fun he => hij.ne (congrArg q he)
  have hp (x : ι × ι) : 0 < densityRatio q c x := by
    rw [densityRatio,transposed_probability hq hn]
    exact div_pos (hq _) (hq _)
  let L := log ((q j : ℝ) / q i)
  have hL : 0 < L := log_pos ((one_lt_div (by exact_mod_cast hq i : 0 < (q i : ℝ))).mpr
    (by exact_mod_cast hij))
  have hs (x : ι × ι) :
      (A x : ℝ) * log (densityRatio q c x : ℝ) =
      (if x = (i,i) then (A (i,i) : ℝ) * L else 0) -
      (if x = (j,j) then (A (j,j) : ℝ) * L else 0) := by
    rcases x with ⟨k,l⟩
    by_cases h : k = l
    · subst l
      rw [densityRatio,transposed_probability hq hn]
      by_cases hi : k = i
      · subst k
        simp [hne,L]
      by_cases hj : k = j
      · subst k
        simp [hi,L,log_div (by exact_mod_cast (hq i).ne' : (q i : ℝ) ≠ 0)
          (by exact_mod_cast (hq j).ne' : (q j : ℝ) ≠ 0),
          log_div (by exact_mod_cast (hq j).ne' : (q j : ℝ) ≠ 0)
          (by exact_mod_cast (hq i).ne' : (q i : ℝ) ≠ 0)] <;> ring
      simp [hi,hj,Equiv.swap_apply_of_ne_of_ne hi hj,div_self (hq k).ne']
    have hz : overlap c k l = 0 := by simp [overlap,c,transposed,column,h,squared]
    have ha : A (k,l) = 0 := by simp [A,coefficient,hz]
    have hi : (k,l) ≠ (i,i) := by simp; grind
    have hj : (k,l) ≠ (j,j) := by simp; grind
    simp [ha,hi,hj]
  have hd (k : ι) : A (k,k) = coefficient q r 0 c (k,k) - t * q (Equiv.swap i j k) := by
    have ho : overlap c k k = 1 := by simp [overlap,c,transposed,column,squared]
    simp only [A,coefficient,zero_mul,sub_zero,densityRatio,
      ho,mul_one,mul_div_cancel₀ _ (hq k).ne']
    rw [transposed_probability hq hn]
  rw [passes,decide_eq_true_eq,certificate_iff _ _ hp]
  change 0 ≤ ∑ x, (A x : ℝ) * log (densityRatio q c x : ℝ) ↔ _
  rw [sum_congr rfl (fun x _ => hs x),sum_sub_distrib]
  simp only [sum_ite_eq',mem_univ,ite_true,← sub_mul,mul_nonneg_iff_of_pos_right hL,
    sub_nonneg,Rat.cast_le,hd,Equiv.swap_apply_left,Equiv.swap_apply_right]
  change _ ↔ t ≤ (coefficient q r 0 c (i,i) - coefficient q r 0 c (j,j)) / (q j - q i)
  rw [le_div_iff₀ (sub_pos.mpr hij)]
  constructor <;> intro h <;> linarith only [h]

lemma swap_stopping (hij : q i < q j) {t : ℚ} (ht : swapCeiling q r i j < t)
    {n : ℕ} (hn' : massHeight q ≤ n) : best q r t n = 0 := by
  have hf : passes q r t (transposed q i j).1 = false := by
    rw [← Bool.not_eq_true,swap_iff r hq hn hij]
    exact ht.not_ge
  have hh : probeHeight (transposed q i j).1 ≤ n := by
    simp only [probeHeight,transposed,wordHeight,max_le_iff,Finset.sup_le_iff]
    exact ⟨Nat.zero_le _,fun k _ => (Finset.le_sup
      (f := fun a => digitHeight (q a)) (mem_univ (Equiv.swap i j k))).trans hn'⟩
  have h := best_by_height (transposed q i j) (by simp [transposed]) hf hh
  rw [transposed_width hq hn] at h
  exact Nat.eq_zero_of_le_zero h

end QuantumRelaxation.Grid
