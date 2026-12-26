/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.EntropyExtremizers

/-!
# Rational parameters for spectral frames

Products of complex rank-one updates approximate every orthonormal basis.

## i. Overview

Each update is unitary for every vector and real phase parameter. The zero
denominator gives the identity. To map one unit vector to another use their
difference, leaving previously matched orthogonal columns fixed.

## ii. Key results

- `turn_inner` verifies unitarity.
- `approximate_frame` gives a dense family of rational words.

## iii. Table of contents

- A. Unitary updates
- B. Rational approximation

## iv. References

The construction uses complex Householder transformations.
-/

@[expose] public section

open Finset Filter Topology
open scoped ComplexConjugate

namespace QuantumRelaxation.Grid

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Real and imaginary coordinates of an update vector, and a phase parameter. -/
abbrev Gate (ι : Type*) := (ι → ℚ × ℚ) × ℚ

noncomputable section

/-! ## A. Unitary updates -/

/-- Complex denominator whose real part is half the squared norm. -/
def pole (v : H) (t : ℝ) : ℂ := inner ℂ v v / 2 + t * Complex.I

/-- A rank-one unitary, with division by zero interpreted as zero. -/
def turn (v : H) (t : ℝ) (x : H) := x - (inner ℂ v x / pole v t) • v

lemma turn_inner (v : H) (t : ℝ) (x y : H) :
    inner ℂ (turn v t x) (turn v t y) = inner ℂ x y := by
  by_cases hz : pole v t = 0
  · simp [turn,hz]
  have hc : conj (pole v t) ≠ 0 := (map_ne_zero _).mpr hz
  have he : inner ℂ v v = pole v t + conj (pole v t) := by
    simp only [pole, map_add, map_mul, map_div₀, inner_conj_symm, map_ofNat,
      Complex.conj_ofReal, Complex.conj_I]
    ring
  simp only [turn, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    map_div₀, inner_conj_symm]
  rw [he]
  field_simp
  ring

/-- Act on every column of a basis. -/
def rotate (b : OrthonormalBasis ι ℂ H) (v : H) (t : ℝ) : OrthonormalBasis ι ℂ H := by
  classical
  have ho : Orthonormal ℂ (fun i => turn v t (b i)) := by
    rw [orthonormal_iff_ite]
    exact fun i j => (turn_inner v t (b i) (b j)).trans
      (orthonormal_iff_ite.mp b.orthonormal i j)
  have : FiniteDimensional ℂ H := Module.Finite.of_basis b.toBasis
  exact OrthonormalBasis.mk ho (ho.linearIndependent.span_eq_top_of_card_eq_finrank'
    (Module.finrank_eq_card_basis b.toBasis).symm).ge

lemma rotate_apply (b : OrthonormalBasis ι ℂ H) (v : H) (t : ℝ) (i : ι) :
    rotate b v t i = turn v t (b i) := by simp [rotate]

private lemma align {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hne : x ≠ y) :
    ∃ t, pole (x - y) t ≠ 0 ∧ turn (x - y) t x = y := by
  let z := inner ℂ (x - y) x
  have he : inner ℂ (x - y) (x - y) = z + conj z := by
    unfold z
    rw [inner_conj_symm]
    simp only [inner_sub_left, inner_sub_right]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) y, hx, hy]
    ring
  have hz : z ≠ 0 := by
    intro h
    rw [h,map_zero,add_zero,inner_self_eq_zero] at he
    exact hne (sub_eq_zero.mp he)
  have hp : pole (x - y) z.im = z := by
    rw [pole, he, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
    linear_combination Complex.re_add_im z
  refine ⟨z.im,hp.symm ▸ hz,?_⟩
  rw [turn, hp, show inner ℂ (x - y) x = z from rfl, div_self hz, one_smul, sub_sub_cancel]

/-! ## B. Rational approximation -/

variable (e : OrthonormalBasis ι ℂ H)

/-- Synthesis of a vector from Gaussian rational coordinates. -/
def vector (c : ι → ℚ × ℚ) :=
  ∑ i, (((c i).1 : ℂ) + ((c i).2 : ℂ) * Complex.I) • e i

/-- Apply the word from right to left. -/
def frame : List (Gate ι) → OrthonormalBasis ι ℂ H
  | [] => e
  | g :: gs => rotate (frame gs) (vector e g.1) g.2

lemma rationals (x : ℝ) : ∃ u : ℕ → ℚ, Tendsto (fun n => (u n : ℝ)) atTop (𝓝 x) := by
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp (Rat.denseRange_cast x)
  choose u hu using hv
  exact ⟨u,by simpa only [hu] using ht⟩

private lemma approximate_vector (v : H) :
    ∃ c : ℕ → ι → ℚ × ℚ, Tendsto (fun n => vector e (c n)) atTop (𝓝 v) := by
  let z := fun i => (e.repr v).ofLp i
  choose a ha using fun i => rationals (z i).re
  choose b hb using fun i => rationals (z i).im
  refine ⟨fun n i => (a i n,b i n), ?_⟩
  conv_rhs => rw [← e.sum_repr v]
  refine tendsto_finsetSum _ fun i _ => Tendsto.smul ?_ tendsto_const_nhds
  have h := (Complex.continuous_ofReal.tendsto _ |>.comp (ha i)).add
    ((Complex.continuous_ofReal.tendsto _ |>.comp (hb i)).mul_const Complex.I)
  simpa only [Complex.re_add_im,Function.comp_apply,Complex.ofReal_ratCast] using h

private lemma extend_word {b : OrthonormalBasis ι ℂ H} {v : H} {t : ℝ} (hp : pole v t ≠ 0)
    {w : ℕ → List (Gate ι)} (hw : ∀ i, Tendsto (fun n => frame e (w n) i) atTop (𝓝 (b i))) :
    ∃ w' : ℕ → List (Gate ι), (∀ n, (w' n).length = (w n).length + 1) ∧
      ∀ i, Tendsto (fun n => frame e (w' n) i) atTop (𝓝 (rotate b v t i)) := by
  obtain ⟨c,hc⟩ := approximate_vector e v
  obtain ⟨u,hu⟩ := rationals t
  refine ⟨fun n => (c n,u n) :: w n,fun _ => rfl,fun i => ?_⟩
  have hz := ((hc.inner (𝕜 := ℂ) hc).div_const 2).add
    ((Complex.continuous_ofReal.tendsto _ |>.comp hu).mul_const Complex.I)
  simp only [frame,rotate_apply,turn]
  exact (hw i).sub (((hc.inner (𝕜 := ℂ) (hw i)).div hz hp).smul hc)

private lemma partial_frame (f : OrthonormalBasis ι ℂ H) (s : Finset ι) :
    ∃ (b : OrthonormalBasis ι ℂ H) (w : ℕ → List (Gate ι)),
      (∀ i ∈ s, b i = f i) ∧ (∀ n, (w n).length ≤ s.card) ∧
      ∀ i, Tendsto (fun n => frame e (w n) i) atTop (𝓝 (b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨e,fun _ => [],by simp,by simp,fun i => by simp [frame]⟩
  | @insert i s hi ih =>
    obtain ⟨b,w,hb,hl,hw⟩ := ih
    rw [card_insert_of_notMem hi]
    by_cases h : b i = f i
    · exact ⟨b,w,by rw [forall_mem_insert]; exact ⟨h,hb⟩,fun n => (hl n).trans (Nat.le_succ _),hw⟩
    obtain ⟨t,hp,ht⟩ := align (b.orthonormal.1 i) (f.orthonormal.1 i) h
    obtain ⟨w',hl',hw'⟩ := extend_word e hp hw
    refine ⟨rotate b (b i - f i) t,w',?_,fun n => (hl' n).trans_le (Nat.succ_le_succ (hl n)),hw'⟩
    rw [forall_mem_insert]
    refine ⟨by rw [rotate_apply,ht],fun j hj => ?_⟩
    have hij : i ≠ j := fun he => hi (he ▸ hj)
    have hz : inner ℂ (b i - f i) (b j) = 0 := by
      rw [inner_sub_left, b.orthonormal.2 hij, hb j hj, f.orthonormal.2 hij,sub_zero]
    rw [rotate_apply,turn,hz,zero_div,zero_smul,sub_zero,hb j hj]

/-- At most one update per dimension is sufficient for density. -/
lemma approximate_frame (f : OrthonormalBasis ι ℂ H) :
    ∃ w : ℕ → List (Gate ι), (∀ n, (w n).length ≤ Fintype.card ι) ∧
      ∀ i, Tendsto (fun n => frame e (w n) i) atTop (𝓝 (f i)) := by
  obtain ⟨b,w,hb,hl,hw⟩ := partial_frame e f univ
  exact ⟨w,hl,fun i => (hb i (mem_univ i)) ▸ hw i⟩

end
end QuantumRelaxation.Grid
