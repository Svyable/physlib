/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.OptimalEntropy

/-!
# Sharp quantum entropy decay for symmetric two-level jumps

Energy exchange competes with phase damping, with two distinct extremizing bases.

## i. Overview

The reference state is maximally mixed. Both exchange rates equal a, while
the two diagonal jump intensities b and c are independent. The best coefficient
is the smaller of 4a and 2a + b + c.

## ii. Key results

- `factorization` separates the basis and eigenvalue dependence.
- `exact_qubit` evaluates the optimal constant.
- `strict_qubit` excludes nonstationary equality for positive exchange.

## iii. Table of contents

- A. The binary entropy ratio
- B. Two-level reduction
- C. Extremizing bases

## iv. References

The normalization is entropy production divided by relative entropy.
-/

@[expose] public section
noncomputable section

open Finset Real
namespace QuantumRelaxation.Qubit

/-! ## A. The binary entropy ratio -/

/-- Relative entropy of a binary spectrum of bias u. -/
def binary (u : ℝ) := ((1 + u) * log (1 + u) + (1 - u) * log (1 - u)) / 2

/-- Logarithm of the ratio of the two eigenvalues. -/
def odds (u : ℝ) := log (1 + u) - log (1 - u)

private lemma rise {f d : ℝ → ℝ} (hz : f 0 = 0)
    (hd : ∀ u ∈ Set.Ico (0 : ℝ) 1, HasDerivAt f (d u) u)
    (hp : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < d u) {u : ℝ} (hu : 0 < u) (h : u < 1) :
    0 < f u := by
  have hs : StrictMonoOn f (Set.Ico 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    rw [interior_Ico]
    intro x hx
    rw [(hd x ⟨hx.1.le,hx.2⟩).deriv]
    exact hp x hx
  simpa only [hz] using hs (Set.left_mem_Ico.mpr zero_lt_one) ⟨hu.le,h⟩ hu

private lemma od {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    HasDerivAt odds (1 / (1 + u) + 1 / (1 - u)) u := by
  obtain ⟨h,h'⟩ := hu
  have a := ((hasDerivAt_id' u).const_add 1).log (by dsimp; linarith)
  have b := ((hasDerivAt_id' u).const_sub 1).log (by dsimp; linarith)
  convert a.sub b using 1 <;> first | rfl | ring

private lemma bd {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    HasDerivAt binary (odds u / 2) u := by
  obtain ⟨h,h'⟩ := hu
  have ha : 1 + u ≠ 0 := by linarith
  have hb : 1 - u ≠ 0 := by linarith
  have a := (hasDerivAt_id' u).const_add 1
  have b := (hasDerivAt_id' u).const_sub 1
  convert ((a.mul (a.log ha)).add (b.mul (b.log hb))).div_const 2 using 1 <;> try rfl
  unfold odds
  field_simp
  ring

private lemma slope {u : ℝ} (hu : 0 < u) (h : u < 1) :
    odds u < u * (1 / (1 + u) + 1 / (1 - u)) := by
  rw [← sub_pos]
  refine rise (f := fun x => x * (1 / (1 + x) + 1 / (1 - x)) - odds x)
    (d := fun x => x * (-1 / (1 + x)^2 + 1 / (1 - x)^2)) (by simp [odds]) ?_ ?_ hu h
  · intro x hx
    obtain ⟨a,b⟩ := hx
    have hl := (hasDerivAt_const x (1 : ℝ)).div ((hasDerivAt_id' x).const_add 1) (by dsimp; linarith)
    have hr := (hasDerivAt_const x (1 : ℝ)).div ((hasDerivAt_id' x).const_sub 1) (by dsimp; linarith)
    convert ((hasDerivAt_id' x).mul (hl.add hr)).sub (od ⟨a,b⟩) using 1
    simp only [Pi.add_apply, Pi.div_apply]
    ring
  · rintro x ⟨a,b⟩
    apply mul_pos a
    rw [neg_div, neg_add_eq_sub, sub_pos, one_div_lt_one_div (by positivity) (by positivity)]
    nlinarith

/-- Lower quadratic control of binary entropy. -/
lemma binary_lower {u : ℝ} (hu : 0 < u) (h : u < 1) :
    u ^ 2 / 2 < binary u := by
  have hl (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) : 0 < odds x - 2 * x := by
    refine rise (f := fun t => odds t - 2 * t)
      (d := fun t => 1 / (1 + t) + 1 / (1 - t) - 2) (by simp [odds]) ?_ ?_ hx.1 hx.2
    · intro t ht
      convert (od ht).sub ((hasDerivAt_id' t).const_mul 2) using 1
      ring
    · rintro t ⟨a,b⟩
      have : 0 < 1 - t := by linarith
      field_simp
      nlinarith
  rw [← sub_pos]
  refine rise (f := fun x => binary x - x ^ 2 / 2) (d := fun x => odds x / 2 - x)
    (by simp [binary]) ?_ (fun x hx => by linarith [hl x hx]) hu h
  intro x hx
  convert (bd hx).sub (((hasDerivAt_id' x).pow 2).div_const 2) using 1
  ring

private lemma binary_strict {u : ℝ} (hu : 0 < u) (h : u < 1) :
    4 * binary u < u * odds u := by
  rw [← sub_pos]
  refine rise (f := fun x => x * odds x - 4 * binary x)
    (d := fun x => x * (1 / (1 + x) + 1 / (1 - x)) - odds x)
    (by simp [binary]) ?_ (fun x hx => sub_pos.mpr (slope hx.1 hx.2)) hu h
  intro x hx
  convert ((hasDerivAt_id' x).mul (od hx)).sub ((bd hx).const_mul 4) using 1
  ring

/-- Upper score bound at positive bias. -/
lemma binary_upper {u : ℝ} (hu : 0 < u) (h : u < 1) :
    (1 - u) * (u * odds u) ≤ 4 * binary u := by
  have hl := log_le_sub_one_of_pos (show 0 < 1 + u by linarith)
  have hr := log_le_sub_one_of_pos (show 0 < (1 - u)⁻¹ by rw [inv_pos]; linarith)
  rw [log_inv] at hr
  have ht := mul_le_mul_of_nonneg_left hr (show 0 ≤ 1 - u by linarith)
  rw [mul_sub, mul_inv_cancel₀ (by linarith : 1 - u ≠ 0)] at ht
  have hh : (1 - u) * odds u ≤ 2 * u := by
    unfold odds
    nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ 1 - u by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hh hu.le, binary_lower hu h]

/-! ## B. Two-level reduction -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (e : OrthonormalBasis (Fin 2) ℂ H) (ρ : Density (Fin 2) H)

/-- Maximally mixed reference spectrum. -/
def half (_ : Fin 2) : ℝ := 1 / 2

/-- Exchange with independent on-site dephasing. -/
def rates (a b c : ℝ) (i j : Fin 2) := if i = j then (if i = 0 then b else c) else a

/-- Sharp rate. -/
def sharp (a b c : ℝ) := min (4 * a) (2 * a + b + c)

/-- Rate factor at overlap w. -/
def factor (a b c w : ℝ) := a + (b + c - 2 * a) * w * (1 - w)

private lemma coordinates :
    weights e ρ 0 1 = 1 - weights e ρ 0 0 ∧ weights e ρ 1 0 = 1 - weights e ρ 0 0 ∧
    weights e ρ 1 1 = weights e ρ 0 0 := by
  have h := rows e ρ 0
  have h' := rows e ρ 1
  have h'' := cols e ρ 0
  simp only [Fin.sum_univ_two] at h h' h''
  exact ⟨by linarith,by linarith,by linarith⟩

/-- The orientation and the eigenvalue bias separate exactly. -/
lemma factorization (a b c u : ℝ) (h0 : ρ.p 0 = (1 + u) / 2) (h1 : ρ.p 1 = (1 - u) / 2) :
    dissipation e ρ half (rates a b c) = factor a b c (weights e ρ 0 0) * (u * odds u) := by
  obtain ⟨hx,hy,hz⟩ := coordinates e ρ
  have h : ratio ρ half (0,0) = 1 + u := by simp [ratio, half, h0]
  have h' : ratio ρ half (0,1) = 1 - u := by simp [ratio, half, h1]
  have h2 : ratio ρ half (1,0) = 1 + u := h
  have h3 : ratio ρ half (1,1) = 1 - u := h'
  simp only [dissipation, ReversibleFlow.production, Fintype.sum_prod_type, Fin.sum_univ_two,
    h, h', h2, h3, conductance, ReversibleFlow.Overlap.edge, half, rates, hx, hy, hz,
    sub_self, mul_zero, zero_add, add_zero, ite_true, Fin.zero_ne_one,
    one_ne_zero, ite_false, factor, odds]
  ring

lemma binary_relative (u : ℝ) (h0 : ρ.p 0 = (1 + u) / 2) (h1 : ρ.p 1 = (1 - u) / 2)
    (hp : ∀ i, 0 < ρ.p i) : relative e ρ half = binary u := by
  obtain ⟨hx,hy,hz⟩ := coordinates e ρ
  have ha : 1 + u ≠ 0 := by linarith [hp 0]
  have hb : 1 - u ≠ 0 := by linarith [hp 1]
  simp only [relative, half, Fin.sum_univ_two, read, hx, hy, hz, h0, h1, binary,
    log_div ha two_ne_zero, log_div hb two_ne_zero, log_div one_ne_zero two_ne_zero, log_one]
  ring

private lemma factor_bound (a b c : ℝ) :
    sharp a b c ≤ 4 * factor a b c (weights e ρ 0 0) := by
  let w := weights e ρ 0 0
  have hw : 0 ≤ w := weights_nonneg e ρ 0 0
  have hw' : 0 ≤ 1 - w := (coordinates e ρ).1 ▸ weights_nonneg e ρ 0 1
  have hl : sharp a b c ≤ 4 * a := min_le_left _ _
  have hr : sharp a b c ≤ 2 * a + b + c := min_le_right _ _
  have hs := mul_le_mul_of_nonneg_right hl (sq_nonneg (2 * w - 1))
  have ht := mul_le_mul_of_nonneg_right hr (mul_nonneg hw hw')
  change _ ≤ 4 * factor a b c w
  unfold factor
  linarith

/-- Strict binary estimate for either sign of the bias. -/
lemma tilted {u : ℝ} (hl : -1 < u) (hr : u < 1) (hn : u ≠ 0) :
    0 < binary u ∧ 4 * binary u < u * odds u := by
  rcases lt_or_gt_of_ne hn with h | h
  · have hu : 0 < -u := by linarith
    have hh : -u < 1 := by linarith
    have he : binary (-u) = binary u := by simp [binary, sub_eq_add_neg, add_comm]
    have ho : odds (-u) = -odds u := by simp [odds, sub_eq_add_neg, add_comm]
    have h1 := binary_lower hu hh
    have h2 := binary_strict hu hh
    rw [he] at h1
    rw [he, ho, neg_mul_neg] at h2
    exact ⟨lt_of_le_of_lt (by positivity) h1,h2⟩
  exact ⟨lt_of_le_of_lt (by positivity) (binary_lower h hr),binary_strict h hr⟩

variable {a b c : ℝ}

/-- At positive exchange the optimum is never achieved at positive entropy. -/
lemma strict_qubit (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hp : ∀ i, 0 < ρ.p i)
    (hne : 0 < relative e ρ half) :
    sharp a b c * relative e ρ half < dissipation e ρ half (rates a b c) := by
  let u := ρ.p 0 - ρ.p 1
  have hn := ρ.norm
  rw [Fin.sum_univ_two] at hn
  have h0 : ρ.p 0 = (1 + u) / 2 := by unfold u; linarith
  have h1 : ρ.p 1 = (1 - u) / 2 := by unfold u; linarith
  rw [binary_relative e ρ u h0 h1 hp] at hne ⊢
  rw [factorization e ρ a b c u h0 h1]
  have hu : u ≠ 0 := by intro h; simp [h,binary] at hne
  have hs := (tilted (by linarith [hp 0] : -1 < u) (by linarith [hp 1]) hu).2
  have hf := factor_bound e ρ a b c
  have hx : 0 < sharp a b c := lt_min (by linarith) (by linarith)
  have hy : 0 < factor a b c (weights e ρ 0 0) := by linarith
  linarith [mul_lt_mul_of_pos_left hs hy, mul_le_mul_of_nonneg_right hf hne.le]

/-! ## C. Extremizing bases -/

private lemma balanced :
    ∃ f : OrthonormalBasis (Fin 2) ℂ H, ‖inner ℂ (e 0) (f 0)‖ ^ 2 = 1 / 2 := by
  let z : ℂ := (1 + Complex.I) / 2
  let v := fun i : Fin 2 => z • (e 0 + (if i = 0 then e 1 else -e 1))
  have hz : z * (starRingEnd ℂ) z = 1 / 2 := by
    norm_num [z, Complex.ext_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply]
  have ho : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [v, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
        inner_neg_left, inner_neg_right, orthonormal_iff_ite.mp e.orthonormal,
        Fin.zero_eta, Fin.mk_one, ite_true, ite_false, one_ne_zero, Fin.zero_ne_one] <;>
      first | ring1 | linear_combination 2 * hz
  have hsp := ho.linearIndependent.span_eq_top_of_card_eq_finrank
    (Module.finrank_eq_card_basis e.toBasis).symm
  refine ⟨OrthonormalBasis.mk ho hsp.ge, ?_⟩
  rw [OrthonormalBasis.coe_mk]
  simp [v, inner_smul_right, inner_add_right, orthonormal_iff_ite.mp e.orthonormal]
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at hz
  rw [one_div] at hz
  apply Complex.ofReal_injective
  push_cast at hz ⊢
  exact hz

/-- Select the diagonal or equally overlapping basis according to the slower mode. -/
lemma optimal_basis (a b c : ℝ) :
    ∃ f : OrthonormalBasis (Fin 2) ℂ H,
      4 * factor a b c (‖inner ℂ (e 0) (f 0)‖ ^ 2) = sharp a b c := by
  rcases le_total (4 * a) (2 * a + b + c) with hl | hr
  · refine ⟨e,?_⟩
    simp [sharp, min_eq_left hl, factor, e.orthonormal.1]
  obtain ⟨f,hf⟩ := balanced e
  refine ⟨f,?_⟩
  rw [hf, sharp, min_eq_right hr, factor]
  ring

/-- Explicit faithful near-extremizers with prescribed spectral bias. -/
lemma biased_trial (a b c : ℝ) {u : ℝ} (hu : 0 < u) (h : u < 1) :
    ∃ x : Trial e half, x.val.p 0 = (1 + u) / 2 ∧ x.val.p 1 = (1 - u) / 2 ∧
      score (rates a b c) x = sharp a b c / 4 * (u * odds u) / binary u := by
  obtain ⟨f,hf⟩ := optimal_basis e a b c
  let p := fun i : Fin 2 => if i = 0 then (1 + u) / 2 else (1 - u) / 2
  have hp (i) : 0 < p i := by unfold p; split <;> linarith
  have hn : ∑ i, p i = 1 := by simp [Fin.sum_univ_two,p]; ring
  let τ : Density (Fin 2) H := ⟨f,p,fun i => (hp i).le,hn⟩
  have h0 : τ.p 0 = (1 + u) / 2 := rfl
  have h1 : τ.p 1 = (1 - u) / 2 := by simp [τ,p]
  have hd := binary_relative e τ u h0 h1 hp
  have he : 0 < relative e τ half := hd.symm ▸ (tilted (by linarith) h hu.ne').1
  refine ⟨⟨τ,hp,he⟩,h0,h1,?_⟩
  change dissipation e τ half (rates a b c) / relative e τ half = _
  rw [hd, factorization e τ a b c u h0 h1, ← hf]
  change factor a b c (weights e τ 0 0) * _ / _ = 4 * factor a b c (weights e τ 0 0) / _ * _ / _
  ring

/-- The sharp constant, with arbitrary diagonal jump intensities. -/
lemma exact_qubit (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    optimum e half (rates a b c) = sharp a b c := by
  have hq (i) : 0 < half i := by norm_num [half]
  have hr (i j) : 0 ≤ rates a b c i j := by unfold rates; split_ifs <;> linarith
  have := trial_exists e hq (by norm_num [Fin.sum_univ_two,half])
  apply le_antisymm
  · by_contra! ht
    let k := optimum e half (rates a b c)
    have hs : 0 < sharp a b c := lt_min (by linarith) (by linarith)
    have hk : 0 < k := hs.trans ht
    let u := (k - sharp a b c) / (2 * k)
    have hu : 0 < u := div_pos (sub_pos.mpr ht) (by positivity)
    have h : u < 1 := (div_lt_one (by positivity : 0 < 2 * k)).mpr (by linarith)
    obtain ⟨x,_,_,hx⟩ := biased_trial e a b c hu h
    have hl : k ≤ score (rates a b c) x := score_bound hq hr x
    rw [hx, le_div_iff₀ (tilted (by linarith) h hu.ne').1] at hl
    have ht' : k * (1 - u) ≤ sharp a b c := by
      apply le_of_mul_le_mul_right _ (tilted (by linarith) h hu.ne').1
      linarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h.le),
        mul_le_mul_of_nonneg_left (binary_upper hu h) hs.le]
    have he : u * (2 * k) = k - sharp a b c := div_mul_cancel₀ _ (by positivity)
    change sharp a b c < k at ht
    linarith
  · refine le_ciInf fun x => (le_div_iff₀ x.property.2).mpr ?_
    exact (strict_qubit e x.val ha hb hc x.property.1 x.property.2).le

/-- The prescribed biases approach the optimum with relative excess at most u/(1-u). -/
lemma matching_bias (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    {u : ℝ} (hu : 0 < u) (h : u < 1) :
    ∃ x : Trial e half, x.val.p 0 = (1 + u) / 2 ∧ x.val.p 1 = (1 - u) / 2 ∧
      sharp a b c < score (rates a b c) x ∧ score (rates a b c) x ≤ sharp a b c / (1 - u) := by
  obtain ⟨x,h0,h1,hx⟩ := biased_trial e a b c hu h
  refine ⟨x,h0,h1,(lt_div_iff₀ x.property.2).mpr
    (strict_qubit e _ ha hb hc x.property.1 x.property.2),?_⟩
  have hs : 0 < sharp a b c := lt_min (by linarith) (by linarith)
  rw [hx, div_le_div_iff₀ (tilted (by linarith) h hu.ne').1 (sub_pos.mpr h)]
  linarith [mul_le_mul_of_nonneg_left (binary_upper hu h) hs.le]

end QuantumRelaxation.Qubit
