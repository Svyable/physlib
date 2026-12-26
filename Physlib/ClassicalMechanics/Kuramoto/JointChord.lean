/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.ClassicalMechanics.Kuramoto.SignedDetour
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Joint chord stiffness on a positive tree

Positive tree coordinates expose the shared cost of negative chords.

## i. Overview

Every normalized drop vector is reachable on a positive tree. Signed
walk incidence gives the exact action of the negative chords on these
coordinates. The finite signed energy is nonnegative precisely when
the resulting rectangular matrix is an operator contraction.

## ii. Key results

- `normalizedDrops_surjective`: actual tree coordinates.
- `signedEnergy_eq_jointForm`: exact energy identity.
- `signedEnergy_nonneg_iff_jointNorm`: sharp joint criterion.
- `jointNorm_iff_gramEigenvalues`: Gram spectral criterion.

## iii. Table of contents

- A. Positive tree coordinates
- B. Signed walk incidence and energy
- C. Joint spectral condition

## iv. References

* Bronski, DeVille and Ferguson, Graph homology and stability of
  coupled oscillator networks, arXiv:1508.01507.
* Zelazo and Bürger, On the definiteness of the weighted Laplacian
  and its connection to effective resistance, CDC (2014).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace ClassicalMechanics.KuramotoNetwork

variable {ι : Type} [Fintype ι] [LinearOrder ι] (S : KuramotoNetwork ι)

/-!
## A. Positive tree coordinates
-/

/-- The positively stiff unordered pairs, oriented by the vertex order. -/
noncomputable def positivePairs (θ : ι → ℝ) : Finset (ι × ι) :=
  (orientedPairs ι).filter fun e ↦ 0 < S.stiffness θ e.1 e.2

/-- The strictly negatively stiff unordered pairs, with the same orientation. -/
noncomputable def negativePairs (θ : ι → ℝ) : Finset (ι × ι) :=
  (orientedPairs ι).filter fun e ↦ S.stiffness θ e.1 e.2 < 0

private lemma pos_mem (θ : ι → ℝ) (e : S.positivePairs θ) :
    0 < S.stiffness θ e.val.1 e.val.2 :=
  (Finset.mem_filter.mp e.property).2

private lemma neg_mem (θ : ι → ℝ) (e : S.negativePairs θ) :
    S.stiffness θ e.val.1 e.val.2 < 0 :=
  (Finset.mem_filter.mp e.property).2

private lemma pos_order (θ : ι → ℝ) (e : S.positivePairs θ) :
    e.val.1 < e.val.2 :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp e.property).1).2

/-- Square-root weighted edge drops of the actual phase perturbation. -/
noncomputable def normalizedDrops (θ x : ι → ℝ) : S.positivePairs θ → ℝ :=
  fun e ↦ Real.sqrt (S.stiffness θ e.val.1 e.val.2) * (x e.val.1 - x e.val.2)

/-- Every normalized drop vector on the positive tree is realized by a potential. -/
lemma normalizedDrops_surjective (θ : ι → ℝ) (G : SimpleGraph ι) (hG : G.IsTree)
    (root : ι) (hcover : ∀ i j, G.Adj i j ↔ edgeRep i j ∈ S.positivePairs θ) :
    Function.Surjective (S.normalizedDrops θ) := by
  classical
  intro z
  let a (i j : ι) : ℝ := if h : (i,j) ∈ S.positivePairs θ then
    z ⟨(i,j), h⟩ / Real.sqrt (S.stiffness θ i j) else 0
  let δ (i j : ι) := a i j - a j i
  have hs (i j : ι) : δ i j = -δ j i := by dsimp [δ]; ring
  obtain ⟨x,hx⟩ := tree_potential_of_skew G hG root δ hs
  refine ⟨x, ?_⟩
  funext e
  have ho := S.pos_order θ e
  have hp := S.pos_mem θ e
  have hr : (e.val.2,e.val.1) ∉ S.positivePairs θ := by
    intro h
    exact (not_lt_of_ge ho.le) (S.pos_order θ ⟨_,h⟩)
  have ha : G.Adj e.val.1 e.val.2 := (hcover _ _).mpr
    (by simpa only [edgeRep, ite_eq_left ho] using e.property)
  change Real.sqrt (S.stiffness θ e.val.1 e.val.2) *
    (x e.val.1 - x e.val.2) = z e
  rw [hx _ _ ha]
  dsimp [δ,a]
  rw [dite_eq_left e.property, dite_eq_right hr, sub_zero]
  field_simp [(Real.sqrt_pos.mpr hp).ne']

/-!
## B. Signed walk incidence and energy
-/

omit [Fintype ι] in
/-- Sign of a dart relative to the increasing orientation of a tree edge. -/
def dartSign (i j : ι) (e : ι × ι) : ℝ :=
  if e = edgeRep i j then (if i < j then 1 else -1) else 0

omit [Fintype ι] in
/-- Signed incidence count of a walk with respect to an oriented edge. -/
noncomputable def walkIncidence {G : SimpleGraph ι} {i j : ι}
    (p : G.Walk i j) (e : ι × ι) : ℝ :=
  (p.darts.map fun d ↦ dartSign d.fst d.snd e).sum

omit [Fintype ι] in
private lemma sum_dartSign (P : Finset (ι × ι)) (i j : ι) (x : ι → ℝ)
    (h : edgeRep i j ∈ P) :
    (∑ e : P, dartSign i j e.val * (x e.val.1 - x e.val.2)) = x i - x j := by
  classical
  let e₀ : P := ⟨edgeRep i j,h⟩
  rw [Finset.sum_eq_single e₀]
  · dsimp [dartSign,e₀]
    rw [ite_eq_left rfl]
    unfold edgeRep
    split_ifs <;> ring
  · intro e _ hn
    have he : e.val ≠ edgeRep i j := fun he ↦ hn (Subtype.ext he)
    simp [dartSign,he]
  · simp

omit [Fintype ι] in
/-- Signed walk incidence telescopes exactly, with no assumption on walk length. -/
lemma sum_walkIncidence {G : SimpleGraph ι} {i j : ι}
    (p : G.Walk i j) (P : Finset (ι × ι)) (x : ι → ℝ)
    (hcover : ∀ u v, G.Adj u v → edgeRep u v ∈ P) :
    (∑ e : P, walkIncidence p e.val * (x e.val.1 - x e.val.2)) = x i - x j := by
  classical
  induction p with
  | nil => simp [walkIncidence]
  | cons ha p ih =>
    simp only [walkIncidence, SimpleGraph.Walk.darts_cons, List.map_cons,
      List.sum_cons, add_mul, Finset.sum_add_distrib]
    rw [sum_dartSign P _ _ x (hcover _ _ ha)]
    rw [show (∑ e : P, (p.darts.map fun d ↦ dartSign d.fst d.snd e.val).sum *
      (x e.val.1 - x e.val.2)) = _ from ih]
    ring

/-- Matrix of negatively stiff chord drops in normalized positive-edge coordinates. -/
noncomputable def jointChordMatrix (θ : ι → ℝ) {G : SimpleGraph ι}
    (p : ∀ c : S.negativePairs θ, G.Walk c.val.1 c.val.2) :
    Matrix (S.negativePairs θ) (S.positivePairs θ) ℝ :=
  fun c e ↦ Real.sqrt (-S.stiffness θ c.val.1 c.val.2) *
    walkIncidence (p c) e.val / Real.sqrt (S.stiffness θ e.val.1 e.val.2)

/-- The chord matrix recovers all negatively stiff normalized drops at once. -/
lemma jointChordMatrix_mulVec (θ x : ι → ℝ) {G : SimpleGraph ι}
    (p : ∀ c : S.negativePairs θ, G.Walk c.val.1 c.val.2)
    (hcover : ∀ i j, G.Adj i j → edgeRep i j ∈ S.positivePairs θ) :
    S.jointChordMatrix θ p *ᵥ S.normalizedDrops θ x =
      fun c ↦ Real.sqrt (-S.stiffness θ c.val.1 c.val.2) * (x c.val.1 - x c.val.2) := by
  classical
  funext c
  change (∑ e : S.positivePairs θ, S.jointChordMatrix θ p c e *
    S.normalizedDrops θ x e) = _
  calc
    _ = ∑ e : S.positivePairs θ, Real.sqrt (-S.stiffness θ c.val.1 c.val.2) *
        (walkIncidence (p c) e.val * (x e.val.1 - x e.val.2)) := by
      apply Finset.sum_congr rfl
      intro e _
      dsimp [jointChordMatrix,normalizedDrops]
      field_simp [(Real.sqrt_pos.mpr (S.pos_mem θ e)).ne']
    _ = _ := by
      rw [← Finset.mul_sum, sum_walkIncidence (p c) _ x hcover]

/-- Positive and negative normalized energies give the exact signed form. -/
lemma signedEnergy_eq_jointForm (θ x : ι → ℝ) {G : SimpleGraph ι}
    (p : ∀ c : S.negativePairs θ, G.Walk c.val.1 c.val.2)
    (hcover : ∀ i j, G.Adj i j → edgeRep i j ∈ S.positivePairs θ) :
    S.signedEnergy θ x = ‖WithLp.toLp 2 (S.normalizedDrops θ x)‖^2 -
      ‖WithLp.toLp 2 (S.jointChordMatrix θ p *ᵥ S.normalizedDrops θ x)‖^2 := by
  classical
  let f (e : ι × ι) := S.stiffness θ e.1 e.2 * (x e.1 - x e.2)^2
  have hpos : ‖WithLp.toLp 2 (S.normalizedDrops θ x)‖^2 =
      ∑ e ∈ S.positivePairs θ, f e := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ = ∑ e : S.positivePairs θ, f e.val := by
        apply Finset.sum_congr rfl
        intro e _
        change (Real.sqrt (S.stiffness θ e.val.1 e.val.2) *
          (x e.val.1 - x e.val.2))^2 = _
        rw [mul_pow, Real.sq_sqrt (S.pos_mem θ e).le]
      _ = _ := Finset.sum_attach _ _
  have hneg : ‖WithLp.toLp 2 (S.jointChordMatrix θ p *ᵥ S.normalizedDrops θ x)‖^2 =
      ∑ e ∈ S.negativePairs θ, -f e := by
    rw [S.jointChordMatrix_mulVec θ x p hcover, EuclideanSpace.real_norm_sq_eq]
    calc
      _ = ∑ e : S.negativePairs θ, -f e.val := by
        apply Finset.sum_congr rfl
        intro e _
        change (Real.sqrt (-S.stiffness θ e.val.1 e.val.2) *
          (x e.val.1 - x e.val.2))^2 = _
        rw [mul_pow, Real.sq_sqrt (neg_nonneg.mpr (S.neg_mem θ e).le)]
        dsimp [f]
        ring
      _ = _ := Finset.sum_attach (S.negativePairs θ) (fun e ↦ -f e)
  rw [hpos,hneg,Finset.sum_neg_distrib,sub_neg_eq_add]
  change (∑ e ∈ orientedPairs ι, f e) = _
  simp only [positivePairs, negativePairs, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rcases lt_trichotomy 0 (S.stiffness θ e.1 e.2) with h|h|h
  · simp [h,not_lt_of_ge h.le]
  · simp [f,← h]
  · simp [h,not_lt_of_ge h.le]

/-!
## C. Joint spectral condition
-/

/-- The joint form is nonnegative precisely when the chord matrix contracts all vectors. -/
lemma signedEnergy_nonneg_iff_jointNorm (θ : ι → ℝ) (G : SimpleGraph ι)
    (hG : G.IsTree) (root : ι)
    (p : ∀ c : S.negativePairs θ, G.Walk c.val.1 c.val.2)
    (hcover : ∀ i j, G.Adj i j ↔ edgeRep i j ∈ S.positivePairs θ) :
    (∀ x, 0 ≤ S.signedEnergy θ x) ↔ ‖S.jointChordMatrix θ p‖ ≤ 1 := by
  classical
  let A := S.jointChordMatrix θ p
  have hform x := S.signedEnergy_eq_jointForm θ x p
    (fun i j ha ↦ (hcover i j).mp ha)
  constructor
  · intro h
    rw [Matrix.l2_opNorm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    obtain ⟨x,hx⟩ := S.normalizedDrops_surjective θ G hG root hcover (WithLp.ofLp z)
    have hz := h x
    rw [hform x, hx] at hz
    have hn := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_nonneg.mp hz)
    simp only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLpLin_apply, one_mul]
    simpa only [WithLp.toLp_ofLp] using hn
  · intro h x
    have hn := A.l2_opNorm_mulVec (S.normalizedDrops θ x)
    have hle : ‖WithLp.toLp 2 (A *ᵥ S.normalizedDrops θ x)‖ ≤
        ‖WithLp.toLp 2 (S.normalizedDrops θ x)‖ :=
      hn.trans (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right h (norm_nonneg _))
    rw [hform x]
    exact sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle)

/-- Strict contraction makes every nonconstant perturbation strictly positive. -/
lemma signedEnergy_pos_of_jointNorm_lt (θ x : ι → ℝ) (G : SimpleGraph ι)
    (hG : G.IsTree)
    (p : ∀ c : S.negativePairs θ, G.Walk c.val.1 c.val.2)
    (hcover : ∀ i j, G.Adj i j ↔ edgeRep i j ∈ S.positivePairs θ)
    (hx : ∃ i j, x i ≠ x j) (h : ‖S.jointChordMatrix θ p‖ < 1) :
    0 < S.signedEnergy θ x := by
  classical
  let z := WithLp.toLp 2 (S.normalizedDrops θ x)
  have hz : 0 < ‖z‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have he (e : S.positivePairs θ) : x e.val.1 - x e.val.2 = 0 := by
      have hzero := congrArg (fun v : EuclideanSpace ℝ (S.positivePairs θ) ↦ v e) hz
      change Real.sqrt (S.stiffness θ e.val.1 e.val.2) *
        (x e.val.1 - x e.val.2) = 0 at hzero
      exact (mul_eq_zero.mp hzero).resolve_left (Real.sqrt_pos.mpr (S.pos_mem θ e)).ne'
    obtain ⟨i,j,hij⟩ := hx
    obtain ⟨q,_,_⟩ := (hG.connected i j).exists_path_of_dist
    have htel := sum_walkIncidence q (S.positivePairs θ) x
      (fun u v ha ↦ (hcover u v).mp ha)
    simp only [he,mul_zero,Finset.sum_const_zero] at htel
    exact hij (sub_eq_zero.mp htel.symm)
  have hmul := (S.jointChordMatrix θ p).l2_opNorm_mulVec (S.normalizedDrops θ x)
  have hlt := hmul.trans_lt (mul_lt_mul_of_pos_right h hz)
  rw [one_mul] at hlt
  rw [S.signedEnergy_eq_jointForm θ x p (fun i j ha ↦ (hcover i j).mp ha)]
  exact sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hlt)

/-- Gram eigenvalues price simultaneous overlaps, not merely individual detours. -/
lemma jointNorm_iff_gramEigenvalues {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    ‖A‖ ≤ 1 ↔ ∀ i, (Matrix.isHermitian_mul_conjTranspose_self A).eigenvalues i ≤ 1 := by
  let hG := Matrix.isHermitian_mul_conjTranspose_self A
  have hn : ‖A * Aᴴ‖ = ‖A‖ * ‖A‖ := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self Aᴴ
    rwa [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at h
  have hd : ‖A * Aᴴ‖ = ‖hG.eigenvalues‖ := by
    conv_lhs => rw [hG.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
      Matrix.l2_opNorm_diagonal]
    rfl
  rw [← sq_le_sq₀ (norm_nonneg A) zero_le_one, one_pow, pow_two, ← hn, hd,
    pi_norm_le_iff_of_nonneg zero_le_one]
  change (∀ i, ‖hG.eigenvalues i‖ ≤ 1) ↔ ∀ i, hG.eigenvalues i ≤ 1
  have hp (i : m) : 0 ≤ hG.eigenvalues i :=
    Matrix.eigenvalues_self_mul_conjTranspose_nonneg A i
  simp only [Real.norm_eq_abs, abs_of_nonneg (hp _)]

/-- Nonnegativity of the actual signed energy is equivalent to every Gram eigenvalue
being at most one. The empty negative-chord index is included. -/
lemma signedEnergy_nonneg_iff_gramEigenvalues (θ : ι → ℝ) (G : SimpleGraph ι)
    (hG : G.IsTree) (root : ι)
    (p : ∀ c : S.negativePairs θ, G.Walk c.val.1 c.val.2)
    (hcover : ∀ i j, G.Adj i j ↔ edgeRep i j ∈ S.positivePairs θ) :
    (∀ x, 0 ≤ S.signedEnergy θ x) ↔
      ∀ i, (Matrix.isHermitian_mul_conjTranspose_self (S.jointChordMatrix θ p)).eigenvalues i
        ≤ 1 :=
  (S.signedEnergy_nonneg_iff_jointNorm θ G hG root p hcover).trans
    (jointNorm_iff_gramEigenvalues (S.jointChordMatrix θ p))

end ClassicalMechanics.KuramotoNetwork
