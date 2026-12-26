/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.ClassicalMechanics.Kuramoto.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Signed linearized energy of finite Kuramoto networks

A single negative stiffness is priced against a simple positive detour.

## i. Overview

The stiffness is the physical nonnegative coupling times the cosine of
the phase difference. A negative stiffness is possible even with
positive couplings. The negative Jacobian's quadratic form counts
each undirected edge once. For one negative edge, a positive detour
bounds the negative term by the detour resistance times positive energy.

## ii. Key results

- `hasDerivAt_phaseVelocity_perturb`: actual directional derivative.
- `signedEnergy_eq_negative_linearized_form`: negative Jacobian pairing.
- `single_negative_detour_le`: simple positive detour certificate.

## iii. Table of contents

- A. Physical stiffness and directional derivatives
- B. Signed energy and detour bound

## iv. References

* Zelazo and Bürger, On the definiteness of the weighted Laplacian and
  its connection to effective resistance, CDC (2014), Theorem III.3.
* Bronski, DeVille and Ferguson, Graph homology and stability of
  coupled oscillator networks, arXiv:1508.01507.
* Weighted walk inequality adapted locally from Sven Hardy Benson,
  [Mathlib candidate #1](https://github.com/Svyable/mathlib4/pull/1),
  source pin e65db7ed787925de09f90aba842ac6a3cbf03bc3.
  No fork-only Mathlib dependency is introduced.
-/

@[expose] public section

namespace ClassicalMechanics.KuramotoNetwork

variable {ι : Type} [Fintype ι] (S : KuramotoNetwork ι)

/-!
## A. Physical stiffness and directional derivatives
-/

/-- The signed differential stiffness of the physical sine interaction. -/
noncomputable def stiffness (θ : ι → ℝ) (i j : ι) : ℝ :=
  S.coupling i j * Real.cos (θ j - θ i)

omit [Fintype ι] in
lemma stiffness_symm (θ : ι → ℝ) (i j : ι) :
    S.stiffness θ i j = S.stiffness θ j i := by
  rw [stiffness, stiffness, S.coupling_symm, ← neg_sub (θ i) (θ j), Real.cos_neg]

/-- The linear action of the actual phase Jacobian at a configuration. -/
noncomputable def linearizedVelocity (θ x : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, S.stiffness θ i j * (x j - x i)

/-- Differentiating the actual native phase vector field along a real
perturbation gives the signed stiffness action. -/
lemma hasDerivAt_phaseVelocity_perturb (θ x : ι → ℝ) (i : ι) :
    HasDerivAt (fun t : ℝ ↦ S.phaseVelocity (fun j ↦ θ j + t * x j) i)
      (S.linearizedVelocity θ x i) 0 := by
  have h (j : ι) :
      HasDerivAt (fun t : ℝ ↦ S.coupling i j *
        Real.sin ((θ j + t * x j) - (θ i + t * x i)))
        (S.stiffness θ i j * (x j - x i)) 0 := by
    have h₁ := ((hasDerivAt_id' (0 : ℝ)).mul_const (x j)).const_add (θ j)
    have h₂ := ((hasDerivAt_id' (0 : ℝ)).mul_const (x i)).const_add (θ i)
    have h₃ := ((h₁.sub h₂).sin).const_mul (S.coupling i j)
    simpa [stiffness, mul_assoc] using h₃
  exact ((HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ h j).const_add
    (S.frequency i))

variable [LinearOrder ι]

/-- Choose the increasing representative of an unordered pair. -/
def edgeRep (i j : ι) : ι × ι := if i < j then (i,j) else (j,i)

/-- All distinct vertex pairs, represented once in increasing order. -/
def orientedPairs (ι : Type) [Fintype ι] [LinearOrder ι] : Finset (ι × ι) :=
  (Finset.univ.product Finset.univ).filter fun e ↦ e.1 < e.2

/-- The negative Jacobian energy, counting each undirected pair once. -/
noncomputable def signedEnergy (θ x : ι → ℝ) : ℝ :=
  ∑ e ∈ orientedPairs ι, S.stiffness θ e.1 e.2 * (x e.1 - x e.2)^2

/-- The backbone energy excludes a specified negative edge. -/
noncomputable def backboneEnergy (θ x : ι → ℝ) (bad : ι × ι) : ℝ :=
  ∑ e ∈ (orientedPairs ι).erase bad, S.stiffness θ e.1 e.2 * (x e.1 - x e.2)^2

omit [Fintype ι] in
private lemma rep_stiffness (θ : ι → ℝ) (i j : ι) :
    S.stiffness θ (edgeRep i j).1 (edgeRep i j).2 = S.stiffness θ i j := by
  unfold edgeRep
  split_ifs
  · rfl
  · exact S.stiffness_symm θ j i

omit [Fintype ι] in
private lemma rep_energy (θ x : ι → ℝ) (i j : ι) :
    S.stiffness θ (edgeRep i j).1 (edgeRep i j).2 *
      (x (edgeRep i j).1 - x (edgeRep i j).2)^2 =
        S.stiffness θ i j * (x i - x j)^2 := by
  rw [S.rep_stiffness]
  unfold edgeRep
  split_ifs
  · rfl
  · ring

/-!
## B. Signed energy and detour bound
-/

/-- The signed energy is the quadratic pairing of the perturbation with
the negative actual phase Jacobian. -/
lemma signedEnergy_eq_negative_linearized_form (θ x : ι → ℝ) :
    S.signedEnergy θ x = -(∑ i, x i * S.linearizedVelocity θ x i) := by
  let f : ι → ι → ℝ := fun i j ↦ S.stiffness θ i j * (x i - x j)^2
  let g : ι → ι → ℝ := fun i j ↦ x i * S.stiffness θ i j * (x j - x i)
  have hf (i j : ι) : f i j = f j i := by
    dsimp [f]
    rw [S.stiffness_symm θ i j]
    ring
  have hdiag (i : ι) : f i i = 0 := by simp [f]
  have hg : (∑ i, ∑ j, g i j) = ∑ i, ∑ j, g j i := Finset.sum_comm
  have hpair (i j : ι) : -(g i j + g j i) = f i j := by
    dsimp [g, f]
    rw [S.stiffness_symm θ j i]
    ring
  have hfull : (∑ i, ∑ j, f i j) = -2 * (∑ i, ∑ j, g i j) := by
    have h : (∑ i, ∑ j, -(g i j + g j i)) = ∑ i, ∑ j, f i j :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hpair i j
    simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib] at h
    linarith
  have hs (i j : ι) :
      f i j = (if i < j then f i j else 0) + (if j < i then f i j else 0) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [h, not_lt_of_ge h.le]
    · subst j
      simp [hdiag]
    · simp [h, not_lt_of_ge h.le]
  have hrev : (∑ i, ∑ j, if j < i then f i j else 0) =
      ∑ i, ∑ j, if i < j then f i j else 0 := by
    calc
      _ = ∑ j, ∑ i, if j < i then f i j else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hf j i]
  have hor : S.signedEnergy θ x = ∑ i, ∑ j, if i < j then f i j else 0 := by
    simp only [signedEnergy, orientedPairs, Finset.sum_filter, f]
    exact Finset.sum_product _ _ (fun e ↦ if e.1 < e.2 then
      S.stiffness θ e.1 e.2 * (x e.1 - x e.2)^2 else 0)
  have hhalf : (∑ i, ∑ j, f i j) = 2 * S.signedEnergy θ x := by
    calc
      _ = ∑ i, ∑ j, ((if i < j then f i j else 0) + (if j < i then f i j else 0)) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hs i j
      _ = _ := by simp only [Finset.sum_add_distrib, hrev, ← hor]; ring
  have hvel : (∑ i, x i * S.linearizedVelocity θ x i) = ∑ i, ∑ j, g i j := by
    apply Finset.sum_congr rfl
    intro i _
    rw [linearizedVelocity, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [g]; ring
  rw [hvel]
  linarith

private lemma list_sum_eq_finset_sum {A : Type*} [DecidableEq A]
    (l : List A) (h : l.Nodup) (f : A → ℝ) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hn := List.nodup_cons.mp h
    rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert]
    · rw [ih hn.2]
    · simpa using hn.1

omit [Fintype ι] [LinearOrder ι] in
/-- Local replay of the pinned Mathlib candidate's walk telescoping
obligation, used only by the detour certificate. -/
private lemma walk_sum_darts_sub {G : SimpleGraph ι} {u v : ι}
    (p : G.Walk u v) (x : ι → ℝ) :
    (p.darts.map fun d ↦ x d.fst - x d.snd).sum = x u - x v := by
  induction p with
  | nil => simp
  | cons h p ih =>
    simp only [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons, ih]
    exact sub_add_sub_cancel _ _ _

omit [Fintype ι] [LinearOrder ι] in
/-- Local application of the pinned weighted walk inequality. -/
private lemma walk_weighted_bound {G : SimpleGraph ι} {u v : ι}
    (p : G.Walk u v) (x : ι → ℝ) (w : G.Dart → ℝ)
    (hw : ∀ d ∈ p.darts, 0 < w d) :
    (x u - x v)^2 ≤ (p.darts.map fun d ↦ (w d)⁻¹).sum *
      (p.darts.map fun d ↦ w d * (x d.fst - x d.snd)^2).sum := by
  let d (i : Fin p.darts.length) := p.darts[(i : ℕ)]
  have hs (f : G.Dart → ℝ) : (p.darts.map f).sum = ∑ i, f (d i) := by
    rw [← List.sum_ofFn, List.ofFn_getElem_eq_map]
  have hwd (i : Fin p.darts.length) : 0 < w (d i) :=
    hw _ (List.getElem_mem i.isLt)
  rw [← walk_sum_darts_sub p x]
  simp_rw [hs]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun i _ ↦ inv_nonneg.mpr (hwd i).le)
    (fun i _ ↦ mul_nonneg (hwd i).le (sq_nonneg _)) ?_
  intro i _
  rw [← mul_assoc, inv_mul_cancel₀ (hwd i).ne', one_mul]

/-- The resistance of a positive detour, with edge occurrences counted. -/
noncomputable def detourResistance (θ : ι → ℝ) {G : SimpleGraph ι} {u v : ι}
    (p : G.Walk u v) : ℝ :=
  (p.darts.map fun d ↦ (S.stiffness θ d.fst d.snd)⁻¹).sum

/-- Every edge of a simple positive detour is charged at most once.
The supplied walk has no repeated unoriented pair. The backbone may
contain additional nonnegative stiff edges. -/
lemma single_negative_detour_le (θ x : ι → ℝ) {G : SimpleGraph ι} {u v : ι}
    (p : G.Walk u v) (huv : u < v) (κ : ℝ) (hκ : 0 ≤ κ)
    (hbad : S.stiffness θ u v = -κ)
    (hgood : ∀ e ∈ (orientedPairs ι).erase (u,v), 0 ≤ S.stiffness θ e.1 e.2)
    (hpos : ∀ d ∈ p.darts, 0 < S.stiffness θ d.fst d.snd)
    (hinside : ∀ d ∈ p.darts, edgeRep d.fst d.snd ∈ (orientedPairs ι).erase (u,v))
    (honce : (p.darts.map fun d ↦ edgeRep d.fst d.snd).Nodup) :
    (1 - κ * S.detourResistance θ p) * S.backboneEnergy θ x (u,v) ≤
      S.signedEnergy θ x := by
  let L := p.darts.map fun d ↦ edgeRep d.fst d.snd
  let f : ι × ι → ℝ := fun e ↦ S.stiffness θ e.1 e.2 * (x e.1 - x e.2)^2
  have hsub : L.toFinset ⊆ (orientedPairs ι).erase (u,v) := by
    intro e he
    have hL : e ∈ L := List.mem_toFinset.mp he
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hL
    exact hinside d hd
  have hpath : (p.darts.map fun d ↦
      S.stiffness θ d.fst d.snd * (x d.fst - x d.snd)^2).sum ≤
        S.backboneEnergy θ x (u,v) := by
    calc
      _ = (L.map f).sum := by
        have he : (p.darts.map (fun d ↦
            S.stiffness θ d.fst d.snd * (x d.fst - x d.snd)^2)) =
            L.map f := by
          simp only [L, List.map_map]
          congr 1
          funext d
          exact (S.rep_energy θ x d.fst d.snd).symm
        rw [he]
      _ = ∑ e ∈ L.toFinset, f e := list_sum_eq_finset_sum L honce f
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun e he _ ↦ mul_nonneg (hgood e he) (sq_nonneg _))
  have hR : 0 ≤ S.detourResistance θ p := by
    unfold detourResistance
    apply List.sum_nonneg
    intro a ha
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
    exact inv_nonneg.mpr (hpos d hd).le
  have hw := walk_weighted_bound p x (fun d ↦ S.stiffness θ d.fst d.snd) hpos
  have he : (x u - x v)^2 ≤ S.detourResistance θ p * S.backboneEnergy θ x (u,v) :=
    hw.trans (mul_le_mul_of_nonneg_left hpath hR)
  have hb : (u,v) ∈ orientedPairs ι := by simp [orientedPairs, huv]
  have hsplit : S.signedEnergy θ x =
      S.backboneEnergy θ x (u,v) - κ * (x u - x v)^2 := by
    unfold signedEnergy backboneEnergy
    have h := Finset.sum_erase_add (orientedPairs ι) f hb
    change (∑ e ∈ (orientedPairs ι).erase (u,v), f e) + f (u,v) =
      ∑ e ∈ orientedPairs ι, f e at h
    rw [← h]
    dsimp [f]
    rw [hbad]
    ring
  rw [hsplit]
  nlinarith [mul_le_mul_of_nonneg_left he hκ]


/-- A single nonzero potential difference on a positive backbone edge
makes the total backbone energy strictly positive. -/
lemma backboneEnergy_pos_of_edge_diff (θ x : ι → ℝ) (bad e : ι × ι)
    (hgood : ∀ q ∈ (orientedPairs ι).erase bad, 0 ≤ S.stiffness θ q.1 q.2)
    (he : e ∈ (orientedPairs ι).erase bad)
    (hw : 0 < S.stiffness θ e.1 e.2) (hx : x e.1 ≠ x e.2) :
    0 < S.backboneEnergy θ x bad := by
  unfold backboneEnergy
  exact (mul_pos hw (sq_pos_of_ne_zero (sub_ne_zero.mpr hx))).trans_le
    (Finset.single_le_sum (f := fun q ↦
      S.stiffness θ q.1 q.2 * (x q.1 - x q.2)^2)
      (fun q hq ↦ mul_nonneg (hgood q hq) (sq_nonneg _)) he)

end ClassicalMechanics.KuramotoNetwork
