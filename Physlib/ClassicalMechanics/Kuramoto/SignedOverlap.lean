/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.ClassicalMechanics.Kuramoto.JointChord

/-!
# Signed path overlap in the Kuramoto chord Gram matrix

The Gram matrix records the exact signed weighted intersection of chord paths.

## i. Overview

On the positive tree, the diagonal of the Gram matrix is the old
single-chord resistance tariff. For edge-disjoint simple detours the
off-diagonal entries vanish, making all separate resistance checks
jointly necessary and sufficient. For general walks the signed
incidence identity retains cancellation, including backtracking.

## ii. Key results

- `jointGram_apply`: signed weighted intersection formula.
- `walkIncidence_sq`: square equals edge membership on a simple path.
- `jointGram_diag`: exact resistance tariff on the diagonal.
- `signedEnergy_nonneg_iff_disjointTariffs`: exact composition criterion.

## iii. Table of contents

- A. Signed weighted overlap
- B. The simple-detour diagonal
- C. Edge-disjoint composition

## iv. References

The joint chord certificate is in
`Physlib.ClassicalMechanics.Kuramoto.JointChord`.
See also Bronski, DeVille and Ferguson, arXiv:1508.01507.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace ClassicalMechanics.KuramotoNetwork

variable {ι : Type} [Fintype ι] [LinearOrder ι] (S : KuramotoNetwork ι)

/-!
## A. Signed weighted overlap
-/

/-- The Gram matrix of the jointly normalized negatively stiff chords. -/
noncomputable def jointGram (θ : ι → ℝ) {G : SimpleGraph ι}
    (p : ∀ c : S.negativePairs θ, G.Walk c.val.1 c.val.2) :
    Matrix (S.negativePairs θ) (S.negativePairs θ) ℝ :=
  S.jointChordMatrix θ p * (S.jointChordMatrix θ p)ᴴ

private lemma positive_stiffness (θ : ι → ℝ) (e : S.positivePairs θ) :
    0 < S.stiffness θ e.val.1 e.val.2 :=
  (Finset.mem_filter.mp e.property).2

private lemma negative_stiffness (θ : ι → ℝ) (e : S.negativePairs θ) :
    S.stiffness θ e.val.1 e.val.2 < 0 :=
  (Finset.mem_filter.mp e.property).2

/-- Each Gram entry is the signed resistance-weighted path intersection. -/
lemma jointGram_apply (θ : ι → ℝ) {G : SimpleGraph ι}
    (p : ∀ c : S.negativePairs θ, G.Walk c.val.1 c.val.2)
    (c d : S.negativePairs θ) :
    S.jointGram θ p c d =
      Real.sqrt (-S.stiffness θ c.val.1 c.val.2) *
        Real.sqrt (-S.stiffness θ d.val.1 d.val.2) *
        ∑ e : S.positivePairs θ,
          walkIncidence (p c) e.val * walkIncidence (p d) e.val /
            S.stiffness θ e.val.1 e.val.2 := by
  classical
  rw [jointGram, Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Matrix.conjTranspose_apply, star_trivial, jointChordMatrix]
  rw [div_mul_div_comm, ← pow_two, Real.sq_sqrt (S.positive_stiffness θ e).le]
  ring

omit [Fintype ι] in
private lemma dartList_incidence_sq {G : SimpleGraph ι} (l : List G.Dart) (e : ι × ι)
    (h : (l.map fun d ↦ edgeRep d.fst d.snd).Nodup) :
    (l.map fun d ↦ dartSign d.fst d.snd e).sum^2 =
      if e ∈ l.map (fun d ↦ edgeRep d.fst d.snd) then 1 else 0 := by
  classical
  induction l with
  | nil => simp
  | cons d l ih =>
    have hl := List.nodup_cons.mp h
    by_cases hd : e = edgeRep d.fst d.snd
    · have htail : e ∉ l.map (fun d ↦ edgeRep d.fst d.snd) := by
        simpa only [hd] using hl.1
      have hz : (l.map fun d ↦ dartSign d.fst d.snd e).sum = 0 :=
        sq_eq_zero_iff.mp (by simpa only [ite_eq_right htail] using ih hl.2)
      simp only [List.map_cons,List.sum_cons,List.mem_cons]
      rw [hz,add_zero]
      have hs : dartSign d.fst d.snd e = (if d.fst < d.snd then 1 else -1) := by
        rw [dartSign,ite_eq_left hd]
      rw [hs,ite_eq_left (Or.inl hd)]
      split_ifs <;> norm_num
    · simp only [List.map_cons,List.sum_cons,List.mem_cons]
      have hz : dartSign d.fst d.snd e = 0 := by rw [dartSign,ite_eq_right hd]
      rw [hz,zero_add]
      simpa only [hd,false_or] using ih hl.2

omit [Fintype ι] in
/-- For a detour without repeated unoriented edges, incidence squared is its edge indicator. -/
lemma walkIncidence_sq {G : SimpleGraph ι} {u v : ι} (p : G.Walk u v)
    (e : ι × ι) (h : (p.darts.map fun d ↦ edgeRep d.fst d.snd).Nodup) :
    walkIncidence p e ^ 2 =
      if e ∈ p.darts.map (fun d ↦ edgeRep d.fst d.snd) then 1 else 0 :=
  dartList_incidence_sq p.darts e h

/-!
## B. The simple-detour diagonal
-/

/-- A simple positive detour has exactly its own resistance in incidence-square coordinates. -/
lemma incidenceSquare_sum_eq_detourResistance (θ : ι → ℝ) {G : SimpleGraph ι}
    {u v : ι} (p : G.Walk u v)
    (hcover : ∀ i j, G.Adj i j → edgeRep i j ∈ S.positivePairs θ)
    (h : (p.darts.map fun d ↦ edgeRep d.fst d.snd).Nodup) :
    (∑ e : S.positivePairs θ, walkIncidence p e.val ^ 2 /
      S.stiffness θ e.val.1 e.val.2) = S.detourResistance θ p := by
  classical
  let L := p.darts.map fun d ↦ edgeRep d.fst d.snd
  let f (e : ι × ι) : ℝ := (S.stiffness θ e.1 e.2)⁻¹
  have hsub : L.toFinset ⊆ S.positivePairs θ := by
    intro e he
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    exact hcover _ _ d.adj
  have hfilter : (S.positivePairs θ).filter (fun e ↦ e ∈ L) = L.toFinset := by
    ext e
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨And.right, fun he ↦ ⟨hsub (List.mem_toFinset.mpr he),he⟩⟩
  calc
    _ = ∑ e : S.positivePairs θ, if e.val ∈ L then f e.val else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      rw [walkIncidence_sq p e.val h]
      change (if e.val ∈ L then 1 else 0) / _ = _
      split_ifs <;> simp [f,one_div]
    _ = ∑ e ∈ S.positivePairs θ, if e ∈ L then f e else 0 :=
      Finset.sum_attach (S.positivePairs θ) (fun e ↦ if e ∈ L then f e else 0)
    _ = ∑ e ∈ L.toFinset, f e := by rw [← Finset.sum_filter,hfilter]
    _ = (L.map f).sum := List.sum_toFinset f h
    _ = S.detourResistance θ p := by
      simp only [L,List.map_map,detourResistance]
      congr 1
      apply List.map_congr_left
      intro d _
      dsimp [f,edgeRep]
      split_ifs
      · rfl
      · rw [S.stiffness_symm θ d.snd d.fst]

/-- Every Gram diagonal entry recovers the corresponding resistance tariff exactly. -/
lemma jointGram_diag (θ : ι → ℝ) {G : SimpleGraph ι}
    (p : ∀ c : S.negativePairs θ, G.Walk c.val.1 c.val.2)
    (hcover : ∀ i j, G.Adj i j → edgeRep i j ∈ S.positivePairs θ)
    (c : S.negativePairs θ)
    (h : ((p c).darts.map fun d ↦ edgeRep d.fst d.snd).Nodup) :
    S.jointGram θ p c c = -S.stiffness θ c.val.1 c.val.2 * S.detourResistance θ (p c) := by
  rw [S.jointGram_apply, ← pow_two, Real.sq_sqrt (neg_nonneg.mpr
    (S.negative_stiffness θ c).le)]
  simp_rw [← pow_two]
  rw [S.incidenceSquare_sum_eq_detourResistance θ (p c) hcover h]

/-!
## C. Edge-disjoint composition
-/

/-- The off-diagonal entry of two edge-disjoint simple paths is zero. -/
lemma jointGram_zero_of_disjoint (θ : ι → ℝ) {G : SimpleGraph ι}
    (p : ∀ c : S.negativePairs θ, G.Walk c.val.1 c.val.2)
    (c d : S.negativePairs θ)
    (hc : ((p c).darts.map fun e ↦ edgeRep e.fst e.snd).Nodup)
    (hd : ((p d).darts.map fun e ↦ edgeRep e.fst e.snd).Nodup)
    (hdis : Disjoint ((p c).darts.map fun e ↦ edgeRep e.fst e.snd).toFinset
      ((p d).darts.map fun e ↦ edgeRep e.fst e.snd).toFinset) :
    S.jointGram θ p c d = 0 := by
  classical
  rw [S.jointGram_apply]
  have hsum : (∑ e : S.positivePairs θ, walkIncidence (p c) e.val *
      walkIncidence (p d) e.val / S.stiffness θ e.val.1 e.val.2) = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    by_cases he : e.val ∈ (p c).darts.map (fun a ↦ edgeRep a.fst a.snd)
    · have hne : e.val ∉ (p d).darts.map (fun a ↦ edgeRep a.fst a.snd) :=
        fun hn ↦ Finset.disjoint_left.mp hdis
          (List.mem_toFinset.mpr he) (List.mem_toFinset.mpr hn)
      have hz : walkIncidence (p d) e.val = 0 :=
        sq_eq_zero_iff.mp (by
          simpa only [ite_eq_right hne] using (walkIncidence_sq (p d) e.val hd))
      rw [hz,mul_zero,zero_div]
    · have hz : walkIncidence (p c) e.val = 0 :=
        sq_eq_zero_iff.mp (by
          simpa only [ite_eq_right he] using (walkIncidence_sq (p c) e.val hc))
      rw [hz,zero_mul,zero_div]
  rw [hsum,mul_zero]

/-- Pairwise edge-disjoint simple detours give the diagonal resistance ledger. -/
lemma jointGram_eq_diagonal_of_disjoint (θ : ι → ℝ) {G : SimpleGraph ι}
    (p : ∀ c : S.negativePairs θ, G.Walk c.val.1 c.val.2)
    (hcover : ∀ i j, G.Adj i j → edgeRep i j ∈ S.positivePairs θ)
    (hs : ∀ c, ((p c).darts.map fun d ↦ edgeRep d.fst d.snd).Nodup)
    (hdis : ∀ c d, c ≠ d →
      Disjoint ((p c).darts.map fun e ↦ edgeRep e.fst e.snd).toFinset
        ((p d).darts.map fun e ↦ edgeRep e.fst e.snd).toFinset) :
    S.jointGram θ p = Matrix.diagonal
      (fun c ↦ -S.stiffness θ c.val.1 c.val.2 * S.detourResistance θ (p c)) := by
  classical
  ext c d
  by_cases he : c = d
  · subst d
    rw [Matrix.diagonal_apply_eq, S.jointGram_diag θ p hcover c (hs c)]
  · rw [Matrix.diagonal_apply_ne _ he,
      S.jointGram_zero_of_disjoint θ p c d (hs c) (hs d) (hdis c d he)]

private lemma jointGram_norm (θ : ι → ℝ) {G : SimpleGraph ι}
    (p : ∀ c : S.negativePairs θ, G.Walk c.val.1 c.val.2) :
    ‖S.jointGram θ p‖ = ‖S.jointChordMatrix θ p‖^2 := by
  classical
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (S.jointChordMatrix θ p)ᴴ
  simpa only [jointGram,Matrix.conjTranspose_conjTranspose,
    Matrix.l2_opNorm_conjTranspose,pow_two] using h

/-- On a positive tree, pairwise edge-disjoint simple detours make their separate
resistance tariffs jointly necessary and sufficient for nonnegative signed energy. -/
lemma signedEnergy_nonneg_iff_disjointTariffs (θ : ι → ℝ) (G : SimpleGraph ι)
    (hG : G.IsTree) (root : ι)
    (p : ∀ c : S.negativePairs θ, G.Walk c.val.1 c.val.2)
    (hcover : ∀ i j, G.Adj i j ↔ edgeRep i j ∈ S.positivePairs θ)
    (hs : ∀ c, ((p c).darts.map fun d ↦ edgeRep d.fst d.snd).Nodup)
    (hdis : ∀ c d, c ≠ d →
      Disjoint ((p c).darts.map fun e ↦ edgeRep e.fst e.snd).toFinset
        ((p d).darts.map fun e ↦ edgeRep e.fst e.snd).toFinset) :
    (∀ x, 0 ≤ S.signedEnergy θ x) ↔
      ∀ c, -S.stiffness θ c.val.1 c.val.2 * S.detourResistance θ (p c) ≤ 1 := by
  classical
  have hc := fun i j (ha : G.Adj i j) ↦ (hcover i j).mp ha
  rw [S.signedEnergy_nonneg_iff_jointNorm θ G hG root p hcover,
    ← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← S.jointGram_norm θ p,
    S.jointGram_eq_diagonal_of_disjoint θ p hc hs hdis,
    Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  have hnonneg (c : S.negativePairs θ) :
      0 ≤ -S.stiffness θ c.val.1 c.val.2 * S.detourResistance θ (p c) := by
    have hR : 0 ≤ S.detourResistance θ (p c) := by
      unfold detourResistance
      apply List.sum_nonneg
      intro a ha
      obtain ⟨d,_,rfl⟩ := List.mem_map.mp ha
      have hp := S.positive_stiffness θ ⟨edgeRep d.fst d.snd, hc _ _ d.adj⟩
      have he : 0 < S.stiffness θ d.fst d.snd := by
        unfold edgeRep at hp
        split_ifs at hp
        · exact hp
        · rwa [S.stiffness_symm θ d.snd d.fst] at hp
      exact inv_nonneg.mpr he.le
    exact mul_nonneg (neg_nonneg.mpr (S.negative_stiffness θ c).le) hR
  simp only [Real.norm_eq_abs, abs_of_nonneg (hnonneg _)]

end ClassicalMechanics.KuramotoNetwork
