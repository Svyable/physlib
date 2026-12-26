/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.ClassicalMechanics.Kuramoto.Cut
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp

/-!
# Exact bounded-flow realization on rooted Kuramoto forests

Bounded antisymmetric flows are realized by phase differences on tree-supported networks.

## i. Overview

With a rooted parent order, phase differences on edges can be prescribed
independently. Hence the attainable velocity vectors and total absolute
velocity errors agree exactly with those of the bounded antisymmetric-flow
relaxation. A cyclic three-vertex network shows that this converse cannot
hold without a support hypothesis.

## ii. Key results

- `exists_phases_of_boundedFlow`: construct phase lifts using arcsine.
- `exists_phases_of_isTree`: specialize to a standard simple graph tree.
- `attainable_velocity_iff_flow`: exact equality of attainable velocities.
- `attainable_error_iff_flow`: exact equality of attainable errors.
- `cut_optimal_phase_of_flow_witness`: lift an attaining cut certificate.
- `triangle_cut_feasible_no_lock`: feasible capacities do not imply locking
  on cyclic support.

## iii. Table of contents

- A. Bounded flows and rooted support
- B. Exact realization and optimization
  - B.1. Standard simple-graph trees
- C. A cyclic counterexample

## iv. References

* Dörfler, Chertkov and Bullo, Synchronization in complex oscillator networks
  and smart grids, PNAS 110 (2013), 2005–2010,
  [arXiv:1208.0045](https://arxiv.org/abs/1208.0045).
-/

@[expose] public section

namespace ClassicalMechanics.KuramotoNetwork

variable {ι : Type} [Fintype ι] [DecidableEq ι] (S : KuramotoNetwork ι)

/-!
## A. Bounded flows and rooted support
-/

/-- The antisymmetric flow into i from j fits the specified capacity. -/
structure IsBoundedFlow (f : ι → ι → ℝ) : Prop where
  skew : ∀ i j, f i j = -f j i
  bound : ∀ i j, |f i j| ≤ S.coupling i j

/-- A rooted forest presentation: a non-root parent has strictly smaller
rank, and every nonzero off-diagonal coupling joins a child and its parent.
Connectivity and positivity on all parent links are not required. -/
structure RootedSupport (parent : ι → ι) (rank : ι → ℕ) : Prop where
  decreases : ∀ i, parent i ≠ i → rank (parent i) < rank i
  edge : ∀ i j, i ≠ j → S.coupling i j ≠ 0 → parent j = i ∨ parent i = j

/-- The edge flows of an actual phase configuration. -/
noncomputable def phaseFlow (θ : ι → ℝ) (i j : ι) : ℝ :=
  S.coupling i j * Real.sin (θ j - θ i)

/-- The velocities of a prescribed flow, without phase-consistency constraints. -/
noncomputable def flowVelocity (f : ι → ι → ℝ) (i : ι) : ℝ :=
  S.frequency i + ∑ j, f i j

omit [Fintype ι] [DecidableEq ι] in
lemma phaseFlow_bounded (θ : ι → ℝ) : S.IsBoundedFlow (S.phaseFlow θ) := by
  constructor
  · intro i j
    unfold phaseFlow
    rw [S.coupling_symm i j, ← neg_sub (θ i) (θ j), Real.sin_neg, mul_neg]
  · intro i j
    rw [phaseFlow, abs_mul, abs_of_nonneg (S.coupling_nonneg i j)]
    exact mul_le_of_le_one_right (S.coupling_nonneg i j) (Real.abs_sin_le_one _)

omit [Fintype ι] [DecidableEq ι] in
lemma flow_eq_zero_of_coupling_eq_zero {f : ι → ι → ℝ} (hf : S.IsBoundedFlow f)
    {i j : ι} (h : S.coupling i j = 0) : f i j = 0 := by
  have hb := hf.bound i j
  rw [h] at hb
  exact abs_eq_zero.mp (le_antisymm hb (abs_nonneg _))

/-- Integrate a prescribed increment along the rooted parent links. -/
private noncomputable def rootPhase (parent : ι → ι) (rank : ι → ℕ)
    (hdepth : ∀ i, parent i ≠ i → rank (parent i) < rank i)
    (δ : ι → ℝ) (i : ι) : ℝ :=
  if _h : parent i = i then 0 else
    rootPhase parent rank hdepth δ (parent i) + δ i
termination_by rank i
decreasing_by exact hdepth i _h

omit [Fintype ι] in
private lemma rootPhase_sub (parent : ι → ι) (rank : ι → ℕ)
    (hdepth : ∀ i, parent i ≠ i → rank (parent i) < rank i)
    (δ : ι → ℝ) (i : ι) (hi : parent i ≠ i) :
    rootPhase parent rank hdepth δ i - rootPhase parent rank hdepth δ (parent i) = δ i := by
  have h : rootPhase parent rank hdepth δ i =
      rootPhase parent rank hdepth δ (parent i) + δ i := by
    rw [rootPhase, dite_eq_right hi]
  rw [h]
  ring

/-!
## B. Exact realization and optimization
-/

omit [Fintype ι] in
/-- Every bounded antisymmetric flow on rooted forest support is the
actual sine interaction of a phase configuration. Zero coupling forces
zero flow, and never requires division by a positive weight. -/
lemma exists_phases_of_boundedFlow {parent : ι → ι} {rank : ι → ℕ}
    (hroot : S.RootedSupport parent rank) (f : ι → ι → ℝ)
    (hf : S.IsBoundedFlow f) :
    ∃ θ : ι → ℝ, ∀ i j, S.phaseFlow θ i j = f i j := by
  let δ := fun j ↦ Real.arcsin (f (parent j) j / S.coupling (parent j) j)
  let θ := rootPhase parent rank hroot.decreases δ
  have hparent (j : ι) (hj : parent j ≠ j) : S.phaseFlow θ (parent j) j = f (parent j) j := by
    by_cases hk : S.coupling (parent j) j = 0
    · rw [phaseFlow, hk, zero_mul, S.flow_eq_zero_of_coupling_eq_zero hf hk]
    have hpos : 0 < S.coupling (parent j) j :=
      lt_of_le_of_ne (S.coupling_nonneg _ _) (Ne.symm hk)
    have hdiv : |f (parent j) j / S.coupling (parent j) j| ≤ 1 := by
      rw [abs_div, abs_of_pos hpos]
      exact (div_le_iff₀ hpos).2 (by simpa using hf.bound (parent j) j)
    have ht : θ j - θ (parent j) = δ j := rootPhase_sub _ _ _ _ _ hj
    rw [phaseFlow, ht, show δ j = Real.arcsin
      (f (parent j) j / S.coupling (parent j) j) from rfl,
      Real.sin_arcsin (abs_le.mp hdiv).1 (abs_le.mp hdiv).2]
    field_simp
  refine ⟨θ, fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst j
    have h := hf.skew i i
    have hz : f i i = 0 := by linarith
    simp [phaseFlow, hz]
  by_cases hk : S.coupling i j = 0
  · rw [phaseFlow, hk, zero_mul, S.flow_eq_zero_of_coupling_eq_zero hf hk]
  rcases hroot.edge i j hij hk with hp | hp
  · simpa only [hp] using hparent j (by simpa only [hp] using hij)
  · have he := hparent i (by simpa only [hp] using Ne.symm hij)
    rw [hp] at he
    calc
      _ = -S.phaseFlow θ j i := (S.phaseFlow_bounded θ).skew i j
      _ = -f j i := by rw [he]
      _ = f i j := (hf.skew i j).symm

/-- The exact set of velocity vectors: the flow relaxation does not lose
any phase constraints on rooted forest support. -/
lemma attainable_velocity_iff_flow {parent : ι → ι} {rank : ι → ℕ}
    (hroot : S.RootedSupport parent rank) (v : ι → ℝ) :
    (∃ θ : ι → ℝ, S.phaseVelocity θ = v) ↔
      ∃ f : ι → ι → ℝ, S.IsBoundedFlow f ∧ S.flowVelocity f = v := by
  constructor
  · rintro ⟨θ, hθ⟩
    exact ⟨S.phaseFlow θ, S.phaseFlow_bounded θ, hθ⟩
  · rintro ⟨f, hf, hv⟩
    obtain ⟨θ, hθ⟩ := S.exists_phases_of_boundedFlow hroot f hf
    refine ⟨θ, ?_⟩
    rw [← hv]
    funext i
    unfold phaseVelocity flowVelocity
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ hθ i j

/-- Equality of attainable total absolute velocity errors, not merely a
relaxation lower bound. In particular their infima are equal. -/
lemma attainable_error_iff_flow {parent : ι → ι} {rank : ι → ℕ}
    (hroot : S.RootedSupport parent rank) (Ω R : ℝ) :
    (∃ θ : ι → ℝ, (∑ i, |Ω - S.phaseVelocity θ i|) = R) ↔
      ∃ f : ι → ι → ℝ, S.IsBoundedFlow f ∧
        (∑ i, |Ω - S.flowVelocity f i|) = R := by
  constructor
  · rintro ⟨θ, hθ⟩
    exact ⟨S.phaseFlow θ, S.phaseFlow_bounded θ, hθ⟩
  · rintro ⟨f, hf, he⟩
    obtain ⟨θ, hθ⟩ := (S.attainable_velocity_iff_flow hroot (S.flowVelocity f)).2 ⟨f, hf, rfl⟩
    exact ⟨θ, by rw [hθ, he]⟩

/-- A bounded flow attaining a cut lower bound yields an actual global
minimizer among phase configurations. This is a certificate interface;
existence of a cut-optimal free flow is a separate flow-theory result. -/
lemma cut_optimal_phase_of_flow_witness {parent : ι → ι} {rank : ι → ℕ}
    (hroot : S.RootedSupport parent rank) (Ω : ℝ)
    (hΩ : (Fintype.card ι : ℝ) * Ω = ∑ i, S.frequency i)
    (A : Finset ι) (f : ι → ι → ℝ) (hf : S.IsBoundedFlow f)
    (hfit : (∑ i, |Ω - S.flowVelocity f i|) =
      2 * (|∑ i ∈ A, (Ω - S.frequency i)| - ∑ i ∈ A, ∑ j ∈ Aᶜ, S.coupling i j)) :
    ∃ θ : ι → ℝ,
      (∑ i, |Ω - S.phaseVelocity θ i|) =
        2 * (|∑ i ∈ A, (Ω - S.frequency i)| - ∑ i ∈ A, ∑ j ∈ Aᶜ, S.coupling i j) ∧
      ∀ φ : ι → ℝ, (∑ i, |Ω - S.phaseVelocity θ i|) ≤ ∑ i, |Ω - S.phaseVelocity φ i| := by
  obtain ⟨θ, hθ⟩ := (S.attainable_error_iff_flow hroot Ω _).2 ⟨f, hf, hfit⟩
  exact ⟨θ, hθ, fun φ ↦ hθ.le.trans (S.twice_cut_overload_le φ Ω hΩ A)⟩

/-- Any bounded antisymmetric flow supplying a common rotation rate
certifies the necessary cut bounds, irrespective of support. -/
lemma boundedFlow_locked_cut_le {f : ι → ι → ℝ} (hf : S.IsBoundedFlow f)
    (Ω : ℝ) (hlock : ∀ i, S.flowVelocity f i = Ω) (A : Finset ι) :
    |∑ i ∈ A, (Ω - S.frequency i)| ≤ ∑ i ∈ A, ∑ j ∈ Aᶜ, S.coupling i j := by
  have hz : ∑ i ∈ A, ∑ j ∈ A, f i j = 0 := by
    have he : (∑ i ∈ A, ∑ j ∈ A, f i j) = -(∑ i ∈ A, ∑ j ∈ A, f i j) := by
      calc
        _ = ∑ i ∈ A, ∑ j ∈ A, f j i := Finset.sum_comm
        _ = ∑ i ∈ A, ∑ j ∈ A, -f i j :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hf.skew j i
        _ = _ := by simp only [Finset.sum_neg_distrib]
    linarith
  have he : (∑ i ∈ A, (Ω - S.frequency i)) = ∑ i ∈ A, ∑ j ∈ Aᶜ, f i j := by
    calc
      _ = ∑ i ∈ A, ((∑ j ∈ A, f i j) + ∑ j ∈ Aᶜ, f i j) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← hlock i, flowVelocity, add_sub_cancel_left, Finset.sum_add_sum_compl A]
      _ = _ := by rw [Finset.sum_add_distrib, hz, zero_add]
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hf.bound i j)

/-- Exact cut-optimal total velocity error on two vertices, including
zero coupling. The optimal bounded flow is the mismatch clipped to its
capacity interval, and the rooted phase lift realizes it. -/
lemma two_vertex_exact_optimum (T : KuramotoNetwork Bool) (Ω : ℝ)
    (hΩ : 2 * Ω = T.frequency true + T.frequency false) :
    ∃ θ : Bool → ℝ,
      (∑ i, |Ω - T.phaseVelocity θ i|) =
        2 * max 0 (|Ω - T.frequency true| - T.coupling true false) ∧
      ∀ φ : Bool → ℝ, (∑ i, |Ω - T.phaseVelocity θ i|) ≤ ∑ i, |Ω - T.phaseVelocity φ i| := by
  let parent : Bool → Bool := fun _ ↦ true
  let rank : Bool → ℕ := fun i ↦ if i then 0 else 1
  have hroot : T.RootedSupport parent rank := by
    constructor
    · intro i hi
      cases i <;> simp [parent, rank] at *
    · intro i j hij _
      cases i <;> cases j <;> simp [parent] at *
  let K := T.coupling true false
  let q := Ω - T.frequency true
  let c := max (-K) (min K q)
  have hK : 0 ≤ K := T.coupling_nonneg true false
  have hc : |c| ≤ K :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclip : |q - c| = max 0 (|q| - K) := by
    dsimp only [c]
    by_cases ha : q < -K
    · rw [min_eq_right (show q ≤ K by linarith),
        max_eq_left (le_of_lt ha), abs_of_nonpos (show q - -K ≤ 0 by linarith),
        abs_of_nonpos (show q ≤ 0 by linarith),
        max_eq_right (show 0 ≤ -q - K by linarith)]
      ring
    by_cases hb : K < q
    · rw [min_eq_left (le_of_lt hb), max_eq_right (show -K ≤ K by linarith),
        abs_of_nonneg (show 0 ≤ q - K by linarith),
        abs_of_nonneg (show 0 ≤ q by linarith),
        max_eq_right (show 0 ≤ q - K by linarith)]
    have hlo : -K ≤ q := le_of_not_gt ha
    have hhi : q ≤ K := le_of_not_gt hb
    rw [min_eq_right hhi, max_eq_right hlo, sub_self, abs_zero,
      max_eq_left (sub_nonpos.mpr (abs_le.mpr ⟨hlo, hhi⟩))]
  let f : Bool → Bool → ℝ := fun i j ↦ if i = j then 0 else if i then c else -c
  have hf : T.IsBoundedFlow f := by
    constructor
    · intro i j
      cases i <;> cases j <;> simp [f]
    · intro i j
      cases i <;> cases j
      · simp [f, T.coupling_nonneg]
      · simpa [f, K, T.coupling_symm false true] using hc
      · simpa [f, K] using hc
      · simp [f, T.coupling_nonneg]
  have hu : (Finset.univ : Finset Bool) = {true, false} := by decide
  have hv1 : T.flowVelocity f true = T.frequency true + c := by simp [flowVelocity, hu, f]
  have hv2 : T.flowVelocity f false = T.frequency false - c := by
    simp [flowVelocity, hu, f, sub_eq_add_neg]
  have he : (∑ i, |Ω - T.flowVelocity f i|) = 2 * max 0 (|q| - K) := by
    calc
      _ = |Ω - (T.frequency true + c)| + |Ω - (T.frequency false - c)| := by
        simp [hu, hv1, hv2]
      _ = 2 * |q - c| := by
        rw [show Ω - (T.frequency true + c) = q - c by dsimp [q]; ring,
          show Ω - (T.frequency false - c) = -(q - c) by dsimp [q]; linarith, abs_neg]
        ring
      _ = _ := by rw [hclip]
  obtain ⟨θ, hθ⟩ := (T.attainable_error_iff_flow hroot Ω _).2 ⟨f, hf, he⟩
  refine ⟨θ, hθ, fun φ ↦ ?_⟩
  have hm : (Fintype.card Bool : ℝ) * Ω = ∑ i, T.frequency i := by
    simpa [hu] using hΩ
  have hcset : ({true} : Finset Bool)ᶜ = {false} := by decide
  have hcut := T.twice_cut_overload_le φ Ω hm {true}
  simp only [hcset, Finset.sum_singleton] at hcut
  rw [hθ]
  by_cases hnonneg : 0 ≤ |q| - K
  · rw [max_eq_right hnonneg]
    exact hcut
  · rw [max_eq_left (le_of_not_ge hnonneg), mul_zero]
    exact Finset.sum_nonneg fun i _ ↦ abs_nonneg _

/-!
### B.1. Standard simple-graph trees
-/

omit [Fintype ι] [DecidableEq ι] in
/-- Along a rooted tree, a path to the higher-distance neighbor is obtained
by appending precisely that edge to the path to the lower neighbor. -/
private lemma lower_neighbor_concat (G : SimpleGraph ι) (hG : G.IsTree)
    {u i j : ι} (h : G.Adj i j) (hd : G.dist u j < G.dist u i)
    {p : G.Walk u i} {q : G.Walk u j} (hp : p.IsPath) (hq : q.IsPath)
    (hpl : p.length = G.dist u i) (hql : q.length = G.dist u j) :
    p = q.concat h.symm := by
  classical
  by_cases hj : j ∈ p.support
  · exact hG.isAcyclic.path_concat hq hp h.symm hj
  · have hi := hG.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hq hp h.symm hj
    have he := hG.isAcyclic.path_concat hp hq h hi
    have he' : q.length = p.length + 1 := by rw [he, p.length_concat]
    omega

omit [Fintype ι] [DecidableEq ι] in
private lemma lower_neighbor_unique (G : SimpleGraph ι) (hG : G.IsTree)
    (u : ι) {i j k : ι} (hj : G.Adj i j) (hk : G.Adj i k)
    (hdj : G.dist u j < G.dist u i) (hdk : G.dist u k < G.dist u i) :
    j = k := by
  obtain ⟨p, hp, hpl⟩ := (hG.connected u i).exists_path_of_dist
  obtain ⟨q, hq, hql⟩ := (hG.connected u j).exists_path_of_dist
  obtain ⟨r, hr, hrl⟩ := (hG.connected u k).exists_path_of_dist
  have hpq := lower_neighbor_concat G hG hj hdj hp hq hpl hql
  have hpr := lower_neighbor_concat G hG hk hdk hp hr hpl hrl
  obtain ⟨h, -⟩ := SimpleGraph.Walk.concat_inj (hpq.symm.trans hpr)
  exact h

omit [Fintype ι] [DecidableEq ι] in
/-- Nonzero off-diagonal couplings supported on a standard simple-graph
tree have a rooted presentation. Tree edges whose coupling is zero are
allowed. The rank is the distance from the chosen root. -/
lemma exists_rootedSupport_of_isTree (G : SimpleGraph ι) (hG : G.IsTree)
    (hS : ∀ i j, i ≠ j → S.coupling i j ≠ 0 → G.Adj i j) (u : ι) :
    ∃ parent : ι → ι, S.RootedSupport parent (G.dist u) := by
  classical
  let parent : ι → ι := fun i ↦
    if hi : ∃ j, G.Adj i j ∧ G.dist u j < G.dist u i then Classical.choose hi else i
  have hchosen (i j : ι) (hij : G.Adj i j) (hd : G.dist u j < G.dist u i) :
      parent i = j := by
    have hi : ∃ j, G.Adj i j ∧ G.dist u j < G.dist u i := ⟨j, hij, hd⟩
    simp only [parent, dite_eq_left hi]
    exact lower_neighbor_unique G hG u (Classical.choose_spec hi).1 hij
      (Classical.choose_spec hi).2 hd
  refine ⟨parent, ?_, ?_⟩
  · intro i hi
    by_cases hex : ∃ j, G.Adj i j ∧ G.dist u j < G.dist u i
    · simp only [parent, dite_eq_left hex]
      exact (Classical.choose_spec hex).2
    · exact (hi (by simp only [parent, dite_eq_right hex])).elim
  · intro i j hij hc
    have he := hS i j hij hc
    rcases hG.dist_eq_dist_add_one_of_adj u he with h | h
    · exact Or.inr (hchosen i j he (by omega))
    · exact Or.inl (hchosen j i he.symm (by omega))

omit [Fintype ι] in
/-- Every capacitated antisymmetric flow on a standard graph tree can be
realized by the actual sine phase model. -/
lemma exists_phases_of_isTree (G : SimpleGraph ι) (hG : G.IsTree)
    (hS : ∀ i j, i ≠ j → S.coupling i j ≠ 0 → G.Adj i j)
    (u : ι) (f : ι → ι → ℝ) (hf : S.IsBoundedFlow f) :
    ∃ θ : ι → ℝ, ∀ i j, S.phaseFlow θ i j = f i j := by
  obtain ⟨parent, hroot⟩ := S.exists_rootedSupport_of_isTree G hG hS u
  exact S.exists_phases_of_boundedFlow hroot f hf

/-!
## C. A cyclic counterexample
-/

/-- Three oscillators on a triangle with unit coupling and mean frequency zero. -/
noncomputable def triangleNetwork : KuramotoNetwork (Fin 3) where
  frequency := fun i ↦ if i = 0 then 2 else if i = 1 then -(3/2) else -(1/2)
  coupling := fun _ _ ↦ 1
  coupling_nonneg := fun _ _ ↦ zero_le_one
  coupling_symm := fun _ _ ↦ rfl

/-- An admissible flow balancing these frequencies. The edge between
vertices one and two transfers half a unit. -/
noncomputable def triangleFlow (i j : Fin 3) : ℝ :=
  if i = j then 0 else if i = 0 then -1 else if j = 0 then 1 else
    if i = 1 then 1/2 else -(1/2)

lemma triangleFlow_bounded : triangleNetwork.IsBoundedFlow triangleFlow := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [triangleFlow]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [triangleFlow, triangleNetwork]

lemma triangleFlow_locks (i : Fin 3) : triangleNetwork.flowVelocity triangleFlow i = 0 := by
  fin_cases i <;> norm_num [flowVelocity, triangleNetwork, triangleFlow, Fin.sum_univ_three]

/-- The saturated two incident sines force zero sine on the third edge,
contradicting the distinct two smaller frequencies. -/
lemma triangle_no_lock : ¬ ∃ (θ : Fin 3 → ℝ) (Ω : ℝ),
    ∀ i, triangleNetwork.phaseVelocity θ i = Ω := by
  rintro ⟨θ, Ω, h⟩
  have hm := triangleNetwork.locked_frequency θ Ω h
  norm_num [triangleNetwork, Fin.sum_univ_three] at hm
  have hΩ : Ω = 0 := by linarith
  have h0 := h 0
  have h1 := h 1
  norm_num [phaseVelocity, triangleNetwork, Fin.sum_univ_three, hΩ] at h0 h1
  have hs1 : Real.sin (θ 1 - θ 0) = -1 := by
    linarith [Real.neg_one_le_sin (θ 1 - θ 0), Real.neg_one_le_sin (θ 2 - θ 0)]
  have hs2 : Real.sin (θ 2 - θ 0) = -1 := by
    linarith [Real.neg_one_le_sin (θ 1 - θ 0), Real.neg_one_le_sin (θ 2 - θ 0)]
  have hc1 : Real.cos (θ 1 - θ 0) = 0 := by
    have he := Real.sin_sq_add_cos_sq (θ 1 - θ 0)
    rw [hs1] at he
    nlinarith
  have hc2 : Real.cos (θ 2 - θ 0) = 0 := by
    have he := Real.sin_sq_add_cos_sq (θ 2 - θ 0)
    rw [hs2] at he
    nlinarith
  have hs3 : Real.sin (θ 2 - θ 1) = 0 := by
    rw [show θ 2 - θ 1 = (θ 2 - θ 0) - (θ 1 - θ 0) by ring,
      Real.sin_sub, hc1, hc2]
    ring
  have hs4 : Real.sin (θ 0 - θ 1) = 1 := by
    rw [← neg_sub (θ 1) (θ 0), Real.sin_neg, hs1]
    norm_num
  linarith

/-- The cut inequalities at the mean all hold, yet no phase-locked
configuration exists. The flow witness proves all cuts at once. -/
lemma triangle_cut_feasible_no_lock :
    (∑ i, triangleNetwork.frequency i) = 0 ∧
      (∀ A : Finset (Fin 3), |∑ i ∈ A, ((0 : ℝ) - triangleNetwork.frequency i)| ≤
        ∑ i ∈ A, ∑ j ∈ Aᶜ, triangleNetwork.coupling i j) ∧
      (¬ ∃ (θ : Fin 3 → ℝ) (Ω : ℝ), ∀ i, triangleNetwork.phaseVelocity θ i = Ω) := by
  refine ⟨?_, fun A ↦ triangleNetwork.boundedFlow_locked_cut_le
    triangleFlow_bounded 0 triangleFlow_locks A, triangle_no_lock⟩
  norm_num [triangleNetwork, Fin.sum_univ_three]

end ClassicalMechanics.KuramotoNetwork
