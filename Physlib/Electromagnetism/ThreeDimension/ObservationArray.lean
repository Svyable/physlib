/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.LinearAlgebra.Basis.SMul
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
public import Mathlib.Topology.Instances.RealVectorSpace
public import Physlib.Electromagnetism.ThreeDimension.Observation

/-!
# Invisible waves on detector arrays

Bounds for fixed sets of stationary detectors in three dimensions.

## i. Overview

Choose propagation directions perpendicular to a common line direction.
Each exponential profile then has the same time dependence and is constant
along every parallel line. The electric polarizations are parallel and the
magnetic polarizations lie in a plane. Each line therefore costs at most three
linear constraints. A Vandermonde argument excludes global cancellation.

## ii. Key results

- `four_le_invisible` gives a lower bound for every nonempty array.
- `least_two_detectors` gives the exact minimum for every pair.
- `least_three_detectors` extends the minimum to arbitrary triples.
- `parallel_line_bound` bounds the count using a parallel line cover.
- `five_front_detection` excludes five finite fronts on five alias-free sites.
- `four_not_invisible` excludes four waves on arrays with no spatial alias.
- `dense_fifth_detector` and `dense_fifth_invisible` show both outcomes are dense.
- `least_tetrahedron` proves sharpness at any four affinely independent sites.

## iii. Table of contents

- A. Geometry of a transverse family
- B. Polarization
- C. Detector constraints
- D. Array bounds
- E. Periodic waves on two parallel lines
- F. Reciprocal lattice and polarizations
- G. Lattice cancellation and midpoint detection
- H. Excluding four waves by detector placement
- I. Adding a fifth detector
- J. Necessary structure at five waves
- K. Excluding quintets with finite fronts

## iv. References

* None.
-/

@[expose] public noncomputable section

namespace Electromagnetism.ThreeDimension

open Space Time ClassicalMechanics InnerProductSpace
open scoped Matrix

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-!
## A. Geometry of a transverse family
-/

/-- Wave counts realizing a nonzero field with zero electric and magnetic
records throughout the detector set. -/
def invisibleCounts (F : FreeSpace) (D : Set Space) : Set ℕ :=
  {n | ∃ w : Fin n → VacuumWave F,
    (∀ x ∈ D, ∀ t, (∑ i, planeWave (w i).e F.c (w i).dir t x) = 0 ∧
      (∑ i, planeWave (w i).b F.c (w i).dir t x) = 0) ∧
    ∃ t y, ¬ ((∑ i, planeWave (w i).e F.c (w i).dir t y) = 0 ∧
      (∑ i, planeWave (w i).b F.c (w i).dir t y) = 0)}

/-- A single detector already rules out every count below four. -/
lemma four_le_invisible {F : FreeSpace} {D : Set Space} (hne : D.Nonempty)
    {n : ℕ} (h : n ∈ invisibleCounts F D) : 4 ≤ n := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨w, hw, t, y, hy⟩ := h
  exact (least_invisible_count F).2 ⟨w, x, hw x hx, t, y, hy⟩

private lemma normal_pair (x y : Space) :
    ∃ u : Space, ‖u‖ = 1 ∧ ⟪x, u⟫_ℝ = 0 ∧ ⟪y, u⟫_ℝ = 0 := by
  classical
  have h : Submodule.span ℝ ({x, y} : Set Space) ≠ ⊤ := by
    apply ne_of_lt
    apply span_lt_top_of_card_lt_finrank
    rw [Space.finrank_eq_dim]
    by_cases hxy : x = y <;> simp [hxy]
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt Submodule.orthogonal_eq_bot_iff.mp h)
  have hp := (Submodule.mem_orthogonal _ _).mp hv
  refine ⟨‖v‖⁻¹ • v, norm_smul_inv_norm hv0, ?_, ?_⟩
  · rw [real_inner_smul_right, hp x (Submodule.subset_span (by simp)), mul_zero]
  · rw [real_inner_smul_right, hp y (Submodule.subset_span (by simp)), mul_zero]

private structure Frame (n : Space) where
  u : Space
  v : Space
  hu : ‖u‖ = 1
  hv : ‖v‖ = 1
  nu : ⟪n, u⟫_ℝ = 0
  nv : ⟪n, v⟫_ℝ = 0
  uv : ⟪u, v⟫_ℝ = 0

private lemma frame_exists (n : Space) : Nonempty (Frame n) := by
  obtain ⟨u, hu, nu, _⟩ := normal_pair n n
  obtain ⟨v, hv, nv, uv⟩ := normal_pair n u
  exact ⟨⟨u, v, hu, hv, nu, nv, uv⟩⟩

private def first (i : ℕ) : ℝ := ((i : ℝ) + 1)⁻¹
private def second (i : ℕ) : ℝ := Real.sqrt (1 - first i ^ 2)

private lemma circle (i : ℕ) : first i ^ 2 + second i ^ 2 = 1 := by
  have h : first i ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  have hp : 0 ≤ first i := by unfold first; positivity
  unfold second
  rw [Real.sq_sqrt (by nlinarith)]
  ring

variable {n : Space}

private def ray (r : Frame n) (i : ℕ) : Direction where
  unit := first i • r.u + second i • r.v
  norm := by
    have h := norm_nonneg (first i • r.u + second i • r.v)
    have hs := real_inner_self_eq_norm_sq (first i • r.u + second i • r.v)
    rw [inner_add_left, inner_add_right, inner_add_right] at hs
    have vu : ⟪r.v, r.u⟫_ℝ = 0 := by rw [real_inner_comm, r.uv]
    simp only [real_inner_smul_left, real_inner_smul_right, r.uv, vu] at hs
    simp only [real_inner_self_eq_norm_sq, r.hu, r.hv] at hs
    nlinarith [circle i]

private lemma ray_normal (r : Frame n) (i : ℕ) : ⟪n, (ray r i).unit⟫_ℝ = 0 := by
  simp [ray, inner_add_right, real_inner_smul_right, r.nu, r.nv]

private lemma ray_first (r : Frame n) (i : ℕ) : ⟪r.u, (ray r i).unit⟫_ℝ = first i := by
  simp [ray, inner_add_right, real_inner_smul_right, r.uv, r.hu]

/-!
## B. Polarization
-/

private def electricAxis (F : FreeSpace) (n : Space) : V :=
  WithLp.toLp 2 (fun i => F.c.1 * n i)

private def magneticAxis (s n : Space) : V := WithLp.toLp 2 (s.val ⨯₃ n.val)

private lemma cross_index (x y : Fin 3 → ℝ) (i : Fin 3) :
    (x ⨯₃ y) i = x (i+1) * y (i+2) - x (i+2) * y (i+1) := by
  fin_cases i <;> rfl

private lemma transverse_wave (F : FreeSpace) (s : Direction) (h : ⟪n, s.unit⟫_ℝ = 0)
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    VacuumFields F (planeWave (fun z => f z • electricAxis F n) F.c s)
      (planeWave (fun z => f z • magneticAxis s.unit n) F.c s) := by
  have hs : s.unit.val ⬝ᵥ s.unit.val = 1 := by
    simpa [dotProduct, sq] using Space.direction_unit_sq_sum s
  have hn : s.unit.val ⬝ᵥ n.val = 0 := by
    rw [dotProduct_comm]
    exact (Space.inner_eq_sum n s.unit).symm.trans h
  refine polarized_vacuum F s _ _ ?_ ?_ ?_ ?_ hf
  · change (∑ i, s.unit i * (F.c.1 * n i)) = 0
    simp_rw [mul_left_comm (s.unit _) F.c.1]
    rw [← Finset.mul_sum]
    exact (congrArg (fun z : ℝ => F.c.1 * z) hn).trans (mul_zero _)
  · exact dot_self_cross s.unit.val n.val
  · intro i
    have he := cross_cross_eq_smul_sub_smul' s.unit.val s.unit.val n.val
    rw [hn, hs, zero_smul, one_smul, zero_sub] at he
    have hi := congrFun he i
    rw [cross_index, Pi.neg_apply] at hi
    have hc : F.μ₀ * F.ε₀ * F.c.1 * F.c.1 = 1 := by
      rw [mul_assoc (F.μ₀ * F.ε₀), ← sq, F.c_sq]
      field_simp
    refine hi.trans ?_
    change -n i = -(F.μ₀ * F.ε₀ * F.c.1) * (F.c.1 * n i)
    rw [neg_mul, ← mul_assoc, hc, one_mul]
  · intro i
    simp only [electricAxis, magneticAxis, PiLp.toLp_apply, cross_index]
    ring

private def beam (F : FreeSpace) (r : Frame n) (i : ℕ) (a : ℝ) : VacuumWave F where
  dir := ray r i
  e z := (a * Real.exp z) • electricAxis F n
  b z := (a * Real.exp z) • magneticAxis (ray r i).unit n
  de := by fun_prop
  db := by fun_prop
  laws := transverse_wave F _ (ray_normal r i) (f := fun z => a * Real.exp z) (by fun_prop)

/-!
## C. Detector constraints
-/

private lemma magnetic_split (r : Frame n) (i : ℕ) :
    magneticAxis (ray r i).unit n =
      first i • magneticAxis r.u n + second i • magneticAxis r.v n := by
  apply PiLp.ext
  intro j
  simp only [magneticAxis, PiLp.toLp_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, cross_index, ray, Space.add_apply, Space.smul_apply]
  ring

private lemma weights {k : ℕ} (r : Frame n) (p : Fin k → Space) :
    ∃ a : Fin (3 * k + 1) → ℝ, a ≠ 0 ∧ ∀ j : Fin k,
      (∑ i, a i * Real.exp ⟪p j, (ray r i.val).unit⟫_ℝ) = 0 ∧
      (∑ i, a i * Real.exp ⟪p j, (ray r i.val).unit⟫_ℝ * first i.val) = 0 ∧
      (∑ i, a i * Real.exp ⟪p j, (ray r i.val).unit⟫_ℝ * second i.val) = 0 := by
  let col := fun (i : Fin (3 * k + 1)) (j : Fin k) =>
    let z := Real.exp ⟪p j, (ray r i.val).unit⟫_ℝ
    ![z, z * first i.val, z * second i.val]
  have h : ¬LinearIndependent ℝ col := by
    intro hi
    have hd := hi.fintype_card_le_finrank
    simp [Module.finrank_pi_fintype, mul_comm] at hd
  obtain ⟨a, ha, i, hi⟩ := Fintype.not_linearIndependent_iff.mp h
  refine ⟨a, fun hz => hi (congrFun hz i), fun j => ?_⟩
  have eq (l : Fin 3) := congrFun (congrFun ha j) l
  exact ⟨by simpa [col, Finset.sum_apply] using eq 0,
    by simpa [col, Finset.sum_apply, mul_assoc] using eq 1,
    by simpa [col, Finset.sum_apply, mul_assoc] using eq 2⟩

private lemma survives {m : ℕ} (F : FreeSpace) (hn : n ≠ 0)
    (r : Frame n) (a : Fin m → ℝ) (ha : a ≠ 0) :
    ∃ y : Space, (∑ i, planeWave (beam F r i.val (a i)).e F.c (ray r i.val) 0 y) ≠ 0 := by
  have he : electricAxis F n ≠ 0 := by
    intro hz
    apply hn
    apply Space.eq_of_apply
    intro j
    have hj := congrArg (fun v : V => v j) hz
    simpa [electricAxis, F.c.val_ne_zero] using hj
  by_contra! h
  apply ha
  have hinj : Function.Injective (fun i : Fin m => Real.exp (first i.val)) := by
    intro i j hij
    apply Fin.ext
    simpa [first] using hij
  apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hinj
  intro j
  have hz := h ((j.val : ℝ) • r.u)
  have hphase (i : Fin m) :
      ⟪(j.val : ℝ) • r.u, (ray r i.val).unit⟫_ℝ - F.c.1 * (0 : Time).val =
      (j.val : ℝ) * first i.val := by
    rw [real_inner_smul_left, ray_first, Time.zero_val, mul_zero, sub_zero]
  change (∑ i, (a i * Real.exp (⟪(j.val : ℝ) • r.u, (ray r i.val).unit⟫_ℝ -
    F.c.1 * (0 : Time).val)) • electricAxis F n) = 0 at hz
  simp_rw [hphase, Real.exp_natCast_mul] at hz
  rw [← Finset.sum_smul] at hz
  exact (smul_eq_zero.mp hz).resolve_right he

private lemma cancels {m : ℕ} (F : FreeSpace) (r : Frame n) (a : Fin m → ℝ)
    (p : Space)
    (h₀ : (∑ i, a i * Real.exp ⟪p, (ray r i.val).unit⟫_ℝ) = 0)
    (h₁ : (∑ i, a i * Real.exp ⟪p, (ray r i.val).unit⟫_ℝ * first i.val) = 0)
    (h₂ : (∑ i, a i * Real.exp ⟪p, (ray r i.val).unit⟫_ℝ * second i.val) = 0)
    (t : Time) (l : ℝ) :
    (∑ i, planeWave (beam F r i.val (a i)).e F.c (ray r i.val) t (p + l • n)) = 0 ∧
    (∑ i, planeWave (beam F r i.val (a i)).b F.c (ray r i.val) t (p + l • n)) = 0 := by
  let z := fun i : Fin m => a i * Real.exp ⟪p, (ray r i.val).unit⟫_ℝ
  let u := Real.exp (-(F.c.1 * t.val))
  have hp (i : Fin m) :
      a i * Real.exp (⟪p + l • n, (ray r i.val).unit⟫_ℝ - F.c.1 * t.val) = u * z i := by
    rw [inner_add_left, real_inner_smul_left, ray_normal, mul_zero, add_zero,
      sub_eq_add_neg, Real.exp_add]
    unfold u z
    ring
  change (∑ i, (a i * Real.exp (⟪p + l • n, (ray r i.val).unit⟫_ℝ -
    F.c.1 * t.val)) • electricAxis F n) = 0 ∧
    (∑ i, (a i * Real.exp (⟪p + l • n, (ray r i.val).unit⟫_ℝ -
      F.c.1 * t.val)) • magneticAxis (ray r i.val).unit n) = 0
  simp_rw [hp, mul_smul, ← Finset.smul_sum]
  constructor
  · rw [← Finset.sum_smul, show ∑ i, z i = 0 from h₀, zero_smul, smul_zero]
  · simp_rw [magnetic_split, smul_add, smul_smul]
    rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_smul,
      show (∑ i, z i * first i.val) = 0 from h₁,
      show (∑ i, z i * second i.val) = 0 from h₂, zero_smul, zero_smul, add_zero, smul_zero]

/-!
## D. Array bounds
-/

/-- For any set covered by `k` parallel lines, three constraints per line
suffice to hide a nonzero field. The set itself need not be finite. -/
lemma parallel_line_bound (F : FreeSpace) {k : ℕ} (D : Set Space)
    (n : Space) (hn : n ≠ 0) (p : Fin k → Space)
    (cover : ∀ x ∈ D, ∃ j, ∃ l : ℝ, x = p j + l • n) :
    3 * k + 1 ∈ invisibleCounts F D := by
  obtain ⟨r⟩ := frame_exists n
  obtain ⟨a, ha, h⟩ := weights r p
  obtain ⟨y, hy⟩ := survives F hn r a ha
  refine ⟨fun i => beam F r i.val (a i), ?_, 0, y, fun hz => hy hz.1⟩
  intro x hx t
  obtain ⟨j, l, rfl⟩ := cover x hx
  exact cancels F r a (p j) (h j).1 (h j).2.1 (h j).2.2 t l

/-- Every nonempty subset of a line has the same sharp minimum as a single site. -/
lemma least_collinear (F : FreeSpace) (D : Set Space) (hne : D.Nonempty)
    (p n : Space) (hn : n ≠ 0) (h : ∀ x ∈ D, ∃ l : ℝ, x = p + l • n) :
    IsLeast (invisibleCounts F D) 4 := by
  refine ⟨parallel_line_bound F D n hn (fun _ : Fin 1 => p) ?_, ?_⟩
  · intro x hx
    exact ⟨0, h x hx⟩
  · intro m hm
    exact four_le_invisible hne hm

private lemma through_pair (p q : Space) :
    ∃ n : Space, n ≠ 0 ∧ ∃ l : ℝ, q = p + l • n := by
  by_cases h : q = p
  · refine ⟨Space.basis 0, ?_, 0, by simp [h]⟩
    intro hz
    have he := Space.basis.orthonormal.1 (0 : Fin 3)
    simp [hz] at he
  · exact ⟨q - p, sub_ne_zero.mpr h, 1, by rw [one_smul, add_sub_cancel]⟩

/-- Two arbitrarily prescribed stationary detectors require exactly four waves
for a nonzero invisible field. Coincident sites are allowed. -/
lemma least_two_detectors (F : FreeSpace) (p q : Space) :
    IsLeast (invisibleCounts F {p, q}) 4 := by
  obtain ⟨n, hn, l, hl⟩ := through_pair p q
  refine least_collinear F _ ⟨p, by simp⟩ p n hn ?_
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | hx
  · exact ⟨0, by simp⟩
  · exact ⟨l, (Set.mem_singleton_iff.mp hx).trans hl⟩

/-- For `m + 2` sites in any geometry, use a common line for the first two
and a parallel line for each remaining site. This gives the bound `3N - 2`
for `N ≥ 2`, with no genericity or separation hypothesis. -/
lemma finite_array_bound (F : FreeSpace) {m : ℕ} (p : Fin (m + 2) → Space) :
    3 * (m + 1) + 1 ∈ invisibleCounts F (Set.range p) := by
  obtain ⟨n, hn, l, hl⟩ := through_pair (p (Fin.succ 0)) (p 0)
  refine parallel_line_bound F _ n hn (fun j : Fin (m + 1) => p j.succ) ?_
  rintro _ ⟨i, rfl⟩
  cases i using Fin.cases with
  | zero => exact ⟨0, l, hl⟩
  | succ j => exact ⟨j, 0, by simp⟩

/-!
## E. Periodic waves on two parallel lines

The free choice of frequency lets a second line see the same phases as
the first. Four counterpropagating waves then cancel along both lines.
-/

private lemma matching_period (d : ℝ) :
    ∃ f : ℝ → ℝ, Differentiable ℝ f ∧ Function.Periodic f d ∧
      f 0 = 1 ∧ ∃ h, f h = -1 ∧ f (-h) = -1 := by
  by_cases hd : d = 0
  · subst d
    exact ⟨Real.cos, Real.differentiable_cos, fun x => by simp, Real.cos_zero,
      Real.pi, Real.cos_pi, by rw [Real.cos_neg, Real.cos_pi]⟩
  let f := fun z : ℝ => Real.cos (z / d * (2 * Real.pi))
  refine ⟨f, by unfold f; fun_prop, ?_, by simp [f], d / 2, ?_, ?_⟩
  · intro x
    unfold f
    rw [add_div, div_self hd, add_mul, one_mul, Real.cos_add_two_pi]
  · unfold f
    rw [show d / 2 / d * (2 * Real.pi) = Real.pi by field_simp, Real.cos_pi]
  · unfold f
    rw [neg_div, neg_mul, Real.cos_neg,
      show d / 2 / d * (2 * Real.pi) = Real.pi by field_simp, Real.cos_pi]

private def paired (F : FreeSpace) (n p : Space) (s : Direction)
    (hs : ⟪n, s.unit⟫_ℝ = 0) (f : ℝ → ℝ) (hf : Differentiable ℝ f) (a : ℝ) :
    VacuumWave F where
  dir := s
  e z := (a * f (z - ⟪p, s.unit⟫_ℝ)) • electricAxis F n
  b z := (a * f (z - ⟪p, s.unit⟫_ℝ)) • magneticAxis s.unit n
  de := by fun_prop
  db := by fun_prop
  laws := transverse_wave F s hs (f := fun z => a * f (z - ⟪p, s.unit⟫_ℝ)) (by fun_prop)

private lemma magnetic_neg (x n : Space) :
    magneticAxis (-x) n = -magneticAxis x n := by
  apply PiLp.ext
  intro i
  simp only [magneticAxis, PiLp.neg_apply, PiLp.toLp_apply, cross_index, Space.neg_apply]
  ring

private lemma four_periodic (F : FreeSpace) (p : Space) (hn : n ≠ 0) (r : Frame n)
    (d : ℝ) (D : Set Space)
    (hD : ∀ x ∈ D, ⟪x - p, r.u⟫_ℝ = 0 ∧
      (⟪x - p, r.v⟫_ℝ = 0 ∨ ⟪x - p, r.v⟫_ℝ = d)) :
    4 ∈ invisibleCounts F D := by
  obtain ⟨f, hf, hp, h0, h, hh, hm⟩ := matching_period d
  let w : Fin 4 → VacuumWave F :=
    ![paired F n p ⟨r.u, r.hu⟩ r.nu f hf 1,
      paired F n p ⟨-r.u, by rw [norm_neg, r.hu]⟩ (by simp [inner_neg_right, r.nu]) f hf 1,
      paired F n p ⟨r.v, r.hv⟩ r.nv f hf (-1),
      paired F n p ⟨-r.v, by rw [norm_neg, r.hv]⟩ (by simp [inner_neg_right, r.nv]) f hf (-1)]
  have phase (x y : Space) (t : ℝ) :
      ⟪x, y⟫_ℝ - F.c.1 * t - ⟪p, y⟫_ℝ =
      -(F.c.1 * t) + ⟪x - p, y⟫_ℝ := by rw [inner_sub_left]; ring
  refine ⟨w, ?_, 0, p + h • r.v, ?_⟩
  · intro x hx t
    obtain ⟨hu, hv⟩ := hD x hx
    have hvp (z : ℝ) : f (z + ⟪x - p, r.v⟫_ℝ) = f z := by
      rcases hv with h' | h'
      · rw [h', add_zero]
      · rw [h', hp]
    have hvm (z : ℝ) : f (z + -⟪x - p, r.v⟫_ℝ) = f z := by
      rcases hv with h' | h'
      · rw [h', neg_zero, add_zero]
      · rw [h', hp.neg]
    simp only [Fin.sum_univ_succ, w, Matrix.cons_val_zero,
      Matrix.cons_val_succ, planeWave, paired, phase]
    simp [inner_neg_right, hu, hvp, hvm, magnetic_neg]
  · intro hz
    have hE := hz.1
    have hu : ⟪p + h • r.v - p, r.u⟫_ℝ = 0 := by
      rw [add_sub_cancel_left, real_inner_smul_left, real_inner_comm, r.uv, mul_zero]
    have hv : ⟪p + h • r.v - p, r.v⟫_ℝ = h := by
      rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, r.hv]
      ring
    apply hn
    apply Space.eq_of_apply
    intro i
    have hi := congrArg (fun v : V => v i) hE
    simp only [Fin.sum_univ_succ, w, Matrix.cons_val_zero, Matrix.cons_val_succ,
      planeWave, paired, phase] at hi
    simp only [inner_neg_right, hu, hv] at hi
    simp [h0, hh, hm, electricAxis] at hi
    change n i = 0
    exact (mul_eq_zero.mp (show F.c.1 * n i = 0 by linarith)).resolve_left F.c.val_ne_zero

/-- A field can vanish on two parallel lines by choosing the period to
match their separation. This construction uses bounded cosine waves. -/
lemma least_two_lines (F : FreeSpace) (D : Set Space) (hne : D.Nonempty)
    (p q n : Space) (hn : n ≠ 0)
    (cover : ∀ x ∈ D, ∃ l : ℝ, x = p + l • n ∨ x = q + l • n) :
    IsLeast (invisibleCounts F D) 4 := by
  obtain ⟨u, hu, nu, qu⟩ := normal_pair n (q - p)
  obtain ⟨v, hv, nv, uv⟩ := normal_pair n u
  let r : Frame n := ⟨u, v, hu, hv, nu, nv, uv⟩
  refine ⟨four_periodic F p hn r ⟪q - p, v⟫_ℝ D ?_, fun _ h => four_le_invisible hne h⟩
  intro x hx
  obtain ⟨l, h | h⟩ := cover x hx
  · rw [h, add_sub_cancel_left]
    simp [r, real_inner_smul_left, nu, nv]
  · rw [h, show q + l • n - p = q - p + l • n by abel]
    simp [r, inner_add_left, real_inner_smul_left, nu, nv, qu]

/-- Every triple of prescribed detector positions has sharp minimum four. -/
lemma least_three_detectors (F : FreeSpace) (p q y : Space) :
    IsLeast (invisibleCounts F {p, q, y}) 4 := by
  obtain ⟨n, hn, l, hl⟩ := through_pair p q
  refine least_two_lines F _ ⟨p, by simp⟩ p y n hn ?_
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨0, Or.inl (by simp)⟩
  · exact ⟨l, Or.inl hl⟩
  · exact ⟨0, Or.inr (by simp)⟩

/-!
## F. Reciprocal lattice and polarizations

Take the origin and the three reciprocal basis vectors. Translating their
circumsphere to the origin gives four wave vectors of equal length. Their
phase differences on the direct lattice are integer multiples of a full turn.
-/

private def reciprocal (b : Module.Basis (Fin 3) ℝ Space) (i : Fin 3) : Space :=
  (InnerProductSpace.toDual ℝ Space).symm (b.coord i).toContinuousLinearMap

private lemma reciprocal_eval (b : Module.Basis (Fin 3) ℝ Space) (i : Fin 3)
    (x : Space) : ⟪x, reciprocal b i⟫_ℝ = b.repr x i := by
  rw [real_inner_comm, reciprocal, InnerProductSpace.toDual_symm_apply]
  rfl

private lemma reciprocal_basis (b : Module.Basis (Fin 3) ℝ Space) (i j : Fin 3) :
    ⟪b j, reciprocal b i⟫_ℝ = if j = i then 1 else 0 := by
  rw [reciprocal_eval, b.repr_self]
  simp [Finsupp.single_apply, eq_comm]

private def shift (b : Module.Basis (Fin 3) ℝ Space) : Space :=
  ∑ i, (-(‖reciprocal b i‖ ^ 2) / 2) • b i

private lemma shift_eval (b : Module.Basis (Fin 3) ℝ Space) (i : Fin 3) :
    ⟪shift b, reciprocal b i⟫_ℝ = -(‖reciprocal b i‖ ^ 2) / 2 := by
  simp [shift, sum_inner, real_inner_smul_left, reciprocal_basis]

private lemma shift_ne (b : Module.Basis (Fin 3) ℝ Space) : shift b ≠ 0 := by
  intro h
  have he := shift_eval b 0
  rw [h, inner_zero_left] at he
  have hu : reciprocal b 0 ≠ 0 := by
    intro hu
    have hx := reciprocal_basis b 0 0
    simp [hu] at hx
  nlinarith [norm_pos_iff.mpr hu]

private def offset (b : Module.Basis (Fin 3) ℝ Space) : Fin 4 → Space :=
  Fin.cons 0 (reciprocal b)

private lemma equal_radius (b : Module.Basis (Fin 3) ℝ Space) (i : Fin 4) :
    ‖shift b + offset b i‖ = ‖shift b‖ := by
  cases i using Fin.cases with
  | zero => simp [offset]
  | succ j =>
    change ‖shift b + reciprocal b j‖ = ‖shift b‖
    have he := norm_add_sq_real (shift b) (reciprocal b j)
    rw [shift_eval] at he
    nlinarith [norm_nonneg (shift b + reciprocal b j), norm_nonneg (shift b)]

private def bearing (b : Module.Basis (Fin 3) ℝ Space) (i : Fin 4) : Direction where
  unit := ‖shift b‖⁻¹ • (shift b + offset b i)
  norm := by
    rw [norm_smul, equal_radius, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (shift_ne b))

private lemma electric_add (F : FreeSpace) (x y : Space) :
    electricAxis F (x + y) = electricAxis F x + electricAxis F y := by
  apply PiLp.ext
  intro i
  simp [electricAxis, mul_add]

private lemma magnetic_add (s x y : Space) :
    magneticAxis s (x + y) = magneticAxis s x + magneticAxis s y := by
  apply PiLp.ext
  intro i
  simp [magneticAxis, cross_index]

private lemma electric_smul (F : FreeSpace) (a : ℝ) (x : Space) :
    electricAxis F (a • x) = a • electricAxis F x := by
  apply PiLp.ext
  intro i
  simp [electricAxis, mul_left_comm]

private lemma magnetic_smul (s : Space) (a : ℝ) (x : Space) :
    magneticAxis s (a • x) = a • magneticAxis s x := by
  apply PiLp.ext
  intro i
  simp [magneticAxis, cross_index]
  ring

private def constraints (F : FreeSpace) (s : Fin 4 → Direction) :
    (Fin 4 → Space) →ₗ[ℝ] ((Fin 4 → ℝ) × V × V) where
  toFun a := (fun i => ⟪a i, (s i).unit⟫_ℝ, ∑ i, electricAxis F (a i),
    ∑ i, magneticAxis (s i).unit (a i))
  map_add' x y := by
    simp [inner_add_left, electric_add, magnetic_add, Finset.sum_add_distrib, Pi.add_def]
  map_smul' a x := by
    simp [real_inner_smul_left, electric_smul, magnetic_smul, Finset.smul_sum, Pi.smul_def]

/-- Twelve amplitude coordinates obey four transversality conditions and
six total field constraints. At least two degrees of freedom remain. -/
private lemma polarization_balance (F : FreeSpace) (s : Fin 4 → Direction) :
    ∃ a : Fin 4 → Space, a ≠ 0 ∧ (∀ i, ⟪a i, (s i).unit⟫_ℝ = 0) ∧
      (∑ i, electricAxis F (a i)) = 0 ∧
      (∑ i, magneticAxis (s i).unit (a i)) = 0 := by
  have hn : ¬Function.Injective (constraints F s) := by
    intro hi
    have h := LinearMap.finrank_le_finrank_of_injective hi
    norm_num [Module.finrank_pi_fintype, Module.finrank_prod, Space.finrank_eq_dim] at h
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt LinearMap.ker_eq_bot.mp hn)
  have h := LinearMap.mem_ker.mp ha
  exact ⟨a, ha0, fun i => congrFun (congrArg Prod.fst h) i,
    congrArg (fun z => z.2.1) h, congrArg (fun z => z.2.2) h⟩

/-!
## G. Lattice cancellation and midpoint detection

One monochromatic superposition vanishes on every integer translate of
the reference point by the basis vectors. At the midpoint of a basis
edge, exactly one of the last three waves changes sign.
-/

private def carrier (b : Module.Basis (Fin 3) ℝ Space) (z : ℝ) : ℝ :=
  Real.cos ((‖shift b‖ * z) * (2 * Real.pi))

private def sample (b : Module.Basis (Fin 3) ℝ Space) (F : FreeSpace)
    (p y : Space) (t : Time) (i : Fin 4) : ℝ :=
  carrier b (⟪p + y, (bearing b i).unit⟫_ℝ - F.c.1 * t.val -
    ⟪p, (bearing b i).unit⟫_ℝ)

private lemma sample_eq (b : Module.Basis (Fin 3) ℝ Space) (F : FreeSpace)
    (p y : Space) (t : Time) (i : Fin 4) :
    sample b F p y t i =
      Real.cos ((⟪y, shift b⟫_ℝ - ‖shift b‖ * (F.c.1 * t.val)) * (2 * Real.pi) +
        ⟪y, offset b i⟫_ℝ * (2 * Real.pi)) := by
  unfold sample carrier
  rw [inner_add_left, show ∀ a b c : ℝ, a + b - c - a = b - c by intros; ring]
  change Real.cos ((‖shift b‖ * (⟪y, ‖shift b‖⁻¹ • (shift b + offset b i)⟫_ℝ -
    F.c.1 * t.val)) * (2 * Real.pi)) = _
  rw [real_inner_smul_right, inner_add_right, mul_sub, mul_inv_cancel_left₀
    (norm_ne_zero_iff.mpr (shift_ne b))]
  congr 1
  ring

private lemma common_sample (b : Module.Basis (Fin 3) ℝ Space) (F : FreeSpace)
    (p y : Space) (t : Time) (hy : ∀ i, ∃ k : ℤ, b.repr y i = k) (i : Fin 4) :
    sample b F p y t i = sample b F p y t 0 := by
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    obtain ⟨k, hk⟩ := hy j
    rw [sample_eq, sample_eq]
    simp [offset, reciprocal_eval, hk, Real.cos_add_int_mul_two_pi]

private lemma midpoint_sample (b : Module.Basis (Fin 3) ℝ Space) (F : FreeSpace)
    (p : Space) (j : Fin 3) :
    ∃ t, ∀ i : Fin 4, sample b F p ((1 / 2 : ℝ) • b j) t i =
      if i = j.succ then -1 else 1 := by
  let y := (1 / 2 : ℝ) • b j
  let t : Time := ⟨(⟪y, shift b⟫_ℝ / ‖shift b‖) / F.c.1⟩
  have ht : ⟪y, shift b⟫_ℝ - ‖shift b‖ * (F.c.1 * t.val) = 0 := by
    unfold t
    dsimp
    rw [mul_div_cancel₀ _ F.c.val_ne_zero, mul_div_cancel₀ _
      (norm_ne_zero_iff.mpr (shift_ne b)), sub_self]
  refine ⟨t, fun i => ?_⟩
  change sample b F p y t i = _
  rw [sample_eq, ht, zero_mul, zero_add]
  cases i using Fin.cases with
  | zero => simp [offset, Ne.symm (Fin.succ_ne_zero j)]
  | succ k =>
    change Real.cos (⟪(1 / 2 : ℝ) • b j, reciprocal b k⟫_ℝ * (2 * Real.pi)) = _
    rw [real_inner_smul_left, reciprocal_basis]
    by_cases hj : j = k
    · subst k
      rw [ite_eq_left rfl, ite_eq_left rfl, show (1 / 2 : ℝ) * 1 * (2 * Real.pi) = Real.pi by ring,
        Real.cos_pi]
    · simp [hj, Ne.symm hj]

private lemma midpoint_nonzero (b : Module.Basis (Fin 3) ℝ Space) (F : FreeSpace)
    (p : Space) (a : Fin 4 → Space) (ha : a ≠ 0)
    (he : ∑ i, electricAxis F (a i) = 0) :
    ∃ y t, (∑ i, sample b F p y t i • electricAxis F (a i)) ≠ 0 := by
  by_contra! hz
  have hs (j : Fin 3) : electricAxis F (a j.succ) = 0 := by
    obtain ⟨t, ht⟩ := midpoint_sample b F p j
    have h := hz ((1 / 2 : ℝ) • b j) t
    have key (i : Fin 4) :
        sample b F p ((1 / 2 : ℝ) • b j) t i • electricAxis F (a i) =
          electricAxis F (a i) - if i = j.succ then (2 : ℝ) • electricAxis F (a i) else 0 := by
      rw [ht]
      split <;> simp [two_smul]
    simp_rw [key] at h
    rw [Finset.sum_sub_distrib, he, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
      zero_sub, neg_eq_zero] at h
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  have hall (i : Fin 4) : electricAxis F (a i) = 0 := by
    cases i using Fin.cases with
    | zero =>
      rw [Fin.sum_univ_succ, Finset.sum_eq_zero (fun j _ => hs j), add_zero] at he
      exact he
    | succ j => exact hs j
  apply ha
  funext i
  apply Space.eq_of_apply
  intro j
  have hj := congrArg (fun v : V => v j) (hall i)
  simpa [electricAxis, F.c.val_ne_zero] using hj

/-- Four bounded cosine waves suffice for any nonempty subset of a translated
full-rank lattice. All four use a common temporal frequency. -/
lemma least_lattice (F : FreeSpace) (D : Set Space) (hne : D.Nonempty)
    (p : Space) (b : Module.Basis (Fin 3) ℝ Space)
    (hD : ∀ x ∈ D, ∀ i, ∃ k : ℤ, b.repr (x - p) i = k) :
    IsLeast (invisibleCounts F D) 4 := by
  obtain ⟨a, ha, hn, he, hm⟩ := polarization_balance F (bearing b)
  have hf : Differentiable ℝ (carrier b) := by unfold carrier; fun_prop
  let w := fun i => paired F (a i) p (bearing b i) (hn i) (carrier b) hf 1
  have e (y : Space) (t : Time) (i : Fin 4) :
      planeWave (w i).e F.c (w i).dir t (p + y) =
        sample b F p y t i • electricAxis F (a i) := by
    simp only [w, paired, planeWave, sample, one_mul]
  have m (y : Space) (t : Time) (i : Fin 4) :
      planeWave (w i).b F.c (w i).dir t (p + y) =
        sample b F p y t i • magneticAxis (bearing b i).unit (a i) := by
    simp only [w, paired, planeWave, sample, one_mul]
  obtain ⟨y, t, hy⟩ := midpoint_nonzero b F p a ha he
  refine ⟨⟨w, ?_, t, p + y, ?_⟩, fun _ h => four_le_invisible hne h⟩
  · intro x hx u
    have hc := common_sample b F p (x - p) u (hD x hx)
    have eq (i : Fin 4) : planeWave (w i).e F.c (w i).dir u x =
        sample b F p (x - p) u 0 • electricAxis F (a i) := by
      simpa only [add_sub_cancel, hc i] using e (x - p) u i
    have mq (i : Fin 4) : planeWave (w i).b F.c (w i).dir u x =
        sample b F p (x - p) u 0 • magneticAxis (bearing b i).unit (a i) := by
      simpa only [add_sub_cancel, hc i] using m (x - p) u i
    simp only [eq, mq, ← Finset.smul_sum, he, hm, smul_zero, and_self]
  · intro h
    apply hy
    simpa only [e] using h.1

/-- The minimum is exactly four for every tetrahedron with independent
edges from its reference vertex, without any metric restrictions. -/
lemma least_tetrahedron (F : FreeSpace) (p : Space) (q : Fin 3 → Space)
    (h : LinearIndependent ℝ (fun i => q i - p)) :
    IsLeast (invisibleCounts F (insert p (Set.range q))) 4 := by
  let b := basisOfLinearIndependentOfCardEqFinrank h
    (by rw [Fintype.card_fin, Space.finrank_eq_dim])
  refine least_lattice F _ ⟨p, Set.mem_insert _ _⟩ p b ?_
  intro x hx i
  rcases Set.mem_insert_iff.mp hx with hx | ⟨j, rfl⟩
  · exact ⟨0, by simp [hx]⟩
  · have he : q j - p = b j := by simp [b]
    rw [he, b.repr_self_apply]
    split
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩


/-!
## H. Excluding four waves by detector placement
-/

section

variable {D : Set Space} {p : Space}

/-- No nonzero linear measurement of the baselines takes only integer values.
Equivalently, the array lies in no family of equally spaced parallel planes. -/
def NoSpatialAlias (D : Set Space) (p : Space) : Prop :=
  ∀ L : Space →ₗ[ℝ] ℝ, (∀ x ∈ D, ∃ k : ℤ, L (x - p) = k) → L = 0

private lemma delay_closure (h : NoSpatialAlias D p) (L : Space →ₗ[ℝ] ℝ)
    (G : AddSubgroup ℝ) (hg : ∀ x ∈ D, L (x - p) ∈ G) (y : Space) :
    L y ∈ closure (G : Set ℝ) := by
  rcases G.dense_or_isCyclic with hd | hc
  · exact hd _
  obtain ⟨a, ha⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq G).mp hc
  have step (x) (hx : x ∈ D) : ∃ k : ℤ, (k : ℝ) * a = L (x - p) := by
    have t := hg x hx
    rw [← ha, AddSubgroup.mem_zmultiples_iff] at t
    simpa only [zsmul_eq_mul] using t
  have hl : L = 0 := by
    by_cases ha' : a = 0
    · apply h
      intro x hx
      obtain ⟨k, hk⟩ := step x hx
      exact ⟨0, by simp [← hk, ha']⟩
    have e : a⁻¹ • L = 0 := by
      apply h
      intro x hx
      obtain ⟨k, hk⟩ := step x hx
      refine ⟨k, ?_⟩
      rw [LinearMap.smul_apply, smul_eq_mul, ← hk, mul_comm _ a, inv_mul_cancel_left₀ ha']
    exact (smul_eq_zero.mp e).resolve_left (inv_ne_zero ha')
  rw [hl, LinearMap.zero_apply]
  exact subset_closure G.zero_mem

private lemma linear_record (h : NoSpatialAlias D p) (f : Space → V)
    (hf : Continuous f) (ha : ∀ x y, f (x + y) = f x + f y)
    (hz : ∀ x ∈ D, f (x - p) = 0) (y : Space) : f y = 0 := by
  let g : Space →+ V :=
    { toFun := f
      map_zero' := by simpa using (ha 0 0).symm
      map_add' := ha }
  apply PiLp.ext
  intro i
  let L : Space →ₗ[ℝ] ℝ := (PiLp.proj 2 (fun _ : Fin 3 => ℝ) (𝕜 := ℝ) i).toLinearMap.comp
    (g.toRealLinearMap hf).toLinearMap
  have e : L = 0 := by
    apply h
    intro x hx
    refine ⟨0, ?_⟩
    change f (x - p) i = _
    simp [hz x hx]
  exact DFunLike.congr_fun e y

private lemma constant_increment (h : NoSpatialAlias D p) (L : Space →ₗ[ℝ] ℝ)
    (f d : ℝ → V) (hf : ∀ u, HasDerivAt f (d u) u)
    (hd : ∀ x ∈ D, Function.Periodic d (L (x - p))) (y : Space) (u v : ℝ) :
    f (u + L y) - f u = f (v + L y) - f v := by
  let G : AddSubgroup ℝ :=
    { carrier := {r | Function.Periodic d r}
      zero_mem' := by change Function.Periodic d 0; intro z; simp
      add_mem' := fun ha hb => Function.Periodic.add_period ha hb
      neg_mem' := fun ha => Function.Periodic.neg ha }
  have fc : Continuous f := continuous_iff_continuousAt.mpr fun z => (hf z).continuousAt
  have hc : IsClosed {r : ℝ | f (u + r) - f u = f (v + r) - f v} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  refine closure_minimal ?_ hc (delay_closure h L G hd y)
  intro r hr
  have per : Function.Periodic d r := hr
  have hz (z : ℝ) : HasDerivAt (fun t => f (t + r) - f t) 0 z := by
    have a := ((hf (z + r)).scomp z ((hasDerivAt_id' z).add_const r))
    have e := a.sub (hf z)
    simp [Function.comp_def, per z] at e
    exact e
  exact is_const_of_deriv_eq_zero (fun z => (hz z).differentiableAt)
    (fun z => (hz z).deriv) u v

variable {F : FreeSpace}

private lemma record_zero {n : ℕ} (h : NoSpatialAlias D p) (hp : p ∈ D)
    (w : Fin (n + 1) → VacuumWave F) (q : Fin (n + 1) → ℝ) (f : Fin (n + 1) → ℝ → V)
    (hf : ∀ i, Differentiable ℝ (f i))
    (hz : ∀ x ∈ D, ∀ u, (∑ i, f i (q i + relativeDelay w i (x - p) + u)) = 0)
    (hd : ∀ (S : Finset (Fin n)) (L : Space →ₗ[ℝ] ℝ),
      (∀ i : Fin n, i ∈ S ↔ relativeDelay w i.succ = L) →
      ∀ x ∈ D, Function.Periodic (fun z => ∑ i ∈ S, deriv (f i.succ) (q i.succ + z))
        (L (x - p))) (y : Space) (u : ℝ) :
    (∑ i, f i (q i + relativeDelay w i y + u)) = 0 := by
  classical
  let a (x : Space) (i : Fin (n + 1)) := f i (q i + relativeDelay w i x + u)
  have hc : Continuous (fun x => ∑ i, a x i) := by
    refine continuous_finsetSum _ fun i _ => (hf i).continuous.comp ?_
    exact (continuous_const.add (relativeDelay w i).continuous_of_finiteDimensional).add
      continuous_const
  refine linear_record h (fun x => ∑ i, a x i) hc ?_ (fun x hx => hz x hx u) y
  intro x z
  have h0 : (∑ i, a 0 i) = 0 := by simpa [a] using hz p hp u
  suffices e : (∑ i, a (x + z) i) - (∑ i, a x i) = (∑ i, a z i) - (∑ i, a 0 i) by
    rw [h0, sub_zero] at e
    rw [sub_eq_iff_eq_add.mp e, add_comm]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Fin.sum_univ_succ (n := n),
    Fin.sum_univ_succ (n := n)]
  have az (t : Space) : a t 0 = f 0 (q 0 + u) := by simp [a, relativeDelay]
  simp only [az, sub_self, zero_add]
  let l (i : Fin n) := relativeDelay w i.succ
  have hm : ∀ i ∈ Finset.univ, l i ∈ Finset.univ.image l :=
    fun i hi => Finset.mem_image_of_mem l hi
  rw [← Finset.sum_fiberwise_of_maps_to hm, ← Finset.sum_fiberwise_of_maps_to hm
    (fun i : Fin n => a z i.succ - a 0 i.succ)]
  refine Finset.sum_congr rfl fun L _ => ?_
  let S := Finset.univ.filter (fun i => l i = L)
  have hs (i : Fin n) : i ∈ S ↔ relativeDelay w i.succ = L := by simp [S, l]
  have eq (t : Space) : (∑ i ∈ S, a t i.succ) =
      ∑ i ∈ S, f i.succ (q i.succ + (u + L t)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [a, (hs i).mp hi, add_assoc, add_comm u]
  have e := constant_increment h L _ _
    (shifted_sum_deriv (fun i : Fin n => f i.succ) (fun i => hf i.succ)
      (fun i => q i.succ) S) (hd S L hs) z (u + L x) u
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, eq, eq, eq, eq,
    map_zero, add_zero, map_add, ← add_assoc u]
  exact e

/-- Full electric and magnetic histories on an array without a spatial alias
detect every nonzero superposition of four differentiable vacuum waves. -/
lemma four_not_invisible (F : FreeSpace) (hp : p ∈ D) (h : NoSpatialAlias D p) :
    4 ∉ invisibleCounts F D := by
  rintro ⟨w, hw, t, y, hy⟩
  let q (i : Fin 4) := ⟪p, (w i).dir.unit⟫_ℝ
  let r (x : Space) (i : Fin 4) := q i + relativeDelay w i (x - p)
  have eq (x : Space) (u : ℝ) (i : Fin 4) :
      r x i + u = ⟪x, (w i).dir.unit⟫_ℝ -
        F.c.1 * (Time.mk ((⟪x - p, (w 0).dir.unit⟫_ℝ - u) / F.c.1)).val := by
    change r x i + u = _ - F.c.1 * ((⟪x - p, (w 0).dir.unit⟫_ℝ - u) / F.c.1)
    rw [mul_div_cancel₀ _ F.c.val_ne_zero]
    simp [r, q, relativeDelay, inner_sub_left]
    ring
  have hz (x : Space) (hx : x ∈ D) (u : ℝ) :
      (∑ i, (w i).e (r x i + u)) = 0 ∧ (∑ i, (w i).b (r x i + u)) = 0 := by
    simp only [eq]
    exact hw x hx ⟨(⟪x - p, (w 0).dir.unit⟫_ℝ - u) / F.c.1⟩
  have hd (S : Finset (Fin 3)) (L : Space →ₗ[ℝ] ℝ)
      (hs : ∀ i : Fin 3, i ∈ S ↔ relativeDelay w i.succ = L)
      (x : Space) (hx : x ∈ D) (z : ℝ) :
      (∑ i ∈ S, deriv (w i.succ).e (q i.succ + (z + L (x - p)))) =
        (∑ i ∈ S, deriv (w i.succ).e (q i.succ + z)) ∧
      (∑ i ∈ S, deriv (w i.succ).b (q i.succ + (z + L (x - p)))) =
        (∑ i ∈ S, deriv (w i.succ).b (q i.succ + z)) := by
    have a := four_wave_period w (r x) (r p) (by simp [r, relativeDelay])
      (fun v => (hz x hx v).1) (fun v => (hz x hx v).2)
      (fun v => (hz p hp v).1) (fun v => (hz p hp v).2) S
      (fun i hi j hij => (hs j).mpr (Eq.trans (by
        apply LinearMap.ext
        intro v
        simp [relativeDelay, ← hij]) ((hs i).mp hi))) z
    have e (i : Fin 3) (hi : i ∈ S) : r x i.succ + z = q i.succ + (z + L (x - p)) := by
      simp only [r, (hs i).mp hi, add_assoc, add_comm z]
    have ep (i) : r p i = q i := by simp [r]
    simp only [ep] at a
    exact ⟨(Finset.sum_congr rfl fun i hi => congrArg (deriv (w i.succ).e)
      (e i hi).symm).trans a.1, (Finset.sum_congr rfl fun i hi =>
        congrArg (deriv (w i.succ).b) (e i hi).symm).trans a.2⟩
  apply hy
  let v := ⟪y - p, (w 0).dir.unit⟫_ℝ - F.c.1 * t.val
  have e (i) : r y i + v = ⟪y, (w i).dir.unit⟫_ℝ - F.c.1 * t.val := by
    simp [r, q, relativeDelay, v, inner_sub_left]
    ring
  have he := record_zero h hp w q (fun i => (w i).e) (fun i => (w i).de)
    (fun x hx u => (hz x hx u).1) (fun S L hs x hx z => (hd S L hs x hx z).1) (y - p) v
  have hb := record_zero h hp w q (fun i => (w i).b) (fun i => (w i).db)
    (fun x hx u => (hz x hx u).2) (fun S L hs x hx z => (hd S L hs x hx z).2) (y - p) v
  change (∑ i, (w i).e (r y i + v)) = 0 at he
  change (∑ i, (w i).b (r y i + v)) = 0 at hb
  simpa only [e, planeWave] using And.intro he hb

end

/-!
## I. Adding a fifth detector
-/

private lemma dense_fifth_site (p : Space) (q : Fin 3 → Space)
    (h : LinearIndependent ℝ (fun i => q i - p)) :
    Dense {y | NoSpatialAlias (insert y (insert p (Set.range q))) p} := by
  classical
  let b := basisOfLinearIndependentOfCardEqFinrank h
    (by rw [Fintype.card_fin, Space.finrank_eq_dim])
  let A := {L : Space →ₗ[ℝ] ℝ // L ≠ 0 ∧ ∀ i, ∃ k : ℤ, L (q i - p) = k}
  let code (a : A) (i : Fin 3) : ℤ := (a.property.2 i).choose
  have inj : Function.Injective code := by
    intro a c hac
    apply Subtype.ext
    apply b.ext
    intro i
    have eq : b i = q i - p := by simp [b]
    rw [eq, (a.property.2 i).choose_spec, (c.property.2 i).choose_spec]
    exact congrArg (fun k : ℤ => (k : ℝ)) (congrFun hac i)
  let : Countable A := inj.countable
  let U (j : A × ℤ) := {y : Space | j.1.val (y - p) ≠ (j.2 : ℝ)}
  have ho (j) : IsOpen (U j) :=
    isOpen_ne_fun (j.1.val.continuous_of_finiteDimensional.comp
      (continuous_id.sub continuous_const)) continuous_const
  have hd (j) : Dense (U j) := by
    have hs : Function.Surjective j.1.val :=
      surjective_of_ne_zero_of_finrank_eq_one (K := ℝ) (by simp) j.1.property.1
    exact ((dense_compl_singleton (j.2 : ℝ)).preimage
      (j.1.val.toContinuousLinearMap.isOpenMap hs)).preimage (isOpenMap_sub_right p)
  refine (dense_iInter_of_isOpen ho hd).mono ?_
  intro y hy L hL
  by_contra hn
  let a : A := ⟨L, hn, fun i => hL (q i) (by simp)⟩
  obtain ⟨k, hk⟩ := hL y (Set.mem_insert _ _)
  exact Set.mem_iInter.mp hy (a, k) hk

/-- For every tetrahedron, every open region contains a fifth site that
rules out all nonzero invisible quartets, regardless of frequency or profile. -/
lemma dense_fifth_detector (F : FreeSpace) (p : Space) (q : Fin 3 → Space)
    (h : LinearIndependent ℝ (fun i => q i - p)) :
    Dense {y | 4 ∉ invisibleCounts F (insert y (insert p (Set.range q)))} :=
  (dense_fifth_site p q h).mono fun _ hy => four_not_invisible F (by simp) hy

/-- Every tetrahedron also has a dense set of fifth sites where four
waves still suffice. Rational coordinates admit a refined lattice. -/
lemma dense_fifth_invisible (F : FreeSpace) (p : Space) (q : Fin 3 → Space)
    (h : LinearIndependent ℝ (fun i => q i - p)) :
    Dense {y | IsLeast (invisibleCounts F (insert y (insert p (Set.range q)))) 4} := by
  let b := basisOfLinearIndependentOfCardEqFinrank h
    (by rw [Fintype.card_fin, Space.finrank_eq_dim])
  have hd : Dense (Set.univ.pi fun _ : Fin 3 => Set.range ((↑) : ℚ → ℝ)) :=
    dense_pi Set.univ fun _ _ => Rat.isDenseEmbedding_coe_real.dense
  have ho : IsOpenMap b.equivFun := b.equivFun.toContinuousLinearEquiv.isOpenMap
  refine ((hd.preimage ho).preimage (isOpenMap_sub_right p)).mono ?_
  intro y hy
  have hr (i : Fin 3) : ∃ r : ℚ, (r : ℝ) = b.repr (y - p) i :=
    hy i (Set.mem_univ i)
  choose r er using hr
  let d (i : Fin 3) : ℝˣ := Units.mk0 ((r i).den : ℝ) (by exact_mod_cast (r i).den_ne_zero)
  refine least_lattice F _ ⟨y, Set.mem_insert _ _⟩ p (b.unitsSMul fun i => (d i)⁻¹) ?_
  intro x hx i
  simp only [Module.Basis.repr_unitsSMul, inv_inv, Units.smul_def, smul_eq_mul]
  change ∃ k : ℤ, ((r i).den : ℝ) * b.repr (x - p) i = k
  rcases Set.mem_insert_iff.mp hx with hxy | hx
  · subst x
    refine ⟨(r i).num, ?_⟩
    rw [← er, Rat.cast_def]
    exact mul_div_cancel₀ _ (show ((r i).den : ℝ) ≠ 0 by exact_mod_cast (r i).den_ne_zero)
  rcases Set.mem_insert_iff.mp hx with rfl | ⟨j, rfl⟩
  · exact ⟨0, by simp⟩
  have eq : q j - p = b j := by simp [b]
  rw [eq, b.repr_self_apply]
  split
  · exact ⟨(r i).den, by simp⟩
  · exact ⟨0, by simp⟩

/-!
## J. Necessary structure at five waves
-/

/-- Phase offsets at a detector after aligning the first member of a quintet. -/
def quintetPhase {F : FreeSpace} (w : Fin 5 → VacuumWave F) (p x : Space) (i : Fin 5) : ℝ :=
  ⟪p, (w i).dir.unit⟫_ℝ + relativeDelay w i (x - p)

/-- On an array without a spatial alias, any nontrivial invisible quintet
has a nonzero aligned change in the second wave. One reference contrast
then determines all direction-group contrasts up to a common complex scalar. -/
lemma five_wave_constraint {F : FreeSpace} {p : Space} {D : Set Space}
    (hp : p ∈ D) (h : NoSpatialAlias D p) (w : Fin 5 → VacuumWave F)
    (hw : ∀ x ∈ D, ∀ t, (∑ i, planeWave (w i).e F.c (w i).dir t x) = 0 ∧
      (∑ i, planeWave (w i).b F.c (w i).dir t x) = 0)
    (t : Time) (y : Space)
    (hy : ¬ ((∑ i, planeWave (w i).e F.c (w i).dir t y) = 0 ∧
      (∑ i, planeWave (w i).b F.c (w i).dir t y) = 0)) :
    ∃ x ∈ D, ∃ z, waveContrast w (quintetPhase w p p) (quintetPhase w p x) z 0 ≠ 0 ∧
      ∀ u ∈ D, ∀ v, ∃ c : ℂ, ∀ S : Finset (Fin 4), (∀ i ∈ S, ∀ j : Fin 4,
        (w i.succ).dir.unit = (w j.succ).dir.unit → j ∈ S) →
        (∑ i ∈ S, waveContrast w (quintetPhase w p p) (quintetPhase w p u) v i) =
          c • ∑ i ∈ S, waveContrast w (quintetPhase w p p) (quintetPhase w p x) z i := by
  let q (i : Fin 5) := ⟪p, (w i).dir.unit⟫_ℝ
  let r (x : Space) (i : Fin 5) := q i + relativeDelay w i (x - p)
  have eq (x : Space) (u : ℝ) (i : Fin 5) :
      r x i + u = ⟪x, (w i).dir.unit⟫_ℝ -
        F.c.1 * (Time.mk ((⟪x - p, (w 0).dir.unit⟫_ℝ - u) / F.c.1)).val := by
    change r x i + u = _ - F.c.1 * ((⟪x - p, (w 0).dir.unit⟫_ℝ - u) / F.c.1)
    rw [mul_div_cancel₀ _ F.c.val_ne_zero]
    simp [r, q, relativeDelay, inner_sub_left]
    ring
  have hz (x : Space) (hx : x ∈ D) (u : ℝ) :
      (∑ i, (w i).e (r x i + u)) = 0 ∧ (∑ i, (w i).b (r x i + u)) = 0 := by
    simp only [eq]
    exact hw x hx ⟨(⟪x - p, (w 0).dir.unit⟫_ℝ - u) / F.c.1⟩
  have bal (x : Space) (hx : x ∈ D) (z : ℝ) : ∑ i, waveContrast w (r p) (r x) z i = 0 :=
    contrast_balance w (r p) (r x) (by simp [r, relativeDelay])
      (fun v => (hz p hp v).1) (fun v => (hz p hp v).2)
      (fun v => (hz x hx v).1) (fun v => (hz x hx v).2) z
  by_cases hn : ∃ x ∈ D, ∃ z, waveContrast w (r p) (r x) z 0 ≠ 0
  · obtain ⟨x, hx, z, hn⟩ := hn
    exact ⟨x, hx, z, hn, fun u hu v =>
      contrast_proportional w (r p) (r x) (r u) z v (bal x hx z) (bal u hu v) hn⟩
  push Not at hn
  exfalso
  have hd (S : Finset (Fin 4)) (L : Space →ₗ[ℝ] ℝ)
      (hs : ∀ i : Fin 4, i ∈ S ↔ relativeDelay w i.succ = L)
      (x : Space) (hx : x ∈ D) (z : ℝ) :
      (∑ i ∈ S, deriv (w i.succ).e (q i.succ + (z + L (x - p)))) =
        (∑ i ∈ S, deriv (w i.succ).e (q i.succ + z)) ∧
      (∑ i ∈ S, deriv (w i.succ).b (q i.succ + (z + L (x - p)))) =
        (∑ i ∈ S, deriv (w i.succ).b (q i.succ + z)) := by
    have a := contrast_group_zero w (r p) (r x) z (bal x hx z) (hn x hx z) S
      (fun i hi j hij => (hs j).mpr (Eq.trans (by
        apply LinearMap.ext
        intro v
        simp [relativeDelay, ← hij]) ((hs i).mp hi)))
    have e (i : Fin 4) (hi : i ∈ S) : r x i.succ + z = q i.succ + (z + L (x - p)) := by
      simp only [r, (hs i).mp hi, add_assoc, add_comm z]
    have ep (i) : r p i = q i := by simp [r]
    simp only [ep] at a
    exact ⟨(Finset.sum_congr rfl fun i hi => congrArg (deriv (w i.succ).e)
      (e i hi).symm).trans a.1, (Finset.sum_congr rfl fun i hi =>
        congrArg (deriv (w i.succ).b) (e i hi).symm).trans a.2⟩
  apply hy
  let v := ⟪y - p, (w 0).dir.unit⟫_ℝ - F.c.1 * t.val
  have e (i) : r y i + v = ⟪y, (w i).dir.unit⟫_ℝ - F.c.1 * t.val := by
    simp [r, q, relativeDelay, v, inner_sub_left]
    ring
  have he := record_zero h hp w q (fun i => (w i).e) (fun i => (w i).de)
    (fun x hx u => (hz x hx u).1) (fun S L hs x hx z => (hd S L hs x hx z).1) (y - p) v
  have hb := record_zero h hp w q (fun i => (w i).b) (fun i => (w i).db)
    (fun x hx u => (hz x hx u).2) (fun S L hs x hx z => (hd S L hs x hx z).2) (y - p) v
  change (∑ i, (w i).e (r y i + v)) = 0 at he
  change (∑ i, (w i).b (r y i + v)) = 0 at hb
  simpa only [e, planeWave] using And.intro he hb

/-- Every pair of directions in an invisible quintet must be distinct on
an alias-free array. Padding a smaller family cannot realize the threshold. -/
lemma five_wave_injective {F : FreeSpace} {p : Space} {D : Set Space}
    (hp : p ∈ D) (h : NoSpatialAlias D p) (w : Fin 5 → VacuumWave F)
    (hw : ∀ x ∈ D, ∀ t, (∑ i, planeWave (w i).e F.c (w i).dir t x) = 0 ∧
      (∑ i, planeWave (w i).b F.c (w i).dir t x) = 0)
    (t : Time) (y : Space)
    (hy : ¬ ((∑ i, planeWave (w i).e F.c (w i).dir t y) = 0 ∧
      (∑ i, planeWave (w i).b F.c (w i).dir t y) = 0)) :
    Function.Injective (fun i => (w i).dir.unit) := by
  intro i j hij
  by_contra hn
  let a := Equiv.swap (0 : Fin 5) i
  let e := (Equiv.swap (1 : Fin 5) (a.symm j)).trans a
  have h0 : (0 : Fin 5) ≠ a.symm j := by
    intro eq
    apply hn
    have he := congrArg a eq
    rw [Equiv.apply_symm_apply] at he
    simpa [a] using he
  have e0 : e 0 = i := by
    rw [show e 0 = a (Equiv.swap (1 : Fin 5) (a.symm j) 0) from rfl,
      Equiv.swap_apply_of_ne_of_ne (by decide) h0]
    simp [a]
  have e1 : e 1 = j := by simp [e]
  have re (f : VacuumWave F → V) : (∑ k, f ((w ∘ e) k)) = ∑ k, f (w k) :=
    Equiv.sum_comp e (fun k => f (w k))
  have eq (x : Space) (u : Time) :
      ((∑ k, planeWave ((w ∘ e) k).e F.c ((w ∘ e) k).dir u x) = 0 ∧
       (∑ k, planeWave ((w ∘ e) k).b F.c ((w ∘ e) k).dir u x) = 0) ↔
      ((∑ k, planeWave (w k).e F.c (w k).dir u x) = 0 ∧
       (∑ k, planeWave (w k).b F.c (w k).dir u x) = 0) := by
    exact and_congr (congrArg (· = 0) (re (fun v => planeWave v.e F.c v.dir u x))).to_iff
      (congrArg (· = 0) (re (fun v => planeWave v.b F.c v.dir u x))).to_iff
  obtain ⟨x, _, z, hz, _⟩ := five_wave_constraint hp h (w ∘ e)
    (fun x hx u => (eq x u).mpr (hw x hx u)) t y (mt (eq y t).mp hy)
  apply hz
  change (w i).dir.unit = (w j).dir.unit at hij
  have hi : (0 : Fin 4).succ = (1 : Fin 5) := rfl
  apply waveContrast_eq_zero
  simp [quintetPhase, relativeDelay, hi, e0, e1, hij]


/-!
## K. Excluding quintets with finite fronts
-/

private lemma two_levels {p : Fin 5 → Space}
    (h : NoSpatialAlias (Set.range p) (p 0)) (L : Space →ₗ[ℝ] ℝ) (a b : ℝ)
    (hs : ∀ i, L (p i) = a ∨ L (p i) = b) : L = 0 := by
  by_cases hab : b - a = 0
  · apply h
    rintro _ ⟨i, rfl⟩
    refine ⟨0, ?_⟩
    rw [map_sub, Int.cast_zero]
    rcases hs i with hi | hi <;> rcases hs 0 with hz | hz <;> linarith
  have e : (b - a)⁻¹ • L = 0 := by
    apply h
    rintro _ ⟨i, rfl⟩
    rw [LinearMap.smul_apply, smul_eq_mul, map_sub]
    rcases hs i with hi | hi <;> rcases hs 0 with hz | hz <;> rw [hi, hz]
    · exact ⟨0, by simp⟩
    · exact ⟨-1, by rw [← neg_sub b a, mul_neg, inv_mul_cancel₀ hab]; norm_num⟩
    · exact ⟨1, by simp [hab]⟩
    · exact ⟨0, by simp⟩
  exact (smul_eq_zero.mp e).resolve_left (inv_ne_zero hab)

/-- Five disjoint sets of exceptional sites have total size at most five. -/
private lemma gap_count (g : Fin 5 → Fin 5 → ℝ)
    (hd : ∀ x i j, 0 < g i x → 0 < g j x → i = j) :
    ∑ i, (Finset.univ.filter fun x => 0 < g i x).card ≤ 5 := by
  have eq (i) : (Finset.univ.filter fun x => 0 < g i x).card =
      ∑ x, if 0 < g i x then (1 : ℕ) else 0 := by simp
  simp_rw [eq]
  rw [Finset.sum_comm]
  have h (x : Fin 5) : (Finset.univ.filter fun i => 0 < g i x).card ≤ 1 := by
    rw [Finset.card_le_one_iff]
    intro i j hi hj
    exact hd x i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  simpa using Finset.sum_le_sum (s := Finset.univ) fun x _ => h x

private lemma every_front_late {p : Fin 5 → Space}
    (h : NoSpatialAlias (Set.range p) (p 0))
    (L : Fin 5 → Space →ₗ[ℝ] ℝ) (hi : Function.Injective L)
    (a m : Fin 5 → ℝ) (g : Fin 5 → Fin 5 → ℝ)
    (hg : ∀ i x, g i x = L i (p x) - a i - m x)
    (hn : ∀ i x, 0 ≤ g i x)
    (hd : ∀ x i j, 0 < g i x → 0 < g j x → i = j) (i : Fin 5) :
    ∃ x, 0 < g i x := by
  by_contra! he
  have hz (x) : g i x = 0 := le_antisymm (he x) (hn i x)
  let n (j : Fin 5) := (Finset.univ.filter fun x => 0 < g j x).card
  have hn' (j : Fin 5) (hj : j ≠ i) : 2 ≤ n j := by
    by_contra! hlt
    obtain ⟨k, hk⟩ := Finset.card_le_one_iff_subset_singleton.mp
      (show (Finset.univ.filter fun x => 0 < g j x).card ≤ 1 by unfold n at hlt; omega)
    apply hj
    apply hi
    apply sub_eq_zero.mp
    apply two_levels h _ (a j - a i) (a j - a i + g j k)
    intro x
    rw [LinearMap.sub_apply]
    by_cases hx : 0 < g j x
    · have ex : x = k := Finset.mem_singleton.mp (hk (Finset.mem_filter.mpr
        ⟨Finset.mem_univ x, hx⟩))
      subst x
      right
      linarith [hg i k, hg j k, hz k]
    · left
      linarith [hg i x, hg j x, hz x, hn j x]
  have count : (∑ _j ∈ Finset.univ.erase i, (2 : ℕ)) ≤ 5 :=
    (Finset.sum_le_sum (s := Finset.univ.erase i) (f := fun _ => (2 : ℕ))
      fun j hj => hn' j (Finset.mem_erase.mp hj).1).trans
      ((Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)).trans (gap_count g hd))
  simp [Finset.card_erase_of_mem] at count

private lemma fronts_impossible {p : Fin 5 → Space}
    (h : NoSpatialAlias (Set.range p) (p 0))
    (L : Fin 5 → Space →ₗ[ℝ] ℝ) (hi : Function.Injective L)
    (a m : Fin 5 → ℝ) (g : Fin 5 → Fin 5 → ℝ)
    (hg : ∀ i x, g i x = L i (p x) - a i - m x)
    (hn : ∀ i x, 0 ≤ g i x)
    (hd : ∀ x i j, 0 < g i x → 0 < g j x → i = j) : False := by
  choose e he using every_front_late h L hi a m g hg hn hd
  have inj : Function.Injective e := fun i j eq =>
    hd (e j) i j (eq ▸ he i) (he j)
  have sur := Finite.surjective_of_injective inj
  let d (i) := (g i (e i))⁻¹
  let r := ∑ i, d i
  have hr : 0 < r := Finset.sum_pos (fun i _ => inv_pos.mpr (he i)) Finset.univ_nonempty
  let M := ∑ i, d i • L i
  let c := ∑ i, d i * a i
  have base (j) : M (p (e j)) = c + r * m (e j) + 1 := by
    have one : (∑ i, d i * g i (e j)) = 1 := by
      rw [Finset.sum_eq_single j]
      · exact inv_mul_cancel₀ (he j).ne'
      · intro i _ hij
        have hz := le_antisymm (le_of_not_gt (fun ht => hij (hd _ _ _ ht (he j)))) (hn i (e j))
        rw [hz, mul_zero]
      · simp
    simp only [hg, mul_sub, Finset.sum_sub_distrib] at one
    rw [← Finset.sum_mul] at one
    unfold M c r
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, smul_eq_mul]
    linarith
  have eq (i) : M = r • L i := by
    apply sub_eq_zero.mp
    apply two_levels h _ (c + 1 - r * a i) (c + 1 - r * a i - r * g i (e i))
    intro x
    obtain ⟨j, rfl⟩ := sur x
    rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, base, ← show
      g i (e j) + a i + m (e j) = L i (p (e j)) by rw [hg]; ring]
    by_cases hij : i = j
    · subst j
      right
      ring
    · have hz := le_antisymm (le_of_not_gt (fun ht => hij (hd _ _ _ ht (he j)))) (hn i (e j))
      left
      rw [hz]
      ring
  exact (show (0 : Fin 5) ≠ 1 by decide)
    (hi (smul_right_injective _ hr.ne' ((eq 0).symm.trans (eq 1))))

/-- Five vacuum waves with finite fronts cannot hide on five alias-free
sites. No upper frequency bound, common waveform or late-time decay is required. -/
lemma five_front_detection {F : FreeSpace} (p : Fin 5 → Space)
    (h : NoSpatialAlias (Set.range p) (p 0)) (w : Fin 5 → VacuumWave F)
    (a : Fin 5 → ℝ) (hf : ∀ i, HasWaveFront (w i) (a i))
    (hw : ∀ x ∈ Set.range p, ∀ t, (∑ i, planeWave (w i).e F.c (w i).dir t x) = 0 ∧
      (∑ i, planeWave (w i).b F.c (w i).dir t x) = 0)
    (t : Time) (y : Space) :
    (∑ i, planeWave (w i).e F.c (w i).dir t y) = 0 ∧
    (∑ i, planeWave (w i).b F.c (w i).dir t y) = 0 := by
  by_contra hy
  have hi := five_wave_injective (Set.mem_range_self 0) h w hw t y hy
  choose m hm using fun j => four_fronts w a hf hi (p j) (hw _ (Set.mem_range_self j))
  let L (i : Fin 5) : Space →ₗ[ℝ] ℝ := (innerSL ℝ (w i).dir.unit).toLinearMap
  have hl (i) (x : Space) : L i x = ⟪x, (w i).dir.unit⟫_ℝ :=
    real_inner_comm x (w i).dir.unit
  have inj : Function.Injective L := by
    intro i j hij
    apply hi
    apply ext_inner_left ℝ
    intro x
    change ⟪x, (w i).dir.unit⟫_ℝ = ⟪x, (w j).dir.unit⟫_ℝ
    rw [← hl, ← hl, hij]
  let g (i x) := ⟪p x, (w i).dir.unit⟫_ℝ - a i - m x
  refine fronts_impossible h L inj a m g (fun i x => by simp only [g, hl])
    (fun i x => sub_nonneg.mpr (hm x i).1) ?_
  exact fun x i j u v => (hm x i).2 j (sub_pos.mp u) (sub_pos.mp v)

end Electromagnetism.ThreeDimension
