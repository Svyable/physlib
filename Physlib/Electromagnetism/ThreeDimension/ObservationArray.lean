/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.Vandermonde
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

## iii. Table of contents

- A. Geometry of a transverse family
- B. Polarization
- C. Detector constraints
- D. Array bounds
- E. Periodic waves on two parallel lines
- F. Reciprocal lattice and polarizations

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
  simp [Finsupp.single_apply]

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
  ring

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

end Electromagnetism.ThreeDimension
