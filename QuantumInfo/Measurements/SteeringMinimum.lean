/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringRigidity
import Mathlib.Tactic.Module

/-!
# Exact cardinalities on an oblique steering boundary

The endpoint sign law gives an optimal ensemble and a closed count of its active states.

## i. Overview

Fix nonzero witness components whose squared sum is one. The three pair moments
determine the off-diagonal coordinates of the noisy settings. Realize the endpoint
law on its positive support alone. Rigidity and moment inversion prove optimality
even over arbitrary stochastic response laws.

## ii. Key results

- `Steering.face_minimum` computes the minimum on the whole family.
- `Steering.face_four_iff` identifies exactly when four labels suffice on the family.

## iii. Table of contents

- A. Constructing the endpoint ensemble
- B. Sharp minimum
- C. Four-label boundary

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

variable {a b c u v w : ℝ}

/-! ## A. Constructing the endpoint ensemble -/

lemma sum_support {E : Type} [AddCommMonoid E] (h : 0 ≤ skewLimit u v w)
    (f : Bool × Bool × Bool → E) (hz : ∀ i, cornerWeight u v w i = 0 → f i = 0) :
    (∑ i : {i // 0 < cornerWeight u v w i}, f i.val) = ∑ i, f i := by
  have hs := Fintype.sum_subtype_add_sum_subtype (fun i => 0 < cornerWeight u v w i) f
  have he : (∑ i : {i // ¬0 < cornerWeight u v w i}, f i.val) = 0 :=
    Finset.sum_eq_zero fun i _ => hz i.val
      (le_antisymm (le_of_not_gt i.property) (corner_nonneg h i.val))
  rwa [he, add_zero] at hs

lemma weight_total (h : 0 ≤ skewLimit u v w) :
    ∑ i : {i // 0 < cornerWeight u v w i}, cornerWeight u v w i.val = 1 := by
  rw [sum_support h (cornerWeight u v w) (fun _ he => he)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, cornerWeight, corner, spin,
    Bool.false_eq_true,
    ↓reduceIte]
  ring

/-- The endpoint model uses only vertices with strictly positive weight. -/
def faceEnsemble (P : Triad) (h : FullDirection a b c) (hm : 0 ≤ skewLimit u v w) :
    MEnsemble Qubit {i // 0 < cornerWeight u v w i} where
  distr := ProbDistribution.mk' (fun i => cornerWeight u v w i.val)
    (fun i => i.property.le) (weight_total hm)
  var i := {
    M := (1 / 2 : ℝ) • bloch P (signedCoord a i.val.1) (signedCoord b i.val.2.1)
      (signedCoord c i.val.2.2)
    nonneg := smul_nonneg (by norm_num)
      (ball_nonneg P (by rw [signed_sq, signed_sq, signed_sq]; exact h.unit.le))
    tr := by rw [HermitianMat.trace_smul, bloch_trace]; norm_num }

lemma face_response (P : Triad) (h : FullDirection a b c) (hm : 0 ≤ skewLimit u v w)
    (f : Bool × Bool × Bool → Bool) (k : Bool) :
    response (faceEnsemble P h hm) (bitLaw (fun i => f i.val)) k =
      ∑ i : Bool × Bool × Bool, (if f i = k then cornerWeight u v w i else 0) •
        ((1 / 2 : ℝ) • bloch P (signedCoord a i.1) (signedCoord b i.2.1)
          (signedCoord c i.2.2)) := by
  refine Eq.trans ?_ (sum_support hm _ ?_)
  swap
  · intro i hi; simp [hi]
  unfold response
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : mass (faceEnsemble P h hm) (bitLaw (fun i => f i.val)) i k =
      if f i.val = k then cornerWeight u v w i.val else 0 := by
    change cornerWeight u v w i.val * (ProbDistribution.constant (f i.val) k : ℝ) = _
    rw [ProbDistribution.constant_def']
    split <;> simp
  rw [he]
  rfl

lemma face_realized (P : Triad) (h : FullDirection a b c) (hm : 0 ≤ skewLimit u v w) :
    cornerCount u v w ∈ labelSizes (axisVector P a (b * u) (c * v))
      (axisVector P (a * u) b (c * w)) (axisVector P (a * v) (b * w) c) := by
  refine ⟨{i // 0 < cornerWeight u v w i}, inferInstance, rfl, faceEnsemble P h hm,
    bitLaw (fun i => i.val.1), bitLaw (fun i => i.val.2.1), bitLaw (fun i => i.val.2.2),
    ?_, ?_, ?_⟩
  · funext k
    rw [face_response P h hm Prod.fst]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    cases k <;> simp [noisy, axisVector, cornerWeight, corner, spin, signedCoord, bloch, plane] <;>
      module
  · funext k
    rw [face_response P h hm (fun i => i.2.1)]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    cases k <;> simp [noisy, axisVector, cornerWeight, corner, spin, signedCoord, bloch, plane] <;>
      module
  · funext k
    rw [face_response P h hm (fun i => i.2.2)]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    cases k <;> simp [noisy, axisVector, cornerWeight, corner, spin, signedCoord, bloch, plane] <;>
      module

/-! ## B. Sharp minimum -/

/-- The lightest opposite pair controls the maximum triple moment and hence the minimum. -/
lemma face_minimum (P : Triad) (h : FullDirection a b c) (hm : 0 ≤ skewLimit u v w) :
    IsLeast (labelSizes (axisVector P a (b * u) (c * v)) (axisVector P (a * u) b (c * w))
      (axisVector P (a * v) (b * w) c)) (cornerCount u v w) := by
  refine ⟨face_realized P h hm, ?_⟩
  rintro n ⟨I, inst, rfl, e, r, s, t, hr, hs, ht⟩
  exact corner_bound (face_moments P h e r s t hr hs ht)

/-- A negative pair weight is impossible for any finite model. -/
lemma face_feasible (P : Triad) (h : FullDirection a b c) :
    (labelSizes (axisVector P a (b * u) (c * v)) (axisVector P (a * u) b (c * w))
      (axisVector P (a * v) (b * w) c)).Nonempty ↔ 0 ≤ skewLimit u v w := by
  constructor
  · rintro ⟨_, I, inst, _, e, r, s, t, hr, hs, ht⟩
    exact (abs_nonneg _).trans (skew_bound (face_moments P h e r s t hr hs ht))
  · exact fun hm => ⟨_, face_realized P h hm⟩

/-! ## C. Four-label boundary -/

/-- Each pair contributes one point if its mass plus the limit is positive, and one
more if its mass strictly exceeds the limit. -/
def pairCount (m q : ℝ) : ℕ := (if 0 < q + m then 1 else 0) + (if m < q then 1 else 0)

lemma count_formula (u v w : ℝ) :
    let m := skewLimit u v w
    cornerCount u v w = pairCount m (1 + u + v + w) + pairCount m (1 + u - v - w) +
      pairCount m (1 - u + v - w) + pairCount m (1 - u - v + w) := by
  dsimp only
  unfold cornerCount
  have hh (p : Bool × Bool × Bool → Prop) [DecidablePred p] :
      Fintype.card {i // p i} = ∑ i, if p i then 1 else 0 := by
    rw [Fintype.card_subtype, Finset.sum_boole, Nat.cast_id]
  rw [hh]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, cornerWeight, spin, corner,
    Bool.false_eq_true, ↓reduceIte, pairCount]
  norm_num [sub_eq_add_neg]
  omega

lemma pair_eq_one {m q : ℝ} (hm : 0 < m) (hq : m ≤ q) :
    1 ≤ pairCount m q ∧ (pairCount m q = 1 ↔ q = m) := by
  rw [pairCount, ite_eq_left (by linarith : 0 < q + m)]
  rcases hq.eq_or_lt with he | he
  · simp [he]
  · simp [he, he.ne']

lemma count_four {u v w : ℝ} (hm : 0 < skewLimit u v w) :
    cornerCount u v w ≤ 4 ↔ u = 0 ∧ v = 0 ∧ w = 0 := by
  have hh : skewLimit u v w ≤ min (min (1 + u + v + w) (1 + u - v - w))
      (min (1 - u + v - w) (1 - u - v + w)) := le_rfl
  simp only [le_min_iff] at hh
  obtain ⟨ha, ha'⟩ := pair_eq_one hm hh.1.1
  obtain ⟨hb, hb'⟩ := pair_eq_one hm hh.1.2
  obtain ⟨hc, hc'⟩ := pair_eq_one hm hh.2.1
  obtain ⟨hd, hd'⟩ := pair_eq_one hm hh.2.2
  rw [count_formula]
  constructor
  · intro h
    have e1 := ha'.mp (by omega)
    have e2 := hb'.mp (by omega)
    have e3 := hc'.mp (by omega)
    have e4 := hd'.mp (by omega)
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num [skewLimit, pairCount]
/-- With all four opposite pairs present, four labels suffice precisely at zero skew
in the three off-diagonal moments. -/
lemma face_four_iff (P : Triad) (h : FullDirection a b c) (hm : 0 < skewLimit u v w) :
    FitsLabels (axisVector P a (b * u) (c * v)) (axisVector P (a * u) b (c * w))
      (axisVector P (a * v) (b * w) c) 4 ↔ u = 0 ∧ v = 0 ∧ w = 0 := by
  rw [← count_four hm]
  exact ⟨fun hf => (face_minimum P h hm.le).2 (fitsLabels_iff.mp hf),
    fun hn => fitsLabels_mono (fitsLabels_iff.mpr (face_realized P h hm.le)) hn⟩

/-- A symmetric negative perturbation of any nondegenerate orthogonal boundary point
requires seven labels, however small the perturbation. -/
lemma seven_labels (P : Triad) (h : FullDirection a b c) {d : ℝ}
    (hd : 0 < d) (hu : d < 1 / 3) :
    IsLeast (labelSizes (axisVector P a (b * -d) (c * -d))
      (axisVector P (a * -d) b (c * -d)) (axisVector P (a * -d) (b * -d) c)) 7 := by
  have he : skewLimit (-d) (-d) (-d) = 1 - 3 * d := by
    unfold skewLimit
    rw [min_eq_left (by linarith : 1 + -d + -d + -d ≤ 1 + -d - -d - -d),
      min_eq_left (le_min (by linarith) (by linarith))]
    ring
  have hn : 0 < skewLimit (-d) (-d) (-d) := by rw [he]; linarith
  have hc : cornerCount (-d) (-d) (-d) = 7 := by
    rw [count_formula]
    simp only [pairCount, he]
    split_ifs <;> first | rfl | linarith
  exact hc ▸ face_minimum P h hn.le

end Steering
