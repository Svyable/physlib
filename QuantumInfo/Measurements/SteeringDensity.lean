/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringRounding

/-!
# Finite steering trials at arbitrary precision

Every exact model admits finite data with a certified error in its observed moments.

## i. Overview

Rounding each bias costs at most one mesh unit per term. The centered and
padded columns cost ten. Normalization costs at most eight more per label
in the aggregate, and the final visibility rounding costs one mesh unit.

## ii. Key results

- `Steering.round_report` bounds one rounded response.
- `Steering.round_trial` rounds all three reports on a common parent.

## iii. Table of contents

- A. Rounding moments
- B. Rounding the model

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

variable {k n : ℕ} {v w a b c : ℝ} {L : BlochList k}

/-! ## A. Rounding moments -/

lemma balanced_bounds (h : Balanced L) :
    (∀ i, |L.p i| ≤ 1) ∧ (∀ i, |L.x i| ≤ 1) ∧
    (∀ i, |L.y i| ≤ 1) ∧ (∀ i, |L.z i| ≤ 1) := by
  have hp (i : Fin k) : L.p i ≤ 1 :=
    (Finset.single_le_sum (f := L.p) (fun j _ => (h.1 j).1) (Finset.mem_univ i)).trans_eq h.2.1
  have hs (i : Fin k) := (h.1 i).2.trans (pow_le_pow_left₀ (h.1 i).1 (hp i) 2)
  refine ⟨fun i => by rw [abs_of_nonneg (h.1 i).1]; exact hp i, ?_, ?_, ?_⟩
  all_goals
    intro i
    apply abs_le_of_sq_le_sq _ zero_le_one
    linarith only [hs i, sq_nonneg (L.x i), sq_nonneg (L.y i), sq_nonneg (L.z i)]

lemma round_moment (hk : 0 < k) (hn : 0 < n) {x r : Fin k → ℝ} {m : ℝ}
    (hx : ∀ i, |x i| ≤ 1) (hm : m = 0 ∨ m = 1)
    {u q : MeshRow k n} (hu : ∀ i, |recenter m (readRow u) i - x i| ≤ 2 * (1 / (n : ℝ)))
    (hq : ∀ i, |readRow q i - r i| ≤ 1 / (n : ℝ))
    (he : momentSum r x = v*a) (hv : |v| ≤ 1)
    (hw : |w-v| ≤ 1 / (n : ℝ)) (ha : |a| ≤ 1) :
    |momentSum (readRow q) (fun i => rawColumn m u i / padding k (1 / (n : ℝ))) - w*a| ≤
      20*k*(1 / (n : ℝ)) := by
  let δ : ℝ := 1 / n
  have hd : 0 ≤ δ := by unfold δ; positivity
  have hs (i : Fin k) : |readRow q i * rawColumn m u i - r i * x i| ≤ 11*δ := by
    have hp : |rawColumn m u i - x i| ≤ 10*δ := by
      rw [rawColumn, add_sub_right_comm]
      refine (abs_add_le _ _).trans ((add_le_add (hu i) le_rfl).trans ?_)
      change 2 * δ + |m * (8 * δ)| ≤ 10 * δ
      rcases hm with rfl | rfl <;> rw [abs_of_nonneg (by positivity)] <;> linarith
    rw [show readRow q i * rawColumn m u i - r i * x i =
        readRow q i * (rawColumn m u i - x i) + (readRow q i - r i) * x i by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_of_le_one_left (abs_nonneg (rawColumn m u i - x i)) (node_bound hn (q i))
    have h2 := mul_le_of_le_one_right (abs_nonneg (readRow q i - r i)) (hx i)
    change |readRow q i| * _ ≤ _ at h1
    linarith only [h1, h2, hp, show |readRow q i - r i| ≤ δ from hq i]
  have hb : |momentSum (readRow q) (rawColumn m u) - v*a| ≤ k*(11*δ) := he ▸
    (show |momentSum (readRow q) (rawColumn m u) - momentSum r x| ≤ k*(11*δ) from sum_error hs)
  have hv' : |v*a| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ha).trans hv
  have hD : 1 ≤ padding k δ := le_add_of_nonneg_right (by positivity)
  have hD' : 0 < padding k δ := by linarith
  refine (abs_sub_le _ (v*a) _).trans ?_
  have hw' : |v*a-w*a| ≤ δ := by
    rw [← sub_mul, abs_mul, abs_sub_comm]
    exact (mul_le_of_le_one_right (abs_nonneg _) ha).trans hw
  have hn' : δ ≤ k*δ := le_mul_of_one_le_left hd (by exact_mod_cast hk)
  suffices |momentSum (readRow q) (fun i => rawColumn m u i / padding k δ) - v*a| ≤
      19*k*δ by
    change _ + _ ≤ 20*k*δ
    linarith only [this, hw', hn']
  simp only [momentSum, ← mul_div_assoc, ← Finset.sum_div]
  rw [div_sub' hD'.ne', abs_div, abs_of_pos hD']
  refine (div_le_self (abs_nonneg _) hD).trans ?_
  change |momentSum (readRow q) (rawColumn m u) - _| ≤ _
  have ht : |8*k*δ*(v*a)| ≤ 8*k*δ := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 8*k*δ)]
    exact mul_le_of_le_one_right (by positivity) hv'
  rw [show padding k δ * (v*a) = v*a + 8*k*δ*(v*a) by unfold padding; ring, ← sub_sub]
  exact (abs_sub _ _).trans ((add_le_add hb ht).trans (by apply le_of_eq; ring))

/-- One column approximates the desired list after subtracting the mean error. -/
def NearColumn (m : ℝ) (u : MeshRow k n) (x : Fin k → ℝ) : Prop :=
  ∀ i, |recenter m (readRow u) i - x i| ≤ 2 * (1 / (n : ℝ))

lemma round_report (hk : 0 < k) (hn : 0 < n) (h : Balanced L)
    {p x y z : MeshRow k n} (hp : NearColumn 1 p L.p) (hx : NearColumn 0 x L.x)
    (hy : NearColumn 0 y L.y) (hz : NearColumn 0 z L.z) (hv : |v| ≤ 1)
    (hw : |w-v| ≤ 1 / (n : ℝ)) {r : Fin k → ℝ} (hr : RowFit L r 0 (v*a) (v*b) (v*c))
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    ∃ q : MeshRow k n, RowFit (meshList p x y z) (readRow q)
      (20*k*(1 / (n : ℝ))) (w*a) (w*b) (w*c) := by
  obtain ⟨bp, bx, by', bz⟩ := balanced_bounds h
  obtain ⟨q, hq⟩ := round_column hn hr.1
  obtain ⟨_, ep, ex, ey, ez⟩ := hr
  simp only [abs_nonpos_iff, sub_eq_zero] at ep ex ey ez
  refine ⟨q, fun i => node_bound hn (q i), ?_, round_moment hk hn bx (.inl rfl) hx hq ex hv hw ha,
    round_moment hk hn by' (.inl rfl) hy hq ey hv hw hb,
    round_moment hk hn bz (.inl rfl) hz hq ez hv hw hc⟩
  simpa only [meshList, mul_zero, sub_zero] using round_moment hk hn bp (.inr rfl) hp hq
    (show momentSum r L.p = v*0 by rw [ep, mul_zero]) hv hw (by norm_num)

/-! ## B. Rounding the model -/

/-- Four parent columns, three response columns and one visibility index. -/
abbrev TrialCode (k n : ℕ) := (Fin 7 → MeshRow k n) × Fin (n+1)

/-- Test a grid point using only finite arithmetic. -/
def MeshPass (u : TrialCode k n) : Prop :=
  TrialFit (meshList (u.1 0) (u.1 1) (u.1 2) (u.1 3))
    (readRow (u.1 4)) (readRow (u.1 5)) (readRow (u.1 6)) (nodeValue n u.2)
    (20*k*(1 / (n : ℝ)))

lemma round_trial (hk : 0 < k) (hn : 0 < n) (hv : |v| ≤ 1)
    {r s t : Fin k → ℝ} (h : TrialFit L r s t v 0) :
    ∃ u : TrialCode k n, MeshPass u ∧ |nodeValue n u.2 - v| ≤ 1 / (n : ℝ) := by
  obtain ⟨bp, bx, by', bz⟩ := balanced_bounds h.1
  obtain ⟨p, hp⟩ := center_round hk hn bp h.1.2.1
  obtain ⟨x, hx⟩ := center_round hk hn bx h.1.2.2.1
  obtain ⟨y, hy⟩ := center_round hk hn by' h.1.2.2.2.1
  obtain ⟨z, hz⟩ := center_round hk hn bz h.1.2.2.2.2
  obtain ⟨j, hj⟩ := nearest_node hn hv
  obtain ⟨r', hr⟩ := round_report hk hn h.1 hp hx hy hz hv hj h.2.1
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨s', hs⟩ := round_report hk hn h.1 hp hx hy hz hv hj h.2.2.1
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨t', ht⟩ := round_report hk hn h.1 hp hx hy hz hv hj h.2.2.2
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨(![p, x, y, z, r', s', t'], j), ⟨round_balanced hk h.1 hp hx hy hz, hr, hs, ht⟩, hj⟩

end Steering
