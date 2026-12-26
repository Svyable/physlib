/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.FiniteCutBounds

/-!
# A multiscale cut resistance bound

Clipping the lowest layer strictly decreases the number of sites above
the minimum. Each cardinality is charged at most once. Reciprocal crossing
flows add by the two-term weighted Cauchy inequality.
-/

@[expose] public section
open Finset ReversibleFlow
namespace QuantumRelaxation.Grid
variable {ι : Type*} [Fintype ι] {q : ι → ℝ} {r : ι → ι → ℝ}

lemma series_bound {u v A B E F : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hE : 0 ≤ E) (hF : 0 ≤ F) (hu : u^2 ≤ A*E) (hv : v^2 ≤ B*F) :
    (u+v)^2 ≤ (A+B)*(E+F) := by
  have h : 2*u*v ≤ A*F+B*E := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [sq_nonneg (A*F-B*E),mul_le_mul hu hv (sq_nonneg v) (mul_nonneg hA hE)]
  linarith

/-- Reciprocal flow allowance indexed by the size of the upper side. -/
def Covers (q : ι → ℝ) (r : ι → ι → ℝ) (w : ℕ → ℝ) :=
  ∀ s : ι → Bool, (∃ i, s i = true) → (∃ i, s i = false) →
    1 ≤ w (Cut.side s false).card * Cut.crossing q r s

lemma clip_local (hq : ∀ i, 0 < q i) (hr : ∀ i j, 0 ≤ r i j)
    (x : ι → ℝ) {a b : ι}
    (ha : ∀ i, x a ≤ x i) (hab : x a < x b)
    (hb : ∀ i, x a < x i → x b ≤ x i) :
    let y := fun i => max (x i) (x b)
    let c := fun i j => q i * r i j
    2 * production c y y + Cut.crossing q r (fun i => decide (x i = x a)) * (x b - x a)^2 ≤ 2 * production c x x := by
  intro y c
  let s := fun i => decide (x i = x a)
  change 2 * production c y y + Cut.crossing q r s * (x b - x a)^2 ≤ _
  unfold production Cut.crossing
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [sum_mul,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have hprod := mul_nonneg (hq i).le (hr i j)
  rcases (ha i).eq_or_lt with hi | hi <;> rcases (ha j).eq_or_lt with hj | hj
  · simp [y,s,← hi,← hj]
  · have h := hb j hj
    simp [y,c,s,← hi,hj.ne',max_eq_right hab.le,max_eq_left h]
    nlinarith only [mul_nonneg hprod (mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr h))]
  · have h := hb i hi
    simp [y,c,s,← hj,hi.ne',max_eq_right hab.le,max_eq_left h]
    nlinarith only [mul_nonneg hprod (mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr h))]
  · simp [y,s,hi.ne',hj.ne',max_eq_left (hb i hi),max_eq_left (hb j hj)]

/-- Sites strictly above a specified base value. -/
noncomputable def above (x : ι → ℝ) (a : ι) := univ.filter fun i => x a < x i

lemma multiscale_layers (hq : ∀ i, 0 < q i) (hr : ∀ i j, 0 ≤ r i j)
    {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k) (hc : Covers q r w)
    (k : ℕ) (x : ι → ℝ) (a : ι) (hmin : ∀ l, x a ≤ x l)
    (hk : (above x a).card ≤ k) (i j : ι) :
    (x i - x j)^2 ≤ (∑ l ∈ range (k+1), w l) *
      (2 * production (fun a b => q a * r a b) x x) := by
  let c := fun a b => q a * r a b
  have hn (z : ι → ℝ) : 0 ≤ 2 * production c z z :=
    mul_nonneg (by norm_num)
      (production_nonneg (fun a b => mul_nonneg (hq a).le (hr a b)) (fun _ _ h => h))
  have hconst (z : ι → ℝ) (l : ℕ) (he : z i = z j) :
      (z i - z j)^2 ≤ (∑ t ∈ range (l+1), w t) * (2 * production c z z) := by
    rw [he,sub_self,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (sum_nonneg fun t _ => hw t) (hn z)
  induction k using Nat.strong_induction_on generalizing x a with
  | ind k ih =>
    by_cases he : ∀ l, x a = x l
    · exact hconst x k ((he i).symm.trans (he j))
    obtain ⟨d,hd⟩ := not_forall.mp he
    obtain ⟨b,hb,hl⟩ := exists_min_image (univ.filter fun l => x a < x l) x
      ⟨d,mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne (hmin d) hd⟩⟩
    have hab := (mem_filter.mp hb).2
    have hnext (l) (h : x a < x l) := hl l (mem_filter.mpr ⟨mem_univ _,h⟩)
    let y := fun l => max (x l) (x b)
    have hy : above y b ⊂ above x a := by
      refine ⟨?_,fun h => ?_⟩
      · intro l hl'
        have hx := (mem_filter.mp hl').2
        simp only [y,max_self,lt_max_iff,lt_self_iff_false,or_false] at hx
        exact mem_filter.mpr ⟨mem_univ _,hab.trans hx⟩
      exact (lt_irrefl (y b)) (mem_filter.mp (h (show b ∈ above x a from
        mem_filter.mpr ⟨mem_univ _,hab⟩))).2
    let n := (above x a).card
    have hm (l) : y b ≤ y l := by simp [y]
    have hu : (y i - y j)^2 ≤ (∑ t ∈ range n, w t) * (2 * production c y y) := by
      have hsub : (above y b).card < n := card_lt_card hy
      have hnk : n ≤ k := hk
      simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega)] using
        ih (n-1) (by omega) y b hm (by omega)
    let s := fun l => decide (x l = x a)
    have hside : Cut.side s false = above x a := by
      ext l
      simp only [Cut.side,s,above,mem_filter,mem_univ,true_and,decide_eq_false_iff_not]
      exact ne_comm.trans (lt_iff_le_and_ne.trans (and_iff_right (hmin l))).symm
    have hf := hc s ⟨a,by simp [s]⟩ ⟨b,by simp [s,hab.ne']⟩
    rw [hside] at hf
    have hclip := clip_local hq hr x hmin hab hnext
    let F := Cut.crossing q r s * (x b - x a)^2
    change 2 * production c y y + F ≤ 2 * production c x x at hclip
    have hF : 0 ≤ F := by
      apply mul_nonneg _ (sq_nonneg _)
      refine sum_nonneg fun l _ => sum_nonneg fun t _ => ?_
      split
      · exact le_rfl
      exact mul_nonneg (hq _).le (hr _ _)
    let u := y i - y j
    let v := (x i - x j) - u
    have hv : v^2 ≤ (x b - x a)^2 := by
      have hh (l) : 0 ≤ y l - x l ∧ y l - x l ≤ x b - x a := by
        unfold y
        rcases le_total (x l) (x b) with h | h
        · rw [max_eq_right h]; constructor <;> linarith [hmin l]
        rw [max_eq_left h]; constructor <;> linarith
      unfold v u
      apply sq_le_sq'
      · linarith [(hh i).2,(hh j).1]
      linarith [(hh j).2,(hh i).1]
    have hv' : v^2 ≤ w n * F := hv.trans (by
      unfold F
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (sq_nonneg _) hf)
    change u^2 ≤ (∑ t ∈ range n, w t) * (2 * production c y y) at hu
    have h := series_bound (sum_nonneg fun t (_ : t ∈ range n) => hw t) (hw n)
      (hn y) hF hu hv'
    rw [← sum_range_succ,show u+v = x i - x j by unfold v; ring] at h
    exact h.trans (mul_le_mul (sum_le_sum_of_subset_of_nonneg
      (range_mono (Nat.succ_le_succ hk)) (fun t _ _ => hw t)) hclip
      (add_nonneg (hn y) hF) (sum_nonneg fun t _ => hw t))

end QuantumRelaxation.Grid
