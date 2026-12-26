/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.EntropyCut

/-!
# A Poincaré bound from the minimum directed cut

Clip at the second distinct value. Each deleted layer contributes at least
half the minimum directed crossing flow times the squared layer height.
The number of layers is at most the number of sites minus one.
-/

@[expose] public section
open Finset ReversibleFlow
namespace QuantumRelaxation.Grid
variable {ι : Type*} [Fintype ι] {q : ι → ℝ} {r : ι → ι → ℝ} {C : ℝ}

/-- Every proper cut has directed crossing flow at least C. -/
def CutFloor (q : ι → ℝ) (r : ι → ι → ℝ) (C : ℝ) :=
  ∀ s : ι → Bool, (∃ i, s i = true) → (∃ i, s i = false) → C ≤ Cut.crossing q r s

lemma clip_energy (hq : ∀ i, 0 < q i) (hr : ∀ i j, 0 ≤ r i j)
    (hc : CutFloor q r C) (x : ι → ℝ) {a b : ι}
    (ha : ∀ i, x a ≤ x i) (hab : x a < x b)
    (hb : ∀ i, x a < x i → x b ≤ x i) :
    let y := fun i => max (x i) (x b)
    let c := fun i j => q i * r i j
    2 * production c y y + C * (x b - x a)^2 ≤ 2 * production c x x := by
  intro y c
  let s := fun i => decide (x i = x a)
  have hf := hc s ⟨a,by simp [s]⟩ ⟨b,by simp [s,hab.ne']⟩
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hf (sq_nonneg _)))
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

lemma layer_bound (hq : ∀ i, 0 < q i) (hr : ∀ i j, 0 ≤ r i j)
    (hc : CutFloor q r C) (hC : 0 ≤ C) (k : ℕ) (x : ι → ℝ)
    (hk : (univ.image x).card ≤ k+1) (i j : ι) :
    C * (x i - x j)^2 ≤ (k : ℝ) * (2 * production (fun a b => q a * r a b) x x) := by
  let c := fun a b => q a * r a b
  have hn (z : ι → ℝ) : 0 ≤ production c z z :=
    production_nonneg (fun a b => mul_nonneg (hq a).le (hr a b)) (fun _ _ h => h)
  induction k generalizing x with
  | zero =>
    have he := card_le_one.mp hk (x i) (mem_image_of_mem x (mem_univ i))
      (x j) (mem_image_of_mem x (mem_univ j))
    simp [he]
  | succ k ih =>
    obtain ⟨a,_,ha⟩ := exists_min_image univ x ⟨i,mem_univ _⟩
    have hmin (l) := ha l (mem_univ l)
    by_cases he : ∀ l, x a = x l
    · rw [(he i).symm,(he j).symm,sub_self]
      have hp := hn x
      change C * (0:ℝ)^2 ≤ _ * (2 * production c x x)
      rw [zero_pow (by decide : 2 ≠ 0),mul_zero]
      positivity
    obtain ⟨d,hd⟩ := not_forall.mp he
    obtain ⟨b,hb,hl⟩ := exists_min_image (univ.filter fun l => x a < x l) x
      ⟨d,mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne (hmin d) hd⟩⟩
    have hab := (mem_filter.mp hb).2
    have hnext (l) (h : x a < x l) := hl l (mem_filter.mpr ⟨mem_univ _,h⟩)
    let y := fun l => max (x l) (x b)
    have hy : univ.image y ⊆ (univ.image x).erase (x a) := by
      intro z hz
      obtain ⟨l,_,rfl⟩ := mem_image.mp hz
      refine mem_erase.mpr ⟨(hab.trans_le (le_max_right _ _)).ne',?_⟩
      rcases le_total (x l) (x b) with h | h
      · simpa only [y,max_eq_right h] using mem_image_of_mem x (mem_univ b)
      simpa only [y,max_eq_left h] using mem_image_of_mem x (mem_univ l)
    have hs := card_le_card hy
    rw [card_erase_of_mem (mem_image_of_mem x (mem_univ a))] at hs
    have hprev := ih y (by omega)
    have hclip := clip_energy hq hr hc x hmin hab hnext
    change 2 * production c y y + C * (x b - x a)^2 ≤ 2 * production c x x at hclip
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
    change C * u^2 ≤ (k : ℝ) * (2 * production c y y) at hprev
    change C * (x i - x j)^2 ≤ _ * (2 * production c x x)
    rw [Nat.cast_succ,show x i - x j = u + v by unfold v; ring]
    have h1 := mul_le_mul_of_nonneg_left hclip (show 0 ≤ (k : ℝ)+1 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hv (show 0 ≤ C * ((k : ℝ)+1) by positivity)
    have h3 : C * (2*u*v) ≤ 2 * production c y y + C * k * v^2 := by
      by_cases h : k = 0
      · subst k
        have he := card_le_one.mp (show (univ.image y).card ≤ 1 by omega)
          (y i) (mem_image_of_mem y (mem_univ i)) (y j) (mem_image_of_mem y (mem_univ j))
        simp only [u,he,sub_self,mul_zero,zero_mul,Nat.cast_zero,add_zero]
        exact mul_nonneg (by norm_num) (hn y)
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < k by exact_mod_cast Nat.pos_of_ne_zero h)
      linarith only [hprev,mul_nonneg hC (sq_nonneg (u - (k : ℝ)*v))]
    linarith only [h1,h2,h3,hprev]


/-- The centered second moment is at most a quarter of the squared range. -/
lemma range_variance (hq : ∀ i, 0 < q i) (hn : ∑ i, q i = 1)
    {x : ι → ℝ} (hx : ∑ i, q i * x i = 0) {a b : ℝ}
    (ha : ∀ i, a ≤ x i) (hb : ∀ i, x i ≤ b) :
    4 * quadratic q x ≤ (b-a)^2 := by
  have h : quadratic q x ≤ ∑ i, ((a+b) * (q i * x i) - a*b * q i) := by
    refine sum_le_sum fun i _ => ?_
    linarith only [mul_nonneg (hq i).le (mul_nonneg
      (sub_nonneg.mpr (ha i)) (sub_nonneg.mpr (hb i)))]
  rw [sum_sub_distrib,← mul_sum,← mul_sum,hx,hn] at h
  linarith only [h,sq_nonneg (a+b)]

/-- Directed crossing counts both orientations. For two sites with equal
masses this gives the exact Poincaré constant. -/
lemma gap_of_cuts [Nontrivial ι] (hq : ∀ i, 0 < q i) (hn : ∑ i, q i = 1)
    (hr : ∀ i j, 0 ≤ r i j) (hc : CutFloor q r C) (hC : 0 ≤ C) :
    Gap (fun i j => q i * r i j) q (2*C / ((Fintype.card ι : ℝ)-1)) := by
  intro x hx
  obtain ⟨a,_,ha⟩ := exists_min_image univ x univ_nonempty
  obtain ⟨b,_,hb⟩ := exists_max_image univ x univ_nonempty
  have hv := range_variance hq hn hx (fun i => ha i (mem_univ i)) (fun i => hb i (mem_univ i))
  have hn' := Fintype.one_lt_card (α := ι)
  have hk : (univ.image x).card ≤ Fintype.card ι - 1 + 1 := by
    rw [Nat.sub_add_cancel hn'.le]
    exact card_image_le.trans (le_of_eq card_univ)
  have hl := layer_bound hq hr hc hC _ x hk b a
  rw [Nat.cast_sub hn'.le,Nat.cast_one] at hl
  rw [div_mul_eq_mul_div,div_le_iff₀ (sub_pos.mpr (by exact_mod_cast hn'))]
  linarith only [hl,mul_le_mul_of_nonneg_left hv hC]

lemma mlsi_of_cuts [Nontrivial ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (e : OrthonormalBasis ι ℂ H) {m : ℝ}
    (hq : ∀ i, m ≤ q i) (hm : 0 < m) (hn : ∑ i, q i = 1)
    (hr : ∀ i j, 0 ≤ r i j) (hb : ∀ i j, q i * r i j = q j * r j i)
    (hc : CutFloor q r C) (hC : 0 < C) :
    m * (m * (2*C / ((Fintype.card ι : ℝ)-1))) ≤ optimum e q r := by
  have hp i := hm.trans_le (hq i)
  have hd : (1:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.one_lt_card (α := ι)
  have h := network_of_gap hq hm hn hr hb (gap_of_cuts hp hn hr hc hC.le)
    (div_pos (by positivity) (sub_pos.mpr hd))
  exact (sharp_constant e hp hn hr).2 (fun ρ hρ => quantum_mlsi e ρ h hρ)

end QuantumRelaxation.Grid
