/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.Optics.NoisyAperture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!

# Matching sources from incomplete Fourier measurements

Disjoint localization balls convert individual detections into a unique association of skies.

## i. Overview

The harmonic result requires a separated reference sky that fills the sparsity budget.
For a planar array we use a linear combination of only the measured samples to estimate
flux in each localization ball. Its response can be tested on a candidate field of view.
A rectangle of emitters illustrates how missing directions can defeat identification.

## ii. Key results

- `Optics.ArrayMatching.harmonic_match` pairs all emitters from consecutive harmonics.
- `Optics.ArrayMatching.planar_match` certifies positions and fluxes using measured baselines.
- `Optics.ArrayMatching.switch_iff` tests whether two diagonals can be distinguished.
- `Optics.ArrayMatching.single_baseline_iff` gives the optimal one-baseline threshold.

## iii. Table of contents

- A. Unique association
- B. Flux in a localization ball
- C. Planar matching
- D. A switching ambiguity

## iv. References

- See `Physlib.Optics.NoisyAperture` for the harmonic noise model.

-/

@[expose] public section

noncomputable section

namespace Optics.ArrayMatching

open Finset NoisyAperture SparseHarmonics SpatialAliasing FringeContrast

/-!

## A. Unique association

-/

variable {X : Type*} [MetricSpace X]

/-- A single candidate in each disjoint ball suffices. The candidate count is
allowed to be smaller a priori and is forced to equal the reference count. -/
lemma associate (S T : Finset X) (hc : T.card ≤ S.card) (r : X → ℝ)
    (hs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r x + r y ≤ dist x y)
    (h : ∀ x ∈ S, ∃ y ∈ T, dist x y < r x) :
    ∃! e : ↥S ≃ ↥T, ∀ x : ↥S, dist (x : X) (e x : X) < r x := by
  have unique (x y : ↥S) (t : ↥T) (hx : dist (x : X) t < r x)
      (hy : dist (y : X) t < r y) : x = y := by
    apply Subtype.ext
    by_contra hn
    have ht := dist_triangle (x : X) (t : X) (y : X)
    rw [dist_comm (t : X)] at ht
    exact (hs x x.property y y.property hn).not_gt (ht.trans_lt (add_lt_add hx hy))
  have ex (x : ↥S) : ∃ t : ↥T, dist (x : X) t < r x := by
    obtain ⟨y, hy, hd⟩ := h x x.property
    exact ⟨⟨y, hy⟩, hd⟩
  choose f hf using ex
  have hi : Function.Injective f := by
    intro x y he
    exact unique x y (f y) (he ▸ hf x) (hf y)
  have hn : Fintype.card ↥S = Fintype.card ↥T :=
    le_antisymm (Fintype.card_le_of_injective f hi) (by simpa using hc)
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi, hn⟩)
  refine ⟨e, hf, fun g hg => ?_⟩
  ext x
  obtain ⟨y, hy⟩ := e.surjective (g x)
  have he : dist (y : X) (g x : X) < r y := by rw [← hy]; exact hf y
  exact congrArg Subtype.val (hy.symm.trans (congrArg e (unique y x (g x) he (hg x))))

/-- With s reference sources and at most s reconstructed sources the individual
harmonic thresholds yield one unique matching. Only the reference is separated. -/
lemma harmonic_match (S T : Finset ℂ) (f g : ℂ → ℝ) (r : ℂ → ℝ)
    (ht : T.card ≤ S.card) (hu : ∀ x ∈ S ∪ T, ‖x‖ = 1)
    (hf : ∀ x ∉ S, f x = 0) (hg : ∀ x ∉ T, g x = 0)
    (y : ℕ → ℂ) {ε : ℝ} (hr : ∀ x ∈ S, 0 < r x ∧ r x ≤ 2)
    (hs : ∀ x ∈ S, ∀ z ∈ S, x ≠ z → r x + r z ≤ ‖x - z‖)
    (ha : ∀ k ≤ S.card, ‖moment S f k - y k‖ ≤ ε)
    (hb : ∀ k ≤ S.card, ‖moment T g k - y k‖ ≤ ε)
    (h : ∀ x ∈ S, 2 * ε < |f x| * (r x / 2) ^ (2 * S.card - 1)) :
    ∃! e : ↥S ≃ ↥T, ∀ x : ↥S, ‖(x : ℂ) - (e x : ℂ)‖ < r x := by
  simp only [← dist_eq_norm] at hs ⊢
  apply associate S T ht r hs
  intro x hx
  have hsep (z : ℂ) (hz : z ∈ S.erase x) : r x ≤ ‖x - z‖ := by
    obtain ⟨hn, hz⟩ := mem_erase.mp hz
    rw [← dist_eq_norm]
    exact (le_add_of_nonneg_right (hr z hz).1.le).trans (hs x hx z hz hn.symm)
  simpa only [dist_eq_norm] using counterpart S T f g x hx le_rfl ht hu hf hg y
    (hr x hx).1 (hr x hx).2 hsep ha hb (h x hx)

/-!

## B. Flux in a localization ball

-/

/-- Synthesized response of a weighted sum of measured complex samples. -/
def beam (B : Finset Point) (c : Point → ℂ) (x : Point) : ℂ :=
  ∑ u ∈ B, c u * phasor (phase u x)

/-- Worst noise contribution for a linear estimate. -/
def noise (B : Finset Point) (c : Point → ℂ) (ε : Point → ℝ) : ℝ :=
  ∑ u ∈ B, ‖c u‖ * ε u

/-- Ideal response of a localization ball. The planar product metric uses the
maximum of the two coordinate distances. -/
def gate (z : Point) (r : ℝ) (x : Point) : ℂ := if dist z x < r then 1 else 0

/-- Flux in an open localization ball. -/
def mass (S : Finset Point) (f : Point → ℝ) (z : Point) (r : ℝ) : ℂ :=
  ∑ x ∈ S, (f x : ℂ) * gate z r x

private lemma synthesize (B S : Finset Point) (c : Point → ℂ) (f : Point → ℝ) :
    ∑ u ∈ B, c u * fourier S f u = ∑ x ∈ S, (f x : ℂ) * beam B c x := by
  simp only [fourier, beam, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- A field-wide response error costs at most that error times the total absolute
flux. The instrument error is charged only on measured frequencies. -/
lemma estimate (B S : Finset Point) (c : Point → ℂ) (f : Point → ℝ)
    (y : Point → ℂ) (ε : Point → ℝ) (z : Point) (r η : ℝ)
    (hfit : ∀ u ∈ B, ‖fourier S f u - y u‖ ≤ ε u)
    (hbeam : ∀ x ∈ S, ‖gate z r x - beam B c x‖ ≤ η) :
    ‖mass S f z r - ∑ u ∈ B, c u * y u‖ ≤ (∑ x ∈ S, |f x|) * η + noise B c ε := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (∑ u ∈ B, c u * fourier S f u) _).trans
  apply add_le_add
  · rw [synthesize, mass, ← sum_sub_distrib, sum_mul]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro x hx
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hbeam x hx) (abs_nonneg _)
  · rw [← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro u hu
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left (hfit u hu) (norm_nonneg _)

/-- The noise term is attained for independently perturbed complex readings.
This concerns the linear estimate alone. -/
lemma noise_attained (B : Finset Point) (c : Point → ℂ) (ε : Point → ℝ)
    (h : ∀ u ∈ B, 0 ≤ ε u) :
    ∃ e : Point → ℂ, (∀ u ∈ B, ‖e u‖ ≤ ε u) ∧ ‖∑ u ∈ B, c u * e u‖ = noise B c ε := by
  let e := fun u => ((‖c u‖ * ε u : ℝ) : ℂ) / c u
  refine ⟨e, ?_, ?_⟩
  · intro u hu
    by_cases hc : c u = 0
    · simpa [e, hc] using h u hu
    unfold e
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (h u hu)),
      mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hc)]
  · have he (u : Point) : c u * e u = ((‖c u‖ * ε u : ℝ) : ℂ) := by
      by_cases hc : c u = 0
      · simp [hc]
      exact mul_div_cancel₀ _ hc
    simp only [he, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, noise]
    exact abs_of_nonneg (sum_nonneg fun u hu => mul_nonneg (norm_nonneg _) (h u hu))

/-!

## C. Planar matching

-/

/-- Combined error budget for two skies with total absolute flux at most F each. -/
def budget (B : Finset Point) (c : Point → ℂ) (ε : Point → ℝ) (F η : ℝ) : ℝ :=
  2 * (F * η + noise B c ε)

private lemma mass_single (S : Finset Point) (f : Point → ℝ) (z : Point) (r : ℝ)
    (x : Point) (hx : x ∈ S) (hd : dist z x < r)
    (h : ∀ t ∈ S, dist z t < r → t = x) : mass S f z r = (f x : ℂ) := by
  unfold mass
  rw [sum_eq_single_of_mem x hx]
  · simp [gate, hd]
  · intro t ht hn
    simp [gate, show ¬dist z t < r from fun he => hn (h t ht he)]

private lemma from_mass (S T : Finset Point) (f g : Point → ℝ) (r L : Point → ℝ)
    (hc : T.card ≤ S.card) (hs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r x + r y ≤ dist x y)
    (h : ∀ x ∈ S, ‖(f x : ℂ) - mass T g x (r x)‖ ≤ L x) (hb : ∀ x ∈ S, L x < |f x|) :
    ∃! e : ↥S ≃ ↥T, ∀ x : ↥S, dist (x : Point) (e x) < r x ∧
      |f x - g (e x)| ≤ L x := by
  have near (x : Point) (hx : x ∈ S) : ∃ t ∈ T, dist x t < r x := by
    by_contra! hn
    have hz : mass T g x (r x) = 0 :=
      sum_eq_zero fun t ht => by simp [gate, (hn t ht).not_gt]
    have he := h x hx
    rw [hz, sub_zero, Complex.norm_real, Real.norm_eq_abs] at he
    exact (hb x hx).not_ge he
  obtain ⟨e, he, hu⟩ := associate S T hc r hs near
  refine ⟨e, fun x => ⟨he x, ?_⟩, fun a ha => hu a fun x => (ha x).1⟩
  have only (t : Point) (ht : t ∈ T) (hd : dist (x : Point) t < r x) : t = e x := by
    obtain ⟨y, hy⟩ := e.surjective ⟨t, ht⟩
    have eq : (e y : Point) = t := congrArg Subtype.val hy
    by_cases hxy : (x : Point) = y
    · rw [← eq, show x = y from Subtype.ext hxy]
    have ht' := dist_triangle (x : Point) t (y : Point)
    rw [dist_comm t, ← eq] at ht'
    rw [← eq] at hd
    exact ((hs x x.property y y.property hxy).not_gt (ht'.trans_lt (add_lt_add hd (he y)))).elim
  have hm := h x x.property
  rw [mass_single T g x (r x) (e x) (e x).property (he x) only,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hm
  exact hm

/-- A beam per reference source certified on the allowed positions yields a unique
matching with simultaneous position and flux error bounds. No closure of the
baseline set under addition is assumed. -/
lemma planar_match (B S T : Finset Point) (f g : Point → ℝ) (r η : Point → ℝ)
    (c : Point → Point → ℂ) (y : Point → ℂ) (ε : Point → ℝ) (F : ℝ)
    (hc : T.card ≤ S.card) (hr : ∀ x ∈ S, 0 < r x)
    (hs : ∀ x ∈ S, ∀ t ∈ S, x ≠ t → r x + r t ≤ dist x t)
    (hf : ∑ x ∈ S, |f x| ≤ F) (hg : ∑ t ∈ T, |g t| ≤ F)
    (ha : ∀ u ∈ B, ‖fourier S f u - y u‖ ≤ ε u)
    (hb : ∀ u ∈ B, ‖fourier T g u - y u‖ ≤ ε u)
    (hw : ∀ x ∈ S, ∀ t ∈ S ∪ T, ‖gate x (r x) t - beam B (c x) t‖ ≤ η x)
    (hd : ∀ x ∈ S, budget B (c x) ε F (η x) < |f x|) :
    ∃! e : ↥S ≃ ↥T, ∀ x : ↥S, dist (x : Point) (e x) < r x ∧
      |f x - g (e x)| ≤ budget B (c x) ε F (η x) := by
  apply from_mass S T f g r _ hc hs _ hd
  intro x hx
  have hn := (norm_nonneg _).trans (hw x hx x (mem_union_left _ hx))
  have he := estimate B S (c x) f y ε x (r x) (η x) ha
    (fun t ht => hw x hx t (mem_union_left _ ht))
  have hu := estimate B T (c x) g y ε x (r x) (η x) hb
    (fun t ht => hw x hx t (mem_union_right _ ht))
  have h₁ (t : Point) (ht : t ∈ S) (h : dist x t < r x) : t = x := by
    by_contra hne
    exact h.not_ge ((le_add_of_nonneg_right (hr t ht).le).trans (hs x hx t ht (Ne.symm hne)))
  rw [mass_single S f x (r x) x hx (by simpa using hr x hx) h₁] at he
  rw [budget, two_mul]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (∑ u ∈ B, c x u * y u) _).trans
  rw [norm_sub_rev _ (mass T g x (r x))]
  exact add_le_add (he.trans (add_le_add (mul_le_mul_of_nonneg_right hf hn) le_rfl))
    (hu.trans (add_le_add (mul_le_mul_of_nonneg_right hg hn) le_rfl))

/-!

## D. A switching ambiguity

-/

/-- Complex visibility from two unit emitters at the specified positions. -/
def pair (x y u : Point) : ℂ := phasor (phase u x) + phasor (phase u y)

/-- Opposite diagonals of a parallelogram differ by a product of two chords. -/
lemma switch_gap (a b u : Point) :
    ‖pair 0 (a + b) u - pair a b u‖ =
      ‖1 - phasor (phase u a)‖ * ‖1 - phasor (phase u b)‖ := by
  have he : phase u (a + b) = phase u a + phase u b := by
    simp only [phase, cycles, Prod.fst_add, Prod.snd_add]
    ring
  have hz : phasor (phase u 0) = 1 := by simp [phasor, phase, cycles]
  rw [← norm_mul, pair, pair, he, hz]
  congr 1
  simp only [phasor, Complex.ofReal_add, add_mul, Complex.exp_add]
  ring

/-- Exact indistinguishability under independent complex error disks. -/
lemma switch_iff (a b : Point) (B : Set Point) (ε : Point → ℝ) :
    (∃ y : Point → ℂ, ∀ u ∈ B, ‖pair 0 (a + b) u - y u‖ ≤ ε u ∧
      ‖pair a b u - y u‖ ≤ ε u) ↔
    ∀ u ∈ B, ‖1 - phasor (phase u a)‖ * ‖1 - phasor (phase u b)‖ ≤ 2 * ε u := by
  constructor
  · rintro ⟨y, hy⟩ u hu
    rw [← switch_gap, two_mul]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (y u) _).trans
    rw [norm_sub_rev (y u)]
    exact add_le_add (hy u hu).1 (hy u hu).2
  · intro h
    refine ⟨fun u => (pair 0 (a + b) u + pair a b u) / 2, fun u hu => ?_⟩
    have he := h u hu
    rw [← switch_gap] at he
    have half (x y : ℂ) (hd : ‖x - y‖ ≤ 2 * ε u) : ‖x - (x + y) / 2‖ ≤ ε u := by
      rw [show x - (x + y) / 2 = (x - y) / 2 by ring, norm_div, Complex.norm_ofNat]
      linarith
    refine ⟨half _ _ he, ?_⟩
    dsimp only
    rw [add_comm]
    rw [norm_sub_rev] at he
    exact half _ _ he

/-- Sampling any number of frequencies on either coordinate axis leaves the
rectangle switch invisible. A mixed frequency resolves it precisely when both
coordinate offsets give nonintegral turns. -/
lemma rectangle (a b : ℝ) (u : Point) :
    pair 0 ((a, 0) + (0, b)) u = pair (a, 0) (0, b) u ↔
      (∃ m : ℤ, u.1 * a = m) ∨ (∃ n : ℤ, u.2 * b = n) := by
  rw [← sub_eq_zero, ← norm_eq_zero, switch_gap, mul_eq_zero,
    norm_eq_zero, norm_eq_zero, sub_eq_zero, sub_eq_zero,
    eq_comm (a := (1 : ℂ)), eq_comm (a := (1 : ℂ)), one_iff, one_iff]
  simp [cycles]

/-- An unrestricted projected baseline placing both edges at a half turn. -/
def best (a b : Point) : Point :=
  ((a.2 - b.2) / (2 * area a b), (b.1 - a.1) / (2 * area a b))

/-- No baseline can exceed gap four. Independent edges attain it simultaneously. -/
lemma best_gap (a b : Point) (h : area a b ≠ 0) :
    ‖pair 0 (a + b) (best a b) - pair a b (best a b)‖ = 4 ∧
    ∀ u, ‖pair 0 (a + b) u - pair a b u‖ ≤ 4 := by
  have ha : phase (best a b) a = Real.pi := by
    simp only [phase, cycles, best]
    field_simp
    unfold area
    ring
  have hb : phase (best a b) b = Real.pi := by
    simp only [phase, cycles, best]
    field_simp
    unfold area
    ring
  have bound (t : ℝ) : ‖1 - phasor t‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_one, show ‖phasor t‖ = 1 from Complex.norm_exp_ofReal_mul_I _]
    norm_num
  constructor
  · rw [switch_gap, ha, hb, show phasor Real.pi = -1 from Complex.exp_pi_mul_I]
    norm_num
  · intro u
    rw [switch_gap, show (4 : ℝ) = 2 * 2 by norm_num]
    exact mul_le_mul (bound _) (bound _) (norm_nonneg _) (by norm_num)

/-- For two unit emitters on each diagonal, some single baseline distinguishes
the hypotheses exactly below error radius two. Equality remains ambiguous. -/
lemma single_baseline_iff (a b : Point) (h : area a b ≠ 0) (ε : ℝ) :
    (∃ u : Point, ¬ ∃ y : Point → ℂ, ∀ v ∈ ({u} : Set Point),
      ‖pair 0 (a + b) v - y v‖ ≤ ε ∧ ‖pair a b v - y v‖ ≤ ε) ↔ ε < 2 := by
  have he (u : Point) := switch_iff a b {u} (fun _ => ε)
  simp only [he]
  simp only [Set.mem_singleton_iff, forall_eq, ← switch_gap, not_le]
  constructor
  · rintro ⟨u, hu⟩
    linarith [(best_gap a b h).2 u]
  · intro hε
    exact ⟨best a b, by linarith [(best_gap a b h).1]⟩

end Optics.ArrayMatching

end
