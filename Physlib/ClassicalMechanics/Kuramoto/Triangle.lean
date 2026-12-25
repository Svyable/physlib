/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.ClassicalMechanics.Kuramoto.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Equilibrium thresholds for the Kuramoto triangle

## i. Overview

For three oscillators with symmetric uniform coupling and natural frequencies
`(-a, a, 0)`, the largest drive admitting a stationary phase configuration
is strictly greater than the largest drive admitting a configuration in the
closed phase-cohesive cell. Both thresholds are attained. These results
concern equilibria, not nonlinear dynamical stability.

## ii. Key results

- `triangle_equilibrium_iff`: the exact unrestricted equilibrium threshold.
- `triangle_cohesive_equilibrium_iff`: the exact cohesive threshold.
- `cohesive_lt_lock`: strict separation of the thresholds.

## iii. Table of contents

- A. Exact scalar locking bounds
- B. Finite-network equilibrium interface

## iv. References

* Dörfler, Chertkov and Bullo, Synchronization in complex oscillator networks and smart grids,
  PNAS 110 (2013), 2005–2010.
* Manik, Timme and Witthaut, Cycle flows and multistability in oscillatory networks, 2017.
-/

@[expose] public section
open Set
open scoped BigOperators
namespace ClassicalMechanics.KuramotoTriangle

/-!
## A. Exact scalar locking bounds
-/

noncomputable def cStar : ℝ := (Real.sqrt 33 - 1) / 8
noncomputable def lockAmplitude : ℝ := Real.sqrt (1 - cStar^2) * (1 + 2*cStar)
noncomputable def cohesiveAmplitude : ℝ := 1 + Real.sqrt 2 / 2

lemma cStar_spec : 0 < cStar ∧ cStar < 1 ∧ 4*cStar^2+cStar=2 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 33)
  have hn := Real.sqrt_nonneg 33
  unfold cStar
  constructor
  · nlinarith
  constructor <;> nlinarith

noncomputable def amplitudeSq (c : ℝ) : ℝ := (1-c^2)*(1+2*c)^2

lemma amplitude_factor (c : ℝ) :
    amplitudeSq cStar - amplitudeSq c =
      (c-cStar)^2*(4*c^2+(4+8*cStar)*c+3+5*cStar) := by
  have hz : 4*cStar^2+cStar-2=0 := by linarith [cStar_spec.2.2]
  calc
    _ = (c-cStar)^2*(4*c^2+(4+8*cStar)*c+3+5*cStar) +
      (4*cStar^2+cStar-2)*(3*(c-cStar)^2+2*(c-cStar)*(1+2*cStar)) := by
        unfold amplitudeSq
        ring
    _ = _ := by rw [hz,zero_mul,add_zero]

lemma amplitude_max {c : ℝ} (hc : 0 ≤ c) : amplitudeSq c ≤ amplitudeSq cStar := by
  have h := amplitude_factor c
  have hs : 0 ≤ cStar := cStar_spec.1.le
  have hn : 0 ≤ (c-cStar)^2*(4*c^2+(4+8*cStar)*c+3+5*cStar) := by positivity
  linarith

lemma lockAmplitude_nonneg : 0 ≤ lockAmplitude := by
  have hs : 0 ≤ cStar := cStar_spec.1.le
  unfold lockAmplitude
  positivity

lemma lockAmplitude_sq : lockAmplitude^2 = amplitudeSq cStar := by
  have h : 0 ≤ 1-cStar^2 := by nlinarith [cStar_spec.1, cStar_spec.2.1]
  unfold lockAmplitude amplitudeSq
  rw [mul_pow,Real.sq_sqrt h]

/-- The square maximum is reduced to a positive polynomial factor, not
an assumed stationary point of the trigonometric curve. -/
lemma trig_amplitude_le (t : ℝ) :
    |Real.sin t| *(1+2*|Real.cos t|) ≤ lockAmplitude := by
  apply le_of_sq_le_sq _ lockAmplitude_nonneg
  have hs : |Real.sin t|^2 = 1 - |Real.cos t|^2 := by
    rw [sq_abs,sq_abs]
    linarith [Real.sin_sq_add_cos_sq t]
  rw [mul_pow,hs,lockAmplitude_sq]
  exact amplitude_max (abs_nonneg _)

/-- Equilibrium of the complete three-oscillator graph in the rotating
frame, natural frequencies (-a,a,0), equal positive coupling K.
The omitted first balance follows from the other two by summation. -/
def Locked (K a θ₀ θ₁ θ₂ : ℝ) : Prop :=
  a = K*(Real.sin (θ₁-θ₂)-Real.sin (θ₀-θ₁)) ∧
  0 = K*(Real.sin (θ₂-θ₀)-Real.sin (θ₁-θ₂))

lemma locked_third {K a θ₀ θ₁ θ₂ : ℝ} (h : Locked K a θ₀ θ₁ θ₂) :
    -a = K*(Real.sin (θ₀-θ₁)-Real.sin (θ₂-θ₀)) := by
  rcases h with ⟨h1,h2⟩
  linarith

lemma locked_upper {K a θ₀ θ₁ θ₂ : ℝ}
    (hK : 0 < K) (ha : 0 ≤ a) (h : Locked K a θ₀ θ₁ θ₂) :
    a ≤ K*lockAmplitude := by
  let x := θ₁-θ₂
  let y := θ₂-θ₀
  have hz : θ₀-θ₁ = -(x+y) := by dsimp [x,y]; ring
  have hprod : K*(Real.sin y-Real.sin x)=0 := h.2.symm
  have hsin : Real.sin y=Real.sin x :=
    sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (ne_of_gt hK))
  have hcos : |Real.cos y|=|Real.cos x| := by
    apply (sq_eq_sq_iff_abs_eq_abs _ _).mp
    have h1 := Real.sin_sq_add_cos_sq x
    have h2 := Real.sin_sq_add_cos_sq y
    rw [hsin] at h2
    linarith
  have heq : a = K*(Real.sin x*(1+Real.cos y+Real.cos x)) := by
    have h1 := h.1
    change a = K*(Real.sin x-Real.sin (θ₀-θ₁)) at h1
    rw [hz,Real.sin_neg,Real.sin_add,hsin] at h1
    rw [h1]
    ring
  have h1 := abs_add_le (1+Real.cos y) (Real.cos x)
  have h2 := abs_add_le (1:ℝ) (Real.cos y)
  rw [abs_one,hcos] at h2
  have hb : |1+Real.cos y+Real.cos x| ≤ 1+2*|Real.cos x| := by linarith
  calc
    a = |a| := (abs_of_nonneg ha).symm
    _ = K*(|Real.sin x| *|1+Real.cos y+Real.cos x|) := by
      rw [heq,abs_mul,abs_mul,abs_of_pos hK]
    _ ≤ K*(|Real.sin x| *(1+2*|Real.cos x|)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (abs_nonneg _)) hK.le
    _ ≤ K*lockAmplitude := mul_le_mul_of_nonneg_left (trig_amplitude_le x) hK.le

noncomputable def drive (K t : ℝ) : ℝ := K*(Real.sin t*(1+2*Real.cos t))

lemma drive_continuous (K : ℝ) : Continuous (drive K) := by
  unfold drive
  exact continuous_const.mul
    (Real.continuous_sin.mul (continuous_const.add (continuous_const.mul Real.continuous_cos)))

lemma locked_symmetric (K t : ℝ) : Locked K (drive K t) 0 (2*t) t := by
  unfold Locked drive
  rw [show 2*t-t=t by ring, sub_zero, zero_sub, Real.sin_neg, Real.sin_two_mul]
  constructor <;> ring

lemma drive_at_star (K : ℝ) : drive K (Real.arccos cStar) = K*lockAmplitude := by
  have hs : -1 ≤ cStar := by linarith [cStar_spec.1]
  unfold drive lockAmplitude
  rw [Real.sin_arccos,Real.cos_arccos hs cStar_spec.2.1.le]

/-- Exact unrestricted equilibrium threshold. The attaining phase
configuration is symmetric, but the upper bound allowed all phases. -/
lemma locked_iff (K a : ℝ) (hK : 0<K) (ha : 0≤a) :
    (∃ θ₀ θ₁ θ₂, Locked K a θ₀ θ₁ θ₂) ↔ a≤K*lockAmplitude := by
  constructor
  · rintro ⟨θ₀,θ₁,θ₂,h⟩
    exact locked_upper hK ha h
  · intro hb
    have h0 : drive K 0=0 := by simp [drive]
    have hI := intermediate_value_Icc (Real.arccos_nonneg cStar) (drive_continuous K).continuousOn
    have hm : a ∈ Icc (drive K 0) (drive K (Real.arccos cStar)) := by
      rw [h0,drive_at_star]
      exact ⟨ha,hb⟩
    obtain ⟨t,_,ht⟩ := hI hm
    refine ⟨0,2*t,t,?_⟩
    rw [← ht]
    exact locked_symmetric K t

lemma locked_at_max (K : ℝ) :
    Locked K (K*lockAmplitude) 0 (2*Real.arccos cStar) (Real.arccos cStar) := by
  rw [← drive_at_star K]
  exact locked_symmetric K _

def Cohesive (θ₀ θ₁ θ₂ : ℝ) : Prop :=
  |θ₀-θ₁|≤Real.pi/2 ∧ |θ₁-θ₂|≤Real.pi/2 ∧ |θ₂-θ₀|≤Real.pi/2

lemma cohesive_upper {K a θ₀ θ₁ θ₂ : ℝ} (hK : 0<K)
    (h : Locked K a θ₀ θ₁ θ₂) (hc : Cohesive θ₀ θ₁ θ₂) :
    a≤K*cohesiveAmplitude := by
  let x := θ₁-θ₂
  let y := θ₂-θ₀
  have hx : x ∈ Icc (-(Real.pi/2)) (Real.pi/2) := abs_le.mp hc.2.1
  have hy : y ∈ Icc (-(Real.pi/2)) (Real.pi/2) := abs_le.mp hc.2.2
  have hprod : K*(Real.sin y-Real.sin x)=0 := h.2.symm
  have hsin : Real.sin y=Real.sin x :=
    sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (ne_of_gt hK))
  have hxy : y=x := Real.strictMonoOn_sin.injOn hy hx hsin
  have hz : θ₀-θ₁=-(2*x) := by
    have h0 : θ₀-θ₁=-(x+y) := by dsimp [x,y]; ring
    rw [h0,hxy]; ring
  have hbound := abs_le.mp hc.1
  rw [hz] at hbound
  have hquarter : x≤Real.pi/4 := by linarith [hbound.1]
  have hq : Real.pi/4 ∈ Icc (-(Real.pi/2)) (Real.pi/2) := by
    constructor <;> linarith [Real.pi_pos]
  have hsinx := Real.strictMonoOn_sin.monotoneOn hx hq hquarter
  rw [Real.sin_pi_div_four] at hsinx
  have h1 := h.1
  change a=K*(Real.sin x-Real.sin (θ₀-θ₁)) at h1
  rw [hz,Real.sin_neg] at h1
  rw [h1]
  unfold cohesiveAmplitude
  apply mul_le_mul_of_nonneg_left _ hK.le
  linarith [Real.sin_le_one (2*x)]

lemma drive_quarter (K : ℝ) : drive K (Real.pi/4)=K*cohesiveAmplitude := by
  unfold drive cohesiveAmplitude
  rw [Real.sin_pi_div_four,Real.cos_pi_div_four]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  congr 1
  nlinarith

lemma symmetric_cohesive {t : ℝ} (h0 : 0≤t) (ht : t≤Real.pi/4) :
    Cohesive 0 (2*t) t := by
  unfold Cohesive
  refine ⟨abs_le.mpr ?_,abs_le.mpr ?_,abs_le.mpr ?_⟩ <;>
    constructor <;> linarith [Real.pi_pos]

/-- Exact threshold for the closed cohesive phase cell. It need not equal
the loss of unrestricted equilibria. -/
lemma cohesive_locked_iff (K a : ℝ) (hK : 0<K) (ha : 0≤a) :
    (∃ θ₀ θ₁ θ₂, Locked K a θ₀ θ₁ θ₂ ∧ Cohesive θ₀ θ₁ θ₂) ↔
      a≤K*cohesiveAmplitude := by
  constructor
  · rintro ⟨θ₀,θ₁,θ₂,h,hc⟩
    exact cohesive_upper hK h hc
  · intro hb
    have h0 : drive K 0=0 := by simp [drive]
    have hI := intermediate_value_Icc (by positivity : 0≤Real.pi/4)
      (drive_continuous K).continuousOn
    have hm : a ∈ Icc (drive K 0) (drive K (Real.pi/4)) := by
      rw [h0,drive_quarter]
      exact ⟨ha,hb⟩
    obtain ⟨t,ht,he⟩ := hI hm
    refine ⟨0,2*t,t,?_,symmetric_cohesive ht.1 ht.2⟩
    rw [← he]
    exact locked_symmetric K t

/-- Strict separation: edge-cohesiveness is lost before the actual
equilibrium disappears. A rational cosine 3/5 already certifies it. -/
lemma cohesive_lt_lock : cohesiveAmplitude < lockAmplitude := by
  have h0 := amplitude_max (c := (3:ℝ)/5) (by norm_num)
  have h1 : ((44:ℝ)/25)^2 ≤ lockAmplitude^2 := by
    rw [lockAmplitude_sq]
    convert h0 using 1; norm_num [amplitudeSq]
  have h2 := le_of_sq_le_sq h1 lockAmplitude_nonneg
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hn := Real.sqrt_nonneg 2
  have h3 : cohesiveAmplitude < (44:ℝ)/25 := by
    unfold cohesiveAmplitude
    nlinarith
  exact h3.trans_le h2


/-!
## B. Finite-network equilibrium interface
-/

/-- Equal nonnegative coupling between all three oscillators.
Self-coupling is immaterial because the self sine term vanishes. -/
noncomputable def network (K a : ℝ) (hK : 0 ≤ K) : KuramotoNetwork (Fin 3) where
  frequency := ![-a, a, 0]
  coupling := fun _ _ => K
  coupling_nonneg := fun _ _ => hK
  coupling_symm := fun _ _ => rfl

/-- The scalar balances are equivalent to zero vector-field velocity
in the actual finite-network model. -/
lemma stationary_iff_locked (K a θ₀ θ₁ θ₂ : ℝ) (hK : 0 ≤ K) :
    (∀ i, (network K a hK).phaseVelocity ![θ₀, θ₁, θ₂] i = 0) ↔
      Locked K a θ₀ θ₁ θ₂ := by
  have h01 : Real.sin (θ₁ - θ₀) = -Real.sin (θ₀ - θ₁) := by
    rw [← Real.sin_neg, neg_sub]
  have h12 : Real.sin (θ₂ - θ₁) = -Real.sin (θ₁ - θ₂) := by
    rw [← Real.sin_neg, neg_sub]
  have h20 : Real.sin (θ₀ - θ₂) = -Real.sin (θ₂ - θ₀) := by
    rw [← Real.sin_neg, neg_sub]
  constructor
  · intro h
    have h1 := h 1
    have h2 := h 2
    simp [KuramotoNetwork.phaseVelocity, network, Fin.sum_univ_three, h12] at h1
    simp [KuramotoNetwork.phaseVelocity, network, Fin.sum_univ_three, h20] at h2
    constructor <;> linarith
  · intro h i
    have h0 := locked_third h
    rcases h with ⟨h1, h2⟩
    fin_cases i <;>
      simp [KuramotoNetwork.phaseVelocity, network, Fin.sum_univ_three, h01, h12, h20] <;>
      linarith

/-- Exact existence threshold in the actual network vector field. -/
lemma triangle_equilibrium_iff (K a : ℝ) (hK : 0 < K) (ha : 0 ≤ a) :
    (∃ θ₀ θ₁ θ₂, ∀ i, (network K a hK.le).phaseVelocity ![θ₀, θ₁, θ₂] i = 0) ↔
      a ≤ K * lockAmplitude := by
  simp only [stationary_iff_locked]
  exact locked_iff K a hK ha

/-- Exact existence threshold when all real lifted gaps lie in the
closed cohesive cell. -/
lemma triangle_cohesive_equilibrium_iff (K a : ℝ) (hK : 0 < K) (ha : 0 ≤ a) :
    (∃ θ₀ θ₁ θ₂,
      (∀ i, (network K a hK.le).phaseVelocity ![θ₀, θ₁, θ₂] i = 0) ∧
      Cohesive θ₀ θ₁ θ₂) ↔ a ≤ K * cohesiveAmplitude := by
  simp only [stationary_iff_locked]
  exact cohesive_locked_iff K a hK ha

end ClassicalMechanics.KuramotoTriangle
