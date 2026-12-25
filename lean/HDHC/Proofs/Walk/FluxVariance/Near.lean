module

public import HDHC.Proofs.Walk.FluxVariance.Sample
public import HDHC.Proofs.Walk.FluxVariance.Mass
public import HDHC.Proofs.Walk.FluxVariance.Tail

/-!
# The near starts

Helpers for node (6.6): the starts outside the set of (6.5) that are near the data. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace HDHC.W8

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}

/-- The sum of `t⁻¹ m |f₀| |w|` over a set of starts. -/
noncomputable def tailSum (E : WalkEnv d n S) (U t : ℝ) (o : Observation d) (p x₀ : Vec d)
    (N : Set (Contact d n)) (x : Sample d S) : ℝ≥0∞ :=
  ∑' y : N, ENNReal.ofReal
    (t⁻¹ * E.mass x y * |vecDot p (y.1.point - x₀)| * |E.adjoint U t o x y|)

theorem measurable_tailSum (hE : E.IsEnvironment s K U) (U' t : ℝ) (o : Observation d)
    (p x₀ : Vec d) (N : Set (Contact d n)) : Measurable (tailSum E U' t o p x₀ N) := by
  have hM := isMeasurableEnv hE
  have hw : ∀ y, Measurable fun x => E.adjoint U' t o x y := hM.adjoint U' t o
  refine Measurable.tsum fun y => Measurable.ennreal_ofReal ?_
  exact ((measurable_const.mul (hM.mass _)).mul measurable_const).mul
    (continuous_abs.measurable.comp (hw _))

theorem lintegral_near_sq_le (hE : E.IsEnvironment s K U) {U' t : ℝ} (ht : 0 < t)
    (o : Observation d) (p x₀ : Vec d) {N : Set (Contact d n)} {r0 α β γ : ℝ}
    (hN : ∀ y ∈ N, ‖y.point - x₀‖ ≤ r0) (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β) (hγ0 : 0 ≤ γ)
    (hα : ∑' y : N, ∫⁻ x, ENNReal.ofReal
      (t⁻¹ * E.mass x y * E.adjoint U' t o x y ^ 2) ∂E.law ≤ ENNReal.ofReal α)
    (hβ : ∫⁻ x, E.totalCost U' t o x ^ 2 ∂E.law ≤ ENNReal.ofReal (β ^ 2))
    (hγ : ∫⁻ x, (∑ z ∈ Finset.Icc (cellBoxLo x₀ r0) (cellBoxHi x₀ r0),
      ENNReal.ofReal (faceSum z (E.mass x))) ^ 4 ∂E.law ≤ ENNReal.ofReal (γ ^ 4))
    (hsample : ∀ᵐ x ∂E.law, (∀ y, 0 ≤ E.mass x y) ∧
      ∑' y, ENNReal.ofReal (t⁻¹ * E.mass x y * E.adjoint U' t o x y ^ 2) ≤
        E.totalCost U' t o x) :
    ∫⁻ x, tailSum E U' t o p x₀ N x ^ 2 ∂E.law ≤
      ENNReal.ofReal (t⁻¹ * (vecNormSq p * ((d : ℝ) * r0 ^ 2)) * (γ * √(α * β))) := by
  have hM := isMeasurableEnv hE
  have hw : ∀ y, Measurable fun x => E.adjoint U' t o x y := hM.adjoint U' t o
  set A : Finset (Fin d → ℤ) := Finset.Icc (cellBoxLo x₀ r0) (cellBoxHi x₀ r0) with hA
  set av : Sample d S → ℝ≥0∞ := fun x =>
    ∑' y : N, ENNReal.ofReal (t⁻¹ * E.mass x y * E.adjoint U' t o x y ^ 2) with hav
  set M : Sample d S → ℝ≥0∞ := fun x =>
    ∑ z ∈ A, ENNReal.ofReal (faceSum z (E.mass x)) with hMd
  set κ : ℝ := t⁻¹ * (vecNormSq p * ((d : ℝ) * r0 ^ 2)) with hκ
  have hκ0 : 0 ≤ κ := by
    have := vecNormSq_nonneg p
    positivity
  have ht' : 0 ≤ t⁻¹ := inv_nonneg.2 ht.le
  have hterm : ∀ y : N, Measurable fun x =>
      ENNReal.ofReal (t⁻¹ * E.mass x y * E.adjoint U' t o x y ^ 2) := fun y =>
    ((measurable_const.mul (hM.mass _)).mul ((hw _).pow_const 2)).ennreal_ofReal
  have havm : Measurable av := Measurable.tsum hterm
  have hMm : Measurable M := Finset.measurable_sum _ fun z _ =>
    measurable_ofReal_faceSum_mass hE z
  have h1 : ∀ᵐ x ∂E.law, tailSum E U' t o p x₀ N x ^ 2 ≤ ENNReal.ofReal κ * (av x * M x) := by
    filter_upwards [hsample] with x hx
    have h2 := sq_tsum_ofReal_le (fun y : N => t⁻¹ * E.mass x y)
      (fun y : N => E.adjoint U' t o x y) (fun y : N => vecDot p (y.1.point - x₀))
      fun y => mul_nonneg ht' (hx.1 _)
    refine h2.trans ?_
    have h3 : ∑' y : N, ENNReal.ofReal (t⁻¹ * E.mass x y * vecDot p (y.1.point - x₀) ^ 2) ≤
        ENNReal.ofReal κ * M x := by
      have h4 : ∀ y : N, ENNReal.ofReal (t⁻¹ * E.mass x y * vecDot p (y.1.point - x₀) ^ 2) ≤
          ENNReal.ofReal κ * ENNReal.ofReal (E.mass x y) := fun y => by
        rw [← ENNReal.ofReal_mul hκ0]
        refine ENNReal.ofReal_le_ofReal ?_
        have h5 : vecDot p (y.1.point - x₀) ^ 2 ≤ vecNormSq p * ((d : ℝ) * r0 ^ 2) := by
          refine (sq_vecDot_le p _).trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)) (vecNormSq_nonneg p))
          exact pow_le_pow_left₀ (norm_nonneg _) (hN _ y.2) 2
        rw [hκ]
        refine (mul_le_mul_of_nonneg_left h5 (mul_nonneg ht' (hx.1 _))).trans (le_of_eq ?_)
        ring
      refine (ENNReal.tsum_le_tsum h4).trans ?_
      rw [ENNReal.tsum_mul_left]
      refine mul_le_mul' le_rfl ?_
      refine (tsum_subtype_le_sum_box (A := A) (fun y hy => mem_cellBox (hN y hy))
        fun y => ENNReal.ofReal (E.mass x y)).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [faceSum, ENNReal.ofReal_sum_of_nonneg fun _ _ => hx.1 _]
    refine (mul_le_mul' le_rfl h3).trans (le_of_eq ?_)
    change av x * (ENNReal.ofReal κ * M x) = ENNReal.ofReal κ * (av x * M x)
    ring
  have hav1 : ∫⁻ x, av x ∂E.law ≤ ENNReal.ofReal α := by
    rw [hav, lintegral_tsum fun y => (hterm y).aemeasurable]
    exact hα
  have hav2 : ∫⁻ x, av x ^ 2 ∂E.law ≤ ENNReal.ofReal (β ^ 2) := by
    refine le_trans (lintegral_mono_ae ?_) hβ
    filter_upwards [hsample] with x hx
    refine pow_le_pow_left' (le_trans ?_ hx.2) 2
    exact ENNReal.tsum_comp_le_tsum_of_injective (f := Subtype.val) Subtype.val_injective
      fun y => ENNReal.ofReal (t⁻¹ * E.mass x y * E.adjoint U' t o x y ^ 2)
  -- Hölder with the exponents 2, 4, 4
  have h6 : (∫⁻ x, av x * M x ∂E.law) ^ 4 ≤ ENNReal.ofReal ((γ * √(α * β)) ^ 4) := by
    have hh : ∀ x, (av x ^ (1 / 2 : ℝ)) ^ 2 = av x := fun x => by
      rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
      norm_num
    have e1 := lintegral_mul_sq_le (μ := E.law) (f := fun x => av x ^ (1 / 2 : ℝ))
      (g := fun x => av x ^ (1 / 2 : ℝ) * M x) (havm.pow_const _).aemeasurable
      ((havm.pow_const _).mul hMm).aemeasurable
    have e2 : ∀ x, av x ^ (1 / 2 : ℝ) * (av x ^ (1 / 2 : ℝ) * M x) = av x * M x := fun x => by
      rw [← mul_assoc, ← sq, hh]
    simp only [e2, hh, mul_pow] at e1
    have e3 := lintegral_mul_sq_le (μ := E.law) (f := av) (g := fun x => M x ^ 2)
      havm.aemeasurable (hMm.pow_const 2).aemeasurable
    have e4 : ∀ x, (M x ^ 2) ^ 2 = M x ^ 4 := fun x => by rw [← pow_mul]
    simp only [e4] at e3
    have e5 : (∫⁻ x, av x * M x ∂E.law) ^ 4 ≤
        (∫⁻ x, av x ∂E.law) ^ 2 * ((∫⁻ x, av x ^ 2 ∂E.law) * ∫⁻ x, M x ^ 4 ∂E.law) := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
      refine (pow_le_pow_left' e1 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul' le_rfl e3
    refine e5.trans ((mul_le_mul' (pow_le_pow_left' hav1 2) (mul_le_mul' hav2 hγ)).trans
      (le_of_eq ?_))
    rw [← ENNReal.ofReal_pow hα0, ← ENNReal.ofReal_mul (sq_nonneg _),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    have h7 : √(α * β) ^ 4 = (α * β) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (mul_nonneg hα0 hβ0)]
    rw [mul_pow, h7]
    ring
  have h8 : ∫⁻ x, av x * M x ∂E.law ≤ ENNReal.ofReal (γ * √(α * β)) := by
    rw [ENNReal.ofReal_pow (by positivity)] at h6
    exact (ENNReal.pow_le_pow_left_iff (by norm_num)).1 h6
  refine (lintegral_mono_ae h1).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact (mul_le_mul' le_rfl h8).trans_eq (ENNReal.ofReal_mul hκ0).symm

end HDHC.W8
