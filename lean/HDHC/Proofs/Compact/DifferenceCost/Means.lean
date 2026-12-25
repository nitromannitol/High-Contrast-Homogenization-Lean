module

public import HDHC.Defs.SanityLinear
public import HDHC.Proofs.Compact.AssemblyFirstMoment
public import HDHC.Proofs.Compact.DifferenceCost.Core
public import HDHC.Proofs.Compact.DifferenceCost.Levels
public import HDHC.Statements.Compact.LowerLevelMeans

/-!
# Means of `F` and `J - K_Z F` with the kernels `∂^α χ₀`

Helper of `DifferenceCost.Stmt` (node C20a, C20, the estimate `(C:means)`): `LowerLevelMeans` at the
length `S_Z`, for the derivatives of the bump.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.DiffCost

variable {d : ℕ}

theorem meanNormSq_le_of_smul {Ω : Type*} [MeasurableSpace Ω] (V : CellEnv d Ω) (t : ℝ)
    {X Y : Sample d Ω → Vec d} (h : ∀ x, X x = t • Y x) :
    meanNormSq V X = ENNReal.ofReal (t ^ 2) * meanNormSq V Y := by
  unfold meanNormSq
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  rw [h x, ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A kernel that is `Λ` times another one. -/
theorem kernelMean_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (ψ : Vec d → ℝ)
    {Λ : ℝ} (hΛ : Λ ≠ 0) (L : Mat d) (g : Vec d → E) (x : Vec d) :
    kernelMean ψ L g x = Λ • kernelMean (fun v => Λ⁻¹ * ψ v) L g x := by
  unfold kernelMean
  rw [← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [smul_smul]
  congr 1
  field_simp

/-- **The means at the length `S_W`** of a level `W` at depth `N` below `F`. -/
theorem exists_means (hllm : LowerLevelMeans.Stmt) (hker : KernelDerivative.Stmt) (d : ℕ)
    (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ) (hd : 3 ≤ d)
    (h𝔟 : 2000 ≤ 𝔟.compare) (hE₀ : IsThreshold d 𝔟 E₀) (hβ : IsShape β e) (hm₀ : 2 ≤ m₀)
    (hC : CompactBound d 𝔟 E₀ β e m₀) (c E : ℝ) (hc : 1 ≤ c) (hE : E₀ e c ≤ E)
    (ρ χ₀ : Vec d → ℝ) (hρ : IsBump ρ) (hχ : IsBump χ₀) (N : ℕ) (M δ : ℝ) (hM : 0 ≤ M)
    (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
      1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F W : Level d n S, IsLevel V c F → IsLevel V c W →
      IsChainBelow V 𝔟.compare c N F W → ∀ b u₁ u₂, F.form b = 1 → IsMinimizer V F b u₁ u₂ →
      W.radius β e E K ≤ (2 * K * F.U) ^ M →
      ∀ k ≤ m₀ + d + 2, ∀ (l : Fin k → Fin d) (w : Vec d),
        meanNormSq V (fun x => W.A *ᵥ kernelMean (coordDeriv 1 l χ₀) (W.L β e E K)
            (minGrad b u₁ u₂ x) w) ≤ ENNReal.ofReal ((2 * K) ^ C * F.U ^ δ * F.U) ∧
        meanNormSq V (fun x => W.A⁻¹ *ᵥ kernelMean (coordDeriv 1 l χ₀) (W.L β e E K)
            (fun y => minFlux F ρ b u₁ u₂ x y - W.Km *ᵥ minGrad b u₁ u₂ x y) w) ≤
          ENNReal.ofReal ((2 * K) ^ C * F.U ^ δ * (F.U / W.U)) := by
  obtain ⟨C, hC0, h⟩ := hllm d 𝔟 E₀ β e m₀ hd h𝔟 hE₀ hβ hm₀ hC c E hc hE ρ hρ N M δ hM hδ
  obtain ⟨Λ, hΛ1, hΛ⟩ := (hker d χ₀ (by omega) hχ.contDiff
    (MeanPotential.hasCompactSupport_bump hχ) hχ.support).2 (m₀ + d + 2) (m₀ + d + 2)
  have hΛ0 : 0 < Λ := by linarith
  refine ⟨2 * C + 1 + Λ ^ 2, by positivity,
    fun n S _ _ V K hn hK hV F W hF hW hchain b u₁ u₂ hb hu hr k hk l w => ?_⟩
  have hFU : 0 < F.U := lt_of_lt_of_le one_pos hF.one_le
  have hWU : 0 < W.U := lt_of_lt_of_le one_pos hW.one_le
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  set r := W.radius β e E K with hr'
  have h1 := (hE₀.one_level β e c E hβ hc hE n S V K hn hK hV W hW).1
  rw [← hr'] at h1
  have hr0 : 0 < r := lt_of_lt_of_le (Real.rpow_pos_of_pos hWU _) h1
  have hWr : W.U ≤ r ^ 2 := by
    have h2 : W.U ^ (1 / 2 : ℝ) ≤ r :=
      (Real.rpow_le_rpow_of_exponent_le hW.one_le hβ.half_lt.le).trans h1
    have h3 := pow_le_pow_left₀ (Real.rpow_nonneg hWU.le _) h2 2
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hWU.le,
      show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at h3
  set ψ : Vec d → ℝ := fun v => Λ⁻¹ * coordDeriv 1 l χ₀ v with hψ
  have hh := h n S V K hn hK hV F W hF hW hchain b u₁ u₂ hb hu r ψ w le_rfl hr (hΛ k hk l)
  have hRle := hh.1
  have hsum := hh.2
  set X := meanNormSq V (fun x => W.A *ᵥ kernelMean ψ (r • W.A) (minGrad b u₁ u₂ x) w) with hX
  set Y := meanNormSq V (fun x => W.A⁻¹ *ᵥ kernelMean ψ (r • W.A)
    (fun y => minFlux F ρ b u₁ u₂ x y - W.Km *ᵥ minGrad b u₁ u₂ x y) w) with hY
  set Lf := (2 * K) ^ C * F.U ^ δ with hLf
  have hLf0 : 0 ≤ Lf :=
    mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hFU.le _)
  have htot : ENNReal.ofReal F.U⁻¹ * X + ENNReal.ofReal (W.U / F.U) * Y ≤
      ENNReal.ofReal ((C + 1) * Lf) := by
    refine hsum.trans ?_
    have h4 : ENNReal.ofReal (W.U / r ^ 2) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ((div_le_one (pow_pos hr0 2)).2 hWr)
    refine (add_le_add (mul_le_mul_right hRle _) (mul_le_of_le_one_right' h4)).trans_eq ?_
    rw [lossFactor, ← ENNReal.ofReal_mul hC0, ← ENNReal.ofReal_add (mul_nonneg hC0 hLf0) hLf0,
      add_one_mul]
  have hXb : X ≤ ENNReal.ofReal (F.U * ((C + 1) * Lf)) := by
    have h5 := (le_self_add.trans htot)
    have h6 : ENNReal.ofReal F.U * ENNReal.ofReal F.U⁻¹ = 1 := by
      rw [← ENNReal.ofReal_mul hFU.le, mul_inv_cancel₀ hFU.ne', ENNReal.ofReal_one]
    have h7 := mul_le_mul_right h5 (ENNReal.ofReal F.U)
    rwa [← mul_assoc, h6, one_mul, ← ENNReal.ofReal_mul hFU.le] at h7
  have hYb : Y ≤ ENNReal.ofReal (F.U / W.U * ((C + 1) * Lf)) := by
    have h5 := (le_add_self.trans htot)
    have h6 : ENNReal.ofReal (F.U / W.U) * ENNReal.ofReal (W.U / F.U) = 1 := by
      rw [← ENNReal.ofReal_mul (div_nonneg hFU.le hWU.le),
        show F.U / W.U * (W.U / F.U) = 1 by field_simp, ENNReal.ofReal_one]
    have h7 := mul_le_mul_right h5 (ENNReal.ofReal (F.U / W.U))
    rwa [← mul_assoc, h6, one_mul, ← ENNReal.ofReal_mul (div_nonneg hFU.le hWU.le)] at h7
  have hconst : Λ ^ 2 * ((C + 1) * Lf) ≤ (2 * K) ^ (2 * C + 1 + Λ ^ 2) * F.U ^ δ := by
    have e1 : C + 1 ≤ (2 * K) ^ (C + 1) := le_two_mul_rpow hK (by linarith)
    have e2 : Λ ^ 2 ≤ (2 * K) ^ (Λ ^ 2) := le_two_mul_rpow hK (one_le_pow₀ hΛ1)
    have e3 : (2 * K) ^ (2 * C + 1 + Λ ^ 2) =
        (2 * K) ^ (Λ ^ 2) * ((2 * K) ^ (C + 1) * (2 * K) ^ C) := by
      rw [← Real.rpow_add h2K0, ← Real.rpow_add h2K0]
      congr 1
      ring
    rw [e3, hLf]
    have e4 : (C + 1) * ((2 * K) ^ C * F.U ^ δ) ≤
        (2 * K) ^ (C + 1) * ((2 * K) ^ C * F.U ^ δ) :=
      mul_le_mul_of_nonneg_right e1 hLf0
    refine (mul_le_mul e2 e4 (mul_nonneg (by linarith) hLf0)
      (Real.rpow_nonneg h2K0.le _)).trans_eq ?_
    ring
  have hL : W.L β e E K = r • W.A := rfl
  have hscale : ∀ (g : Sample d S → Vec d → Vec d) (A : Mat d),
      meanNormSq V (fun x => A *ᵥ kernelMean (coordDeriv 1 l χ₀) (r • W.A) (g x) w) =
        ENNReal.ofReal (Λ ^ 2) *
          meanNormSq V (fun x => A *ᵥ kernelMean ψ (r • W.A) (g x) w) := by
    intro g A
    refine meanNormSq_le_of_smul V Λ fun x => ?_
    rw [kernelMean_scale (coordDeriv 1 l χ₀) hΛ0.ne', mulVec_smul]
  rw [hL, hscale, hscale, ← hX, ← hY]
  refine ⟨(mul_le_mul_right hXb _).trans ?_, (mul_le_mul_right hYb _).trans ?_⟩
  · rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc Λ ^ 2 * (F.U * ((C + 1) * Lf)) = Λ ^ 2 * ((C + 1) * Lf) * F.U := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hconst hFU.le
  · rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc Λ ^ 2 * (F.U / W.U * ((C + 1) * Lf))
        = Λ ^ 2 * ((C + 1) * Lf) * (F.U / W.U) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hconst (div_nonneg hFU.le hWU.le)

end HDHC.DiffCost
