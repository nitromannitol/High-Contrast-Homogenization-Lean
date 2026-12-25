module

public import HDHC.Defs.Compact.Decay
public import HDHC.Proofs.Compact.CellSumVariance.Flux
public import HDHC.Proofs.Compact.FirstAverages.Means

/-!
# Means of the two fields through sums of cell moments

Shared by `FirstAverages.Stmt` (C7) and `TailFour.Stmt` (C8). If the two kernel means are close to
the sums of the centred cell moments with the weights `ψ`, their second moments are bounded by the
error and by the variances of these sums, because the slope and the mean current of the pair are its
load.
-/

public section

open MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal

namespace HDHC.K7

variable {d : ℕ}

/-- The second moment of `M` through an approximation `A` whose components are the centred random
variables `X_i - b_i`. -/
theorem meanNormSq_le_of_approx {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (M A : Ω → Vec d) (X : Fin d → Ω → ℝ) (b : Fin d → ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ) (hXm : ∀ i, Measurable (X i))
    (hmean : ∀ i, ∫ x, X i x ∂μ = b i) (hA : ∀ᵐ x ∂μ, ∀ i, A x i = X i x - b i) :
    ∫⁻ x, ENNReal.ofReal (vecNormSq (M x)) ∂μ ≤
      2 * (∫⁻ x, ENNReal.ofReal (vecNormSq (M x - A x)) ∂μ) +
        2 * ∑ i, evariance (X i) μ := by
  set g : Ω → ℝ≥0∞ := fun x => ∑ i, ENNReal.ofReal ((X i x - b i) ^ 2) with hg
  have hgm : Measurable g :=
    Finset.measurable_sum _ fun i _ => (((hXm i).sub_const _).pow_const 2).ennreal_ofReal
  have h1 : ∀ᵐ x ∂μ, ENNReal.ofReal (vecNormSq (M x)) ≤
      2 * ENNReal.ofReal (vecNormSq (M x - A x)) + 2 * g x := by
    filter_upwards [hA] with x hx
    have h2 : vecNormSq (M x) ≤
        2 * vecNormSq (M x - A x) + 2 * ∑ i, (X i x - b i) ^ 2 := by
      unfold vecNormSq vecDot
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Pi.sub_apply, hx i]
      nlinarith [sq_nonneg (M x i - 2 * (X i x - b i))]
    refine (ENNReal.ofReal_le_ofReal h2).trans_eq ?_
    rw [ENNReal.ofReal_add (mul_nonneg zero_le_two (vecNormSq_nonneg' _))
        (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => sq_nonneg _)),
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, ENNReal.ofReal_ofNat]
  refine (lintegral_mono_ae h1).trans_eq ?_
  rw [lintegral_add_right _ (hgm.const_mul 2), lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  congr 2
  rw [lintegral_finsetSum _ fun i _ => (((hXm i).sub_const _).pow_const 2).ennreal_ofReal]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : Integrable (fun x => (X i x - b i) ^ 2) μ :=
    ((hX i).sub (memLp_const (b i))).integrable_sq
  rw [← (hX i).ofReal_variance_eq, variance_eq_integral (hXm i).aemeasurable, hmean i]
  exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => sq_nonneg _)).symm

/-- The second moments of two kernel means `M`, `N` that are close to the sums of the centred cell
moments of the minimizing pair with the weights `ψ`. -/
theorem meanNormSq_fields_le {d n : ℕ} {S : Type} [MeasurableSpace S] [StandardBorelSpace S]
    {𝔟 : CompactBase} {s : WalkConst} {K c a C₀ δ₁ T₀ κ₀ : ℝ} {cw : ℝ → ℝ → ℕ → ℝ → ℝ}
    {V : CellEnv d S} {F : Level d n S} {m : Sample d S → Contact d n → ℝ} (hd : 1 ≤ d)
    (hK : 1 ≤ K) (hML : IsMassLevel 𝔟 s K c V F m κ₀)
    (hdec : HasDecay (F.walkEnv V m κ₀) K F.U T₀ a C₀ δ₁ cw) {b : BlockVec d}
    {u₁ u₂ : Sample d S → Contact d n → ℝ} (hmin : IsMinimizer V F b u₁ u₂)
    (ψ : (Fin d → ℤ) → ℝ) (Z : Finset (Fin d → ℤ)) (hψZ : ∀ z ∉ Z, ψ z = 0)
    (M N : Sample d S → Vec d) (Esam Bvar : ℝ≥0∞)
    (herr : meanNormSq V (fun x => M x -
          ∑' z, ψ z • (cellSlope (cellVolt (u₁ x + u₂ x) z) - b.1)) +
        meanNormSq V (fun x => N x -
          ∑' z, ψ z • (cellMoment (pairCurrent F (u₁ x) (u₂ x) x z) - b.2)) ≤ Esam)
    (hvar : ∀ i : Fin d,
      evariance (fun x => ∑' z, ψ z *
          vecDot (Pi.single i 1) (cellSlope (cellVolt (u₁ x + u₂ x) z))) V.law +
        evariance (fun x => ∑' z, ψ z *
          vecDot (Pi.single i 1) (cellMoment (pairCurrent F (u₁ x) (u₂ x) x z))) V.law ≤ Bvar) :
    meanNormSq V M + meanNormSq V N ≤ 2 * Esam + 2 * ((d : ℝ≥0∞) * Bvar) := by
  set E := F.walkEnv V m κ₀ with hEdef
  have hE : E.IsEnvironment s K F.U := hML.environment
  have := hE.isProbabilityMeasure
  have hU : 1 ≤ F.U := by
    obtain ⟨x, hx⟩ := hE.isNetworkField.exists
    exact hx.one_le_U
  have hsum : ∀ f : (Fin d → ℤ) → ℝ, ∑' z, ψ z * f z = ∑ z ∈ Z, ψ z * f z := fun f =>
    tsum_eq_sum fun z hz => by rw [hψZ z hz, zero_mul]
  -- the pair
  have hsol : E.HasSolutions K F.U C₀ := by
    intro E' hE' p
    obtain ⟨u, hu⟩ := hdec E' hE' p
    exact ⟨u, hu.isSolution, hu.slope_le⟩
  have hM : E.IsMeanMatrix F.U F.T F.Km := by
    have h := hML.level.isMeanMatrix
    refine ⟨h.posDef, h.skew, h.current, h.current_transpose, fun E' hE' p u hu => ?_⟩
    rcases hE' with rfl | rfl
    · exact h.energy (F.bareEnv V) (Or.inl rfl) p u hu
    · exact h.energy (F.bareEnv V).transpose (Or.inr rfl) p u hu
  have hprice := (MeanPrice.proof d s C₀ hd n S E K F.U hK hU hE hsol).2 F.T F.Km hM
    b.1 b.2 u₁ u₂ hmin.forward hmin.adjoint
  have hpair := hprice.1
  have hcur := hprice.2.1
  set w : Sample d S → Contact d n → ℝ := u₁ + u₂ with hw
  set h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ :=
    E.physCurrent F.U u₁ - E.transpose.physCurrent F.U u₂ with hh
  have hpc : ∀ x z, pairCurrent F (u₁ x) (u₂ x) x z = h x z := by
    intro x z
    change √F.U • (E.field x z *ᵥ cellVolt (u₁ x) z -
        E.transpose.field x z *ᵥ cellVolt (u₂ x) z) =
      √F.U • (E.field x z *ᵥ cellVolt (u₁ x) z) -
        √F.U • (E.transpose.field x z *ᵥ cellVolt (u₂ x) z)
    rw [smul_sub]
  have hg := fun z i => cellSlope_mean hd hK hU hE hpair z i
  have hj := fun z i => cellMoment_mean hE hpair z i
  -- the components of the two kernel sums
  set X : Fin d → Sample d S → ℝ := fun i x =>
    ∑ z ∈ Z, ψ z * cellSlope (cellVolt (w x) z) i with hX
  set Y : Fin d → Sample d S → ℝ := fun i x => ∑ z ∈ Z, ψ z * cellMoment (h x z) i with hY
  have hXL : ∀ i, MemLp (X i) 2 E.law := fun i =>
    memLp_finsetSum _ fun z _ => (hg z i).1.const_mul _
  have hYL : ∀ i, MemLp (Y i) 2 E.law := fun i =>
    memLp_finsetSum _ fun z _ => (hj z i).1.const_mul _
  have hXm : ∀ i, Measurable (X i) := fun i =>
    Finset.measurable_sum _ fun z _ => (measurable_cellSlope hpair.measurable_volt z i).const_mul _
  have hYm : ∀ i, Measurable (Y i) := fun i =>
    Finset.measurable_sum _ fun z _ =>
      (measurable_cellMoment hpair.measurable_current z i).const_mul _
  have hXmean : ∀ i, ∫ x, X i x ∂E.law = (∑ z ∈ Z, ψ z) * b.1 i := by
    intro i
    rw [integral_finsetSum _ fun z _ => ((hg z i).1.integrable one_le_two).const_mul _,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ => by rw [integral_const_mul, (hg z i).2]
  have hYmean : ∀ i, ∫ x, Y i x ∂E.law = (∑ z ∈ Z, ψ z) * b.2 i := by
    intro i
    rw [integral_finsetSum _ fun z _ => ((hj z i).1.integrable one_le_two).const_mul _,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ => by rw [integral_const_mul, (hj z i).2, hcur]
  have hcomp : ∀ (f : (Fin d → ℤ) → Vec d) (e : Vec d) (i : Fin d),
      (∑' z, ψ z • (f z - e)) i = ∑ z ∈ Z, ψ z * f z i - (∑ z ∈ Z, ψ z) * e i := by
    intro f e i
    rw [tsum_eq_sum (s := Z) fun z hz => by rw [hψZ z hz, zero_smul], Finset.sum_apply,
      Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z _ => by
      rw [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub]
  have h1 := meanNormSq_le_of_approx (μ := E.law) M
    (fun x => ∑' z, ψ z • (cellSlope (cellVolt (u₁ x + u₂ x) z) - b.1)) X
    (fun i => (∑ z ∈ Z, ψ z) * b.1 i) hXL hXm hXmean
    (ae_of_all _ fun x i => hcomp _ _ i)
  have h2 := meanNormSq_le_of_approx (μ := E.law) N
    (fun x => ∑' z, ψ z • (cellMoment (pairCurrent F (u₁ x) (u₂ x) x z) - b.2)) Y
    (fun i => (∑ z ∈ Z, ψ z) * b.2 i) hYL hYm hYmean
    (ae_of_all _ fun x i => by
      simp only [hpc]
      exact hcomp _ _ i)
  have hvi : ∀ i, evariance (X i) E.law + evariance (Y i) E.law ≤ Bvar := by
    intro i
    have hdot : ∀ v : Vec d, vecDot (Pi.single i 1) v = v i := fun v => by
      simp [vecDot, Pi.single_apply]
    have h4 : (fun x => ∑' z, ψ z *
        vecDot (Pi.single i 1) (cellSlope (cellVolt (u₁ x + u₂ x) z))) = X i := by
      funext x
      simp only [hdot]
      exact hsum _
    have h5 : (fun x => ∑' z, ψ z *
        vecDot (Pi.single i 1) (cellMoment (pairCurrent F (u₁ x) (u₂ x) x z))) = Y i := by
      funext x
      simp only [hdot, hpc]
      exact hsum _
    have h3 := hvar i
    rwa [h4, h5] at h3
  have hsumv : (∑ i, evariance (X i) E.law) + ∑ i, evariance (Y i) E.law ≤ (d : ℝ≥0∞) * Bvar := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun i _ => hvi i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (add_le_add h1 h2).trans ?_
  have hre : ∀ a₁ a₂ a₃ a₄ : ℝ≥0∞, (2 * a₁ + 2 * a₂) + (2 * a₃ + 2 * a₄) =
      2 * (a₁ + a₃) + 2 * (a₂ + a₄) := fun a₁ a₂ a₃ a₄ => by ring
  rw [hre]
  exact add_le_add (mul_le_mul' le_rfl herr) (mul_le_mul' le_rfl hsumv)

/-- The first `j` with `y ≤ 2^j` has `2^j ≤ 2 y`. -/
theorem exists_two_pow_between {y : ℝ} (hy : 1 ≤ y) :
    ∃ j : ℕ, y ≤ 2 ^ j ∧ (2 : ℝ) ^ j ≤ 2 * y := by
  classical
  have h : ∃ j : ℕ, y ≤ 2 ^ j := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt y (one_lt_two (α := ℝ))
    exact ⟨j, hj.le⟩
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find h) with h0 | h0
  · rw [h0, pow_zero]; linarith
  have h1 := Nat.find_min h (Nat.sub_one_lt h0.ne')
  push Not at h1
  have h2 : (2 : ℝ) ^ Nat.find h = 2 * 2 ^ (Nat.find h - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [h2]
  exact mul_le_mul_of_nonneg_left h1.le zero_le_two

end HDHC.K7
