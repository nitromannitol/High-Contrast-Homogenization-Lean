module

public import HDHC.Proofs.Closing.Walk
public import HDHC.Proofs.Compact.LowerLevelFields
public import HDHC.Statements.Exterior.ObservedVariance

/-!
# `ObservedVariance`: the bound for the samples from the variance of the observations

Target `HDHC.ObservedVariance.Stmt`.

The split into the observations of `u₊` and `u₋` is `CompactK12.sampleVariance_le_of_bound`. Each
of them is, at the time `t`, the observation of the voltage `u_t`, with variance at most `B`, plus
the observation of `u - u_t`, bounded by the second part of C18.2
(`CompactK12.exists_remainder`, with `A = 0`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace HDHC

namespace X9

open CompactK12

variable {d n : ℕ} {S : Type*} [MeasurableSpace S] {V : CellEnv d S} {c : ℝ} {F : Level d n S}

/-- `|A_U p_±|² ≤ U` for the slopes of the two solutions of a load with `𝒢_U(b) = 1`. In fact the
sum of the two is `U / 2`. -/
private theorem vecNormSq_levelA_sideSlope (hF : IsLevel V c F) {b : BlockVec d}
    (hb : F.form b = 1) (side : Bool) : vecNormSq (F.A *ᵥ sideSlope F b side) ≤ F.U := by
  have hU : 0 < F.U := by linarith [hF.one_le]
  have hs : 0 < √F.U := Real.sqrt_pos.2 hU
  have hM := hF.isMeanMatrix
  have hA : ∀ p : Vec d, vecNormSq (F.A *ᵥ p) = √F.U * (p ⬝ᵥ (F.T *ᵥ p)) := by
    intro p
    change (F.A *ᵥ p) ⬝ᵥ (F.A *ᵥ p) = _
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_levelA, mulVec_mulVec,
      levelA_mul_self hF, Level.M, smul_mulVec, smul_dotProduct, smul_eq_mul, dotProduct_comm]
  have hnn : ∀ p : Vec d, 0 ≤ p ⬝ᵥ (F.T *ᵥ p) := fun p => by
    simpa using hM.posDef.posSemidef.dotProduct_mulVec_nonneg p
  have hT : F.T * F.T⁻¹ = 1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hM.posDef.det_pos.ne')
  set t : Vec d := F.T⁻¹ *ᵥ (b.2 - F.Km *ᵥ b.1) with ht
  have hTt : F.T *ᵥ t = b.2 - F.Km *ᵥ b.1 := by rw [ht, mulVec_mulVec, hT, one_mulVec]
  have e1 : sideSlope F b false = (1 / 2 : ℝ) • (b.1 + t) := by
    simp only [sideSlope, sideSign, splitSlope, ← ht, Bool.false_eq_true, ↓reduceIte, one_smul]
  have e2 : sideSlope F b true = (1 / 2 : ℝ) • (b.1 - t) := by
    simp only [sideSlope, sideSign, splitSlope, ← ht, ↓reduceIte, neg_one_smul, ← sub_eq_add_neg]
  have hG : meanForm F.T F.Km b.1 b.2 = √F.U := by
    rw [Level.form, div_eq_one_iff_eq hs.ne'] at hb
    exact hb
  have htt : t ⬝ᵥ (F.T *ᵥ t) = (b.2 - F.Km *ᵥ b.1) ⬝ᵥ (F.T⁻¹ *ᵥ (b.2 - F.Km *ᵥ b.1)) := by
    rw [hTt, ← ht, dotProduct_comm]
  have halg : sideSlope F b false ⬝ᵥ (F.T *ᵥ sideSlope F b false) +
      sideSlope F b true ⬝ᵥ (F.T *ᵥ sideSlope F b true) = √F.U / 2 := by
    rw [← hG, e1, e2, meanForm, ← htt]
    simp only [mulVec_smul, mulVec_add, mulVec_sub, dotProduct_smul, smul_dotProduct,
      dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct, smul_eq_mul]
    ring
  have hle : sideSlope F b side ⬝ᵥ (F.T *ᵥ sideSlope F b side) ≤ √F.U / 2 := by
    rw [← halg]
    cases side
    · exact le_add_of_nonneg_right (hnn _)
    · exact le_add_of_nonneg_left (hnn _)
  rw [hA]
  refine (mul_le_mul_of_nonneg_left hle hs.le).trans ?_
  rw [← mul_div_assoc, Real.mul_self_sqrt hU.le]
  linarith

end X9

open CompactK12 X9 in
/-- The bound with `LowerLevelLoads` as a hypothesis. -/
theorem ObservedVariance.proof_of (hlow : LowerLevelLoads.Stmt) : ObservedVariance.Stmt := by
  intro d 𝔟 E₀ β e m₀ hd h𝔟 hE₀ hs hm hC c E hc hE s N M δ a C₀ δ₁ cw hM hδ ha hδ₁
  have hd1 : 1 ≤ d := by omega
  have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  obtain ⟨C2, hC2, h2⟩ := exists_remainder hlow d 𝔟 E₀ β e m₀ hd h𝔟 hE₀ hs hm hC c E hc hE s N
    0 M δ a C₀ δ₁ cw le_rfl hM hδ ha hδ₁
  set C : ℝ := C2 + 16 * d with hCdef
  have h16 : (1 : ℝ) ≤ 16 * d := by linarith
  have hC0 : 0 ≤ C := by rw [hCdef]; linarith
  refine ⟨C, hC0, fun n S _ _ V K hn hK F W m κ₀ hF hW hchain T₀ hT₀ hD b u₁ u₂ hb hu r χ y j
    hr _ hχ => ?_⟩
  intro t htW htM B hB
  have hU1 := hF.level.one_le
  have hU0 : 0 < F.U := by linarith
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have hprob := hF.cellEnv.isProbabilityMeasure
  set R : ℝ≥0∞ := ENNReal.ofReal ((T₀ / t) ^ a) with hR
  have hflux : ∀ (side : Bool) (i : Fin d) (κ : Bool),
      evariance (fluxSample (F.sideEnv V m κ₀ side) F.U (sampleWeight χ (r • W.A) y)
        (testLoad W side i κ) (sideVolt u₁ u₂ side)) V.law ≤
        2 * B + 2 * (lossFactor K F.U C2 δ * R) := by
    intro side i κ
    set Es := F.sideEnv V m κ₀ side with hEs
    set g := sideVolt u₁ u₂ side with hgdef
    set p := sideSlope F b side with hpdef
    set b₁ := testLoad W side i κ with hb₁def
    have henv : Es.IsEnvironment s K F.U := isEnvironment_side hF side
    have hlaw : Es.law = V.law := sideEnv_law side
    have hg : Es.IsSolution F.U p g := isSolution_side hu side
    have hb₁ : W.form (b₁.1, sideSign side • b₁.2) ≤ 1 :=
      le_of_eq (form_testLoad hW side i κ)
    have hD1 : Es.meanEnergy g ≤ 1 := by
      have h := meanEnergy_side_add (m := m) (κ₀ := κ₀) hF.level hu hb
      have h' : Es.meanEnergy g ≤ ENNReal.ofReal (1 / 2) := by
        rw [← h, hEs, hgdef]
        cases side
        · exact le_self_add
        · exact le_add_self
      refine h'.trans ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    set ψ := sampleWeight χ (r • W.A) y with hψ
    obtain ⟨Z, hZ⟩ := exists_finset_sampleWeight hχ.support (r • W.A) y
    rw [← hψ] at hZ
    have hZ' : ∀ z ∉ Z, ψ z • b₁.1 = 0 ∧ ψ z • b₁.2 = 0 := fun z hz => by
      rw [hZ z hz, zero_smul, zero_smul]
      exact ⟨rfl, rfl⟩
    set X : Sample d S → ℝ := Es.observe F.U p t (testFlux ψ b₁) with hX
    set Y : Sample d S → ℝ := fun x => Observation.fluxValue F.U (Es.field x)
      (fun z => ψ z • b₁.1) (fun z => ψ z • b₁.2) (fun y' => g x y' - Es.volt p t x y') with hY
    have hsum : ∀ x, fluxSample Es F.U ψ b₁ g x - X x = Y x := by
      intro x
      have e : g x = Es.volt p t x + fun y' => g x y' - Es.volt p t x y' := by
        funext y'
        simp
      have h := fluxValue_add (U := F.U) (A := Es.field x) hZ' (Es.volt p t x)
        (fun y' => g x y' - Es.volt p t x y')
      rw [← e] at h
      change Observation.fluxValue F.U (Es.field x) _ _ (g x) -
        Observation.fluxValue F.U (Es.field x) _ _ (Es.volt p t x) = _
      rw [h, add_sub_cancel_left]
    have hXm : Measurable X := (W8.isMeasurableEnv henv).observe F.U p t (B := Z)
      fun z hz => hZ' z (by simpa using hz)
    have hmem := memLp_fluxSample henv hU0 hg hZ b₁
    rw [hlaw] at hmem
    have h3 := evariance_le_add hmem hXm
    have h4 : evariance X V.law ≤ B := by
      have hσ : sideSign side ∈ ({1, -1} : Set ℝ) := by
        cases side
        · exact Or.inl rfl
        · exact Or.inr rfl
      have h𝓦 : (if sideSign side = 1 then F.walkEnv V m κ₀ else (F.walkEnv V m κ₀).transpose) =
          Es := by
        cases side
        · exact ite_eq_left rfl
        · exact ite_eq_right (by norm_num [sideSign])
      have h := hB (sideSign side) hσ b₁ hb₁ p (vecNormSq_levelA_sideSlope hF.level hb side)
      simp only [h𝓦] at h
      exact h
    have h6 : ∫⁻ x, ENNReal.ofReal ((fluxSample Es F.U ψ b₁ g x - X x) ^ 2) ∂V.law ≤
        lossFactor K F.U C2 δ * R := by
      have hat : (2 * K) ^ (-(0 : ℝ)) * (F.U * W.radius β e E K ^ 2) ≤ t := by
        rw [neg_zero, Real.rpow_zero, one_mul]
        exact htW
      have h := h2 n S V K hn hK F W hW m κ₀ hF hchain r χ y hr hχ T₀ hT₀ hD side b₁ hb₁ p g hg
        j hat htM
      rw [lintegral_congr fun x => by rw [hsum x]]
      exact h.trans ((mul_le_mul_right hD1 _).trans_eq (mul_one _))
    exact h3.trans (add_le_add (mul_le_mul_right h4 2) (mul_le_mul_right h6 2))
  refine (sampleVariance_le_of_bound hd1 hK.le hF hW hu r χ y hχ.support
    (fun _ => 2 * B + 2 * (lossFactor K F.U C2 δ * R)) hflux).trans ?_
  have h16d : ENNReal.ofReal (16 * d) = ENNReal.ofReal (4 * d) * 4 := by
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hsplit : ENNReal.ofReal (4 * d) * (2 * B + 2 * (lossFactor K F.U C2 δ * R) +
      (2 * B + 2 * (lossFactor K F.U C2 δ * R))) =
      ENNReal.ofReal (16 * d) * B +
        ENNReal.ofReal (16 * d) * lossFactor K F.U C2 δ * R := by
    rw [h16d]
    ring
  rw [hsplit]
  refine add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by rw [hCdef]; linarith)) _)
    (mul_le_mul_left ?_ _)
  exact (ofReal_mul_lossFactor hK (self_le_two_mul_rpow hK h16)).trans_eq
    (by rw [hCdef, add_comm])

theorem ObservedVariance.proof : ObservedVariance.Stmt :=
  ObservedVariance.proof_of LowerLevelLoads.proof

end HDHC
