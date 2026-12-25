module

public import HDHC.Defs.SanityField
public import HDHC.Proofs.Exterior.Levels
public import HDHC.Proofs.Network.PriceDuality
public import HDHC.Statements.Compact.CompactFour
public import HDHC.Statements.Compact.ShapeAxioms
public import HDHC.Statements.Cube.CubeMeasurable
public import HDHC.Statements.Cube.SurfaceEstimateHigh
public import HDHC.Statements.Exterior.VolumeBoundHigh
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Assembly of Proposition 2.3

`surfaceEstimate_of_levels` is for every `d ≥ 3` and every exponent `ξ`: a bound for the mean price
of a cube at every level gives the surface estimate. For `d = 3` it is used with `ξ = 1 + ε`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-! ## The form `G_V` -/

theorem blockForm_formMatrix {d : ℕ} (T Km : Mat d) (b : BlockVec d) :
    blockForm (formMatrix T Km) b = meanForm T Km b.1 b.2 := by
  have h1 : blockForm (formMatrix T Km) b =
      b.1 ⬝ᵥ ((T + Kmᵀ * T⁻¹ * Km) *ᵥ b.1 + (-(Kmᵀ * T⁻¹)) *ᵥ b.2) +
        b.2 ⬝ᵥ ((-(T⁻¹ * Km)) *ᵥ b.1 + T⁻¹ *ᵥ b.2) := rfl
  have h2 : ∀ v : Vec d, b.1 ⬝ᵥ (Kmᵀ *ᵥ v) = (Km *ᵥ b.1) ⬝ᵥ v := fun v => by
    rw [dotProduct_mulVec, vecMul_transpose]
  rw [h1, meanForm]
  simp only [add_mulVec, neg_mulVec, ← mulVec_mulVec, dotProduct_add, dotProduct_neg, h2,
    mulVec_sub, dotProduct_sub, sub_dotProduct]
  ring

theorem isSelfDualForm_formMatrix {d : ℕ} {T Km : Mat d} (hT : T.PosDef) (hK : Kmᵀ = -Km) :
    IsSelfDualForm (formMatrix T Km) := by
  have hTi : (T⁻¹)ᵀ = T⁻¹ := by
    have := hT.inv.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hTt : Tᵀ = T := by
    have := hT.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  refine ⟨?_, T, Km, hT, hK, fun p q => blockForm_formMatrix T Km (p, q)⟩
  have e1 : (T + Kmᵀ * T⁻¹ * Km)ᵀ = T + Kmᵀ * T⁻¹ * Km := by
    simp only [transpose_add, transpose_mul, transpose_transpose, hTi, hTt, Matrix.mul_assoc]
  have e2 : (-(Kmᵀ * T⁻¹))ᵀ = -(T⁻¹ * Km) := by
    simp only [transpose_neg, transpose_mul, transpose_transpose, hTi]
  rintro (i | i) (j | j)
  · exact congrFun (congrFun e1 j) i
  · exact congrFun (congrFun e2 j) i
  · exact (congrFun (congrFun e2 i) j).symm
  · exact congrFun (congrFun hTi j) i

/-! ## From a level to the surface estimate -/

section Choice

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {𝔟 : CompactBase} {K c R V : ℝ}
  {Q : Measure (CoeffSpace d)} {data : CoeffSpace d → S} {W : CellEnv d S} {F : Level d n S}

theorem IsSurfaceLevel.measurable_array (h : IsSurfaceLevel 𝔟 K c Q R V data W F) :
    Measurable fun a (z : Fin d → ℤ) => data (translateCoeff z a) := by
  have hle : coeffSigma d (unitCell (0 : Fin d → ℤ)).toSet ≤ instMeasurableSpaceCoeffSpace d := by
    refine MeasurableSpace.generateFrom_mono ?_
    rintro _ ⟨e, e', φ, hφ, h⟩
    exact ⟨e, e', φ, ⟨hφ.contDiff, hφ.hasCompactSupport, Set.subset_univ _⟩, h⟩
  exact Measurable.of_eval fun z =>
    (h.measurable_data.mono hle le_rfl).comp (measurable_translateCoeff z)

/-- What holds for almost every array holds for almost every field. -/
theorem IsSurfaceLevel.ae_field (h : IsSurfaceLevel 𝔟 K c Q R V data W F) {p : Sample d S → Prop}
    (hp : ∀ᵐ x ∂W.law, p x) : ∀ᵐ a ∂Q, p fun z => data (translateCoeff z a) := by
  rw [h.law_eq] at hp
  exact ae_of_ae_map h.measurable_array.aemeasurable hp

/-- The price of a cube is measurable in the array, up to a null set. -/
theorem IsLevel.aemeasurable_cubePrice [NeZero d] (hmeas : CubeMeasurable.Stmt)
    (hwell : CubeWellPosed.Stmt) (hF : IsLevel W c F) {C : Finset (Fin d → ℤ)} (hC : C.Nonempty)
    (b : BlockVec d) : AEMeasurable (fun x => cubePrice (fun z => F.net (x z)) C b) W.law := by
  choose m hm hm' using hmeas d n C hC
  have hn : Measurable fun s => F.net s :=
    Measurable.of_eval fun i => Measurable.of_eval fun j => hF.measurable_net i j
  refine ⟨fun x => ∑ α, ∑ β, blockCoordOf b α *
    (m α β (fun z => F.net (x z.1)) * blockCoordOf b β), ?_, ?_⟩
  · refine Finset.measurable_fun_sum _ fun α _ => Finset.measurable_fun_sum _ fun β _ => ?_
    refine (((hm α β).comp ?_).mul_const _).const_mul _
    exact Measurable.of_eval fun z => hn.comp (measurable_pi_apply z.1)
  · filter_upwards [hF.isNetwork] with x hx
    rw [← ((hwell d n C hC).2 _ fun z _ => hx z).2.1 b, blockForm_eq_sum]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by
      rw [hm' α β _ fun z _ => hx z]

/-- The rule `Λ_V` of a level with the bound for the mean price of a cube. -/
theorem IsSurfaceLevel.isSurfaceChoice [NeZero d] (hmeas : CubeMeasurable.Stmt)
    (hwell : CubeWellPosed.Stmt) (h : IsSurfaceLevel 𝔟 K c Q R V data W F) {C ξ : ℝ}
    (hC : 𝔟.compare ≤ C) (hC0 : 0 ≤ C) (hcube : HasCubeBound C ξ W F) :
    IsSurfaceChoice Q R V ξ C (fun a => F.net (data a)) (formMatrix F.T F.Km) := by
  have hT := h.level.isMeanMatrix.posDef
  have hKm := h.level.isMeanMatrix.skew
  have hnet := h.ae_field h.level.isNetwork
  set Λ : CoeffSpace d → (Fin d → ℤ) → CellMap d n := cellField fun a => F.net (data a) with hΛ
  have hV : 0 < V := by linarith [h.level.one_le, h.level_eq]
  -- the forms are integrable, with the bound
  have hform : ∀ (z₀ : Fin d → ℤ) (L : ℕ), 1 ≤ L → ∀ b : BlockVec d,
      Integrable (fun a => blockForm (cubeMatrix (Λ a) (cubeCells z₀ L)) b) Q ∧
        ∫ a, blockForm (cubeMatrix (Λ a) (cubeCells z₀ L)) b ∂Q ≤
          (1 + C * V ^ ξ / L) * meanForm F.T F.Km b.1 b.2 := by
    intro z₀ L hL b
    have hne := cubeCells_nonempty z₀ hL
    have hprice : ∀ᵐ a ∂Q, blockForm (cubeMatrix (Λ a) (cubeCells z₀ L)) b =
        cubePrice (Λ a) (cubeCells z₀ L) b ∧
        0 ≤ blockForm (cubeMatrix (Λ a) (cubeCells z₀ L)) b := by
      filter_upwards [hnet] with a ha
      have hw := (hwell d n (cubeCells z₀ L) hne).2 (Λ a) fun z _ => ha z
      refine ⟨hw.2.1 b, ?_⟩
      by_cases hb : b = 0
      · subst hb
        exact le_of_eq (by simp [blockForm_eq_sum, blockCoordOf])
      · exact (hw.2.2.2.1 b hb).le
    have hpm : AEMeasurable (fun x => cubePrice (fun z => F.net (x z)) (cubeCells z₀ L) b)
        (Q.map fun a (z : Fin d → ℤ) => data (translateCoeff z a)) :=
      h.law_eq ▸ h.level.aemeasurable_cubePrice hmeas hwell hne b
    have hsm : AEStronglyMeasurable
        (fun a => blockForm (cubeMatrix (Λ a) (cubeCells z₀ L)) b) Q := by
      refine ((hpm.comp_measurable h.measurable_array).congr ?_).aestronglyMeasurable
      filter_upwards [hprice] with a ha
      exact ha.1.symm
    have hB : 0 ≤ (1 + C * V ^ ξ / L) * meanForm F.T F.Km b.1 b.2 :=
      mul_nonneg (by positivity) (Level.meanForm_nonneg h.level b)
    have hlint : ∫⁻ a, ENNReal.ofReal (blockForm (cubeMatrix (Λ a) (cubeCells z₀ L)) b) ∂Q ≤
        ENNReal.ofReal ((1 + C * V ^ ξ / L) * meanForm F.T F.Km b.1 b.2) := by
      have h1 := hcube z₀ L hL b
      rw [h.level_eq, h.law_eq] at h1
      rw [lintegral_map' hpm.ennreal_ofReal h.measurable_array.aemeasurable] at h1
      refine le_trans (lintegral_mono_ae ?_) h1
      filter_upwards [hprice] with a ha
      rw [ha.1]
      exact le_rfl
    have hint : Integrable (fun a => blockForm (cubeMatrix (Λ a) (cubeCells z₀ L)) b) Q := by
      refine ⟨hsm, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (hprice.mono fun a ha => ha.2)]
      exact hlint.trans_lt ENNReal.ofReal_lt_top
    refine ⟨hint, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (hprice.mono fun a ha => ha.2) hsm]
    exact ENNReal.toReal_le_of_le_ofReal hB hlint
  have hentry : ∀ (z₀ : Fin d → ℤ) (L : ℕ), 1 ≤ L → ∀ α β : BlockCoord d,
      Integrable (fun a => blockMatEntry (cubeMatrix (Λ a) (cubeCells z₀ L)) α β) Q := by
    intro z₀ L hL α β
    have hne := cubeCells_nonempty z₀ hL
    have hi : ∀ b, Integrable (fun a => cubePrice (Λ a) (cubeCells z₀ L) b) Q := fun b => by
      refine (hform z₀ L hL b).1.congr ?_
      filter_upwards [hnet] with a ha
      exact ((hwell d n (cubeCells z₀ L) hne).2 (Λ a) fun z _ => ha z).2.1 b
    simp only [cubeMatrix, blockMatEntry_blockMatOf]
    by_cases hαβ : α = β
    · simp only [hαβ, ite_true]
      exact hi _
    · simp only [hαβ, ite_false]
      exact (((hi _).sub (hi _)).sub (hi _)).div_const 2
  refine
    { measurable := ?_
      isNetwork := hnet
      top := h.top
      price_le := ?_
      isSelfDual := isSelfDualForm_formMatrix hT hKm
      integrable := hentry
      mean_le := ?_ }
  · have hn : Measurable fun s => F.net s :=
      Measurable.of_eval fun i => Measurable.of_eval fun j => h.level.measurable_net i j
    exact hn.comp h.measurable_data
  · filter_upwards [h.price_le, hnet] with a ha hna z Λ' hΛ' f k hk
    refine (ha z Λ' hΛ' f k hk).trans ?_
    have hp : 0 ≤ price (F.net (data (translateCoeff z a))) f k :=
      PriceN2.price_nonneg (hna z).1 (hna z).2 f hk
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _)) hp
  · intro z₀ L hL b
    rw [(integrable_blockForm (hentry z₀ L hL) b).2, blockForm_formMatrix]
    exact (hform z₀ L hL b).2

end Choice

/-- Proposition 2.3 for a class of levels, for every `d ≥ 1` and every exponent `ξ`: it is enough to
bound the mean price of a cube for the levels of the class, with a constant `(2K)^C`. -/
theorem surfaceEstimate_of_levels (hmeas : CubeMeasurable.Stmt) (hwell : CubeWellPosed.Stmt)
    {d : ℕ} (hd : 1 ≤ d) {γ ξ : ℝ} {𝔟 : CompactBase} {𝒩 : LevelClass d} {c C : ℝ}
    (hκ : 1 ≤ 𝔟.compare) (hC : 0 ≤ C) (hfam : HasSurfaceFamily d γ 𝔟 𝒩 c)
    (hcube : ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S)
      (K : ℝ), 1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
      HasChildren 𝔟 𝒩 c V K F → HasCubeBound ((2 * K) ^ C) ξ V F) :
    SurfaceEstimate d γ ξ := by
  have : NeZero d := ⟨by omega⟩
  set e : ℝ := Real.logb 2 𝔟.compare with he
  have he0 : 0 ≤ e := Real.logb_nonneg (by norm_num) hκ
  refine ⟨max C e, fun K hK => ⟨(2 * K) ^ max C e, ?_, le_rfl, ?_⟩⟩
  · exact Real.one_le_rpow (by linarith) (hC.trans (le_max_left _ _))
  intro P E₀ Ψ Sc hP H₀ hH₀ ht V hV hVR
  obtain ⟨n₀, h⟩ := hfam K P E₀ Ψ Sc hK hP H₀ hH₀ ht V hV hVR
  refine ⟨n₀, fun n hn hn1 => ?_⟩
  obtain ⟨S, _, _, data, W, F, hF, hch⟩ := h n hn hn1
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have hcomp : 𝔟.compare ≤ (2 * K) ^ max C e := by
    calc 𝔟.compare = 2 ^ e := (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
      _ ≤ (2 * K) ^ e := Real.rpow_le_rpow (by norm_num) (by linarith) he0
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h2K (le_max_right _ _)
  refine ⟨_, _, hF.isSurfaceChoice hmeas hwell hcomp (by positivity) fun z₀ L hL b => ?_⟩
  refine (hcube n S W K hn1 hK hF.cellEnv F hF.level hch z₀ L hL b).trans
    (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right ?_ (Level.meanForm_nonneg hF.level b)))
  have hU : 0 ≤ F.U := by linarith [hF.level.one_le]
  have := Real.rpow_le_rpow_of_exponent_le h2K (le_max_left C e)
  gcongr

/-! ## Proposition 2.3 -/

/-- E32b: Proposition 2.3 for `d ≥ 4` from the bound (9.3) for a class of levels that contains the
levels of every law. -/
theorem surfaceEstimate_of_varianceBound (hmeas : CubeMeasurable.Stmt)
    (hwell : CubeWellPosed.Stmt) (hsol : StartSolutions.Stmt) (hlev : LevelEnvironment.Stmt)
    (hshape : ShapeAxioms.Stmt) (hcompact : CompactFour.Stmt)
    (htail : TailFour.Stmt)
    (htr : OneLevelCube.Stmt) (hlarge : LargeLevels.Stmt) {d : ℕ} (hd : 4 ≤ d) {γ : ℝ}
    {𝔟 : CompactBase} (hκ : 2000 ≤ 𝔟.compare) {𝒩 : LevelClass d} {c : ℝ} (hc : 1 ≤ c)
    (hfam : HasSurfaceFamily d γ 𝔟 𝒩 c)
    (h𝒩 : ∀ (E₀ : ℝ → ℝ → ℝ) (m₀ : ℕ), IsThreshold d 𝔟 E₀ → 2 ≤ m₀ →
      CompactBound d 𝔟 E₀ Exterior.bet (1 / 4) m₀ → ∃ m, HasVarianceBound d 𝔟 E₀ 𝒩 m) :
    SurfaceEstimate d γ 1 := by
  obtain ⟨E₀, hE₀⟩ := hshape d 𝔟 (by omega) hκ
  obtain ⟨m₀, hm₀, hC⟩ := hcompact d Exterior.bet hd
    (by norm_num [Exterior.bet, Exterior.eps]) (by norm_num [Exterior.bet, Exterior.eps])
  have hC := hC 𝔟 E₀ hκ hE₀ (1 / 4) le_rfl (by norm_num)
  obtain ⟨m, hm⟩ := h𝒩 E₀ m₀ hE₀ hm₀ hC
  obtain ⟨C, hC0, h⟩ := levelCube_of hsol hlev htr hwell hlarge hd hκ hE₀ hm₀ hC hm hc htail
  exact surfaceEstimate_of_levels hmeas hwell (by omega) (by linarith) hC0 hfam h

/-- Proposition 2.3 for `d ≥ 5`. The hypothesis `htail` is C8. -/
theorem surfaceEstimate_of_five (hmeas : CubeMeasurable.Stmt)
    (hwell : CubeWellPosed.Stmt) (hsol : StartSolutions.Stmt) (hlev : LevelEnvironment.Stmt)
    (hshape : ShapeAxioms.Stmt) (hcompact : CompactFour.Stmt)
    (htail : TailFour.Stmt)
    (htr : OneLevelCube.Stmt) (hlarge : LargeLevels.Stmt) (hsurf : SurfaceLevels.Stmt)
    (hch : ChainExistence.Stmt) (hvol : VolumeBoundHigh.Stmt) {d : ℕ} (hd : 5 ≤ d) {γ : ℝ}
    (hγ : 0 ≤ γ) (hγ1 : γ < 1) : SurfaceEstimate d γ 1 := by
  obtain ⟨𝔟, c, hκ, hc, hfam⟩ := hasSurfaceFamily_all hsurf hch (by omega : 3 ≤ d) hγ hγ1
  exact surfaceEstimate_of_varianceBound hmeas hwell hsol hlev hshape hcompact htail htr hlarge
    (by omega) hκ hc hfam fun E₀ m₀ hE₀ hm₀ hC => ⟨_, hvol d 𝔟 E₀ m₀ hd hκ hE₀ hm₀ hC⟩

/-- Proposition 2.3 for `d ≥ 4`. The hypothesis `hfour` is the case `d = 4`: a class of levels with
(9.3) that contains the levels of every law. It comes from E24b, E24c and Proposition 4.1(i), (ii);
only E24c uses Proposition 9.1. -/
theorem surfaceEstimateHigh_of (hmeas : CubeMeasurable.Stmt)
    (hwell : CubeWellPosed.Stmt) (hsol : StartSolutions.Stmt) (hlev : LevelEnvironment.Stmt)
    (hshape : ShapeAxioms.Stmt) (hcompact : CompactFour.Stmt)
    (htail : TailFour.Stmt)
    (htr : OneLevelCube.Stmt) (hlarge : LargeLevels.Stmt) (hsurf : SurfaceLevels.Stmt)
    (hch : ChainExistence.Stmt) (hvol : VolumeBoundHigh.Stmt)
    (hfour : ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∃ (𝔟 : CompactBase) (𝒩 : LevelClass 4) (c : ℝ),
      2000 ≤ 𝔟.compare ∧ 1 ≤ c ∧ HasSurfaceFamily 4 γ 𝔟 𝒩 c ∧
      ∀ (E₀ : ℝ → ℝ → ℝ) (m₀ : ℕ), IsThreshold 4 𝔟 E₀ → 2 ≤ m₀ →
        CompactBound 4 𝔟 E₀ Exterior.bet (1 / 4) m₀ → ∃ m, HasVarianceBound 4 𝔟 E₀ 𝒩 m) :
    SurfaceEstimateHigh.Stmt := by
  intro d hd γ hγ hγ1
  rcases hd.eq_or_lt with rfl | h
  · obtain ⟨𝔟, 𝒩, c, hκ, hc, hfam, h𝒩⟩ := hfour γ hγ hγ1
    exact surfaceEstimate_of_varianceBound hmeas hwell hsol hlev hshape hcompact htail htr hlarge
      le_rfl hκ hc hfam h𝒩
  · exact surfaceEstimate_of_five hmeas hwell hsol hlev hshape hcompact htail htr hlarge hsurf hch
      hvol h hγ hγ1

end HDHC
