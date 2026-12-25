import HCPoly.Frozen.CoarseEllipticityDagger
import HCPoly.Frozen.Stationarity
import HCPoly.Frozen.UnitRange
import HCPoly.Setup.SpectralNorm
import HDHC.Bridge.Cubes
import HDHC.Defs.Assumptions
import HDHC.Defs.SanityGeometry

/-!
# The laws of `HDHC` and of `HCPoly`

The two coefficient spaces are the same type, `CoeffSpace d = HighContrast.CoeffSpace d` by
definition, and the σ-fields are equal. A law of `HDHC` is transported by the identity map `toHC`.
This file proves that (P1), (P2), (P3) with reference block `E₀` give the hypotheses of Theorem D of
AKL with the same data, and that the two reference contrasts agree.

Dictionary T3.
-/

open MeasureTheory

namespace HDHC.Plane

noncomputable section

variable {d : ℕ}

/-! ## The coefficient space -/

/-- The identity map from the coefficient space of `HDHC` to that of `HCPoly`. -/
def toHC (a : CoeffSpace d) : Homogenization.HighContrast.CoeffSpace d := ⟨a.1, a.2⟩

/-- The identity map in the other direction. -/
def ofHC (a : Homogenization.HighContrast.CoeffSpace d) : CoeffSpace d := ⟨a.1, a.2⟩

theorem ofHC_toHC (a : CoeffSpace d) : ofHC (toHC a) = a := rfl

theorem toHC_ofHC (a : Homogenization.HighContrast.CoeffSpace d) : toHC (ofHC a) = a := rfl

/-- The σ-field of a set is the same for both spaces. -/
theorem coeffSigma_eq (U : Set (Vec d)) :
    coeffSigma d U = (Homogenization.HighContrast.coeffSigma d U).comap toHC := by
  have h : ∀ φ : Vec d → ℝ, IsLocalTest U φ ↔ Homogenization.HighContrast.IsLocalTest U φ :=
    fun φ => ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩
  refine le_antisymm (MeasurableSpace.generateFrom_le ?_) ?_
  · rintro s ⟨e, e', φ, hφ, t, ht, rfl⟩
    exact ⟨_, MeasurableSpace.measurableSet_generateFrom ⟨e, e', φ, (h φ).1 hφ, t, ht, rfl⟩, rfl⟩
  · rw [← measurable_iff_comap_le]
    refine @measurable_generateFrom _ _ (coeffSigma d U) _ _ ?_
    rintro s ⟨e, e', φ, hφ, t, ht, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom ⟨e, e', φ, (h φ).2 hφ, t, ht, rfl⟩

theorem measurable_toHC : Measurable (toHC : CoeffSpace d → _) := by
  rw [measurable_iff_comap_le]
  exact (coeffSigma_eq Set.univ).ge

theorem measurable_ofHC : Measurable (ofHC : _ → CoeffSpace d) := by
  intro s hs
  have h : MeasurableSet[(Homogenization.HighContrast.coeffSigma d Set.univ).comap toHC] s :=
    coeffSigma_eq (d := d) Set.univ ▸ hs
  obtain ⟨t, ht, rfl⟩ := h
  exact ht

/-- The identity map as an isomorphism of measurable spaces. -/
def coeffEquiv : CoeffSpace d ≃ᵐ Homogenization.HighContrast.CoeffSpace d where
  toFun := toHC
  invFun := ofHC
  left_inv := ofHC_toHC
  right_inv := toHC_ofHC
  measurable_toFun := measurable_toHC
  measurable_invFun := measurable_ofHC

theorem toHC_translateCoeff (z : Fin d → ℤ) (a : CoeffSpace d) :
    toHC (translateCoeff z a) = Homogenization.HighContrast.translateCoeff z (toHC a) := rfl

/-! ## (P1) and (P2) -/

theorem isStationaryLaw_map {P : Measure (CoeffSpace d)} (h : IsStationaryLaw P) :
    HCPoly.Frozen.IsStationaryLaw (P.map toHC) := by
  intro z
  rw [Measure.map_map (Homogenization.HighContrast.measurable_translateCoeff z) measurable_toHC]
  have e : Homogenization.HighContrast.translateCoeff z ∘ toHC = toHC ∘ translateCoeff (d := d) z :=
    rfl
  rw [e, ← Measure.map_map measurable_toHC (measurable_translateCoeff z), h z]

theorem isUnitRangeLaw_map {P : Measure (CoeffSpace d)} (h : IsUnitRangeLaw P) :
    HCPoly.Frozen.IsUnitRangeLaw (P.map toHC) := by
  intro U V hU hV hUV
  have h1 := h U V hU hV hUV
  rw [ProbabilityTheory.Indep_iff] at h1 ⊢
  have hle : ∀ (W : Set (Vec d)) (s : Set (Homogenization.HighContrast.CoeffSpace d)),
      MeasurableSet[Homogenization.HighContrast.coeffSigma d W] s →
        MeasurableSet[coeffSigma d W] (toHC ⁻¹' s) := fun W s hs => by
    rw [coeffSigma_eq]
    exact ⟨s, hs, rfl⟩
  have hmap : ∀ s, (P.map toHC) s = P (toHC ⁻¹' s) := fun s => coeffEquiv.map_apply s
  intro s t hs ht
  rw [hmap, hmap, hmap, Set.preimage_inter]
  exact h1 _ _ (hle U s hs) (hle V t ht)

/-! ## The matrix `A(Q)` and (P3) -/

theorem coarseBlock_toHC (U : Set (Vec d)) (a : CoeffSpace d) :
    Homogenization.HighContrast.coarseBlock U (toHC a) = (responseMatrix U a.field).toLib := by
  rw [responseMatrix_eq_lib, BlockMat.toLib_ofLib]
  rfl

theorem blockPosDef_toLib {E : BlockMat d} (h : BlockPosDef E) :
    Homogenization.Book.Ch02.BlockPosDef E.toLib := h

theorem isSymmetricBlockMat_toLib {E : BlockMat d} (h : IsSymmetricBlockMat E) :
    Homogenization.IsSymmetricBlockMat E.toLib := by
  rw [← isSymmetricBlockMat_ofLib]
  exact h

/-- An aligned cube of `HCPoly` as a cube of `HDHC`. -/
theorem standardCell_eq (k : ℤ) (w : Fin d → ℤ) :
    Homogenization.HighContrast.standardCell d k w =
      (Cube.mk (fun i => (3 : ℝ) ^ k * w i) ((3 : ℝ) ^ k)).toSet := by
  rw [Homogenization.HighContrast.standardCell, ← Cube.toSet_ofLib]
  congr 1
  ext i
  · simp [Cube.ofLib, Homogenization.translateCube, Homogenization.originCube, mul_comm]
  · simp [Cube.ofLib, Homogenization.translateCube, Homogenization.originCube]

/-- An aligned cube with center in `Q_{3^m}` and scale `k ≤ m` is a triadic descendant of `Q_{3^m}`.
-/
theorem isTriadicDescendant_of_mem {m k : ℤ} (hk : k ≤ m) {w : Fin d → ℤ}
    (hw : Homogenization.HighContrast.standardCellCenter k w ∈
      Homogenization.HighContrast.centeredCube d m) :
    IsTriadicDescendant (centeredCube d ((3 : ℝ) ^ m))
      ⟨fun i => (3 : ℝ) ^ k * w i, (3 : ℝ) ^ k⟩ := by
  obtain ⟨n, hn⟩ := Int.le.dest hk
  rw [isTriadicDescendant_centeredCube_iff]
  have hkm : m - n = k := by omega
  refine ⟨n, w, fun i => ?_, by rw [hkm]⟩
  have h3 : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
  have hm : (3 : ℝ) ^ m = (3 : ℝ) ^ k * 3 ^ n := by
    rw [← hn, zpow_add₀ three_ne_zero, zpow_natCast]
  have h := hw i
  simp only [Homogenization.HighContrast.standardCellCenter, Homogenization.originCube,
    Homogenization.cubeScaleFactor, Pi.zero_apply, Int.cast_zero, hm] at h
  have h1 : -((3 : ℝ) ^ n) < 2 * w i := by
    have := h.1
    refine lt_of_mul_lt_mul_left ?_ h3.le
    nlinarith
  have h2 : 2 * (w i : ℝ) < 3 ^ n := by
    have := h.2
    refine lt_of_mul_lt_mul_left ?_ h3.le
    nlinarith
  have h4 : |(2 * w i : ℤ)| < 3 ^ n := by
    rw [abs_lt]
    constructor
    · exact_mod_cast h1
    · exact_mod_cast h2
  rwa [abs_mul, abs_two] at h4

/-- (P3) in the form of `HCPoly`, with the same data. -/
theorem coarseEllipticityDagger_map {P : Measure (CoeffSpace d)} {E₀ : BlockMat d} {γ K : ℝ}
    {Ψ : ℝ → ℝ} {S : CoeffSpace d → ℝ} (h : CoarseEllipticity P E₀ γ K Ψ S) :
    HCPoly.Frozen.CoarseEllipticityDagger (P.map toHC) γ E₀.toLib Ψ K (S ∘ ofHC) where
  g_mem := ⟨h.γ_nonneg, h.γ_lt_one⟩
  refBlock_isSymm := isSymmetricBlockMat_toLib h.E₀_isSymm
  refBlock_posDef := blockPosDef_toLib h.E₀_posDef
  gauge_admissible := ⟨h.isGauge.monotone, fun t ht => h.isGauge.one_le t ht⟩
  one_lt_growthWitness := h.one_lt_K
  gauge_growth := fun t ht => h.isGauge.growth t ht
  source_measurable := h.measurable_S.comp measurable_ofHC
  source_nonneg := fun a => h.S_nonneg _
  source_tail := by
    intro t ht
    have h1 := h.tail t ht
    rw [one_div] at h1
    refine le_trans (le_of_eq ?_) h1
    exact congrArg ENNReal.toReal (coeffEquiv.map_apply _)
  coarse_bound := by
    have h1 : ∀ᵐ a ∂(P.map toHC), ∀ m : ℤ, S (ofHC a) ≤ (3 : ℝ) ^ m →
        ∀ Q : Cube d, IsTriadicDescendant (centeredCube d ((3 : ℝ) ^ m)) Q →
          BlockMatLoewnerLE (responseMatrix Q.toSet (ofHC a).field)
            (blockScale (((3 : ℝ) ^ m / Q.side) ^ γ) E₀) :=
      coeffEquiv.measurableEmbedding.ae_map_iff.2 h.bound
    filter_upwards [h1] with a ha m hm k hk w hw
    have h2 := ha m hm _ (isTriadicDescendant_of_mem hk hw)
    have h3 : ((3 : ℝ) ^ m / (3 : ℝ) ^ k) ^ γ = (3 : ℝ) ^ (γ * ((m : ℝ) - (k : ℝ))) := by
      rw [← zpow_sub₀ three_ne_zero, ← Real.rpow_intCast, ← Real.rpow_mul zero_le_three]
      push_cast
      ring_nf
    rw [standardCell_eq]
    have h4 := coarseBlock_toHC (Cube.mk (fun i => (3 : ℝ) ^ k * w i) ((3 : ℝ) ^ k)).toSet (ofHC a)
    rw [toHC_ofHC] at h4
    rw [h4]
    intro X
    have h5 := h2 X
    simp only [h3] at h5
    exact mul_le_mul_of_nonneg_left h5 (by norm_num)

/-! ## The reference contrast -/

theorem specBound_eq_opNorm {A : Mat d} (hA : A.PosSemidef) :
    Homogenization.HighContrast.specBound A = opNorm A := by
  open scoped Matrix.Norms.L2Operator in
  exact (Homogenization.HighContrast.specBound_eq_norm hA).trans (Matrix.cstar_norm_def A)

/-- `Π` of (1.3) is the aspect ratio of `HCPoly`. -/
theorem aspectRatio_toLib {E : BlockMat d} (hE : IsSymmetricBlockMat E) (hpos : BlockPosDef E) :
    Homogenization.HighContrast.aspectRatio E.toLib = referenceContrast E := by
  have hN := posDef_lowerRight hE hpos
  have h1 : Homogenization.HighContrast.bigLambdaRef E.toLib = referenceLambda E := by
    rw [referenceLambda_eq_loewner hE hpos, Homogenization.HighContrast.bigLambdaRef]
    congr 1
    ext t
    refine and_congr_right fun _ => exists_congr fun H => and_congr_right fun _ =>
      forall_congr' fun x => ?_
    have h2 : Homogenization.vecDot x
        (Homogenization.matVecMul (t • (1 : Homogenization.Mat d)) x) = t * vecNormSq x := by
      change vecDot x (matVecMul (t • (1 : Mat d)) x) = _
      simp only [vecDot_eq_dotProduct, matVecMul_eq_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul, vecNormSq]
    rw [h2]
    exact ⟨fun h => by
      have h3 := (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 1 / 2)).1 h
      exact h3, fun h => mul_le_mul_of_nonneg_left h (by norm_num)⟩
  rw [Homogenization.HighContrast.aspectRatio, Homogenization.HighContrast.lambdaRef, h1,
    referenceContrast, div_inv_eq_mul]
  exact congrArg _ (specBound_eq_opNorm hN.posSemidef)

end

end HDHC.Plane
