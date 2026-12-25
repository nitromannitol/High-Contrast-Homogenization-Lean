module

public import HDHC.Defs.Network.Facts
public import HDHC.Proofs.Cube.Contrast
public import HDHC.Proofs.ThreeStart.CubeMeans
public import HDHC.Proofs.ThreeStart.Levels
public import HDHC.Statements.Compact.ChainExistence
public import HDHC.Statements.Compact.TailFour
public import HDHC.Statements.Exterior.LargeLevels
public import HDHC.Statements.Exterior.OneLevelCube
public import HDHC.Statements.Exterior.SurfaceLevels

/-!
# Assembly: the mean price of a cube for one level

Bounded levels come from the trial at one level and TAIL(1/2), large levels from `LargeLevels`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-! ## The trial at one level -/

/-- T3.5 for `d = 3` is a case of E32a. -/
theorem oneLevelTrial_of (h : OneLevelCube.Stmt) : OneLevelTrial.Stmt := by
  intro s
  obtain ⟨a, ha, h⟩ := h 3 s le_rfl
  exact ⟨a, ha, h⟩

theorem opNorm_one_le (d : ℕ) : opNorm (1 : Mat d) ≤ 1 := by
  rw [opNorm, map_one]
  exact ContinuousLinearMap.norm_id_le

theorem hasRadiusGE_smul_one (d : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    HasRadiusGE (t • (1 : Mat d)) 1 := fun w => by
  have h1 : vecNormSq ((t • (1 : Mat d)) *ᵥ w) = t ^ 2 * vecNormSq w := by
    rw [smul_mulVec, one_mulVec]
    simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : 0 ≤ vecNormSq w := by
    simp only [vecNormSq, vecDot]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [h1]
  gcongr

theorem Level.meanForm_nonneg {d n : ℕ} {S : Type*} [MeasurableSpace S] {V : CellEnv d S} {c : ℝ}
    {F : Level d n S} (hF : IsLevel V c F) (b : BlockVec d) :
    0 ≤ meanForm F.T F.Km b.1 b.2 := by
  have h1 := hF.isMeanMatrix.posDef.posSemidef.dotProduct_mulVec_nonneg b.1
  have h2 := hF.isMeanMatrix.posDef.inv.posSemidef.dotProduct_mulVec_nonneg (b.2 - F.Km *ᵥ b.1)
  simp only [star_trivial] at h1 h2
  exact add_nonneg h1 h2

/-- The physical map of the environment of a level is the network of the level. -/
theorem Level.physMap_field {d n : ℕ} {S : Type*} (F : Level d n S) (hU : 0 < F.U)
    (x : Sample d S) (z : Fin d → ℤ) : physMap F.U (F.field x z) = F.net (x z) := by
  rw [physMap, Level.field, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 hU).ne', one_smul]

theorem meanForm_smul {d : ℕ} (T Km : Mat d) (t : ℝ) (p q : Vec d) :
    meanForm T Km (t • p) (t • q) = t ^ 2 * meanForm T Km p q := by
  have h : t • q - Km *ᵥ (t • p) = t • (q - Km *ᵥ p) := by rw [mulVec_smul, smul_sub]
  rw [meanForm, meanForm, h]
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

theorem eq_zero_of_meanForm {d : ℕ} {T Km : Mat d} (hT : T.PosDef) {b : BlockVec d}
    (h : meanForm T Km b.1 b.2 = 0) : b = 0 := by
  have h1 := hT.posSemidef.dotProduct_mulVec_nonneg b.1
  have h2 := hT.inv.posSemidef.dotProduct_mulVec_nonneg (b.2 - Km *ᵥ b.1)
  simp only [star_trivial] at h1 h2
  rw [meanForm] at h
  have hp : b.1 = 0 := by
    by_contra h0
    have := hT.dotProduct_mulVec_pos h0
    simp only [star_trivial] at this
    linarith
  have hq : b.2 - Km *ᵥ b.1 = 0 := by
    by_contra h0
    have := hT.inv.dotProduct_mulVec_pos h0
    simp only [star_trivial] at this
    linarith
  rw [hp, mulVec_zero, sub_zero] at hq
  exact Prod.ext hp hq

/-- The price of a cube is a quadratic form in the load. -/
theorem cubePrice_smul (hwell : CubeWellPosed.Stmt) {d n : ℕ} [NeZero d]
    {F : Finset (Fin d → ℤ)} (hF : F.Nonempty) {Λ : (Fin d → ℤ) → CellMap d n}
    (hΛ : ∀ z ∈ F, IsNetwork (Λ z) ∧ IsIrreducible (Λ z)) (t : ℝ) (b : BlockVec d) :
    cubePrice Λ F (t • b) = t ^ 2 * cubePrice Λ F b := by
  have h := ((hwell d n F hF).2 Λ hΛ).2.1
  have hc : blockCoordOf (t • b) = t • blockCoordOf b := by
    funext α
    cases α <;> rfl
  rw [← h, ← h, blockForm_eq_sum, blockForm_eq_sum, Finset.mul_sum, hc]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun β _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem cubeCells_nonempty {d : ℕ} (z₀ : Fin d → ℤ) {L : ℕ} (hL : 1 ≤ L) :
    (cubeCells z₀ L).Nonempty :=
  ⟨z₀, by
    simp only [cubeCells, Fintype.mem_piFinset, Finset.mem_Ico]
    exact fun i => ⟨le_rfl, by omega⟩⟩

theorem IsLevel.isNetwork {d n : ℕ} {S : Type*} [MeasurableSpace S] {V : CellEnv d S} {c : ℝ}
    {F : Level d n S} (hF : IsLevel V c F) :
    ∀ᵐ x ∂V.law, ∀ z, IsNetwork (F.net (x z)) ∧ IsIrreducible (F.net (x z)) := by
  filter_upwards [hF.inClass] with x hx z
  exact ⟨InClass.isNetwork (Real.sqrt_pos.2 (by linarith [hF.one_le])) (hx z),
    InClass.isIrreducible (hx z)⟩

/-- E32a with TAIL(1/2) for one level: `𝔼 M_{U,L} ≤ (1 + (2KU)^C / L) G_U`. The hypothesis `htail`
is C8. -/
theorem cubeBound_of_tail (hsol : StartSolutions.Stmt) (hlev : LevelEnvironment.Stmt)
    (htr : OneLevelCube.Stmt) (hwell : CubeWellPosed.Stmt) {d : ℕ} (hd : 3 ≤ d)
    {𝔟 : CompactBase} {c ζ : ℝ} (hc : 1 ≤ c)
    (hζ : 0 < ζ) (hζ1 : ζ < 1) (htail : HasTail d 𝔟 1 ζ c) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
      HasCubeBound ((2 * K * F.U) ^ C) 0 V F := by
  obtain ⟨s, hs⟩ := hlev d 𝔟 c (by omega) hc
  obtain ⟨c₀, hsol⟩ := hsol d s hd
  obtain ⟨a, ha, htr⟩ := htr d s hd
  obtain ⟨ρ, hρ⟩ := exists_isBump d
  obtain ⟨c₁, htr⟩ := htr ρ (1 + ζ) hρ (by linarith) (by linarith) (by linarith)
  obtain ⟨c₂, hc₂, htail⟩ := htail ρ hρ 1 a zero_le_one ha
  refine ⟨max c₁ 0 + c₂, by positivity, ?_⟩
  intro n S _ _ V K hn hK hV F hF z₀ L hL b
  obtain ⟨m, κ₀, hE, hm⟩ := hs n S V K hn hK hV F hF.one_le hF.measurable_net hF.inClass
    hF.rate_bounded
  have hU := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have hKU : 2 ≤ 2 * K * F.U := by nlinarith
  have hKU1 : 1 ≤ 2 * K * F.U := by linarith
  have hG := Level.meanForm_nonneg hF b
  have hT := Level.isMeanMatrix_walkEnv hF.isMeanMatrix m κ₀
  have hsol' := hsol n S (F.walkEnv V m κ₀) K F.U hK.le hU hE hm
  -- the bound for a load `b'` with `𝒢_U(b') = 1`, or `b' = 0`
  have key : ∀ b' : BlockVec d, F.form b' = 1 →
      ∫⁻ x, ENNReal.ofReal (cubePrice (fun z => F.net (x z)) (cubeCells z₀ L) b') ∂V.law ≤
        ENNReal.ofReal ((1 + (2 * K * F.U) ^ (max c₁ 0 + c₂) / L) *
          meanForm F.T F.Km b'.1 b'.2) := by
    intro b' hb'
    obtain ⟨u₁, h1, -⟩ := hsol' _ (Or.inl rfl) (splitSlope F.T F.Km b'.1 b'.2 1)
    obtain ⟨u₂, h2, -⟩ := hsol' _ (Or.inr rfl) (splitSlope F.T F.Km b'.1 b'.2 (-1))
    have hu : IsMinimizer V F b' u₁ u₂ := ⟨h1, h2⟩
    have hb1 : meanForm F.T F.Km b'.1 b'.2 / √F.U = 1 := hb'
    have h := (htr n S (F.walkEnv V m κ₀) K F.U hK.le hU hE hm F.T F.Km hT b' u₁ u₂
      (hu.isMinPair m κ₀) ((2 * K * F.U) ^ c₂) (Real.one_le_rpow hKU1 hc₂) ?_ z₀ L hL).2
    · have hphys : ∀ x : Sample d S, (fun z => physMap F.U ((F.walkEnv V m κ₀).field x z)) =
          fun z => F.net (x z) := fun x => funext fun z => F.physMap_field hU0 x z
      simp only [hphys] at h
      refine h.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right ?_ (Level.meanForm_nonneg hF b')))
      rw [min_eq_right (by linarith : (1 : ℝ) ≤ 1 + ζ), Real.rpow_neg_one,
        ← Real.rpow_add (by linarith), ← div_eq_mul_inv]
      gcongr
      · exact le_max_left _ _
    · intro k χ hχ y z
      have hl : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      have h1 := htail n S V K hn hK hV F hF b' u₁ u₂ hb' hu 1 (2 ^ k) χ PosDef.one
        (by rw [inv_one, Real.rpow_one]; linarith [opNorm_one_le d]) hl
        (hasRadiusGE_smul_one d hl) hχ y z
      rw [hb1, mul_one]
      simp only [WalkEnv.fieldMean, Level.fieldSq_walkEnv]
      rw [show -(1 + ζ) = -1 - ζ by ring]
      exact h1
  have : NeZero d := ⟨by omega⟩
  have hsq : 0 < √F.U := Real.sqrt_pos.2 hU0
  rw [Real.rpow_zero, mul_one]
  rcases hG.eq_or_lt with h0 | h0
  · have hb := eq_zero_of_meanForm hF.isMeanMatrix.posDef h0.symm
    subst hb
    refine le_of_eq_of_le ?_ zero_le
    rw [lintegral_congr_ae (g := fun _ => 0), lintegral_zero]
    filter_upwards [hF.isNetwork] with x hx
    have h := cubePrice_smul hwell (cubeCells_nonempty z₀ hL) (fun z _ => hx z) 0 (0 : BlockVec d)
    rw [smul_zero] at h
    rw [h]
    simp
  · set t : ℝ := √(F.form b) with ht
    have hg : 0 < F.form b := div_pos h0 hsq
    have ht0 : 0 < t := Real.sqrt_pos.2 hg
    have ht2 : t ^ 2 = F.form b := Real.sq_sqrt hg.le
    have hbt : b = t • (t⁻¹ • b) := by rw [smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
    have hform : F.form (t⁻¹ • b) = 1 := by
      have h := meanForm_smul F.T F.Km t⁻¹ b.1 b.2
      rw [Level.form, show (t⁻¹ • b).1 = t⁻¹ • b.1 from rfl,
        show (t⁻¹ • b).2 = t⁻¹ • b.2 from rfl, h, mul_div_assoc,
        show meanForm F.T F.Km b.1 b.2 / √F.U = F.form b from rfl, ← ht2, inv_pow,
        inv_mul_cancel₀ (pow_pos ht0 2).ne']
    have h := key _ hform
    have hm1 : meanForm F.T F.Km b.1 b.2 =
        t ^ 2 * meanForm F.T F.Km (t⁻¹ • b).1 (t⁻¹ • b).2 := by
      conv_lhs => rw [hbt]
      exact meanForm_smul _ _ _ _ _
    have hp : ∀ᵐ x ∂V.law, ENNReal.ofReal (cubePrice (fun z => F.net (x z)) (cubeCells z₀ L) b) =
        ENNReal.ofReal (t ^ 2) *
          ENNReal.ofReal (cubePrice (fun z => F.net (x z)) (cubeCells z₀ L) (t⁻¹ • b)) := by
      filter_upwards [hF.isNetwork] with x hx
      rw [← ENNReal.ofReal_mul (by positivity),
        ← cubePrice_smul hwell (cubeCells_nonempty z₀ hL) (fun z _ => hx z), ← hbt]
    rw [lintegral_congr_ae hp, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hm1]
    refine (mul_le_mul_right h _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring

/-- E32b for one level, bounded and large. The hypothesis `htail` is C8. -/
theorem levelCube_of (hsol : StartSolutions.Stmt) (hlev : LevelEnvironment.Stmt)
    (htr : OneLevelCube.Stmt) (hwell : CubeWellPosed.Stmt) (hlarge : LargeLevels.Stmt)
    {d : ℕ} (hd : 4 ≤ d) {𝔟 : CompactBase} (hκ : 2000 ≤ 𝔟.compare) {E₀ : ℝ → ℝ → ℝ}
    (hE₀ : IsThreshold d 𝔟 E₀) {m₀ m : ℕ} (hm₀ : 2 ≤ m₀)
    (hC : CompactBound d 𝔟 E₀ Exterior.bet (1 / 4) m₀) {𝒩 : LevelClass d}
    (h𝒩 : HasVarianceBound d 𝔟 E₀ 𝒩 m) {c : ℝ} (hc : 1 ≤ c)
    (htail : TailFour.Stmt) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
      HasChildren 𝔟 𝒩 c V K F → HasCubeBound ((2 * K) ^ C) 1 V F := by
  obtain ⟨C₀, C₁, hC₀, hC₁, hlarge⟩ := hlarge d 𝔟 E₀ m₀ m 𝒩 c hd hκ hE₀ hm₀ hC h𝒩 hc
  obtain ⟨C₂, hC₂, hsmall⟩ := cubeBound_of_tail hsol hlev htr hwell (by omega) hc
    (by norm_num) (by norm_num) (htail d 𝔟 1 c hd le_rfl hc)
  refine ⟨C₁ + (1 + C₀) * C₂, by positivity, ?_⟩
  intro n S _ _ V K hn hK hV F hF hch z₀ L hL b
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hU := hF.one_le
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hG := Level.meanForm_nonneg hF b
  rcases le_or_gt ((2 * K) ^ C₀) F.U with h | h
  · refine (hlarge n S V K hn hK hV F hF hch h z₀ L hL b).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hG))
    have : (2 * K) ^ C₁ ≤ (2 * K) ^ (C₁ + (1 + C₀) * C₂) :=
      Real.rpow_le_rpow_of_exponent_le h2K (le_add_of_nonneg_right (by positivity))
    gcongr
  · refine (hsmall n S V K hn hK hV F hF z₀ L hL b).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hG))
    have h1 : (2 * K * F.U) ^ C₂ ≤ (2 * K) ^ (C₁ + (1 + C₀) * C₂) := by
      calc (2 * K * F.U) ^ C₂ ≤ (2 * K * (2 * K) ^ C₀) ^ C₂ := by gcongr
        _ = (2 * K) ^ ((1 + C₀) * C₂) := by
          rw [Real.rpow_mul h2K0.le, Real.rpow_add h2K0, Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h2K (by linarith)
    rw [Real.rpow_zero, Real.rpow_one, mul_one]
    have h3 : (0 : ℝ) ≤ (2 * K) ^ (C₁ + (1 + C₀) * C₂) := by positivity
    gcongr
    exact h1.trans (le_mul_of_one_le_right h3 hU)

/-- (9.3) for a class whose members are in one of two classes. For `d = 4` the first one is
`LevelClass.wide`, E24b, and the second one is the class of Proposition 9.1, E24c. -/
theorem HasVarianceBound.union {d : ℕ} {𝔟 : CompactBase} {E₀ : ℝ → ℝ → ℝ}
    {𝒩 𝒩₁ 𝒩₂ : LevelClass d} {m₁ m₂ : ℕ} (h₁ : HasVarianceBound d 𝔟 E₀ 𝒩₁ m₁)
    (h₂ : HasVarianceBound d 𝔟 E₀ 𝒩₂ m₂)
    (h : ∀ (n : ℕ) (S : Type) [MeasurableSpace S] (V : CellEnv d S) (K : ℝ) (F : Level d n S),
      𝒩 n S V K F → 𝒩₁ n S V K F ∨ 𝒩₂ n S V K F) :
    HasVarianceBound d 𝔟 E₀ 𝒩 (max m₁ m₂) := by
  intro c E hc hE
  obtain ⟨C₁, hC₁, h₁⟩ := h₁ c E hc hE
  obtain ⟨C₂, hC₂, h₂⟩ := h₂ c E hc hE
  refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), ?_⟩
  intro n S _ _ V K hn hK hV F W hF hW hred hWU hcl hM b u₁ u₂ hb hu l χ y hχ hl hl'
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have hU : 0 ≤ F.U ^ (-(4 * Exterior.sig)) := Real.rpow_nonneg (by linarith [hF.one_le]) _
  rcases h n S V K F hcl with h' | h'
  · refine (h₁ n S V K hn hK hV F W hF hW hred hWU h' hM b u₁ u₂ hb hu l χ y
      (hχ.mono (le_max_left _ _)) hl hl').trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le h2K (le_max_left _ _)) hU
  · refine (h₂ n S V K hn hK hV F W hF hW hred hWU h' hM b u₁ u₂ hb hu l χ y
      (hχ.mono (le_max_right _ _)) hl hl').trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le h2K (le_max_right _ _)) hU

/-! ## The levels of a law -/

/-- `SurfaceLevels` with `ChainExistence`: the lower levels are there, with the class constant of
chains of depth one. So the class of all levels has a surface family, for every `d ≥ 3`. -/
theorem hasSurfaceFamily_all (hsurf : SurfaceLevels.Stmt) (hch : ChainExistence.Stmt) {d : ℕ}
    (hd : 3 ≤ d) {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ (𝔟 : CompactBase) (c : ℝ), 2000 ≤ 𝔟.compare ∧ 1 ≤ c ∧
      HasSurfaceFamily d γ 𝔟 (LevelClass.all d) c := by
  obtain ⟨𝔟, c, hκ, hc, h⟩ := hsurf d γ hd hγ hγ1
  obtain ⟨cN, hcN⟩ := hch d 𝔟 hd hκ
  have hc1 : 1 ≤ cN c 1 := by
    have := hcN.mono c hc (Nat.zero_le 1)
    rw [hcN.zero c hc] at this
    linarith
  refine ⟨𝔟, cN c 1, hκ, hc1, ?_⟩
  intro K P E₀ Ψ Sc hK hP H₀ hH₀ ht V hV hVR
  refine ⟨0, fun n _ hn => ?_⟩
  obtain ⟨S, _, _, data, W, F, hF⟩ := h K P E₀ Ψ Sc hK hP H₀ hH₀ ht V hV hVR n hn
  have key : ∀ U : ℝ, 1 ≤ U → U ≤ F.U → IsLevel W (cN c 1) F ∧
      ∃ G : Level d n S, G.U = U ∧ IsLevel W (cN c 1) G ∧ IsReduction W 𝔟.compare G F := by
    intro U hU hUF
    obtain ⟨G, hG0, hG, hred⟩ := hcN.chain c 1 hc n S W K hn hK hF.cellEnv F hF.level
      (fun j => if j = 0 then F.U else U) (by simp)
      (fun i j hij => by
        by_cases hi : i = 0
        · by_cases hj : j = 0 <;> simp [hi, hj, hUF]
        · have hj : j ≠ 0 := by omega
          simp [hi, hj])
      (fun j => by by_cases hj : j = 0 <;> simp [hj, hU, hF.level.one_le])
    have h0 := (hG 0 (by omega)).2
    have h1 := hG 1 le_rfl
    have h2 := hred 0 (by omega)
    rw [hG0] at h0 h2
    exact ⟨h0, G 1, by simpa using h1.1, h1.2, h2⟩
  refine ⟨S, inferInstance, inferInstance, data, W, F, ⟨hF.measurable_data, hF.law_eq, hF.cellEnv,
    (key F.U hF.level.one_le le_rfl).1, hF.level_eq, hF.top, hF.price_le⟩, trivial, ?_⟩
  intro i hUF
  obtain ⟨-, G, h1, h2, h3⟩ := key _ (one_le_pow₀ (by norm_num)) hUF.le
  exact ⟨G, h1, h2, h3, trivial⟩

end HDHC
