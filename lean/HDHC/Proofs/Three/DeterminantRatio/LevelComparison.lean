module

public import HDHC.Defs.Compact.Level
public import HDHC.Statements.Walk.LimitVoltage
import HDHC.Defs.SanityLinear
import HDHC.Proofs.Compact.ChainExistence.NetworkEnvironment
import HDHC.Proofs.Network.PriceValues
import HDHC.Proofs.ThreeStart.Voltage
import HDHC.Proofs.Walk.Closing
import HDHC.Proofs.Walk.EnvironmentTranspose

/-!
# The mean matrices of levels: (6.22)

Helper of the targets `DeterminantRatio.Stmt`, `ComparisonLevel.Stmt` and `GainThree.Stmt`, of use
for every packet that compares levels. (6.22) is `MeanComparison.proof`; the solutions that it asks
for come from `LimitVoltage.Stmt`. The route is that of
`HDHC/Proofs/Compact/ShapeAxioms.lean:52-139`, with the comparison of the forms `𝒢` added.
-/

public section

open Matrix MeasureTheory

namespace HDHC.ThreeRatio

variable {d n : ℕ}

/-- (6.22) for the levels of the class `c`: the form of `M_U` is bounded from below, and for a
reduction `G` of `F` the matrices `M` and the forms `𝒢` of the two levels are comparable. -/
theorem exists_level_comparison (hlim : LimitVoltage.Stmt) (d : ℕ) (𝔟 : CompactBase) (c : ℝ)
    (hd : 3 ≤ d) (h𝔟 : 1 ≤ 𝔟.compare) (hc : 1 ≤ c) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S]
      (V : CellEnv d S) (K : ℝ), 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
      (∀ a : Vec d, (2 * K) ^ (-κ) * vecNormSq a ≤ a ⬝ᵥ (F.M *ᵥ a)) ∧
      ∀ G : Level d n S, IsLevel V c G → IsReduction V 𝔟.compare G F →
        (∀ a : Vec d, a ⬝ᵥ (G.M *ᵥ a) ≤ 𝔟.compare * (a ⬝ᵥ (F.M *ᵥ a)) ∧
          a ⬝ᵥ (F.M *ᵥ a) ≤ 𝔟.compare * (F.U / G.U) * (a ⬝ᵥ (G.M *ᵥ a))) ∧
        ∀ b : BlockVec d, G.form b ≤ 𝔟.compare * (F.U / G.U) * F.form b := by
  obtain ⟨s, henv⟩ := CompactK1.exists_environment d 𝔟 c (by omega) hc
  obtain ⟨c₀, hsol⟩ := startSolutions_of hlim EnvironmentTranspose.proof d s hd
  obtain ⟨cm, hcm⟩ := MeanComparison.proof d s c₀ (by omega)
  refine ⟨max cm 0, le_max_right _ _, fun n S _ _ V K hK hV F hF => ?_⟩
  have hex : ∀ F : Level d n S, IsLevel V c F → ∃ m κ₀,
      (F.walkEnv V m κ₀).IsEnvironment s K F.U ∧ (F.walkEnv V m κ₀).HasSolutions K F.U c₀ ∧
      (F.walkEnv V m κ₀).IsMeanMatrix F.U F.T F.Km := by
    intro F hF
    obtain ⟨m, κ₀, h1, h2⟩ := henv n S V K hV F.U F.net hF.one_le hF.measurable_net hF.inClass
      hF.rate_bounded
    exact ⟨m, κ₀, h1, hsol n S _ K F.U hK.le hF.one_le h1 h2,
      CompactK1.isMeanMatrix_of_mass (E := F.bareEnv V) hF.isMeanMatrix m κ₀⟩
  have hM : ∀ (H : Level d n S) (a : Vec d), a ⬝ᵥ (H.M *ᵥ a) = √H.U * a ⬝ᵥ H.T *ᵥ a :=
    fun H a => by rw [Level.M, smul_mulVec, dotProduct_smul, smul_eq_mul]
  obtain ⟨m, κ₀, hE, hS, hMm⟩ := hex F hF
  obtain ⟨-, h2, h3⟩ := hcm n S _ K F.U hK.le hF.one_le hE hS F.T F.Km hMm
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  refine ⟨fun a => ?_, fun G hG hred => ?_⟩
  · rw [hM]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (vecNormSq_nonneg a)) (h2 a).1
    exact Real.rpow_le_rpow_of_exponent_le h2K (neg_le_neg (le_max_left _ _))
  obtain ⟨m₂, κ₂, hE₂, hS₂, hM₂⟩ := hex G hG
  have hU : 0 ≤ F.U := zero_le_one.trans hF.one_le
  have hsF : 0 < √F.U := Real.sqrt_pos.2 (zero_lt_one.trans_le hF.one_le)
  have hsG : 0 < √G.U := Real.sqrt_pos.2 (zero_lt_one.trans_le hG.one_le)
  have hGU : 0 < G.U := zero_lt_one.trans_le hG.one_le
  have hprice : ∀ᵐ x ∂V.law, ∀ v h : Terminal d n → ℝ, IsZeroTotal h →
      unitPrice F.U ((F.walkEnv V m κ₀).field x 0) v h ≤
        𝔟.compare * unitPrice G.U ((G.walkEnv V m₂ κ₂).field x 0) v h ∧
      unitPrice G.U ((G.walkEnv V m₂ κ₂).field x 0) v h ≤
        𝔟.compare * (F.U / G.U) * unitPrice F.U ((F.walkEnv V m κ₀).field x 0) v h := by
    filter_upwards [hred.price_le] with x hx v h hh
    have hu : ∀ H : Level d n S, 0 < √H.U →
        unitPrice H.U ((√H.U)⁻¹ • H.net (x 0)) v h = (√H.U)⁻¹ * price (H.net (x 0)) v h :=
      fun H hH => PriceN2.price_smul _ _ _ (inv_nonneg.2 hH.le)
    change unitPrice F.U ((√F.U)⁻¹ • F.net (x 0)) v h ≤
        𝔟.compare * unitPrice G.U ((√G.U)⁻¹ • G.net (x 0)) v h ∧
      unitPrice G.U ((√G.U)⁻¹ • G.net (x 0)) v h ≤
        𝔟.compare * (F.U / G.U) * unitPrice F.U ((√F.U)⁻¹ • F.net (x 0)) v h
    rw [hu F hsF, hu G hsG]
    obtain ⟨h1, h4⟩ := hx 0 v h hh
    rw [Real.sqrt_div' _ hGU.le] at h1 h4
    constructor
    · rw [inv_mul_le_iff₀ hsF]
      refine h4.trans_eq ?_
      field_simp
    · rw [inv_mul_le_iff₀ hsG]
      refine h1.trans_eq ?_
      have hF2 := Real.sq_sqrt hU
      have hG2 := Real.sq_sqrt hGU.le
      field_simp
      rw [hF2, hG2]
      ring
  obtain ⟨h4, h5⟩ := h3 (G.walkEnv V m₂ κ₂) G.U 𝔟.compare hG.one_le hred.le h𝔟 hE₂ rfl hS₂
    hprice G.T G.Km hM₂
  refine ⟨fun a => ?_, fun b => (h4 b.1 b.2).2⟩
  rw [hM, hM]
  exact h5 a

/-- The comparisons of `M` along a chain of depth `N`. -/
theorem chain_comparison {S : Type*} [MeasurableSpace S] {V : CellEnv d S} {κ c : ℝ}
    (hκ : 0 ≤ κ)
    (hstep : ∀ F G : Level d n S, IsLevel V c F → IsLevel V c G → IsReduction V κ G F →
      ∀ a : Vec d, a ⬝ᵥ (G.M *ᵥ a) ≤ κ * (a ⬝ᵥ (F.M *ᵥ a))) :
    ∀ (N : ℕ) (F G : Level d n S), IsLevel V c F → IsChainBelow V κ c N F G →
      IsLevel V c G ∧ G.U ≤ F.U ∧ ∀ a : Vec d, a ⬝ᵥ (G.M *ᵥ a) ≤ κ ^ N * (a ⬝ᵥ (F.M *ᵥ a)) := by
  intro N
  induction N with
  | zero =>
    intro F G hF h
    obtain rfl : G = F := h
    exact ⟨hF, le_rfl, fun a => by simp⟩
  | succ N ih =>
    rintro F G hF ⟨F', hF', hred, hchain⟩
    obtain ⟨hG, hle, h⟩ := ih F' G hF' hchain
    refine ⟨hG, hle.trans hred.le, fun a => ?_⟩
    calc a ⬝ᵥ (G.M *ᵥ a) ≤ κ ^ N * (a ⬝ᵥ (F'.M *ᵥ a)) := h a
      _ ≤ κ ^ N * (κ * (a ⬝ᵥ (F.M *ᵥ a))) :=
        mul_le_mul_of_nonneg_left (hstep F F' hF hF' hred a) (pow_nonneg hκ N)
      _ = κ ^ (N + 1) * (a ⬝ᵥ (F.M *ᵥ a)) := by ring

/-- `M_U` is positive definite. -/
theorem posDef_M {S : Type*} [MeasurableSpace S] {V : CellEnv d S} {c : ℝ} {F : Level d n S}
    (hF : IsLevel V c F) : F.M.PosDef :=
  hF.isMeanMatrix.posDef.smul (Real.sqrt_pos.2 (zero_lt_one.trans_le hF.one_le))

/-- `‖M_U‖ > 0` in positive dimension. -/
theorem opNorm_M_pos {S : Type*} [MeasurableSpace S] {V : CellEnv d S} {c : ℝ} {F : Level d n S}
    (hd : 1 ≤ d) (hF : IsLevel V c F) : 0 < opNorm F.M := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine norm_pos_iff.2 fun h0 => ?_
  have h1 : F.M = 0 :=
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).injective (by simpa using h0)
  have h2 := (posDef_M hF).det_pos
  simp [h1] at h2

end HDHC.ThreeRatio
