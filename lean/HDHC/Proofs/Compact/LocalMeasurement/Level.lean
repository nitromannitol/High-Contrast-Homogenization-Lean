module

public import HDHC.Statements.Walk.LimitVoltage
public import HDHC.Proofs.Compact.LocalMeasurement.Jet
import HDHC.Proofs.Compact.ChainExistence.NetworkEnvironment
import HDHC.Proofs.ThreeStart.Voltage
import HDHC.Proofs.Walk.Closing
import HDHC.Proofs.Walk.EnvironmentTranspose

/-!
# The mean matrices along a chain

Helper of `LocalMeasurement.Stmt` (node C17a). The bounds (6.22) for `A_U` and `K_U`, the
comparison of the forms `𝒢_Z(u, K_U u)` along a chain of reductions, and the properties of `A_U`
and of its eigenvalues. The solutions that (6.22) asks for come from `LimitVoltage.Stmt`.
-/

public section

open Matrix MeasureTheory

namespace HDHC.K11

variable {d n : ℕ}

/-! ## The bounds of one level -/

theorem exists_mean_bounds (hlim : LimitVoltage.Stmt) (d : ℕ) (𝔟 : CompactBase) (hd : 3 ≤ d)
    (h𝔟 : 1 ≤ 𝔟.compare) (c : ℝ) (hc : 1 ≤ c) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S]
      (V : CellEnv d S) (K : ℝ), 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
      (∀ a : Vec d, (2 * K) ^ (-κ) * vecNormSq a ≤ a ⬝ᵥ (F.M *ᵥ a) ∧
        a ⬝ᵥ (F.M *ᵥ a) ≤ (2 * K) ^ κ * F.U * vecNormSq a ∧
        vecNormSq (F.Km *ᵥ a) ≤ (2 * K) ^ κ * (a ⬝ᵥ (F.M *ᵥ a))) ∧
      ∀ G : Level d n S, IsLevel V c G → IsReduction V 𝔟.compare G F → ∀ p q : Vec d,
        meanForm G.T G.Km p q / √G.U ≤
          𝔟.compare * (F.U / G.U) * (meanForm F.T F.Km p q / √F.U) := by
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
  obtain ⟨m, κ₀, hE, hS, hM⟩ := hex F hF
  obtain ⟨-, h2, h3⟩ := hcm n S _ K F.U hK.le hF.one_le hE hS F.T F.Km hM
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith only [hK]
  have hU : 0 ≤ F.U := zero_le_one.trans hF.one_le
  have hMq : ∀ a : Vec d, a ⬝ᵥ (F.M *ᵥ a) = √F.U * a ⬝ᵥ F.T *ᵥ a := fun a => by
    rw [Level.M, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hk1 : (2 * K) ^ cm ≤ (2 * K) ^ max cm 0 :=
    Real.rpow_le_rpow_of_exponent_le h2K (le_max_left _ _)
  refine ⟨fun a => ?_, fun G hG hred p q => ?_⟩
  · obtain ⟨b1, b2, b3⟩ := h2 a
    have h0 : 0 ≤ √F.U * a ⬝ᵥ F.T *ᵥ a :=
      le_trans (mul_nonneg (Real.rpow_nonneg (by linarith) _) (vecNormSq_nonneg a)) b1
    rw [hMq]
    refine ⟨le_trans (mul_le_mul_of_nonneg_right ?_ (vecNormSq_nonneg a)) b1,
      b2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk1 hU)
        (vecNormSq_nonneg a)), b3.trans (mul_le_mul_of_nonneg_right hk1 h0)⟩
    exact Real.rpow_le_rpow_of_exponent_le h2K (neg_le_neg (le_max_left _ _))
  · obtain ⟨m₂, κ₂, hE₂, hS₂, hM₂⟩ := hex G hG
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
    exact ((h3 (G.walkEnv V m₂ κ₂) G.U 𝔟.compare hG.one_le hred.le h𝔟 hE₂ rfl hS₂ hprice
      G.T G.Km hM₂).1 p q).2

/-- The comparison of the forms along a chain of depth `N`. -/
theorem chain_form_le {S : Type*} [MeasurableSpace S] {V : CellEnv d S} {P c : ℝ} (hP : 0 ≤ P)
    (hstep : ∀ F G : Level d n S, IsLevel V c F → IsLevel V c G → IsReduction V P G F →
      ∀ p q : Vec d, meanForm G.T G.Km p q / √G.U ≤
        P * (F.U / G.U) * (meanForm F.T F.Km p q / √F.U)) :
    ∀ (N : ℕ) (F G : Level d n S), IsLevel V c F → IsChainBelow V P c N F G →
      IsLevel V c G ∧ G.U ≤ F.U ∧ ∀ p q : Vec d,
        meanForm G.T G.Km p q / √G.U ≤ P ^ N * (F.U / G.U) * (meanForm F.T F.Km p q / √F.U) := by
  intro N
  induction N with
  | zero =>
    intro F G hF h
    have h' : G = F := h
    subst h'
    refine ⟨hF, le_rfl, fun p q => ?_⟩
    rw [pow_zero, one_mul, div_self (zero_lt_one.trans_le hF.one_le).ne', one_mul]
  | succ N ih =>
    rintro F G hF ⟨F', hF', hred, hchain⟩
    obtain ⟨hG, hle, h2⟩ := ih F' G hF' hchain
    refine ⟨hG, hle.trans hred.le, fun p q => ?_⟩
    have hF0 : 0 < F.U := zero_lt_one.trans_le hF.one_le
    have hF'0 : 0 < F'.U := zero_lt_one.trans_le hF'.one_le
    have hG0 : 0 < G.U := zero_lt_one.trans_le hG.one_le
    refine (h2 p q).trans ?_
    refine (mul_le_mul_of_nonneg_left (hstep F F' hF hF' hred p q)
      (mul_nonneg (pow_nonneg hP _) (div_nonneg hF'0.le hG0.le))).trans_eq ?_
    rw [pow_succ]
    field_simp

/-! ## The root `A_U` -/

section Root

variable {S : Type*} [MeasurableSpace S] {V : CellEnv d S} {c : ℝ} {F : Level d n S}

theorem posDef_M (hF : IsLevel V c F) : F.M.PosDef :=
  hF.isMeanMatrix.posDef.smul (Real.sqrt_pos.2 (zero_lt_one.trans_le hF.one_le))

omit [MeasurableSpace S] in
theorem transpose_A (F : Level d n S) : F.Aᵀ = F.A := psdSqrt_transpose _

theorem isUnit_det_A (hF : IsLevel V c F) : IsUnit F.A.det :=
  CompactK1.isUnit_det_psdSqrt (posDef_M hF)

theorem posDef_A (hF : IsLevel V c F) : F.A.PosDef := by
  refine (psdSqrt_posSemidef F.M).posDef_iff_isUnit.2 ?_
  exact (isUnit_iff_isUnit_det _).2 (isUnit_det_A hF)

theorem elen_A_sq (hF : IsLevel V c F) (a : Vec d) : elen (F.A *ᵥ a) ^ 2 = a ⬝ᵥ (F.M *ᵥ a) := by
  rw [elen_sq]
  exact CompactK1.vecNormSq_psdSqrt (posDef_M hF).posSemidef a

/-- The bounds of `A_U` and `K_U` in lengths, with `k = (2K)^{κ/2}`. -/
structure IsFrameBound (F : Level d n S) (k : ℝ) : Prop where
  one_le : 1 ≤ k
  inv : ∀ u : Vec d, elen (F.A⁻¹ *ᵥ u) ≤ k * elen u
  skew : ∀ a : Vec d, elen (F.Km *ᵥ a) ≤ k * elen (F.A *ᵥ a)

theorem isFrameBound (hF : IsLevel V c F) {Λ κ : ℝ} (hΛ : 1 ≤ Λ) (hκ : 0 ≤ κ)
    (h : ∀ a : Vec d, Λ ^ (-κ) * vecNormSq a ≤ a ⬝ᵥ (F.M *ᵥ a) ∧
      a ⬝ᵥ (F.M *ᵥ a) ≤ Λ ^ κ * F.U * vecNormSq a ∧
      vecNormSq (F.Km *ᵥ a) ≤ Λ ^ κ * (a ⬝ᵥ (F.M *ᵥ a))) :
    IsFrameBound F (Λ ^ (κ / 2)) := by
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  have hk1 : 1 ≤ Λ ^ (κ / 2) := Real.one_le_rpow hΛ (by positivity)
  have hk0 : 0 ≤ Λ ^ (κ / 2) := zero_le_one.trans hk1
  have hk2 : (Λ ^ (κ / 2)) ^ 2 = Λ ^ κ := by
    rw [← Real.rpow_natCast (Λ ^ (κ / 2)) 2, ← Real.rpow_mul hΛ0.le]
    congr 1
    push_cast
    ring
  refine ⟨hk1, fun u => ?_, fun a => ?_⟩
  · set w := F.A⁻¹ *ᵥ u with hw
    have hu : F.A *ᵥ w = u := by
      rw [hw, mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_A hF), one_mulVec]
    have h1 := (h w).1
    rw [← elen_A_sq hF, hu, ← elen_sq, Real.rpow_neg hΛ0.le,
      inv_mul_le_iff₀ (Real.rpow_pos_of_pos hΛ0 _), ← hk2, ← mul_pow] at h1
    exact (pow_le_pow_iff_left₀ (elen_nonneg _) (mul_nonneg hk0 (elen_nonneg _))
      two_ne_zero).1 h1
  · have h1 := (h a).2.2
    rw [← elen_A_sq hF, ← elen_sq, ← hk2, ← mul_pow] at h1
    exact (pow_le_pow_iff_left₀ (elen_nonneg _) (mul_nonneg hk0 (elen_nonneg _))
      two_ne_zero).1 h1

/-- The eigenvalues of `A_U` are at least `k⁻¹`. -/
theorem one_le_mul_eigenvalue (hF : IsLevel V c F) {k : ℝ} (hk : IsFrameBound F k) {O : Mat d}
    {a : Fin d → ℝ} (hE : IsEigenbasis F.A O a) (i : Fin d) : 0 < a i ∧ 1 ≤ k * a i := by
  set o : Vec d := O *ᵥ Pi.single i 1 with ho
  have hOo : Oᵀ *ᵥ o = Pi.single i 1 := by rw [ho, mulVec_mulVec, hE.1, one_mulVec]
  have hAo : F.A *ᵥ o = a i • o := by
    have h1 : F.A *ᵥ o = O *ᵥ (diagonal a *ᵥ (Oᵀ *ᵥ o)) := by
      have h2 : F.A *ᵥ o = (O * diagonal a * Oᵀ) *ᵥ o := by rw [← hE.2]
      rw [h2, ← mulVec_mulVec, ← mulVec_mulVec]
    rw [h1, hOo, diagonal_mulVec_single, mul_one, ho, ← mulVec_smul, ← Pi.single_smul,
      smul_eq_mul, mul_one]
  have hsingle : elen (Pi.single i 1 : Vec d) = 1 := by
    have h2 : elen (Pi.single i 1 : Vec d) ^ 2 = 1 := by
      rw [elen_sq, vecNormSq, vecDot_eq_dotProduct, single_dotProduct, Pi.single_eq_same,
        one_mul]
    exact (pow_left_inj₀ (elen_nonneg _) zero_le_one two_ne_zero).1 (by rw [h2, one_pow])
  have hone : elen o = 1 := by rw [ho, elen_orthogonal_mulVec hE.1, hsingle]
  have ha0 : 0 ≤ a i := by
    have h1 := (psdSqrt_posSemidef F.M).dotProduct_mulVec_nonneg o
    rw [star_trivial, show psdSqrt F.M = F.A from rfl, hAo, dotProduct_smul, smul_eq_mul] at h1
    have h2 : o ⬝ᵥ o = 1 := by
      rw [← vecDot_eq_dotProduct, ← vecNormSq, ← elen_sq, hone, one_pow]
    rwa [h2, mul_one] at h1
  have h1 := hk.inv (F.A *ᵥ o)
  rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_det_A hF), one_mulVec, hone, hAo, elen_smul,
    hone, mul_one, abs_of_nonneg ha0] at h1
  refine ⟨ha0.lt_of_ne' fun h => ?_, h1⟩
  rw [h, mul_zero] at h1
  exact absurd h1 (by norm_num)

end Root

end HDHC.K11
