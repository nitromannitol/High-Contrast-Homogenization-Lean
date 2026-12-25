module

public import HDHC.Statements.Compact.ShapeAxioms
public import HDHC.Statements.Walk.LimitVoltage
import HDHC.Proofs.Compact.ChainExistence.NetworkEnvironment
import HDHC.Proofs.Compact.ShapeAxioms.Forms
import HDHC.Proofs.ThreeStart.Voltage
import HDHC.Proofs.Walk.Closing
import HDHC.Proofs.Walk.EnvironmentTranspose

/-!
# The shape axioms

Target `ShapeAxioms.Stmt`.

The bounds of (6.22) and the comparison of `M_Z` with `M_U` are `MeanComparison.proof`; the
solutions that it asks for come from `LimitVoltage.Stmt`. With the exponent `κ(c)` of (6.22), made
nondecreasing in `c`, the threshold is `E₀(e, c) = κ(c) + 10 d`, and along a chain of depth `N` the
constant is `C = κ(c) + 𝔟.compare N`.
-/

public section

open Matrix MeasureTheory

namespace HDHC

namespace CompactK1

variable {d n : ℕ}

/-- The class `𝔑(U; c)` increases with `c`. -/
theorem isLevel_mono {S : Type*} [MeasurableSpace S] {𝔟 : CompactBase} {K c c' : ℝ}
    {V : CellEnv d S} {F : Level d n S} (hV : IsCellEnv 𝔟 K V) (hF : IsLevel V c F) (hc : 1 ≤ c)
    (hcc : c ≤ c') : IsLevel V c' F := by
  refine ⟨hF.one_le, hF.measurable_net, ?_, hF.rate_bounded, hF.isMeanMatrix⟩
  filter_upwards [hF.inClass, hV.one_le_weight] with x h1 h2 z
  have hc0 : (0 : ℝ) ≤ c := zero_le_one.trans hc
  refine inClass_mono (Real.sqrt_pos.2 (zero_lt_one.trans_le hF.one_le)) ?_
    (mul_rpow_self_mono hc0 hcc (h2 z)) (h1 z)
  exact mul_pos (zero_lt_one.trans_le hc) (Real.rpow_pos_of_pos (zero_lt_one.trans_le (h2 z)) _)

theorem posDef_M {S : Type*} [MeasurableSpace S] {V : CellEnv d S} {c : ℝ} {F : Level d n S}
    (hF : IsLevel V c F) : F.M.PosDef :=
  hF.isMeanMatrix.posDef.smul (Real.sqrt_pos.2 (zero_lt_one.trans_le hF.one_le))

theorem form_M {S : Type*} (F : Level d n S) (a : Vec d) :
    a ⬝ᵥ (F.M *ᵥ a) = √F.U * (a ⬝ᵥ (F.T *ᵥ a)) := by
  rw [Level.M, smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- (6.22) for one level of the class `c`, and the comparison of `M_Z` with `M_U` for one
reduction. -/
private theorem exists_form_bounds (hlim : LimitVoltage.Stmt)
    (d : ℕ) (𝔟 : CompactBase) (hd : 3 ≤ d) (h𝔟 : 1 ≤ 𝔟.compare) (c : ℝ) (hc : 1 ≤ c) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S]
      (V : CellEnv d S) (K : ℝ), 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
      (∀ a : Vec d, (2 * K) ^ (-κ) * vecNormSq a ≤ a ⬝ᵥ (F.M *ᵥ a) ∧
        a ⬝ᵥ (F.M *ᵥ a) ≤ (2 * K) ^ κ * F.U * vecNormSq a) ∧
      ∀ G : Level d n S, IsLevel V c G → IsReduction V 𝔟.compare G F → ∀ a : Vec d,
        a ⬝ᵥ (G.M *ᵥ a) ≤ 𝔟.compare * (a ⬝ᵥ (F.M *ᵥ a)) ∧
        a ⬝ᵥ (F.M *ᵥ a) ≤ 𝔟.compare * (F.U / G.U) * (a ⬝ᵥ (G.M *ᵥ a)) := by
  obtain ⟨s, henv⟩ := exists_environment d 𝔟 c (by omega) hc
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
      isMeanMatrix_of_mass (E := F.bareEnv V) hF.isMeanMatrix m κ₀⟩
  obtain ⟨m, κ₀, hE, hS, hM⟩ := hex F hF
  obtain ⟨-, h2, h3⟩ := hcm n S _ K F.U hK.le hF.one_le hE hS F.T F.Km hM
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith only [hK]
  have hU : 0 ≤ F.U := zero_le_one.trans hF.one_le
  refine ⟨fun a => ?_, fun G hG hred a => ?_⟩
  · rw [form_M]
    refine ⟨le_trans (mul_le_mul_of_nonneg_right ?_ (vecNormSq_nonneg' a)) (h2 a).1,
      (h2 a).2.1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ?_ hU) (vecNormSq_nonneg' a))⟩
    · exact Real.rpow_le_rpow_of_exponent_le h2K (neg_le_neg (le_max_left _ _))
    · exact Real.rpow_le_rpow_of_exponent_le h2K (le_max_left _ _)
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
    have h4 := (h3 (G.walkEnv V m₂ κ₂) G.U 𝔟.compare hG.one_le hred.le h𝔟 hE₂ rfl hS₂ hprice
      G.T G.Km hM₂).2 a
    rw [form_M, form_M]
    exact h4

/-- The comparisons along a chain of depth `N`. -/
private theorem chain_form_bounds {S : Type*} [MeasurableSpace S] {V : CellEnv d S} {P c : ℝ}
    (hP : 0 ≤ P)
    (hstep : ∀ F G : Level d n S, IsLevel V c F → IsLevel V c G → IsReduction V P G F →
      ∀ a : Vec d, a ⬝ᵥ (G.M *ᵥ a) ≤ P * (a ⬝ᵥ (F.M *ᵥ a)) ∧
        a ⬝ᵥ (F.M *ᵥ a) ≤ P * (F.U / G.U) * (a ⬝ᵥ (G.M *ᵥ a))) :
    ∀ (N : ℕ) (F G : Level d n S), IsLevel V c F → IsChainBelow V P c N F G →
      IsLevel V c G ∧ G.U ≤ F.U ∧ ∀ a : Vec d,
        a ⬝ᵥ (G.M *ᵥ a) ≤ P ^ N * (a ⬝ᵥ (F.M *ᵥ a)) ∧
        a ⬝ᵥ (F.M *ᵥ a) ≤ P ^ N * (F.U / G.U) * (a ⬝ᵥ (G.M *ᵥ a)) := by
  intro N
  induction N with
  | zero =>
    intro F G hF h
    obtain rfl : G = F := h
    refine ⟨hF, le_rfl, fun a => ?_⟩
    rw [div_self (zero_lt_one.trans_le hF.one_le).ne']
    simp
  | succ N ih =>
    rintro F G hF ⟨F', hF', hred, hchain⟩
    obtain ⟨hG, hle, h⟩ := ih F' G hF' hchain
    refine ⟨hG, hle.trans hred.le, fun a => ?_⟩
    have h1 := hstep F F' hF hF' hred a
    have hF'0 : 0 < F'.U := zero_lt_one.trans_le hF'.one_le
    have hG0 : 0 < G.U := zero_lt_one.trans_le hG.one_le
    have hF0 : 0 ≤ F.U := zero_le_one.trans hF.one_le
    refine ⟨?_, ?_⟩
    · calc a ⬝ᵥ (G.M *ᵥ a) ≤ P ^ N * (a ⬝ᵥ (F'.M *ᵥ a)) := (h a).1
        _ ≤ P ^ N * (P * (a ⬝ᵥ (F.M *ᵥ a))) := mul_le_mul_of_nonneg_left h1.1 (pow_nonneg hP N)
        _ = P ^ (N + 1) * (a ⬝ᵥ (F.M *ᵥ a)) := by ring
    · calc a ⬝ᵥ (F.M *ᵥ a) ≤ P * (F.U / F'.U) * (a ⬝ᵥ (F'.M *ᵥ a)) := h1.2
        _ ≤ P * (F.U / F'.U) * (P ^ N * (F'.U / G.U) * (a ⬝ᵥ (G.M *ᵥ a))) :=
          mul_le_mul_of_nonneg_left (h a).2 (mul_nonneg hP (div_nonneg hF0 hF'0.le))
        _ = P ^ (N + 1) * (F.U / G.U) * (a ⬝ᵥ (G.M *ᵥ a)) := by
          rw [pow_succ]
          field_simp

/-- The bounds for `‖M_U‖` that follow from (6.22). -/
private theorem opNorm_M_bounds {S : Type*} [MeasurableSpace S] {V : CellEnv d S} {c κ K : ℝ}
    {F : Level d n S} (hd : 1 ≤ d) (hK : 1 < K) (hF : IsLevel V c F)
    (h : ∀ a : Vec d, (2 * K) ^ (-κ) * vecNormSq a ≤ a ⬝ᵥ (F.M *ᵥ a) ∧
      a ⬝ᵥ (F.M *ᵥ a) ≤ (2 * K) ^ κ * F.U * vecNormSq a) :
    (2 * K) ^ (-κ) ≤ opNorm F.M ∧ opNorm F.M ≤ (2 * K) ^ κ * F.U := by
  have hM := (posDef_M hF).posSemidef
  have h2K : (0 : ℝ) < 2 * K := by linarith only [hK]
  have hU : 0 ≤ F.U := zero_le_one.trans hF.one_le
  constructor
  · set e : Vec d := Pi.single ⟨0, hd⟩ 1 with he
    have hne : vecNormSq e = 1 := by
      rw [vecNormSq_eq_dotProduct', he, single_one_dotProduct, Pi.single_eq_same]
    have h1 := (opNorm_le_iff hM (opNorm_nonneg _)).1 le_rfl e
    rw [vecDot_eq_dotProduct, matVecMul_eq_mulVec, hne, mul_one] at h1
    have h2 := (h e).1
    rw [hne, mul_one] at h2
    exact h2.trans h1
  · refine (opNorm_le_iff hM (mul_nonneg (Real.rpow_nonneg h2K.le _) hU)).2 fun a => ?_
    rw [vecDot_eq_dotProduct, matVecMul_eq_mulVec]
    exact (h a).2

private theorem radius_eq {S : Type*} (F : Level d n S) (β e E K : ℝ) :
    F.radius β e E K = (2 * K) ^ E * F.U ^ (β + e) * opNorm F.M ^ (-e) := rfl

/-- Item 1 of C1a. -/
private theorem one_level_bounds {S : Type*} [MeasurableSpace S] {V : CellEnv d S}
    {c κ K β e E : ℝ} {F : Level d n S} (hd : 1 ≤ d) (hK : 1 < K) (hF : IsLevel V c F)
    (hκ : 0 ≤ κ) (hsh : IsShape β e) (hE : κ + 10 * d ≤ E)
    (h : ∀ a : Vec d, (2 * K) ^ (-κ) * vecNormSq a ≤ a ⬝ᵥ (F.M *ᵥ a) ∧
      a ⬝ᵥ (F.M *ᵥ a) ≤ (2 * K) ^ κ * F.U * vecNormSq a) :
    F.U ^ β ≤ F.radius β e E K ∧ HasRadiusGE (F.L β e E K) (10 * d * F.U ^ β) ∧
      F.U ^ (2 * β + 1 / 2) ≤ F.radius β e E K ^ 2 * √(opNorm F.M) := by
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith only [hK]
  have h2K0 : (0 : ℝ) < 2 * K := by linarith only [hK]
  have hU : 0 < F.U := zero_lt_one.trans_le hF.one_le
  obtain ⟨hlo, hup⟩ := opNorm_M_bounds hd hK hF h
  set m := opNorm F.M with hm
  have hm0 : 0 < m := (Real.rpow_pos_of_pos h2K0 _).trans_le hlo
  have he0 : 0 ≤ e := le_trans (by norm_num) hsh.quarter_le
  have hd0 : (0 : ℝ) ≤ 10 * d := by positivity
  have hmpow : ∀ t : ℝ, t ≤ 0 → (2 * K) ^ (κ * t) * F.U ^ t ≤ m ^ t := fun t ht => by
    rw [Real.rpow_mul h2K0.le, ← Real.mul_rpow (Real.rpow_nonneg h2K0.le _) hU.le]
    exact Real.rpow_le_rpow_of_nonpos hm0 hup ht
  have hrad : (2 * K) ^ (E - κ * e) * F.U ^ β ≤ F.radius β e E K := by
    have h1 := hmpow (-e) (neg_nonpos.2 he0)
    rw [radius_eq, ← hm]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1
      (mul_nonneg (Real.rpow_nonneg h2K0.le E) (Real.rpow_nonneg hU.le (β + e))))
    rw [show E - κ * e = E + κ * -e by ring, Real.rpow_add h2K0,
      show F.U ^ β = F.U ^ (β + e) * F.U ^ (-e) by
        rw [← Real.rpow_add hU]; congr 1; ring]
    ring
  have hr0 : 0 ≤ F.radius β e E K :=
    le_trans (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hU.le _)) hrad
  have hκe : κ * e ≤ κ / 2 := by
    have := mul_le_mul_of_nonneg_left hsh.le_half hκ
    linarith only [this]
  have hEκ : 0 ≤ E - κ * e := by linarith only [hE, hκe, hκ, hd0]
  refine ⟨le_trans (le_mul_of_one_le_left (Real.rpow_nonneg hU.le _)
    (Real.one_le_rpow h2K hEκ)) hrad, fun w => ?_, ?_⟩
  · have hLw : vecNormSq (F.L β e E K *ᵥ w) = F.radius β e E K ^ 2 * (w ⬝ᵥ (F.M *ᵥ w)) := by
      rw [Level.L, smul_mulVec, vecNormSq_smul, Level.A, vecNormSq_psdSqrt (posDef_M hF).posSemidef]
    have h10 : 10 * (d : ℝ) ≤ (2 * K) ^ (10 * d : ℝ) := by
      have h1 : 10 * d ≤ 2 ^ (10 * d) := (Nat.lt_two_pow_self).le
      have h2 : ((10 * d : ℕ) : ℝ) ≤ (2 : ℝ) ^ (10 * d) := by exact_mod_cast h1
      rw [show (10 * d : ℝ) = ((10 * d : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      exact h2.trans (pow_le_pow_left₀ zero_le_two (by linarith only [hK]) _)
    have hkey : 10 * d * F.U ^ β ≤ F.radius β e E K * (2 * K) ^ (-κ / 2) := by
      calc 10 * d * F.U ^ β ≤ (2 * K) ^ (E - κ * e + -κ / 2) * F.U ^ β := by
            refine mul_le_mul_of_nonneg_right (h10.trans ?_) (Real.rpow_nonneg hU.le _)
            exact Real.rpow_le_rpow_of_exponent_le h2K (by linarith only [hE, hκe])
        _ = (2 * K) ^ (E - κ * e) * F.U ^ β * (2 * K) ^ (-κ / 2) := by
            rw [Real.rpow_add h2K0]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hrad (Real.rpow_nonneg h2K0.le _)
    have hsq : (10 * d * F.U ^ β) ^ 2 ≤ F.radius β e E K ^ 2 * (2 * K) ^ (-κ) := by
      refine (pow_le_pow_left₀ (mul_nonneg hd0 (Real.rpow_nonneg hU.le _)) hkey 2).trans_eq ?_
      rw [mul_pow, ← Real.rpow_mul_natCast h2K0.le]
      congr 2
      push_cast; ring
    rw [hLw]
    calc (10 * d * F.U ^ β) ^ 2 * vecNormSq w
        ≤ F.radius β e E K ^ 2 * (2 * K) ^ (-κ) * vecNormSq w :=
          mul_le_mul_of_nonneg_right hsq (vecNormSq_nonneg' w)
      _ = F.radius β e E K ^ 2 * ((2 * K) ^ (-κ) * vecNormSq w) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h w).1 (sq_nonneg _)
  · have h1 := hmpow (1 / 2 - 2 * e) (by linarith only [hsh.quarter_le])
    have hsq : F.radius β e E K ^ 2 * √m =
        (2 * K) ^ (2 * E) * F.U ^ (2 * β + 2 * e) * m ^ (1 / 2 - 2 * e) := by
      rw [radius_eq, ← hm, Real.sqrt_eq_rpow, mul_pow, mul_pow,
        ← Real.rpow_mul_natCast h2K0.le, ← Real.rpow_mul_natCast hU.le,
        ← Real.rpow_mul_natCast hm0.le, mul_assoc, ← Real.rpow_add hm0,
        show E * ((2 : ℕ) : ℝ) = 2 * E by push_cast; ring,
        show (β + e) * ((2 : ℕ) : ℝ) = 2 * β + 2 * e by push_cast; ring,
        show -e * ((2 : ℕ) : ℝ) + 1 / 2 = 1 / 2 - 2 * e by push_cast; ring]
    have hexp : 0 ≤ 2 * E + κ * (1 / 2 - 2 * e) := by
      have := mul_le_mul_of_nonneg_left
        (show (-(1 / 2) : ℝ) ≤ 1 / 2 - 2 * e by linarith only [hsh.le_half]) hκ
      linarith only [this, hE, hκ, hd0]
    rw [hsq]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1
      (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hU.le _)))
    refine le_trans (le_mul_of_one_le_left (Real.rpow_nonneg hU.le _)
      (Real.one_le_rpow h2K hexp)) (le_of_eq ?_)
    rw [Real.rpow_add h2K0,
      show F.U ^ (2 * β + 1 / 2) = F.U ^ (2 * β + 2 * e) * F.U ^ (1 / 2 - 2 * e) by
        rw [← Real.rpow_add hU]; congr 1; ring]
    ring

/-- Items 2-4 of C1a, from the comparison of `M_Z` with `M_U` with the factor `Q`. -/
private theorem two_level_bounds {S : Type*} [MeasurableSpace S] {V : CellEnv d S}
    {c κ K β e E C Q : ℝ} {F G : Level d n S} (hd : 1 ≤ d) (hK : 1 < K) (hF : IsLevel V c F)
    (hG : IsLevel V c G) (hGF : G.U ≤ F.U) (hκ : 0 ≤ κ) (hsh : IsShape β e)
    (hQ : 1 ≤ Q) (hQC : Q ≤ (2 * K) ^ C) (hκC : κ ≤ C)
    (hbF : ∀ a : Vec d, (2 * K) ^ (-κ) * vecNormSq a ≤ a ⬝ᵥ (F.M *ᵥ a) ∧
      a ⬝ᵥ (F.M *ᵥ a) ≤ (2 * K) ^ κ * F.U * vecNormSq a)
    (hbG : ∀ a : Vec d, (2 * K) ^ (-κ) * vecNormSq a ≤ a ⬝ᵥ (G.M *ᵥ a) ∧
      a ⬝ᵥ (G.M *ᵥ a) ≤ (2 * K) ^ κ * G.U * vecNormSq a)
    (hcmp : ∀ a : Vec d, a ⬝ᵥ (G.M *ᵥ a) ≤ Q * (a ⬝ᵥ (F.M *ᵥ a)) ∧
      a ⬝ᵥ (F.M *ᵥ a) ≤ Q * (F.U / G.U) * (a ⬝ᵥ (G.M *ᵥ a))) :
    (2 * K) ^ (-C) * (G.U / F.U) ^ (β + e) ≤ G.radius β e E K / F.radius β e E K ∧
      G.radius β e E K / F.radius β e E K ≤ (2 * K) ^ C * (G.U / F.U) ^ β ∧
      opNorm (F.A⁻¹ * G.A) ≤ (2 * K) ^ C ∧
      opNorm ((F.L β e E K)⁻¹ * G.L β e E K) ≤
        (2 * K) ^ C * (G.radius β e E K / F.radius β e E K) ∧
      opNorm (G.A⁻¹ * F.A) ≤ (2 * K) ^ C * √(F.U / G.U) ∧
      opNorm (F.L β e E K) ≤ (2 * K) ^ (C + E) * F.U ^ (β + 1 / 2) := by
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith only [hK]
  have h2K0 : (0 : ℝ) < 2 * K := by linarith only [hK]
  have hU : 0 < F.U := zero_lt_one.trans_le hF.one_le
  have hW : 0 < G.U := zero_lt_one.trans_le hG.one_le
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ
  have he0 : 0 ≤ e := le_trans (by norm_num) hsh.quarter_le
  have he1 : e ≤ 1 := hsh.le_half.trans (by norm_num)
  have hMF := posDef_M hF
  have hMG := posDef_M hG
  obtain ⟨hloF, hupF⟩ := opNorm_M_bounds hd hK hF hbF
  obtain ⟨hloG, -⟩ := opNorm_M_bounds hd hK hG hbG
  set mF := opNorm F.M with hmF
  set mG := opNorm G.M with hmG
  have hmF0 : 0 < mF := (Real.rpow_pos_of_pos h2K0 _).trans_le hloF
  have hmG0 : 0 < mG := (Real.rpow_pos_of_pos h2K0 _).trans_le hloG
  set ρ : ℝ := G.U / F.U with hρ
  have hρ0 : 0 < ρ := div_pos hW hU
  have hFG : F.U / G.U = ρ⁻¹ := by rw [hρ, inv_div]
  have hFG1 : 1 ≤ F.U / G.U := (one_le_div hW).2 hGF
  -- the norms of the two matrices
  have hform : ∀ (M : Mat d), M.PosSemidef → ∀ a : Vec d, a ⬝ᵥ (M *ᵥ a) ≤ opNorm M * vecNormSq a :=
    fun M hM a => by
      have h := (opNorm_le_iff hM (opNorm_nonneg M)).1 le_rfl a
      rwa [vecDot_eq_dotProduct, matVecMul_eq_mulVec] at h
  have hGF' : mG ≤ Q * mF := by
    refine (opNorm_le_iff hMG.posSemidef (mul_nonneg hQ0.le hmF0.le)).2 fun a => ?_
    rw [vecDot_eq_dotProduct, matVecMul_eq_mulVec, mul_assoc]
    exact (hcmp a).1.trans (mul_le_mul_of_nonneg_left (hform _ hMF.posSemidef a) hQ0.le)
  have hFG' : mF ≤ Q * (F.U / G.U) * mG := by
    have hc : 0 ≤ Q * (F.U / G.U) := mul_nonneg hQ0.le (zero_le_one.trans hFG1)
    refine (opNorm_le_iff hMF.posSemidef (mul_nonneg hc hmG0.le)).2 fun a => ?_
    rw [vecDot_eq_dotProduct, matVecMul_eq_mulVec, mul_assoc]
    exact (hcmp a).2.trans (mul_le_mul_of_nonneg_left (hform _ hMG.posSemidef a) hc)
  set q : ℝ := mF / mG with hq
  have hq0 : 0 < q := div_pos hmF0 hmG0
  have hqlo : Q⁻¹ ≤ q := by
    rw [hq, le_div_iff₀ hmG0, inv_mul_le_iff₀ hQ0]
    exact hGF'
  have hqup : q ≤ Q * ρ⁻¹ := by
    rw [hq, div_le_iff₀ hmG0, ← hFG]
    exact hFG'
  have hrF : 0 < F.radius β e E K := by
    rw [radius_eq]
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos h2K0 _) (Real.rpow_pos_of_pos hU _))
      (Real.rpow_pos_of_pos hmF0 _)
  have hrG : 0 < G.radius β e E K := by
    rw [radius_eq]
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos h2K0 _) (Real.rpow_pos_of_pos hW _))
      (Real.rpow_pos_of_pos hmG0 _)
  have hratio : G.radius β e E K / F.radius β e E K = ρ ^ (β + e) * q ^ e := by
    have h1 : (2 * K) ^ E ≠ 0 := (Real.rpow_pos_of_pos h2K0 _).ne'
    have h2 : F.U ^ (β + e) ≠ 0 := (Real.rpow_pos_of_pos hU _).ne'
    have h3 : mF ^ e ≠ 0 := (Real.rpow_pos_of_pos hmF0 _).ne'
    have h4 : mG ^ e ≠ 0 := (Real.rpow_pos_of_pos hmG0 _).ne'
    rw [radius_eq, radius_eq, ← hmF, ← hmG, hρ, hq, Real.div_rpow hW.le hU.le,
      Real.div_rpow hmF0.le hmG0.le, Real.rpow_neg hmF0.le, Real.rpow_neg hmG0.le]
    field_simp
  have hQe : Q ^ e ≤ Q := by
    conv_rhs => rw [← Real.rpow_one Q]
    exact Real.rpow_le_rpow_of_exponent_le hQ he1
  have hC1 : (1 : ℝ) ≤ (2 * K) ^ C := hQ.trans hQC
  have hAA : opNorm (F.A⁻¹ * G.A) ≤ (2 * K) ^ C := by
    refine (opNorm_inv_psdSqrt_mul hMF hMG hQ0.le fun w => (hcmp w).1).trans (le_trans ?_ hQC)
    rw [Real.sqrt_le_left hQ0.le]
    exact le_self_pow₀ hQ two_ne_zero
  refine ⟨?_, ?_, hAA, ?_, ?_, ?_⟩
  · rw [hratio, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hρ0.le _)
    rw [Real.rpow_neg h2K0.le]
    calc ((2 * K) ^ C)⁻¹ ≤ (Q ^ e)⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hQ0 _) (hQe.trans hQC)
      _ = Q⁻¹ ^ e := (Real.inv_rpow hQ0.le _).symm
      _ ≤ q ^ e := Real.rpow_le_rpow (inv_nonneg.2 hQ0.le) hqlo he0
  · rw [hratio]
    calc ρ ^ (β + e) * q ^ e ≤ ρ ^ (β + e) * (Q * ρ⁻¹) ^ e :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hq0.le hqup he0) (Real.rpow_nonneg hρ0.le _)
      _ = Q ^ e * ρ ^ β := by
          rw [Real.mul_rpow hQ0.le (inv_nonneg.2 hρ0.le), Real.inv_rpow hρ0.le,
            Real.rpow_add hρ0]
          have : ρ ^ e ≠ 0 := (Real.rpow_pos_of_pos hρ0 _).ne'
          field_simp
      _ ≤ (2 * K) ^ C * ρ ^ β :=
          mul_le_mul_of_nonneg_right (hQe.trans hQC) (Real.rpow_nonneg hρ0.le _)
  · have hL : (F.L β e E K)⁻¹ * G.L β e E K =
        (G.radius β e E K / F.radius β e E K) • (F.A⁻¹ * G.A) := by
      have hA : IsUnit F.A.det := isUnit_det_psdSqrt hMF
      have hinv : (F.L β e E K)⁻¹ = (F.radius β e E K)⁻¹ • F.A⁻¹ := by
        refine inv_eq_right_inv ?_
        rw [Level.L, smul_mul_smul_comm, mul_inv_cancel₀ hrF.ne', mul_nonsing_inv _ hA, one_smul]
      rw [hinv, Level.L, smul_mul_smul_comm, div_eq_inv_mul]
    have hr : 0 ≤ G.radius β e E K / F.radius β e E K := (div_pos hrG hrF).le
    rw [hL, opNorm_smul_of_nonneg hr, mul_comm ((2 * K) ^ C)]
    exact mul_le_mul_of_nonneg_left hAA hr
  · have ht : 0 ≤ Q * (F.U / G.U) := mul_nonneg hQ0.le (zero_le_one.trans hFG1)
    refine (opNorm_inv_psdSqrt_mul hMG hMF ht fun w => (hcmp w).2).trans ?_
    rw [Real.sqrt_mul hQ0.le]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hQC) (Real.sqrt_nonneg _)
    rw [Real.sqrt_le_left hQ0.le]
    exact le_self_pow₀ hQ two_ne_zero
  · have hA : opNorm F.A ≤ √mF := by
      refine opNorm_le_of_sq (Real.sqrt_nonneg _) fun w => ?_
      rw [Real.sq_sqrt hmF0.le, Level.A, vecNormSq_psdSqrt hMF.posSemidef]
      exact hform _ hMF.posSemidef w
    have hpow : mF ^ (1 / 2 - e) ≤ (2 * K) ^ (κ * (1 / 2 - e)) * F.U ^ (1 / 2 - e) := by
      rw [Real.rpow_mul h2K0.le, ← Real.mul_rpow (Real.rpow_nonneg h2K0.le _) hU.le]
      exact Real.rpow_le_rpow hmF0.le hupF (by linarith only [hsh.le_half])
    have hκe : κ * (1 / 2 - e) ≤ C := by
      have := mul_le_mul_of_nonneg_left
        (show 1 / 2 - e ≤ 1 by linarith only [hsh.quarter_le]) hκ
      linarith only [this, hκC]
    have hrm : F.radius β e E K * √mF =
        (2 * K) ^ E * F.U ^ (β + e) * mF ^ (1 / 2 - e) := by
      rw [radius_eq, ← hmF, Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hmF0]
      congr 2; ring
    rw [Level.L, opNorm_smul_of_nonneg hrF.le]
    calc F.radius β e E K * opNorm F.A ≤ F.radius β e E K * √mF :=
          mul_le_mul_of_nonneg_left hA hrF.le
      _ = (2 * K) ^ E * F.U ^ (β + e) * mF ^ (1 / 2 - e) := hrm
      _ ≤ (2 * K) ^ E * F.U ^ (β + e) * ((2 * K) ^ C * F.U ^ (1 / 2 - e)) := by
          refine mul_le_mul_of_nonneg_left (hpow.trans (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le h2K hκe) (Real.rpow_nonneg hU.le _))) ?_
          exact mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hU.le _)
      _ = (2 * K) ^ (C + E) * F.U ^ (β + 1 / 2) := by
          rw [Real.rpow_add h2K0 C E,
            show F.U ^ (β + 1 / 2) = F.U ^ (β + e) * F.U ^ (1 / 2 - e) by
              rw [← Real.rpow_add hU]; congr 1; ring]
          ring

end CompactK1

open CompactK1 in
/-- C1a, the shape axioms, from the limit voltage. -/
theorem ShapeAxioms.proof_of (hlim : LimitVoltage.Stmt) : ShapeAxioms.Stmt := by
  intro d 𝔟 hd h2000
  have hP1 : (1 : ℝ) ≤ 𝔟.compare := le_trans (by norm_num) h2000
  have hP0 : (0 : ℝ) ≤ 𝔟.compare := zero_le_one.trans hP1
  have hj : ∀ j : ℕ, (1 : ℝ) ≤ max (j : ℝ) 1 := fun j => le_max_right _ _
  choose κf hκf hb using fun j : ℕ =>
    exists_form_bounds hlim d 𝔟 hd hP1 (max (j : ℝ) 1) (hj j)
  set κ : ℝ → ℝ := fun c => ∑ j ∈ Finset.range (⌈c⌉₊ + 1), κf j with hκ
  have hκ0 : ∀ c, 0 ≤ κ c := fun c => Finset.sum_nonneg fun j _ => hκf j
  have hbounds : ∀ (c : ℝ), 1 ≤ c → ∀ (n : ℕ) (S : Type) [MeasurableSpace S]
      [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ), 1 < K → IsCellEnv 𝔟 K V →
      (∀ F : Level d n S, IsLevel V c F → ∀ a : Vec d,
        (2 * K) ^ (-κ c) * vecNormSq a ≤ a ⬝ᵥ (F.M *ᵥ a) ∧
        a ⬝ᵥ (F.M *ᵥ a) ≤ (2 * K) ^ (κ c) * F.U * vecNormSq a) ∧
      ∀ F G : Level d n S, IsLevel V c F → IsLevel V c G → IsReduction V 𝔟.compare G F →
        ∀ a : Vec d, a ⬝ᵥ (G.M *ᵥ a) ≤ 𝔟.compare * (a ⬝ᵥ (F.M *ᵥ a)) ∧
          a ⬝ᵥ (F.M *ᵥ a) ≤ 𝔟.compare * (F.U / G.U) * (a ⬝ᵥ (G.M *ᵥ a)) := by
    intro c hc n S _ _ V K hK hV
    set j := ⌈c⌉₊ with hjdef
    have hcj : c ≤ max (j : ℝ) 1 := (Nat.le_ceil c).trans (le_max_left _ _)
    have hjκ : κf j ≤ κ c := Finset.single_le_sum (fun i _ => hκf i)
      (Finset.mem_range.2 (Nat.lt_succ_self _))
    have hmono : ∀ F : Level d n S, IsLevel V c F → IsLevel V (max (j : ℝ) 1) F :=
      fun F hF => isLevel_mono hV hF hc hcj
    refine ⟨fun F hF a => ?_, fun F G hF hG hred => ?_⟩
    · have h := ((hb j n S V K hK hV F (hmono F hF)).1 a)
      have h2K : (1 : ℝ) ≤ 2 * K := by linarith only [hK]
      have hU : 0 ≤ F.U := zero_le_one.trans hF.one_le
      exact ⟨le_trans (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le h2K (neg_le_neg hjκ)) (vecNormSq_nonneg' a)) h.1,
        h.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le h2K hjκ) hU) (vecNormSq_nonneg' a))⟩
    · exact (hb j n S V K hK hV F (hmono F hF)).2 G (hmono G hG) hred
  refine ⟨fun _ c => κ c + 10 * d, fun _ c => add_nonneg (hκ0 c) (by positivity),
    fun _ c c' _ hcc => ?_, ?_, ?_⟩
  · refine add_le_add ?_ le_rfl
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.succ_le_succ (Nat.ceil_mono hcc))) fun j _ _ => hκf j
  · intro β e c E hsh hc hE n S _ _ V K _ hK hV F hF
    exact one_level_bounds (by omega) hK hF (hκ0 c) hsh hE
      ((hbounds c hc n S V K hK hV).1 F hF)
  · intro e c N _ _ hc
    refine ⟨κ c + 𝔟.compare * N, add_nonneg (hκ0 c) (mul_nonneg hP0 (Nat.cast_nonneg N)), ?_⟩
    intro β E hsh _ n S _ _ V K _ hK hV F G hF hchain
    obtain ⟨h1, h2⟩ := hbounds c hc n S V K hK hV
    obtain ⟨hG, hle, hcomp⟩ := chain_form_bounds hP0 h2 N F G hF hchain
    have h2K : (1 : ℝ) ≤ 2 * K := by linarith only [hK]
    have hPK : 𝔟.compare ≤ (2 * K) ^ 𝔟.compare := by
      have h := one_add_mul_self_le_rpow_one_add (s := 1) (by norm_num) hP1
      have h' : (1 + 1 : ℝ) ^ 𝔟.compare ≤ (2 * K) ^ 𝔟.compare :=
        Real.rpow_le_rpow (by norm_num) (by linarith only [hK]) hP0
      linarith only [h, h']
    have hQ : 𝔟.compare ^ N ≤ (2 * K) ^ (κ c + 𝔟.compare * N) := by
      refine (pow_le_pow_left₀ hP0 hPK N).trans ?_
      rw [← Real.rpow_mul_natCast (by linarith only [hK])]
      exact Real.rpow_le_rpow_of_exponent_le h2K (le_add_of_nonneg_left (hκ0 c))
    exact two_level_bounds (by omega) hK hF hG hle (hκ0 c) hsh (one_le_pow₀ hP1) hQ
      (le_add_of_nonneg_right (mul_nonneg hP0 (Nat.cast_nonneg N))) (h1 F hF) (h1 G hG) hcomp

end HDHC
