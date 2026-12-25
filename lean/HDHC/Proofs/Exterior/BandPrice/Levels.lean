module

public import HDHC.Proofs.Compact.AssemblyLongGain
public import HDHC.Proofs.Compact.PotentialMoments.Derivatives
public import HDHC.Proofs.Compact.ShapeAxioms.Forms
public import HDHC.Proofs.Exterior.BandTail.Pointwise
public import HDHC.Proofs.Exterior.Costs
public import HDHC.Proofs.Exterior.Levels
public import HDHC.Proofs.Exterior.StripFlat.Cells

/-!
# Levels for the returned bands

Helper of `BandPrice.Stmt`. A level is a reduction of itself, so `HasChildren` gives the dyadic list
of `FaceLoads` with `Z_max = U`. The
bounds C1a for a level and a reduction, and the form `𝒢_U` as a sum of two squares.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.X8

variable {d n : ℕ} {S : Type} [MeasurableSpace S]

/-! ## A level is a reduction of itself -/

theorem energy_nonneg_of_network {A : CellMap d n} (h : IsNetwork A ∧ IsIrreducible A)
    (f : Terminal d n → ℝ) : 0 ≤ energy A f := by
  have e : energy A f = (1 / 2) * ∑ x, ∑ y, (-A x y) * (f x - f y) ^ 2 := by
    have a1 : ∑ x, ∑ y, A x y * f x ^ 2 = 0 := Finset.sum_eq_zero fun x _ => by
      rw [← Finset.sum_mul, h.1.row_sum x, zero_mul]
    have a2 : ∑ x, ∑ y, A x y * f y ^ 2 = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun y _ => by rw [← Finset.sum_mul, h.1.col_sum y, zero_mul]
    have a3 : ∑ x, ∑ y, (-A x y) * (f x - f y) ^ 2 =
        2 * ∑ x, ∑ y, A x y * (f x * f y) - ∑ x, ∑ y, A x y * f x ^ 2 -
          ∑ x, ∑ y, A x y * f y ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [a3, a1, a2]
    simp only [energy, pairing, RCLike.inner_apply, conj_trivial]
    have : ∑ x, ∑ y, A x y * (f y * f x) = ∑ x, ∑ y, A x y * (f x * f y) :=
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [this]; ring
  rw [e]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_)
  by_cases hxy : x = y
  · subst hxy; simp
  · exact mul_nonneg (by linarith [h.1.offDiag_nonpos x y hxy]) (sq_nonneg _)

theorem energy_add_smul_eq (A : CellMap d n) (v f : Terminal d n → ℝ) (t : ℝ) :
    energy A (v + t • f) =
      energy A v + t * (pairing A v f + pairing A f v) + t ^ 2 * energy A f := by
  simp only [energy, pairing_eq_dotProduct, mulVec_add, mulVec_smul, add_dotProduct,
    dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

theorem reduction_refl {V : CellEnv d S} {c κ : ℝ} (hκ : 2 ≤ κ) {F : Level d n S}
    (hF : IsLevel V c F) : IsReduction V κ F F := by
  have hU : F.U / F.U = 1 := div_self (by linarith [hF.one_le])
  refine ⟨le_rfl, ?_, ?_, ?_⟩
  · filter_upwards [hF.isNetwork] with x hx z f
    have := energy_nonneg_of_network (hx z) f
    rw [hU, Real.sqrt_one, mul_one]
    constructor <;> nlinarith
  · filter_upwards [hF.isNetwork] with x hx z v f
    set A := F.net (x z)
    have hv := energy_nonneg_of_network (hx z) v
    have hf := energy_nonneg_of_network (hx z) f
    rw [hU, Real.sqrt_one, Real.sqrt_one, mul_one]
    have hd : discrim (energy A f) (pairing A v f + pairing A f v) (energy A v) ≤ 0 :=
      discrim_le_zero fun t => by
        have h1 := energy_nonneg_of_network (hx z) (v + t • f)
        rw [energy_add_smul_eq] at h1
        nlinarith
    have h2 : (pairing A v f + pairing A f v) ^ 2 ≤ (2 * √(energy A v * energy A f)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hv hf)]
      unfold discrim at hd
      nlinarith
    refine (abs_le_of_sq_le_sq h2 (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_right hκ (Real.sqrt_nonneg _)
  · filter_upwards [hF.isNetwork] with x hx z f h hh
    have := price_nonneg_cell (hx z) f hh
    rw [hU, Real.sqrt_one, mul_one]
    constructor <;> nlinarith

/-- The dyadic list of `FaceLoads` with `Z_max = U`. -/
theorem exists_family {𝔟 : CompactBase} (hκ : 2 ≤ 𝔟.compare) {V : CellEnv d S} {c K : ℝ}
    {F : Level d n S} (hF : IsLevel V c F) (hch : HasChildren 𝔟 (LevelClass.all d) c V K F) :
    ∃ G : ℝ → Level d n S, ∀ Z ∈ {Z : ℝ | Z = F.U ∨ Z < F.U ∧ ∃ i : ℕ, Z = 2 ^ i},
      (G Z).U = Z ∧ IsLevel V c (G Z) ∧ IsReduction V 𝔟.compare (G Z) F := by
  have key : ∀ Z : ℝ, ∃ G : Level d n S,
      Z ∈ {Z : ℝ | Z = F.U ∨ Z < F.U ∧ ∃ i : ℕ, Z = 2 ^ i} →
        G.U = Z ∧ IsLevel V c G ∧ IsReduction V 𝔟.compare G F := by
    intro Z
    by_cases h : Z = F.U ∨ Z < F.U ∧ ∃ i : ℕ, Z = 2 ^ i
    · rcases h with rfl | ⟨h1, i, rfl⟩
      · exact ⟨F, fun _ => ⟨rfl, hF, reduction_refl hκ hF⟩⟩
      · obtain ⟨G, h2, h3, h4, -⟩ := hch.2 i h1
        exact ⟨G, fun _ => ⟨h2, h3, h4⟩⟩
    · exact ⟨F, fun h' => absurd h' h⟩
  choose G hG using key
  exact ⟨G, hG⟩

/-! ## The bounds C1a for a reduction -/

/-- The bounds of C1a for a level `F` and a reduction `G`, with the constant `C`. -/
structure RedBounds (C E β e K : ℝ) (F G : Level d n S) : Prop where
  radius_le : G.radius β e E K ≤ (2 * K) ^ C * (G.U / F.U) ^ β * F.radius β e E K
  A_le : opNorm (F.A⁻¹ * G.A) ≤ (2 * K) ^ C
  inv_A_le : opNorm (G.A⁻¹ * F.A) ≤ (2 * K) ^ C * √(F.U / G.U)
  L_le : opNorm ((F.L β e E K)⁻¹ * G.L β e E K) ≤
    (2 * K) ^ C * (G.radius β e E K / F.radius β e E K)
  top : opNorm (F.L β e E K) ≤ (2 * K) ^ (C + E) * F.U ^ (β + 1 / 2)

theorem exists_redBounds {𝔟 : CompactBase} {E₀ : ℝ → ℝ → ℝ} (hE₀ : IsThreshold d 𝔟 E₀) {c : ℝ}
    (hc : 1 ≤ c) {E : ℝ} (hE : E₀ (1 / 4) c ≤ E) {β : ℝ} (hβ : IsShape β (1 / 4)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S]
      (V : CellEnv d S) (K : ℝ), 1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F G : Level d n S,
      IsLevel V c F → IsLevel V c G → IsReduction V 𝔟.compare G F →
      0 < F.radius β (1 / 4) E K ∧ RedBounds C E β (1 / 4) K F G := by
  obtain ⟨C, hC, h⟩ := hE₀.two_levels (1 / 4) c 1 le_rfl (by norm_num) hc
  refine ⟨C, hC, fun n S _ _ V K hn hK hV F G hF hG hr => ?_⟩
  have hchain : IsChainBelow V 𝔟.compare c 1 F G := ⟨G, hG, hr, rfl⟩
  obtain ⟨-, h2, h3, h4, h5, h6⟩ := h β E hβ hE n S V K hn hK hV F G hF hchain
  have hS : 0 < F.radius β (1 / 4) E K := by
    have h1 := (hE₀.one_level β (1 / 4) c E hβ hc hE n S V K hn hK hV F hF).1
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hF.one_le]) _) h1
  refine ⟨hS, ?_, h3, h5, h4, h6⟩
  exact (div_le_iff₀ hS).1 h2

/-! ## The form as a sum of two squares -/

/-- `(A p / √U, A⁻¹ (q - K p))`: its square is `𝒢_U(p, q)`. -/
@[expose] noncomputable def formMap (F : Level d n S) : Vec d × Vec d →L[ℝ] Vec d × Vec d :=
  ((√F.U)⁻¹ • (Matrix.mulVecLin F.A).toContinuousLinearMap ∘L
      ContinuousLinearMap.fst ℝ (Vec d) (Vec d)).prod
    ((Matrix.mulVecLin F.A⁻¹).toContinuousLinearMap ∘L
      (ContinuousLinearMap.snd ℝ (Vec d) (Vec d) -
        (Matrix.mulVecLin F.Km).toContinuousLinearMap ∘L
          ContinuousLinearMap.fst ℝ (Vec d) (Vec d)))

omit [MeasurableSpace S] in
theorem formMap_apply (F : Level d n S) (p q : Vec d) :
    formMap F (p, q) = ((√F.U)⁻¹ • (F.A *ᵥ p), F.A⁻¹ *ᵥ (q - F.Km *ᵥ p)) := rfl

theorem form_eq {V : CellEnv d S} {c : ℝ} {F : Level d n S} (hF : IsLevel V c F)
    (b : BlockVec d) :
    F.form b = vecNormSq (formMap F (b.1, b.2)).1 + vecNormSq (formMap F (b.1, b.2)).2 := by
  have hU : 0 < F.U := by linarith [hF.one_le]
  have hs : 0 < √F.U := Real.sqrt_pos.2 hU
  have hM : F.M.PosDef := hF.isMeanMatrix.posDef.smul hs
  have hA : F.A * F.A = F.M := psdSqrt_mul_self hM.posSemidef
  have hAt : F.Aᵀ = F.A := psdSqrt_transpose F.M
  have h1 : vecNormSq (F.A *ᵥ b.1) = √F.U * (b.1 ⬝ᵥ (F.T *ᵥ b.1)) := by
    rw [Level.A, CompactK1.vecNormSq_psdSqrt hM.posSemidef, Level.M, smul_mulVec,
      dotProduct_smul, smul_eq_mul]
  set r : Vec d := b.2 - F.Km *ᵥ b.1 with hr
  have h2 : vecNormSq (F.A⁻¹ *ᵥ r) = (√F.U)⁻¹ * (r ⬝ᵥ (F.T⁻¹ *ᵥ r)) := by
    have hinv : F.M⁻¹ = (√F.U)⁻¹ • F.T⁻¹ := by
      rw [Level.M]
      refine inv_eq_right_inv ?_
      rw [smul_mul_smul_comm, mul_inv_cancel₀ hs.ne', one_smul,
        mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hF.isMeanMatrix.posDef.det_pos.ne')]
    have h3 : (F.A⁻¹)ᵀ * F.A⁻¹ = F.M⁻¹ := by
      rw [transpose_nonsing_inv, hAt, ← hA, Matrix.mul_inv_rev]
    rw [CompactK1.vecNormSq_eq_dotProduct', dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
      h3, hinv, smul_mulVec, smul_dotProduct, smul_eq_mul, dotProduct_comm]
  rw [formMap_apply]
  change meanForm F.T F.Km b.1 b.2 / √F.U = _
  rw [CompactK1.vecNormSq_smul, h1, ← hr, h2, meanForm, ← hr]
  have h4 : √F.U ^ 2 = F.U := Real.sq_sqrt hU.le
  field_simp

/-! ## The matrices of a level -/

theorem sqrt_vecNormSq_le_opNorm (M : Mat d) (w : Vec d) :
    √(vecNormSq (M *ᵥ w)) ≤ opNorm M * √(vecNormSq w) := by
  refine (Real.sqrt_le_sqrt (K7.vecNormSq_mulVec_le M w)).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (show 0 ≤ opNorm M from norm_nonneg _)]

theorem norm_le_sqrt_vecNormSq' (v : Vec d) : ‖v‖ ≤ √(vecNormSq v) := by
  refine X6.norm_le_of_vecNormSq_le (Real.sqrt_nonneg _) (Real.sq_sqrt ?_).ge
  exact CompactK1.vecNormSq_nonneg' v

/-- The bounds for `A_U`, `K_U` and the form of a level, with the constant `C`. -/
structure MatBounds (C K : ℝ) (F : Level d n S) : Prop where
  posDef : F.A.PosDef
  A_le : opNorm F.A ≤ (2 * K) ^ C * √F.U
  inv_le : opNorm F.A⁻¹ ≤ (2 * K) ^ C
  form_le : ‖formMap F‖ ≤ (2 * K * F.U) ^ C

theorem exists_matBounds {𝔟 : CompactBase} (hκ : 2 ≤ 𝔟.compare) {E₀ : ℝ → ℝ → ℝ}
    (hE₀ : IsThreshold d 𝔟 E₀) (hd : 3 ≤ d) {c : ℝ} (hc : 1 ≤ c) {E : ℝ} (hE : E₀ (1 / 4) c ≤ E)
    {β : ℝ} (hβ : IsShape β (1 / 4)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S]
      (V : CellEnv d S) (K : ℝ), 1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S,
      IsLevel V c F → MatBounds C K F := by
  obtain ⟨c₀, e, -, he, hdata⟩ := X6.exists_cellData (d := d) 𝔟 hd hc
  obtain ⟨C₂, hC₂, hred⟩ := exists_redBounds hE₀ hc hE hβ
  have hE0 : 0 ≤ E := (hE₀.nonneg _ _).trans hE
  set c₁ : ℝ := C₂ + E + e with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  refine ⟨3 * c₁ + d + 1, by positivity, ?_⟩
  intro n S _ _ V K hn hK hV F hF
  obtain ⟨-, hform⟩ := hdata n S V K hn hK hV F hF
  obtain ⟨hS, hb⟩ := hred n S V K hn hK hV F F hF hF (reduction_refl hκ hF)
  have hU := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have hsq : 0 < √F.U := Real.sqrt_pos.2 hU0
  have hsq1 : 1 ≤ √F.U := Real.one_le_sqrt.2 hU
  have hA := Level.posDef_A hF
  have hpow : ∀ x y : ℝ, x ≤ y → (2 * K) ^ x ≤ (2 * K) ^ y := fun x y h =>
    Real.rpow_le_rpow_of_exponent_le h2K h
  have hAdet : IsUnit F.A.det := isUnit_iff_ne_zero.2 hA.det_pos.ne'
  -- the upper bound of `A`
  have hAle : opNorm F.A ≤ (2 * K) ^ c₁ * √F.U := by
    have h1 := hb.top
    have h2 := (hE₀.one_level β (1 / 4) c E hβ hc hE n S V K hn hK hV F hF).1
    rw [Level.L, CompactK1.opNorm_smul_of_nonneg hS.le] at h1
    have h3 : F.U ^ (β + 1 / 2) = F.U ^ β * √F.U := by
      rw [Real.rpow_add hU0, Real.sqrt_eq_rpow]
    have h4 : F.U ^ β * opNorm F.A ≤ F.U ^ β * ((2 * K) ^ (C₂ + E) * √F.U) := by
      refine (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans (h1.trans_eq ?_)
      rw [h3]
      ring
    refine (le_of_mul_le_mul_left h4 (Real.rpow_pos_of_pos hU0 _)).trans ?_
    exact mul_le_mul_of_nonneg_right (hpow _ _ (by rw [hc₁]; linarith)) hsq.le
  -- the lower bound of `A`, and the bound of `K`
  have hlow : ∀ p : Vec d, vecNormSq p + vecNormSq (F.Km *ᵥ p) ≤
      (2 * K) ^ e * vecNormSq (F.A *ᵥ p) := by
    intro p
    have h1 := hform (p, F.Km *ᵥ p)
    have h2 : F.form (p, F.Km *ᵥ p) = vecNormSq (F.A *ᵥ p) / F.U := by
      rw [form_eq hF, formMap_apply]
      have h0 : vecNormSq (0 : Vec d) = 0 := by simp [vecNormSq, vecDot]
      simp only [sub_self, mulVec_zero, h0, add_zero]
      rw [CompactK1.vecNormSq_smul, inv_pow, Real.sq_sqrt hU0.le, inv_mul_eq_div]
    rw [h2] at h1
    refine h1.trans_eq ?_
    field_simp
  have he1 : (2 * K) ^ e ≤ (2 * K) ^ c₁ := hpow _ _ (by rw [hc₁]; linarith)
  have hB1 : 1 ≤ (2 * K) ^ c₁ := Real.one_le_rpow h2K hc₁0
  set B : ℝ := (2 * K) ^ c₁ with hB
  have hB0 : 0 ≤ B := by linarith
  have hlowB : ∀ p : Vec d, vecNormSq p + vecNormSq (F.Km *ᵥ p) ≤ B ^ 2 * vecNormSq (F.A *ᵥ p) :=
    fun p => (hlow p).trans (mul_le_mul_of_nonneg_right
      (he1.trans (le_self_pow₀ hB1 two_ne_zero)) (CompactK1.vecNormSq_nonneg' _))
  have hinv : opNorm F.A⁻¹ ≤ B := by
    refine CompactK1.opNorm_le_of_sq hB0 fun w => ?_
    have h1 := hlowB (F.A⁻¹ *ᵥ w)
    rw [mulVec_mulVec _ F.A, mul_nonsing_inv _ hAdet, one_mulVec] at h1
    exact (le_add_of_nonneg_right (CompactK1.vecNormSq_nonneg' _)).trans h1
  have hC1 : c₁ ≤ 3 * c₁ + d + 1 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    linarith
  refine ⟨hA, hAle.trans (mul_le_mul_of_nonneg_right (hpow _ _ hC1) hsq.le),
    hinv.trans (hpow _ _ hC1), ?_⟩
  -- the norm of the form map
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast le_trans (by norm_num : 1 ≤ 3) hd
  have hvec : ∀ p : Vec d, √(vecNormSq p) ≤ d * ‖p‖ := fun p => by
    refine (X6.sqrt_vecNormSq_le_norm p).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg _, ?_⟩
    nlinarith
  have hmain : ‖formMap F‖ ≤ 2 * d * B ^ 3 * √F.U := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    obtain ⟨p, q⟩ := v
    set N : ℝ := ‖((p, q) : Vec d × Vec d)‖ with hN
    have hN0 : 0 ≤ N := norm_nonneg _
    have hp : √(vecNormSq p) ≤ d * N :=
      (hvec p).trans (mul_le_mul_of_nonneg_left (norm_fst_le (p, q)) (Nat.cast_nonneg _))
    have hq : √(vecNormSq q) ≤ d * N :=
      (hvec q).trans (mul_le_mul_of_nonneg_left (norm_snd_le (p, q)) (Nat.cast_nonneg _))
    have hAp : √(vecNormSq (F.A *ᵥ p)) ≤ B * √F.U * (d * N) :=
      (sqrt_vecNormSq_le_opNorm _ _).trans
        (mul_le_mul hAle hp (Real.sqrt_nonneg _) (by positivity))
    have hKp : √(vecNormSq (F.Km *ᵥ p)) ≤ B * (B * √F.U * (d * N)) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hAp hB0)
      refine (Real.sqrt_le_sqrt ((le_add_of_nonneg_left (CompactK1.vecNormSq_nonneg' p)).trans
        (hlowB p))).trans_eq ?_
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hB0]
    have hsub : √(vecNormSq (q - F.Km *ᵥ p)) ≤
        √(vecNormSq q) + √(vecNormSq (F.Km *ᵥ p)) := by
      have h := norm_sub_le (WithLp.toLp 2 q) (WithLp.toLp 2 (F.Km *ᵥ p))
      rw [← WithLp.toLp_sub] at h
      have e : ∀ w : Vec d, ‖WithLp.toLp 2 w‖ = √(vecNormSq w) := fun w => by
        rw [EuclideanSpace.norm_eq]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by
          rw [Real.norm_eq_abs, sq_abs, sq]
      rwa [e, e, e] at h
    have hd3 : (d : ℝ) * N ≤ B ^ 3 * √F.U * (d * N) :=
      le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB1) hsq1)
    rw [formMap_apply]
    refine max_le ?_ ?_
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg hsq.le]
      have h1 := (norm_le_sqrt_vecNormSq' (F.A *ᵥ p)).trans hAp
      refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
      have h2 : (√F.U)⁻¹ * (B * √F.U * (d * N)) = B * (d * N) := by field_simp
      rw [h2]
      have h3 : B * (d * N) ≤ B ^ 3 * √F.U * (d * N) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact (le_self_pow₀ hB1 (by norm_num : (3 : ℕ) ≠ 0)).trans
          (le_mul_of_one_le_right (by positivity) hsq1)
      have h4 : 0 ≤ B ^ 3 * √F.U * (d * N) := by positivity
      linarith
    · refine (norm_le_sqrt_vecNormSq' _).trans ((sqrt_vecNormSq_le_opNorm _ _).trans ?_)
      refine (mul_le_mul hinv (hsub.trans (add_le_add hq hKp)) (Real.sqrt_nonneg _) hB0).trans ?_
      have h1 : B * (d * N) ≤ B ^ 3 * √F.U * (d * N) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact (le_self_pow₀ hB1 (by norm_num : (3 : ℕ) ≠ 0)).trans
          (le_mul_of_one_le_right (by positivity) hsq1)
      have h2 : B * (d * N + B * (B * √F.U * (d * N))) =
          B * (d * N) + B ^ 3 * √F.U * (d * N) := by ring
      rw [h2]
      linarith
  refine hmain.trans ?_
  have h2d : 2 * (d : ℝ) ≤ (2 * K) ^ (d : ℝ) := by
    rw [Real.rpow_natCast]
    have h1 : 2 * d ≤ 2 ^ d := by
      have h2 := @Nat.lt_two_pow_self (d - 1)
      have h3 : 2 ^ d = 2 * 2 ^ (d - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      omega
    refine le_trans (by exact_mod_cast h1) (pow_le_pow_left₀ zero_le_two (by linarith) d)
  have h3 : B ^ 3 = (2 * K) ^ (3 * c₁) := by
    rw [hB, ← Real.rpow_natCast ((2 * K) ^ c₁), ← Real.rpow_mul h2K0.le]
    congr 1
    push_cast
    ring
  have h4 : √F.U ≤ F.U ^ (3 * c₁ + d + 1) := by
    rw [Real.sqrt_eq_rpow]
    refine Real.rpow_le_rpow_of_exponent_le hU ?_
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    linarith
  rw [h3, Real.mul_rpow h2K0.le hU0.le]
  refine mul_le_mul ?_ h4 hsq.le (Real.rpow_nonneg h2K0.le _)
  refine (mul_le_mul_of_nonneg_right h2d (Real.rpow_nonneg h2K0.le _)).trans ?_
  rw [← Real.rpow_add h2K0]
  exact hpow _ _ (by linarith)

end HDHC.X8
