module

public import HDHC.Defs.Compact.SanityCarrier
public import HDHC.Proofs.Compact.MassLevel
public import HDHC.Proofs.Three.Compact
public import HDHC.Proofs.Three.Rescale
public import HDHC.Proofs.Three.Samples
public import HDHC.Statements.Compact.ChainExistence
public import HDHC.Statements.Compact.LowerLevelFields
public import HDHC.Statements.Compact.LowerLevelMeans
public import HDHC.Statements.Three.ComparisonLevel
public import HDHC.Statements.Three.ComparisonRatios
public import HDHC.Statements.Three.EllipsoidDecay
public import HDHC.Statements.Three.FirstSizeVariance
public import HDHC.Statements.Three.GainOneLength
public import HDHC.Statements.Three.GridHitting

/-!
# The gain at one length in three dimensions: the assembly

The order of the constants is `κ, ρ`; the depth `N` of the chain; the class constant `c_N`; `E ≥
E₀(1/2, c_N)`; the constant of DEC; the exponent `M` of the range of times; the losses; `C`. The
case of a smaller `E` follows by a change of the kernel.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace HDHC

/-! ## Exponents -/

theorem threeRho_eq (β : ℝ) : threeRho β = 40 * threeKappa β := by rw [threeKappa]; ring

theorem threeGap_eq (β : ℝ) : threeGap β = 2560 * threeKappa β := by
  rw [threeKappa, threeRho]; ring

/-- `2 β - 1 ≥ 5120 κ`. -/
theorem threeKappa_le {β : ℝ} (hβ : 1 / 2 < β) : 5120 * threeKappa β ≤ 2 * β - 1 := by
  have h0 : 0 < β := by linarith
  have h : 5120 * threeKappa β = 2 * ((β - 1 / 2) ^ 2 / β) := by rw [threeKappa_eq]; ring
  rw [h, mul_div_assoc', div_le_iff₀ h0]
  nlinarith

/-- `T^δ` for `δ = κ / (100 M)`. -/
theorem range_rpow {K U M κ : ℝ} (hK : 1 < K) (hU : 1 ≤ U) (hM : 1 ≤ M) :
    ((2 * K * U) ^ M) ^ (κ / (100 * M)) = (2 * K) ^ (κ / 100) * U ^ (κ / 100) := by
  rw [← Real.rpow_mul (by positivity), ← Real.mul_rpow (by linarith) (by linarith)]
  congr 1
  field_simp

/-- A family of bounds with increasing constants has one constant for finitely many indices. -/
theorem exists_uniform_const {P : ℕ → ℝ → Prop} (hmono : ∀ j C C', C ≤ C' → P j C → P j C')
    (h : ∀ j, ∃ C, 0 ≤ C ∧ P j C) (N : ℕ) : ∃ C, 0 ≤ C ∧ ∀ j ≤ N, P j C := by
  induction N with
  | zero =>
    obtain ⟨C, hC, h⟩ := h 0
    exact ⟨C, hC, fun j hj => by rwa [Nat.le_zero.1 hj]⟩
  | succ N ih =>
    obtain ⟨C, hC, ih⟩ := ih
    obtain ⟨C', -, h⟩ := h (N + 1)
    refine ⟨max C C', hC.trans (le_max_left _ _), fun j hj => ?_⟩
    rcases Nat.lt_or_ge j (N + 1) with h1 | h1
    · exact hmono _ _ _ (le_max_left _ _) (ih j (by omega))
    · rw [show j = N + 1 by omega]
      exact hmono _ _ _ (le_max_right _ _) h

theorem isChainBelow_of_chain {d n : ℕ} {S : Type*} [MeasurableSpace S] {V : CellEnv d S}
    {κ c : ℝ} (G : ℕ → Level d n S) (j : ℕ) (h1 : ∀ i ≤ j, IsLevel V c (G i))
    (h2 : ∀ i < j, IsReduction V κ (G (i + 1)) (G i)) : IsChainBelow V κ c j (G 0) (G j) := by
  induction j generalizing G with
  | zero => rfl
  | succ j ih =>
    refine ⟨G 1, h1 1 (by omega), h2 0 (by omega), ?_⟩
    exact ih (fun i => G (i + 1)) (fun i hi => h1 _ (by omega)) fun i hi => h2 _ (by omega)

/-! ## The variance at the first time -/

/-- The bound of the variance in AC20d, with one power of `U`. -/
def FirstSizePower (𝔟 : CompactBase) (β : ℝ) (m₀ : ℕ) (c E M : ℝ) (s : WalkConst) (C₁ Ce : ℝ)
    (N : ℕ) (C : ℝ) : Prop :=
  ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv 3 S) (K : ℝ)
    (F G : Level 3 n S) (m : Sample 3 S → Contact 3 n → ℝ) (κ₀ t : ℝ) (side : Bool)
    (χ : Vec 3 → ℝ) (b : BlockVec 3),
    IsUnitSetting 𝔟 s β (1 / 2) c E M K (m₀ + 3 + 2) V F m κ₀ t side χ b →
    IsLevel V c G → IsChainBelow V 𝔟.compare c N F G → (2 * K) ^ C ≤ F.U →
    (2 * K) ^ (-C₁) * F.U ^ (1 / 2 - threeRho β) ≤ G.radius β (1 / 2) E K →
    G.radius β (1 / 2) E K ≤ √F.U → G.U ≤ F.U ^ (1 / (2 * β)) →
    F.U * F.radius β (1 / 2) E K ^ 2 * F.U ^ (2 * threeKappa β) ≤ t →
    t ≤ 2 * (F.U * F.radius β (1 / 2) E K ^ 2 * F.U ^ (2 * threeKappa β)) →
    ∀ x₀ p : Vec 3, (F.sideEnv V m κ₀ side).slopeEnergy p t ≤
        ENNReal.ofReal ((2 * K) ^ Ce * F.slopeSq p) →
      evariance ((F.sideEnv V m κ₀ side).observe F.U p t
          (F.unitTest (F.radius β (1 / 2) E K) χ x₀ b)) V.law ≤
        ENNReal.ofReal ((2 * K) ^ C * F.U ^ (-(2 * threeKappa β / 5)) * F.slopeSq p)

theorem FirstSizePower.mono {𝔟 : CompactBase} {β : ℝ} {m₀ : ℕ} {c E M : ℝ} {s : WalkConst}
    {C₁ Ce : ℝ} {N : ℕ} {C C' : ℝ} (hC : C ≤ C')
    (h : FirstSizePower 𝔟 β m₀ c E M s C₁ Ce N C) :
    FirstSizePower 𝔟 β m₀ c E M s C₁ Ce N C' := by
  intro n S _ _ V K F G m κ₀ t side χ b hs hG hch hU h1 h2 h3 h4 h5 x₀ p hen
  have hU1 := hs.level.level.one_le
  have hK : (1 : ℝ) ≤ 2 * K := by linarith [hs.one_lt]
  have hp : (2 * K) ^ C ≤ (2 * K) ^ C' := Real.rpow_le_rpow_of_exponent_le hK hC
  have h0 : 0 ≤ F.slopeSq p := div_nonneg (vecNormSq_nonneg _) (by linarith)
  refine (h n S V K F G m κ₀ t side χ b hs hG hch (hp.trans hU) h1 h2 h3 h4 h5 x₀ p hen).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  gcongr

theorem threeSide_le {β K U M : ℝ} (hβ : 1 / 2 < β) (hβ4 : β ≤ 4) (hK : 1 < K) (hU : 1 ≤ U)
    (hM : 1 ≤ M) : (threeSide β U : ℝ) ≤ (2 * K * U) ^ M := by
  have hκ := threeKappa_le hβ
  have hp : U ^ (1 / 2 + threeRho β) ≤ U := by
    conv_rhs => rw [← Real.rpow_one U]
    exact Real.rpow_le_rpow_of_exponent_le hU (by rw [threeRho_eq]; linarith)
  have h1 : (threeSide β U : ℝ) ≤ U + 1 :=
    (Nat.ceil_lt_add_one (Real.rpow_nonneg (by linarith) _)).le.trans (by linarith)
  have h2 : U + 1 ≤ 2 * K * U := by nlinarith
  have h3 : 2 * K * U ≤ (2 * K * U) ^ M := by
    simpa using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 2 * K * U by linarith) hM
  linarith

/-- AC20d, the variance, from AC19, AC19e and AC20c. -/
theorem exists_firstSizePower (hG : GridHitting.Stmt) (hV : FirstSizeVariance.Stmt)
    (hC : ComparisonRatios.Stmt) {𝔟 : CompactBase} {E₀ : ℝ → ℝ → ℝ} {β : ℝ} {m₀ : ℕ} {c E M : ℝ}
    (h : IsStandard 3 𝔟 E₀ β (1 / 2) m₀ c E M) (s : WalkConst) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (Ce : ℝ)
    (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ FirstSizePower 𝔟 β m₀ c E M s C₁ Ce N C := by
  have hβ := h.shape.half_lt
  have hκ := threeKappa_pos hβ
  have hM := h.one_le_range
  obtain ⟨C₂, prof, hC₂, hG⟩ := hG 3 𝔟 E₀ β (1 / 2) m₀ c E M h s N (s.k + 2) 0 le_rfl
  obtain ⟨C₃, hC₃, hV⟩ := hV 3 𝔟 E₀ β (1 / 2) m₀ c E M h s Ce prof (threeKappa β / (100 * M))
    (by positivity)
  obtain ⟨C, hC0, hC⟩ := hC 𝔟 E₀ β N c E (max C₁ C₂) h.compare h.threshold h.shape h.one_le_class
    h.radius (hC₁.trans (le_max_left _ _))
  refine ⟨C₃ + threeKappa β / 100 + 1 + C, by positivity, ?_⟩
  intro n S _ _ V K F G m κ₀ t side χ b hs hGl hchain hU h1 h2 h3 h4 h5 x₀ p hen
  have hF := hs.level.level
  have hU1 := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have hK1 := hs.one_lt
  have hK : 1 ≤ 2 * K := by linarith
  have hK0 : 0 < 2 * K := by linarith
  have hGU : 0 < G.U := by linarith [hGl.one_le]
  obtain ⟨hr1, -, -⟩ := h.threshold.one_level β (1 / 2) c E h.shape h.one_le_class h.radius n S V K
    hs.mesh hs.one_lt hs.level.cellEnv F hF
  have hr0 : 0 < F.radius β (1 / 2) E K := (Real.rpow_pos_of_pos hU0 β).trans_le hr1
  have hr : 1 ≤ F.radius β (1 / 2) E K := (Real.one_le_rpow hU1 (by linarith)).trans hr1
  have hVS : 0 < F.radius β (1 / 2) E K ^ 3 * F.A.det :=
    mul_pos (by positivity) (Level.posDef_A hF).det_pos
  have hGd : 0 < G.A.det := (Level.posDef_A hGl).det_pos
  have ht : 1 ≤ t := by
    have : 1 ≤ F.U * F.radius β (1 / 2) E K ^ 2 := one_le_mul_of_one_le_of_one_le hU1
      (one_le_pow₀ hr)
    exact this.trans hs.le_time
  have hUC : (2 * K) ^ C ≤ F.U :=
    (Real.rpow_le_rpow_of_exponent_le hK (by linarith)).trans hU
  obtain ⟨q1, q2, q3, q4, q5⟩ := hC n S V K hs.mesh hs.one_lt hs.level.cellEnv F G
    hF hchain hUC (by
      refine le_trans ?_ h1
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hK (neg_le_neg (le_max_left _ _)))
        (Real.rpow_nonneg hU0.le _)) h2 h3 t h4 h5
  have q1' : 2 ≤ threeSide β F.U := by exact_mod_cast q1
  have hlT : (threeSide β F.U : ℝ) ≤ F.timeBound K M :=
    threeSide_le hβ h.shape.le_four hs.one_lt hU1 hM
  obtain ⟨hH, hhit⟩ := hG n S V K hs.mesh hs.one_lt F G m κ₀ hs.level hchain (threeSide β F.U) t q1'
    (by simpa using q2) q3 ht hs.time_le
  have hside : (F.sideEnv V m κ₀ side).transpose = F.sideEnv V m κ₀ (!side) := by
    cases side <;> rfl
  have key := hV n S V K F m κ₀ t side χ b hs (threeSide β F.U) _ q1' hlT hH
    (by rw [hside]; exact hhit _) x₀ p hen
  refine key.trans ?_
  have he0 : 0 ≤ F.slopeSq p := div_nonneg (vecNormSq_nonneg _) hU0.le
  have hl0 : (0 : ℝ) ≤ (threeSide β F.U : ℝ) := Nat.cast_nonneg _
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have hexp : ((3 : ℕ) : ℝ) / 2 = 3 / 2 := by norm_num
  have hpow : (2 * K) ^ C₂ ≤ (2 * K) ^ max C₁ C₂ :=
    Real.rpow_le_rpow_of_exponent_le hK (le_max_right _ _)
  have hfirst : (2 * K) ^ C₂ * G.A.det * ((threeSide β F.U : ℝ) ^ 3 +
        t * (threeSide β F.U : ℝ) ^ (3 - 2) / G.U) / (F.radius β (1 / 2) E K ^ 3 * F.A.det) ≤
      (2 * K) ^ C * F.U ^ (2 * threeRho β + 2 * threeKappa β - threeGap β) := by
    refine le_trans ?_ q4
    rw [show (3 - 2 : ℕ) = 1 from rfl, pow_one]
    refine div_le_div_of_nonneg_right ?_ hVS.le
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hGd.le) ?_
    positivity
  have hsecond : √F.U / (threeSide β F.U : ℝ) *
      (t / (F.U * F.radius β (1 / 2) E K ^ 2)) ^ (((3 : ℕ) : ℝ) / 2) ≤
      (2 * K) ^ C * F.U ^ (3 * threeKappa β - threeRho β) := by rw [hexp]; exact q5
  refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) he0)) _).trans ?_
  rw [lossFactor, ← ENNReal.ofReal_mul (by
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (by unfold Level.timeBound; positivity) _))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Level.timeBound, range_rpow hs.one_lt hU1 hM]
  have p1 : F.U ^ (2 * threeRho β + 2 * threeKappa β - threeGap β) ≤ F.U ^ (-(37 * threeKappa β)) :=
    Real.rpow_le_rpow_of_exponent_le hU1 (by rw [threeRho_eq, threeGap_eq]; linarith)
  have p2 : F.U ^ (3 * threeKappa β - threeRho β) ≤ F.U ^ (-(37 * threeKappa β)) :=
    Real.rpow_le_rpow_of_exponent_le hU1 (by rw [threeRho_eq]; linarith)
  have p3 : F.U ^ (threeKappa β / 100) * F.U ^ (-(37 * threeKappa β)) ≤
      F.U ^ (-(2 * threeKappa β / 5)) := by
    rw [← Real.rpow_add hU0]
    exact Real.rpow_le_rpow_of_exponent_le hU1 (by linarith)
  have p4 : (2 * K) ^ (C₃ + threeKappa β / 100 + 1 + C) =
      (2 * K) ^ C₃ * (2 * K) ^ (threeKappa β / 100) * (2 * K) * (2 * K) ^ C := by
    rw [Real.rpow_add hK0, Real.rpow_add hK0, Real.rpow_add hK0, Real.rpow_one]
  rw [p4]
  calc _ ≤ (2 * K) ^ C₃ * ((2 * K) ^ (threeKappa β / 100) * F.U ^ (threeKappa β / 100)) *
        (F.slopeSq p * ((2 * K) ^ C * F.U ^ (-(37 * threeKappa β)) +
          (2 * K) ^ C * F.U ^ (-(37 * threeKappa β)))) := by gcongr
    _ = (2 * K) ^ C₃ * (2 * K) ^ (threeKappa β / 100) * 2 * (2 * K) ^ C *
        (F.U ^ (threeKappa β / 100) * F.U ^ (-(37 * threeKappa β))) * F.slopeSq p := by ring
    _ ≤ (2 * K) ^ C₃ * (2 * K) ^ (threeKappa β / 100) * (2 * K) * (2 * K) ^ C *
        F.U ^ (-(2 * threeKappa β / 5)) * F.slopeSq p := by gcongr; linarith
    _ = _ := by ring

/-! ## The cell samples -/

/-- `S_U` is at most a power of `U`, by DEC and the bound for `‖L_U‖`. -/
theorem radius_sq_le {d n : ℕ} (hd : 1 ≤ d) {S : Type} [MeasurableSpace S] {V : CellEnv d S}
    {F : Level d n S} {β e E K c a C₀ δ₁ T₀ κ₀ CL : ℝ} {cw : ℝ → ℝ → ℕ → ℝ → ℝ}
    {m : Sample d S → Contact d n → ℝ} (hF : IsLevel V c F) (hK : 1 < K)
    (hdec : HasDecay (F.walkEnv V m κ₀) K F.U T₀ a C₀ δ₁ cw)
    (hL : opNorm (F.L β e E K) ≤ (2 * K) ^ (CL + E) * F.U ^ (β + 1 / 2)) :
    F.radius β e E K ^ 2 ≤ (2 * K) ^ (C₀ + 2 * (CL + E)) * F.U ^ (2 * β + 1) := by
  have hU0 : 0 < F.U := by linarith [hF.one_le]
  have hK0 : 0 < 2 * K := by linarith
  let p : Vec d := Pi.single ⟨0, hd⟩ 1
  have hp : vecNormSq p = 1 := by simp [p, vecNormSq, vecDot, Pi.single_apply]
  have h1 := vecNormSq_le_of_hasDecay hF hK hdec p
  have h2 : vecNormSq (F.L β e E K *ᵥ p) = F.radius β e E K ^ 2 * vecNormSq (F.A *ᵥ p) := by
    rw [Level.L, smul_mulVec]
    simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h3 : vecNormSq (F.L β e E K *ᵥ p) ≤ opNorm (F.L β e E K) ^ 2 := by
    have h := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (F.L β e E K)).le_opNorm
      (WithLp.toLp 2 p)
    have h4 : ‖WithLp.toLp 2 p‖ = 1 := by
      have := norm_toLp_sq p
      rw [hp] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
    rw [h4, mul_one] at h
    rw [← norm_toLp_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [hp] at h1
  have h5 : opNorm (F.L β e E K) ^ 2 ≤ ((2 * K) ^ (CL + E) * F.U ^ (β + 1 / 2)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hL 2
  have h6 : ((2 * K) ^ (CL + E) * F.U ^ (β + 1 / 2)) ^ 2 =
      (2 * K) ^ (2 * (CL + E)) * F.U ^ (2 * β + 1) := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hK0.le,
      ← Real.rpow_mul hU0.le]
    congr 2 <;> push_cast <;> ring
  calc F.radius β e E K ^ 2 = F.radius β e E K ^ 2 * 1 := (mul_one _).symm
    _ ≤ F.radius β e E K ^ 2 * ((2 * K) ^ C₀ * vecNormSq (F.A *ᵥ p)) := by gcongr
    _ = (2 * K) ^ C₀ * vecNormSq (F.L β e E K *ᵥ p) := by rw [h2]; ring
    _ ≤ (2 * K) ^ C₀ * ((2 * K) ^ (2 * (CL + E)) * F.U ^ (2 * β + 1)) := by
        rw [← h6]; gcongr; exact h3.trans h5
    _ = _ := by rw [Real.rpow_add hK0]; ring

/-- A dyadic time in the range of AC20c. -/
theorem exists_dyadic {u : ℝ} (hu : 1 ≤ u) : ∃ j : ℕ, u ≤ 2 ^ j ∧ (2 : ℝ) ^ j ≤ 2 * u := by
  obtain ⟨j, h1, h2⟩ := exists_nat_pow_near hu one_lt_two
  exact ⟨j + 1, h2.le, by rw [pow_succ]; linarith⟩

/-- AC20d for the cell samples and `E ≥ E₀(1/2, c')`, where `c'` is the constant of a chain. -/
theorem exists_sample_gain (hCh : ChainExistence.Stmt) (hLE : LevelEnvironment.Stmt)
    (hD : EllipsoidDecay.Stmt) (hG : GridHitting.Stmt) (hV : FirstSizeVariance.Stmt)
    (hCL : ComparisonLevel.Stmt) (hCR : ComparisonRatios.Stmt) (hLF : LowerLevelFields.Stmt)
    (hLM : LowerLevelMeans.Stmt) (hSC : SampleComponents.Stmt) (𝔟 : CompactBase)
    (E₀ : ℝ → ℝ → ℝ) (β : ℝ) (m₀ : ℕ) (hκ' : 2000 ≤ 𝔟.compare) (hE₀ : IsThreshold 3 𝔟 E₀)
    (hsh : IsShape β (1 / 2)) (hm₀ : 2 ≤ m₀) (hcb : CompactBound 3 𝔟 E₀ β (1 / 2) m₀)
    (ρ : Vec 3 → ℝ) (hρ : IsBump ρ) (c : ℝ) (hc : 1 ≤ c) :
    ∃ c' : ℝ, 1 ≤ c' ∧
      (∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv 3 S) (K : ℝ),
        1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level 3 n S, IsLevel V c F → IsLevel V c' F) ∧
      ∀ E : ℝ, E₀ (1 / 2) c' ≤ E → ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv 3 S) (K : ℝ),
      1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level 3 n S, IsLevel V c F →
      ∀ b u₁ u₂, F.form b = 1 → IsMinimizer V F b u₁ u₂ →
      ∀ χ : Vec 3 → ℝ, IsKernel (m₀ + 3 + 2) χ → ∀ y : Vec 3,
        F.radius β (1 / 2) E K ≤ (2 * K * F.U) ^ M ∧
        sampleVariance V F F b u₁ u₂ (F.radius β (1 / 2) E K) χ y ≤
          ENNReal.ofReal ((2 * K) ^ C * F.U ^ (-(threeKappa β / 3))) := by
  have hβ := hsh.half_lt
  have hκ := threeKappa_pos hβ
  have hκ5 := threeKappa_le hβ
  have hκ1 : threeKappa β < 1 := by linarith [hsh.le_four]
  have hρ0 : 0 < threeRho β := by rw [threeRho_eq]; positivity
  obtain ⟨N, hN⟩ := exists_nat_ge (5 / threeRho β)
  have hN' : 5 ≤ threeRho β * N := by rwa [div_le_iff₀' hρ0] at hN
  have hN0 : (0 : ℝ) < N := (by positivity : (0 : ℝ) < 5 / threeRho β).trans_le hN
  obtain ⟨cN, hcN⟩ := hCh 3 𝔟 le_rfl hκ'
  have hc' : 1 ≤ cN c N := by
    have := hcN.mono c hc (Nat.zero_le N)
    rw [hcN.zero c hc] at this
    exact hc.trans this
  -- the chain below a level
  have hchain : ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv 3 S)
      (K : ℝ), 1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level 3 n S, IsLevel V c F →
      ∃ G : ℕ → Level 3 n S, G 0 = F ∧
        (∀ j ≤ N, (G j).U = F.U ^ (1 - j / N : ℝ) ∧ IsLevel V (cN c N) (G j)) ∧
        ∀ j < N, IsReduction V 𝔟.compare (G (j + 1)) (G j) := by
    intro n S _ _ V K hn hK hVe F hF
    have hU := hF.one_le
    obtain ⟨G, h0, h1, h2⟩ := hcN.chain c N hc n S V K hn hK hVe F hF
      (fun j => F.U ^ max (1 - j / N : ℝ) 0) (by simp) (fun i j hij => by
        refine Real.rpow_le_rpow_of_exponent_le hU (max_le_max_right _ ?_)
        have : (i : ℝ) ≤ j := by exact_mod_cast hij
        gcongr) (fun j => Real.one_le_rpow hU (le_max_right _ _))
    refine ⟨G, h0, fun j hj => ⟨?_, (h1 j hj).2⟩, h2⟩
    rw [(h1 j hj).1, max_eq_left]
    have : (j : ℝ) ≤ N := by exact_mod_cast hj
    rw [sub_nonneg, div_le_one hN0]
    exact this
  refine ⟨cN c N, hc', fun n S _ _ V K hn hK hVe F hF => ?_, fun E hE => ?_⟩
  · obtain ⟨G, h0, h1, -⟩ := hchain n S V K hn hK hVe F hF
    exact h0 ▸ (h1 0 (Nat.zero_le _)).2
  have hE0 : 0 ≤ E := (hE₀.nonneg _ _).trans hE
  -- the constants
  obtain ⟨s, hs⟩ := isMassLevel_of hLE 3 𝔟 (cN c N) (by norm_num) hc'
  obtain ⟨C₀, δ₁, cw, hδ₁, -, hD⟩ := hD 3 𝔟 E₀ β (1 / 2) m₀ (cN c N) E 1
    ⟨le_rfl, hκ', hE₀, hsh, hm₀, hcb, hc', hE, le_rfl⟩ s (threeKappa β) (9 / 20) hκ hκ1
    (by norm_num) (by norm_num)
  obtain ⟨CT, hCT, hTL⟩ := hE₀.two_levels (1 / 2) (cN c N) 0 (by norm_num) le_rfl hc'
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = 1 + (max C₀ 0 + 2 * (CT + E)) + (2 * β + 4) := ⟨_, rfl⟩
  have hM : 1 ≤ M := by
    rw [hMdef]; linarith [le_max_right C₀ 0]
  have hstd : IsStandard 3 𝔟 E₀ β (1 / 2) m₀ (cN c N) E M :=
    ⟨le_rfl, hκ', hE₀, hsh, hm₀, hcb, hc', hE, hM⟩
  obtain ⟨C₁, hC₁, hCL⟩ := hCL 3 𝔟 E₀ β N (cN c N) E le_rfl hκ' hE₀ hsh hN' hc' hE
  obtain ⟨C₂, hC₂, hFS⟩ := exists_uniform_const
    (P := fun i C => FirstSizePower 𝔟 β m₀ (cN c N) E M s C₁ C₀ i C)
    (fun _ _ _ h => FirstSizePower.mono h)
    (fun i => exists_firstSizePower hG hV hCR hstd s hC₁ C₀ i) N
  obtain ⟨C₃, hC₃, hLF⟩ := hLF 3 𝔟 E₀ β (1 / 2) m₀ le_rfl hκ' hE₀ hsh hm₀ hcb (cN c N) E hc' hE s 0
    0 M (threeKappa β / 100) le_rfl (by linarith) (by positivity) (9 / 20) C₀ δ₁ cw (by norm_num)
    hδ₁
  obtain ⟨C₄, hC₄, hLM⟩ := hLM 3 𝔟 E₀ β (1 / 2) m₀ le_rfl hκ' hE₀ hsh hm₀ hcb (cN c N) E hc' hE ρ
    hρ 0 M (threeKappa β / 100) (by linarith) (by positivity)
  obtain ⟨C₅, hC₅, hSV⟩ := sampleVariance_le hSC 3 (by norm_num)
  refine ⟨2 * C₅ + C₂ + C₃ + 1 + C₄ + (C₁ + C₂), M, by positivity, by linarith, ?_⟩
  intro n S _ _ V K hn hK hVe F hF₀ b u₁ u₂ hb hmin χ hχ y
  obtain ⟨G, hG0, hG1, hG2⟩ := hchain n S V K hn hK hVe F hF₀
  have hF : IsLevel V (cN c N) F := hG0 ▸ (hG1 0 (Nat.zero_le _)).2
  have hU1 := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have hK2 : 1 ≤ 2 * K := by linarith
  have hK0 : 0 < 2 * K := by linarith
  have hKm : ∀ {a b : ℝ}, a ≤ b → (2 * K) ^ a ≤ (2 * K) ^ b := fun h =>
    Real.rpow_le_rpow_of_exponent_le hK2 h
  have hKU : ∀ {a a' x x' : ℝ}, a ≤ a' → x ≤ x' →
      (2 * K) ^ a * F.U ^ x ≤ (2 * K) ^ a' * F.U ^ x' := fun h h' =>
    mul_le_mul (Real.rpow_le_rpow_of_exponent_le hK2 h) (Real.rpow_le_rpow_of_exponent_le hU1 h')
      (by positivity) (by positivity)
  have hUm : ∀ {a b : ℝ}, a ≤ b → F.U ^ a ≤ F.U ^ b := fun h =>
    Real.rpow_le_rpow_of_exponent_le hU1 h
  obtain ⟨m, κ₀, hmass⟩ := hs n S V K hn hK hVe F hF
  obtain ⟨r, hr⟩ : ∃ r, r = F.radius β (1 / 2) E K := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by
    rw [hr]
    exact (Real.one_le_rpow hU1 (by linarith)).trans
      (hE₀.one_level β (1 / 2) (cN c N) E hsh hc' hE n S V K hn hK hVe F hF).1
  have hTs : 1 ≤ F.U * r ^ 2 := one_le_mul_of_one_le_of_one_le hU1 (one_le_pow₀ hr1)
  have hUκ : 1 ≤ F.U ^ threeKappa β := Real.one_le_rpow hU1 hκ.le
  obtain ⟨T₀, hT₀⟩ : ∃ T₀, T₀ = F.U * r ^ 2 * F.U ^ threeKappa β := ⟨_, rfl⟩
  have hT₀1 : 1 ≤ T₀ := hT₀ ▸ one_le_mul_of_one_le_of_one_le hTs hUκ
  have hdec := hD n S V K hn hK F m κ₀ hmass T₀ (by rw [hT₀, hr]) (by rw [← hr, ← hT₀]; linarith)
  -- the range of the times
  have hrsq : r ^ 2 ≤ (2 * K) ^ (max C₀ 0 + 2 * (CT + E)) * F.U ^ (2 * β + 1) := by
    rw [hr]
    refine (radius_sq_le (by norm_num) hF hK hdec
      (hTL β E hsh hE n S V K hn hK hVe F F hF rfl).2.2.2.2.2).trans ?_
    exact mul_le_mul_of_nonneg_right (hKm (by linarith [le_max_left C₀ 0])) (by positivity)
  obtain ⟨j, hj1, hj2⟩ := exists_dyadic hUκ
  obtain ⟨t, htdef⟩ : ∃ t, t = dyadicTime T₀ j := ⟨_, rfl⟩
  have hU2κ : F.U ^ (2 * threeKappa β) = F.U ^ threeKappa β * F.U ^ threeKappa β := by
    rw [two_mul, Real.rpow_add hU0]
  have ht1 : F.U * r ^ 2 * F.U ^ (2 * threeKappa β) ≤ t := by
    rw [htdef, dyadicTime, hT₀, hU2κ]
    calc _ = F.U ^ threeKappa β * (F.U * r ^ 2 * F.U ^ threeKappa β) := by ring
      _ ≤ _ := by gcongr
  have ht2 : t ≤ 2 * (F.U * r ^ 2 * F.U ^ (2 * threeKappa β)) := by
    rw [htdef, dyadicTime, hT₀, hU2κ]
    calc _ ≤ 2 * F.U ^ threeKappa β * (F.U * r ^ 2 * F.U ^ threeKappa β) := by gcongr
      _ = _ := by ring
  have htT : F.U * r ^ 2 ≤ t :=
    (le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hU1 (by linarith))).trans ht1
  have hrange : 2 * (F.U * r ^ 2 * F.U ^ (2 * threeKappa β)) ≤ (2 * K * F.U) ^ M := by
    rw [Real.mul_rpow hK0.le hU0.le]
    have e1 : 2 * (F.U * ((2 * K) ^ (max C₀ 0 + 2 * (CT + E)) * F.U ^ (2 * β + 1)) *
        F.U ^ (2 * threeKappa β)) = (2 * (2 * K) ^ (max C₀ 0 + 2 * (CT + E))) *
          F.U ^ (1 + (2 * β + 1) + 2 * threeKappa β) := by
      rw [Real.rpow_add hU0 (1 + (2 * β + 1)), Real.rpow_add hU0 1, Real.rpow_one]; ring
    have e2 : 2 * (2 * K) ^ (max C₀ 0 + 2 * (CT + E)) ≤ (2 * K) ^ M := by
      calc _ ≤ (2 * K) ^ (1 : ℝ) * (2 * K) ^ (max C₀ 0 + 2 * (CT + E)) := by
            rw [Real.rpow_one]; gcongr; linarith
        _ = (2 * K) ^ (1 + (max C₀ 0 + 2 * (CT + E))) := (Real.rpow_add hK0 _ _).symm
        _ ≤ _ := hKm (by rw [hMdef]; linarith)
    have e3 : F.U ^ (1 + (2 * β + 1) + 2 * threeKappa β) ≤ F.U ^ M :=
      hUm (by rw [hMdef]; linarith [le_max_right C₀ 0])
    calc _ ≤ 2 * (F.U * ((2 * K) ^ (max C₀ 0 + 2 * (CT + E)) * F.U ^ (2 * β + 1)) *
          F.U ^ (2 * threeKappa β)) := by gcongr
      _ ≤ _ := by rw [e1]; gcongr
  have ht0 : 0 < t := by linarith
  have hT₀0 : 0 < T₀ := by linarith
  have htM : t ≤ (2 * K * F.U) ^ M := ht2.trans hrange
  have hrM : r ≤ (2 * K * F.U) ^ M := by
    refine le_trans ?_ (htT.trans htM)
    nlinarith
  rw [← hr]
  refine ⟨hrM, ?_⟩
  rcases lt_or_ge F.U ((2 * K) ^ (C₁ + C₂)) with hsmall | hlarge
  · -- small `U`
    refine (hLM n S V K hn hK hVe F F hF hF rfl b u₁ u₂ hb hmin r χ y hr.symm.le hrM hχ).1.trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : F.U ^ (threeKappa β / 100) ≤ F.U ^ (-(threeKappa β / 3)) * F.U := by
      conv_rhs => rw [← Real.rpow_one F.U, ← Real.rpow_mul hU0.le, one_mul, ← Real.rpow_add hU0]
      exact hUm (by linarith)
    calc _ ≤ (2 * K) ^ C₄ * (F.U ^ (-(threeKappa β / 3)) * (2 * K) ^ (C₁ + C₂)) := by
          refine mul_le_mul_of_nonneg_left (e1.trans ?_) (by positivity)
          gcongr
      _ = (2 * K) ^ (C₄ + (C₁ + C₂)) * F.U ^ (-(threeKappa β / 3)) := by
          rw [Real.rpow_add hK0 C₄]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hKm (by linarith)) (by positivity)
  -- large `U`
  obtain ⟨i, hi0, hiN, hi1, hi2, hi3⟩ := hCL n S V K hn hK hVe G (fun j hj => by
    rw [hG0]; exact hG1 j hj) hG2 (by rw [hG0]; exact (hKm (by linarith)).trans hlarge)
  rw [hG0] at hi1 hi2 hi3
  have hGi := (hG1 i hiN).2
  have hbelow : IsChainBelow V 𝔟.compare (cN c N) i F (G i) := by
    have := isChainBelow_of_chain G i (fun k hk => (hG1 k (hk.trans hiN)).2)
      fun k hk => hG2 k (hk.trans_le hiN)
    rwa [hG0] at this
  have hχ0 : IsKernel 0 χ := ⟨hχ.contDiff, hχ.hasCompactSupport, hχ.support,
    fun k hk => hχ.deriv_le k (hk.trans (Nat.zero_le _))⟩
  have hTt : (T₀ / t) ^ (9 / 20 : ℝ) ≤ F.U ^ (-(9 * threeKappa β / 20)) := by
    have e1 : T₀ / t ≤ F.U ^ (-threeKappa β) := by
      rw [htdef, dyadicTime, Real.rpow_neg hU0.le, div_le_iff₀ (by positivity)]
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
      gcongr
    refine (Real.rpow_le_rpow (by positivity) e1 (by norm_num)).trans (le_of_eq ?_)
    rw [← Real.rpow_mul hU0.le]
    congr 1; ring
  have key := hSV 𝔟 s (cN c N) n S V K hn hK F F m κ₀ hmass hF b u₁ u₂ hb hmin r t χ y
    (ENNReal.ofReal ((2 * K) ^ C₂ * F.U ^ (-(2 * threeKappa β / 5))))
    (lossFactor K F.U C₃ (threeKappa β / 100) * ENNReal.ofReal ((T₀ / t) ^ (9 / 20 : ℝ)))
    (by linarith) hχ0 fun side b₁ hb₁ p u hu => ⟨?_, ?_⟩
  · refine key.trans ?_
    rw [lossFactor, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity), ← ENNReal.ofReal_mul hC₅]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : (2 * K) ^ C₂ * F.U ^ (-(2 * threeKappa β / 5)) ≤
        (2 * K) ^ (C₂ + C₃) * F.U ^ (-(threeKappa β / 3)) := hKU (by linarith) (by linarith)
    have e2 : (2 * K) ^ C₃ * F.U ^ (threeKappa β / 100) * (T₀ / t) ^ (9 / 20 : ℝ) ≤
        (2 * K) ^ (C₂ + C₃) * F.U ^ (-(threeKappa β / 3)) := by
      calc _ ≤ (2 * K) ^ C₃ * F.U ^ (threeKappa β / 100) * F.U ^ (-(9 * threeKappa β / 20)) := by
            gcongr
        _ = (2 * K) ^ C₃ * F.U ^ (threeKappa β / 100 + -(9 * threeKappa β / 20)) := by
            rw [mul_assoc, ← Real.rpow_add hU0]
        _ ≤ _ := hKU (by linarith) (by linarith)
    have e3 : C₅ ≤ (2 * K) ^ (2 * C₅) := by
      have := WalkW7.add_mul_rpow_le (b := 2 * K) (by linarith) hC₅ le_rfl le_rfl le_rfl
      simpa using this
    calc _ ≤ (2 * K) ^ (2 * C₅) * ((2 * K) ^ (C₂ + C₃) * F.U ^ (-(threeKappa β / 3)) +
          (2 * K) ^ (C₂ + C₃) * F.U ^ (-(threeKappa β / 3))) := by gcongr
      _ = (2 * K) ^ (2 * C₅) * (2 * K) ^ (C₂ + C₃) * 2 * F.U ^ (-(threeKappa β / 3)) := by ring
      _ ≤ (2 * K) ^ (2 * C₅) * (2 * K) ^ (C₂ + C₃) * (2 * K) ^ (1 : ℝ) *
          F.U ^ (-(threeKappa β / 3)) := by rw [Real.rpow_one]; gcongr; linarith
      _ = (2 * K) ^ (2 * C₅ + (C₂ + C₃) + 1) * F.U ^ (-(threeKappa β / 3)) := by
          rw [Real.rpow_add hK0 (2 * C₅ + (C₂ + C₃)), Real.rpow_add hK0 (2 * C₅)]
      _ ≤ _ := hKU (by linarith) le_rfl
  · -- the variance at the time `t`
    rw [meanEnergy_eq_slopeSq hF m κ₀ side hu, ← ENNReal.ofReal_mul (by positivity),
      ← Level.unitTest_eq_testFlux, hr]
    refine hFS i hiN n S V K F (G i) m κ₀ t side χ b₁
      ⟨hn, hK, hmass, by rw [← hr]; exact htT, htM, hχ, hb₁⟩ hGi hbelow
      ((hKm (by linarith)).trans hlarge) hi1 hi2 hi3 (by rw [← hr]; exact ht1)
      (by rw [← hr]; exact ht2) y p ?_
    rw [htdef]
    exact slopeEnergy_le_of_hasDecay hF hK hdec side p j
  · -- the remainder
    have h2 := (hLF n S V K hn hK F F m κ₀ hmass hF rfl r χ y hr.symm.le hrM hχ).2 T₀ hT₀1 hdec
    have h3 := h2.1 (if side then -1 else 1) (by cases side <;> simp) b₁
      (by cases side <;> simpa [Level.sideForm] using hb₁) p u
      (by cases side
          · simpa [Level.sideEnv] using hu
          · have : ¬ ((-1 : ℝ) = 1) := by norm_num
            simpa [Level.sideEnv, this] using hu) j
      (by rw [neg_zero, Real.rpow_zero, one_mul, ← hr, ← htdef]; exact htT)
      (by rw [← htdef]; exact htM)
    rw [← htdef] at h3
    cases side
    · simpa [Level.sideEnv] using h3
    · have : ¬ ((-1 : ℝ) = 1) := by norm_num
      simpa [Level.sideEnv, this] using h3

/-! ## The means of the two fields -/

/-- The conclusion of AC20d for one length: both means, with one constant. -/
def MeanGain (𝔟 : CompactBase) (β : ℝ) (k : ℕ) (ρ : Vec 3 → ℝ) (c E C : ℝ) : Prop :=
  ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv 3 S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level 3 n S, IsLevel V c F →
    ∀ b u₁ u₂, F.form b = 1 → IsMinimizer V F b u₁ u₂ →
    ∀ χ : Vec 3 → ℝ, IsKernel k χ → ∀ x : Vec 3,
      let L := F.L β (1 / 2) E K
      meanNormSq V (fun s => F.A *ᵥ kernelMean χ L (minGrad b u₁ u₂ s) x) ≤
        ENNReal.ofReal ((2 * K) ^ C * F.U ^ (1 - threeKappa β / 3)) ∧
      meanNormSq V (fun s => F.A⁻¹ *ᵥ kernelMean χ L
          (fun y => minFlux F ρ b u₁ u₂ s y - F.Km *ᵥ minGrad b u₁ u₂ s y) x) ≤
        ENNReal.ofReal ((2 * K) ^ C * F.U ^ (-(threeKappa β / 3)))

/-- The gain at the constant `E'` gives the gain at every smaller constant `E`. -/
theorem MeanGain.of_le {𝔟 : CompactBase} {β : ℝ} {k : ℕ} {ρ : Vec 3 → ℝ} {c E E' C : ℝ}
    (hE : E ≤ E') (h : MeanGain 𝔟 β k ρ c E' C) :
    MeanGain 𝔟 β k ρ c E ((E' - E) * (2 * (3 + k)) + C) := by
  intro n S _ _ V K hn hK hVe F hF b u₁ u₂ hb hmin χ hχ x L
  have hK2 : 1 ≤ 2 * K := by linarith
  have hK0 : 0 < 2 * K := by linarith
  have hU0 : 0 < F.U := by linarith [hF.one_le]
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (2 * K) ^ (E' - E) := ⟨_, rfl⟩
  have hσ1 : 1 ≤ σ := hσ ▸ Real.one_le_rpow hK2 (by linarith)
  have hL : σ • L = F.L β (1 / 2) E' K := by
    rw [Level.L, F.radius_add (by linarith : 0 < K) β (1 / 2) E E', ← hσ, mul_smul]; rfl
  have hr0 : 0 < F.radius β (1 / 2) E K := by
    have hM : F.M.PosDef := hF.isMeanMatrix.posDef.smul (Real.sqrt_pos.2 hU0)
    have hop : 0 < opNorm F.M := norm_pos_iff.2 fun h0 => by
      have h1 : F.M = 0 :=
        (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)).injective (by simpa using h0)
      have h2 := hM.det_pos
      simp [h1] at h2
    unfold Level.radius
    positivity
  have hdet : IsUnit L.det := (((Level.posDef_A hF).smul hr0).det_pos).ne'.isUnit
  have hsq : (σ ^ (3 + k)) ^ 2 = (2 * K) ^ ((E' - E) * (2 * (3 + k))) := by
    rw [← pow_mul, hσ, ← Real.rpow_natCast, ← Real.rpow_mul hK0.le]
    congr 1; push_cast; ring
  have hmul : ∀ y : ℝ, (2 * K) ^ ((E' - E) * (2 * (3 + k)) + C) * y =
      (σ ^ (3 + k)) ^ 2 * ((2 * K) ^ C * y) := fun y => by
    rw [hsq, Real.rpow_add hK0]; ring
  obtain ⟨h1, h2⟩ := h n S V K hn hK hVe F hF b u₁ u₂ hb hmin _ (hχ.rescale hσ1) x
  rw [← hL] at h1 h2
  constructor
  · simp only [kernelMean_rescale (k := k) χ hdet hσ1, mulVec_smul]
    rw [meanNormSq_smul, hmul, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right h1 _
  · simp only [kernelMean_rescale (k := k) χ hdet hσ1, mulVec_smul]
    rw [meanNormSq_smul, hmul, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right h2 _

/-- AC20d with C18.3, for the two fields. -/
theorem GainOneLength_of (hCh : ChainExistence.Stmt) (hLE : LevelEnvironment.Stmt)
    (hD : EllipsoidDecay.Stmt) (hG : GridHitting.Stmt) (hV : FirstSizeVariance.Stmt)
    (hCL : ComparisonLevel.Stmt) (hCR : ComparisonRatios.Stmt) (hLF : LowerLevelFields.Stmt)
    (hLM : LowerLevelMeans.Stmt) (hSC : SampleComponents.Stmt) : GainOneLength.Stmt := by
  intro 𝔟 E₀ β m₀ hκ' hE₀ hsh hm₀ hcb ρ hρ c E hc _
  have hβ := hsh.half_lt
  have hκ := threeKappa_pos hβ
  have hκ5 := threeKappa_le hβ
  obtain ⟨c', hc', hlev, hgain⟩ := exists_sample_gain hCh hLE hD hG hV hCL hCR hLF hLM hSC 𝔟 E₀ β
    m₀ hκ' hE₀ hsh hm₀ hcb ρ hρ c hc
  obtain ⟨E', hE'⟩ : ∃ E', E' = max E (E₀ (1 / 2) c') := ⟨_, rfl⟩
  have hEE : E ≤ E' := hE' ▸ le_max_left _ _
  have hE1 : E₀ (1 / 2) c' ≤ E' := hE' ▸ le_max_right _ _
  obtain ⟨C₁, M, hC₁, hM, hgain⟩ := hgain E' hE1
  obtain ⟨C₂, hC₂, hLM⟩ := hLM 3 𝔟 E₀ β (1 / 2) m₀ le_rfl hκ' hE₀ hsh hm₀ hcb c' E' hc' hE1 ρ
    hρ 0 M (threeKappa β / 100) hM (by positivity)
  have main : MeanGain 𝔟 β (m₀ + 5) ρ c E' (2 * C₂ + C₁ + C₂ + 1) := by
    intro n S _ _ V K hn hK hVe F hF₀ b u₁ u₂ hb hmin χ hχ x L
    have hF := hlev n S V K hn hK hVe F hF₀
    have hU1 := hF.one_le
    have hU0 : 0 < F.U := by linarith
    have hK2 : 1 ≤ 2 * K := by linarith
    have hK0 : 0 < 2 * K := by linarith
    obtain ⟨hrM, hR⟩ := hgain n S V K hn hK hVe F hF₀ b u₁ u₂ hb hmin χ hχ x
    have hr := (hE₀.one_level β (1 / 2) c' E' hsh hc' hE1 n S V K hn hK hVe F hF).1
    have key := (hLM n S V K hn hK hVe F F hF hF rfl b u₁ u₂ hb hmin _ χ x le_rfl hrM hχ).2
    have hKU : ∀ {a a' x x' : ℝ}, a ≤ a' → x ≤ x' →
        (2 * K) ^ a * F.U ^ x ≤ (2 * K) ^ a' * F.U ^ x' := fun h h' =>
      mul_le_mul (Real.rpow_le_rpow_of_exponent_le hK2 h) (Real.rpow_le_rpow_of_exponent_le hU1 h')
        (by positivity) (by positivity)
    have hsum : ENNReal.ofReal C₂ *
          sampleVariance V F F b u₁ u₂ (F.radius β (1 / 2) E' K) χ x +
        lossFactor K F.U C₂ (threeKappa β / 100) *
          ENNReal.ofReal (F.U / F.radius β (1 / 2) E' K ^ 2) ≤
        ENNReal.ofReal ((2 * K) ^ (2 * C₂ + C₁ + C₂ + 1) * F.U ^ (-(threeKappa β / 3))) := by
      refine (add_le_add (mul_le_mul_right hR _) le_rfl).trans ?_
      have hq : F.U / F.radius β (1 / 2) E' K ^ 2 ≤ F.U ^ (1 - 2 * β) := by
        have e1 : (F.U ^ β) ^ 2 = F.U ^ (2 * β) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hU0.le]; congr 1; push_cast; ring
        rw [Real.rpow_sub hU0, Real.rpow_one, ← e1]
        gcongr
      rw [lossFactor, ← ENNReal.ofReal_mul hC₂, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e2 : C₂ ≤ (2 * K) ^ (2 * C₂) := by
        have := WalkW7.add_mul_rpow_le (b := 2 * K) (by linarith) hC₂ le_rfl le_rfl le_rfl
        simpa using this
      have e3 : C₂ * ((2 * K) ^ C₁ * F.U ^ (-(threeKappa β / 3))) ≤
          (2 * K) ^ (2 * C₂ + C₁ + C₂) * F.U ^ (-(threeKappa β / 3)) := by
        calc _ ≤ (2 * K) ^ (2 * C₂) * ((2 * K) ^ C₁ * F.U ^ (-(threeKappa β / 3))) := by gcongr
          _ = (2 * K) ^ (2 * C₂ + C₁) * F.U ^ (-(threeKappa β / 3)) := by
              rw [Real.rpow_add hK0]; ring
          _ ≤ _ := hKU (by linarith) le_rfl
      have e4 : (2 * K) ^ C₂ * F.U ^ (threeKappa β / 100) *
          (F.U / F.radius β (1 / 2) E' K ^ 2) ≤
          (2 * K) ^ (2 * C₂ + C₁ + C₂) * F.U ^ (-(threeKappa β / 3)) := by
        calc _ ≤ (2 * K) ^ C₂ * F.U ^ (threeKappa β / 100) * F.U ^ (1 - 2 * β) := by gcongr
          _ = (2 * K) ^ C₂ * F.U ^ (threeKappa β / 100 + (1 - 2 * β)) := by
              rw [mul_assoc, ← Real.rpow_add hU0]
          _ ≤ _ := hKU (by linarith) (by linarith)
      calc _ ≤ 2 * ((2 * K) ^ (2 * C₂ + C₁ + C₂) * F.U ^ (-(threeKappa β / 3))) := by
            linarith
        _ ≤ (2 * K) * ((2 * K) ^ (2 * C₂ + C₁ + C₂) * F.U ^ (-(threeKappa β / 3))) := by
            gcongr; linarith
        _ = _ := by rw [Real.rpow_add hK0 (2 * C₂ + C₁ + C₂), Real.rpow_one]; ring
    have key := key.trans hsum
    constructor
    · have h1 := le_self_add.trans key
      have hUne : ENNReal.ofReal F.U ≠ 0 := (ENNReal.ofReal_pos.2 hU0).ne'
      rw [ENNReal.ofReal_inv_of_pos hU0, ← ENNReal.div_eq_inv_mul,
        ENNReal.div_le_iff hUne ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul (by positivity)] at h1
      refine h1.trans (le_of_eq ?_)
      rw [sub_eq_add_neg, Real.rpow_add hU0, Real.rpow_one]
      congr 1; ring
    · have h2 := le_add_self.trans key
      rwa [div_self hU0.ne', ENNReal.ofReal_one, one_mul] at h2
  exact ⟨_, add_nonneg (mul_nonneg (sub_nonneg.2 hEE) (by positivity)) (by positivity),
    main.of_le hEE⟩

end HDHC
