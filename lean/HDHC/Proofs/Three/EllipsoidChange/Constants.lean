module

public import HDHC.Proofs.Three.EllipsoidChange.Regions
public import HDHC.Proofs.Compact.SampleVarianceSplit

/-!
# Numbers, monotonicity and orientations for the change estimate

The region of the masses, the powers of the losses, and elementary facts on the definitions of
`Defs/Three/Change.lean`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.EllChange

variable {d n : ℕ}

/-! ## Monotonicity -/

theorem IsCellCut.mono {D N N' : Set (Fin d → ℤ)} {b b' : ℝ} {χ : Vec d → ℝ}
    (h : IsCellCut D N b χ) (hN : N ⊆ N') (hb : b ≤ b') : IsCellCut D N' b' χ where
  contDiff := h.contDiff
  nonneg := h.nonneg
  le_one := h.le_one
  eq_one := h.eq_one
  eq_zero z hz := h.eq_zero z fun hc => hz (hN hc)
  lipschitz y y' := (h.lipschitz y y').trans (mul_le_mul_of_nonneg_right hb (eucDist_nonneg _ _))

theorem IsCutSmoothing.mono {K : Mat d} {p : Vec d} {t P P' : ℝ} {χ s : Vec d → ℝ}
    {m v : Contact d n → ℝ} (h : IsCutSmoothing K p t P χ s m v) (hP : P ≤ P') :
    IsCutSmoothing K p t P' χ s m v where
  contDiff := h.contDiff
  mass_le := h.mass_le.trans (ENNReal.ofReal_le_ofReal hP)
  oscillation := by
    obtain ⟨ρ, h0, h1, h2⟩ := h.oscillation
    exact ⟨ρ, h0, h1.trans (ENNReal.ofReal_le_ofReal hP), h2⟩

/-- The bounds do not see the sign of the skew matrix. -/
theorem IsCutSmoothing.neg {K : Mat d} {p : Vec d} {t P : ℝ} {χ s : Vec d → ℝ}
    {m v : Contact d n → ℝ} (h : IsCutSmoothing (-K) p t P χ s m v) :
    IsCutSmoothing K p t P χ s m v where
  contDiff := h.contDiff
  mass_le := h.mass_le
  oscillation := by
    have e : ∀ w : Vec d, vecNormSq (-K *ᵥ w) = vecNormSq (K *ᵥ w) := fun w => by
      simp [neg_mulVec, vecNormSq, vecDot]
    simpa only [e] using h.oscillation

theorem IsSlopeCorrection.mono {U t P P' : ℝ} {A : (Fin d → ℤ) → CellMap d n}
    {m : Contact d n → ℝ} {a c : (Fin d → ℤ) → Vec d} {N N' : Set (Fin d → ℤ)}
    {y : Contact d n → ℝ} {h : (Fin d → ℤ) → Terminal d n → ℝ}
    (H : IsSlopeCorrection U t P A m a c N y h) (hP : P ≤ P') (hN : N ⊆ N') :
    IsSlopeCorrection U t P' A m a c N' y h where
  isCorrection :=
    { isCurrentField := H.isCorrection.isCurrentField
      current_eq_zero := fun z hz => H.isCorrection.current_eq_zero z fun hc => hz (hN hc)
      volt_eq_zero := fun z hz => H.isCorrection.volt_eq_zero z fun hc => hz (hN hc) }
  price_le := H.price_le.trans (ENNReal.ofReal_le_ofReal hP)
  mass_le := H.mass_le.trans (ENNReal.ofReal_le_ofReal hP)

/-! ## Orientations -/

section Side

variable {S : Type*} [MeasurableSpace S] (F : Level d n S) (V : CellEnv d S)
  (m : Sample d S → Contact d n → ℝ) (κ₀ : ℝ) (side : Bool)

theorem sideEnv_not_field (x : Sample d S) : (F.sideEnv V m κ₀ (!side)).field x =
    fun z => ((F.sideEnv V m κ₀ side).field x z)ᵀ := by
  cases side
  · rfl
  · funext z
    exact (transpose_transpose _).symm

omit [MeasurableSpace S] in
theorem sideSkew_not : F.sideSkew (!side) = -F.sideSkew side := by
  cases side <;> simp [Level.sideSkew]

omit [MeasurableSpace S] in
theorem isSkewMat_sideSkew (h : IsSkewMat F.Km) : IsSkewMat (F.sideSkew side) := by
  cases side
  · exact h
  · simp only [IsSkewMat, Level.sideSkew, transpose_neg] at h ⊢
    rw [h]

theorem sideEnv_facts : (F.sideEnv V m κ₀ side).law = V.law ∧ (F.sideEnv V m κ₀ side).mass = m ∧
    (F.sideEnv V m κ₀ side).rateBound = κ₀ ∧
    ∀ x z, (F.sideEnv V m κ₀ side).weights x z = V.weight (x z) := by
  cases side <;> exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

theorem sideEnv_volt (p : Vec d) (t : ℝ) (x : Sample d S) :
    (F.sideEnv V m κ₀ side).volt p t x =
      affineVolt κ₀ t ((F.sideEnv V m κ₀ side).field x) (m x) p ∧
    (F.sideEnv V m κ₀ side).corr p t x =
      affineCorr κ₀ t ((F.sideEnv V m κ₀ side).field x) (m x) p := by
  cases side <;> exact ⟨rfl, rfl⟩

theorem containsChanges_side {D : Set (Fin d → ℤ)} {x₁ x₂ : Sample d S}
    (h : ContainsChanges D (F.field x₁) (F.field x₂) (m x₁) (m x₂)) :
    ContainsChanges D ((F.sideEnv V m κ₀ side).field x₁) ((F.sideEnv V m κ₀ side).field x₂)
      (m x₁) (m x₂) := by
  intro z hz
  obtain ⟨h1, h2⟩ := h z hz
  refine ⟨?_, h2⟩
  cases side
  · exact h1
  · exact congrArg Matrix.transpose h1

end Side

/-! ## Sums -/

/-- A finite sum of real numbers against a sum in `[0, ∞]` over a larger set. -/
theorem sum_le_toReal {N : Finset (Fin d → ℤ)} {D : Set (Fin d → ℤ)}
    (hN : (N : Set (Fin d → ℤ)) ⊆ D) {f : (Fin d → ℤ) → ℝ} {g : (Fin d → ℤ) → ℝ≥0∞}
    (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, ENNReal.ofReal (f z) ≤ g z) (hfin : ∑' z : D, g z ≠ ∞) :
    ∑ z ∈ N, f z ≤ (∑' z : D, g z).toReal := by
  refine (ENNReal.ofReal_le_iff_le_toReal hfin).1 ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun z _ => hf z, ← Finset.tsum_subtype']
  exact (ENNReal.tsum_le_tsum fun z : (N : Set (Fin d → ℤ)) => hg z).trans
    (ENNReal.tsum_mono_subtype g hN)

theorem tsum_ne_top {D : Set (Fin d → ℤ)} (hD : D.Finite) {g : (Fin d → ℤ) → ℝ≥0∞}
    (hg : ∀ z, g z ≠ ∞) : ∑' z : D, g z ≠ ∞ := by
  have := hD.fintype
  rw [tsum_fintype]
  exact ENNReal.sum_ne_top.2 fun z _ => hg z

/-! ## Powers -/

/-- The radius of the region in which the masses and the weights are controlled. -/
theorem region_le {T a b : ℝ} (hT : 2 ≤ T) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    T ^ a + T ^ b + 1 / 2 ≤ T ^ (a + b + 2) := by
  have hT0 : 0 < T := by linarith
  have h1 : 1 ≤ T ^ a := Real.one_le_rpow (by linarith) ha
  have h2 : 1 ≤ T ^ b := Real.one_le_rpow (by linarith) hb
  rw [Real.rpow_add hT0, Real.rpow_add hT0, Real.rpow_two]
  have h3 : 1 ≤ T ^ a * T ^ b := one_le_mul_of_one_le_of_one_le h1 h2
  have h4 : T ^ a ≤ T ^ a * T ^ b := le_mul_of_one_le_right (by linarith) h2
  have h5 : T ^ b ≤ T ^ a * T ^ b := le_mul_of_one_le_left (by linarith) h1
  have h6 : 4 ≤ T ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h6 (by linarith : 0 ≤ T ^ a * T ^ b)]

/-- The powers in the main term, with `δ' = δ / (2 c + 4)`. -/
theorem main_count {b T C δ c : ℝ} (hb : 2 ≤ b) (hT : 1 ≤ T) (hc : 1 ≤ c) :
    (21 * c * (b ^ C * T ^ (δ / (2 * c + 4))) ^ (c + 2)) ^ 2 ≤
      b ^ (C * (2 * c + 4) + 441 * c ^ 2) * T ^ δ := by
  have hb0 : 0 < b := by linarith
  have hT0 : 0 < T := by linarith
  have h1 : ((b ^ C * T ^ (δ / (2 * c + 4))) ^ (c + 2)) ^ 2 = b ^ (C * (2 * c + 4)) * T ^ δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.mul_rpow (by positivity)
      (by positivity), ← Real.rpow_mul hb0.le, ← Real.rpow_mul hT0.le]
    congr 2
    · push_cast; ring
    · push_cast; field_simp; ring
  have h2 : 441 * c ^ 2 ≤ b ^ (441 * c ^ 2) := by
    have h3 := one_add_mul_self_le_rpow_one_add (s := 1) (by norm_num) (p := 441 * c ^ 2)
      (by nlinarith)
    refine le_trans (by linarith) (h3.trans ?_)
    exact Real.rpow_le_rpow (by norm_num) (by linarith) (by positivity)
  rw [mul_pow, h1, Real.rpow_add hb0, show (21 * c) ^ 2 = 441 * c ^ 2 by ring]
  calc 441 * c ^ 2 * (b ^ (C * (2 * c + 4)) * T ^ δ) ≤
        b ^ (441 * c ^ 2) * (b ^ (C * (2 * c + 4)) * T ^ δ) := by gcongr
    _ = _ := by ring

/-- `(2K)^C' T^δ ≤ (2K)^C T^δ` for `C' ≤ C`. -/
theorem loss_le {b T C C' δ : ℝ} (hb : 1 ≤ b) (hT : 0 ≤ T) (h : C' ≤ C) :
    b ^ C' * T ^ δ ≤ b ^ C * T ^ δ :=
  mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hb h) (Real.rpow_nonneg hT _)

/-- The probability of the union of three exceptional events and a null set. -/
theorem measure_compl_le {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {g₁ g₂ g₃ g : Set Ω}
    {b T w C₁ C₂ C₃ C : ℝ} (hb : 2 ≤ b) (hT : 0 < T) (h0₁ : 0 ≤ C₁) (h0₂ : 0 ≤ C₂) (h0₃ : 0 ≤ C₃)
    (hC : C₁ + C₂ + C₃ + 2 ≤ C) (h₁ : Q g₁ᶜ ≤ ENNReal.ofReal (b ^ C₁ * T ^ (-w)))
    (h₂ : Q g₂ᶜ ≤ ENNReal.ofReal (b ^ C₂ * T ^ (-w)))
    (h₃ : Q g₃ᶜ ≤ ENNReal.ofReal (b ^ C₃ * T ^ (-w))) (h : Q gᶜ = 0) :
    Q (g₁ ∩ g₂ ∩ g₃ ∩ g)ᶜ ≤ ENNReal.ofReal (b ^ C * T ^ (-w)) := by
  have hb0 : 0 < b := by linarith
  have hb1 : 1 ≤ b := by linarith
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = C₁ + C₂ + C₃ := ⟨_, rfl⟩
  have hbd : ∀ {C'}, C' ≤ C₀ → ENNReal.ofReal (b ^ C' * T ^ (-w)) ≤
      ENNReal.ofReal (b ^ C₀ * T ^ (-w)) := fun h =>
    ENNReal.ofReal_le_ofReal (loss_le hb1 hT.le h)
  rw [Set.compl_inter, Set.compl_inter, Set.compl_inter]
  refine (measure_union_le _ _).trans ?_
  rw [h, add_zero]
  refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans (add_le_add
    (h₁.trans (hbd (by linarith))) (h₂.trans (hbd (by linarith)))))
    (h₃.trans (hbd (by linarith)))).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ = 3 * (b ^ C₀ * T ^ (-w)) := by ring
    _ ≤ b ^ (2 : ℝ) * (b ^ C₀ * T ^ (-w)) := by
        gcongr
        rw [Real.rpow_two]
        nlinarith
    _ = b ^ (C₀ + 2) * T ^ (-w) := by rw [Real.rpow_add hb0]; ring
    _ ≤ _ := loss_le hb1 hT.le (by linarith)

/-- The matrix `L_U` is positive definite and its shortest radius is at least one. -/
theorem levelL_facts {𝔟 : CompactBase} {E₀ : ℝ → ℝ → ℝ} {β e c E K : ℝ} (hd : 1 ≤ d)
    (hth : IsThreshold d 𝔟 E₀) (hsh : IsShape β e) (hc : 1 ≤ c) (hE : E₀ e c ≤ E) {S : Type}
    [MeasurableSpace S] [StandardBorelSpace S] {V : CellEnv d S} (hn : 1 ≤ n) (hK : 1 < K)
    (hV : IsCellEnv 𝔟 K V) {F : Level d n S} (hF : IsLevel V c F) :
    (F.L β e E K).PosDef ∧ HasRadiusGE (F.L β e E K) 1 ∧ F.U ≤ F.U * F.radius β e E K ^ 2 := by
  obtain ⟨hrad, hrad2, -⟩ := hth.one_level β e c E hsh hc hE n S V K hn hK hV F hF
  have hU := hF.one_le
  have hr0 : 0 < F.radius β e E K := (Real.rpow_pos_of_pos (by linarith) _).trans_le hrad
  refine ⟨(CompactK12.posDef_levelA hF).smul hr0, fun w => ?_, (H4.one_le_radius hsh hU hrad).2⟩
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (vecNormSq_nonneg w)) (hrad2 w)
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : 1 ≤ F.U ^ β := Real.one_le_rpow hU (by linarith [hsh.half_lt])
  rw [one_pow]
  exact one_le_pow₀ (by nlinarith)

/-- All enlargements of the proof, with one factor `(2K)^G`, are in a ball of polynomial radius. -/
theorem enlargements {L : Mat d} (hL : L.PosDef) (hr : HasRadiusGE L 1) {b T G₁ G₂ G M' qL M₃ : ℝ}
    (hb : 2 ≤ b) (hbT : b ≤ T) (hG₁ : 0 ≤ G₁) (hG₂ : 0 ≤ G₂) (hG : G = G₁ + G₂ + (3 * (d : ℝ) + 2))
    (hM' : 0 ≤ M') (hqL : 0 ≤ qL) (hLq : opNorm L ≤ T ^ qL) (hM₃ : M' + (G + qL) + 2 ≤ M₃)
    {D : Set (Fin d → ℤ)} {z₀ : Fin d → ℤ} (hD : D ⊆ latticeBall z₀ (T ^ M')) :
    ∃ N : Finset (Fin d → ℤ), (N : Set (Fin d → ℤ)) = enlargeCells (b ^ G₂ • L) D ∧ D ⊆ N ∧
      ((N.biUnion (latticeBox 3) : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) ⊆
        enlargeCells (b ^ G • L) D ∧
      enlargeCells (b ^ G₁ • L) (N : Set (Fin d → ℤ)) ⊆ enlargeCells (b ^ G • L) D ∧
      (enlargeCells (b ^ G • L) D).Finite ∧
      enlargeCells (b ^ G • L) D ⊆ latticeBall z₀ (T ^ M₃) := by
  have hb0 : ∀ a : ℝ, 0 < b ^ a := fun a => Real.rpow_pos_of_pos (by linarith) a
  have hT0 : 0 < T := by linarith
  have hTM : 0 ≤ T ^ M' := Real.rpow_nonneg hT0.le _
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  have hNf := finite_enlargeCells (b ^ G₂ • L) hTM hD
  have hfac := factor_le (d := d) hb hG₁ hG₂
  rw [← hG] at hfac
  refine ⟨hNf.toFinset, hNf.coe_toFinset, fun z hz => ?_, fun z hz => ?_, ?_,
    finite_enlargeCells _ hTM hD, fun z hz => ?_⟩
  · rw [hNf.coe_toFinset]
    exact mem_enlargeCells.2 ⟨z, hz, 0, fun i => by simp, 0, by simp [vecNormSq, vecDot], by simp⟩
  · obtain ⟨z', hz', hzz⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hz)
    refine enlargeCells_mono L D (add_nonneg (hb0 _).le (by positivity)) ?_
      (latticeBox_enlargeCells hL hr D (hb0 G₂) (hNf.mem_toFinset.1 hz') hzz)
    linarith [hb0 G₁]
  · rw [hNf.coe_toFinset]
    refine (enlargeCells_comp hL hr D (hb0 _) (hb0 _)).trans
      (enlargeCells_mono L D (add_nonneg (add_pos (hb0 _) (hb0 _)).le hd0) ?_)
    push_cast at hfac
    linarith
  · have hLT : opNorm (b ^ G • L) ≤ T ^ (G + qL) := by
      have e : opNorm (b ^ G • L) = b ^ G * opNorm L := by
        unfold opNorm
        rw [map_smul, norm_smul, Real.norm_of_nonneg (hb0 _).le]
      rw [e, Real.rpow_add hT0]
      exact mul_le_mul (Real.rpow_le_rpow (by linarith) hbT hG0) hLq (norm_nonneg _)
        (Real.rpow_nonneg hT0.le _)
    rw [LongRecord.mem_latticeBall (Real.rpow_nonneg hT0.le _)]
    intro i
    refine (LongRecord.enlarge_subset hTM hD hz i).trans ?_
    have h1 := region_le (hb.trans hbT) hM' (add_nonneg hG0 hqL)
    have h2 : T ^ (M' + (G + qL) + 2) ≤ T ^ M₃ :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hM₃
    linarith

end HDHC.EllChange
