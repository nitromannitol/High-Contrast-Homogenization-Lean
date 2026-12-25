module

public import HDHC.Proofs.Exterior.Surface
public import HDHC.Statements.Compact.EarlierDecay
public import HDHC.Statements.Compact.LowerLevelMeans
public import HDHC.Statements.Exterior.LastTime
public import HDHC.Statements.Exterior.ObservedVariance
public import HDHC.Statements.Exterior.PairEnvironment
public import HDHC.Statements.Exterior.SurfaceLevelsFour
public import HDHC.Statements.Exterior.ThinVariance
public import HDHC.Statements.Exterior.VolumeBoundFour

/-!
# Assembly: the bound (9.3) for d = 4 from Proposition 9.1
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-! ## Elementary steps -/

/-- The first dyadic multiple of `T₀` that is at least `τ` is at most `2 τ`. -/
theorem exists_dyadicTime {T₀ τ : ℝ} (hT : 0 < T₀) (h : T₀ ≤ τ) :
    ∃ j : ℕ, τ ≤ dyadicTime T₀ j ∧ dyadicTime T₀ j ≤ 2 * τ := by
  classical
  have hex : ∃ j : ℕ, τ ≤ dyadicTime T₀ j := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (τ / T₀) (one_lt_two (α := ℝ))
    exact ⟨j, ((div_lt_iff₀ hT).1 hj).le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases hj : Nat.find hex with _ | j
  · simp only [dyadicTime, pow_zero, one_mul]
    linarith
  · have hlt := Nat.find_min hex (m := j) (by omega)
    simp only [dyadicTime, not_le, pow_succ] at hlt ⊢
    linarith

/-- The level one below a level, with the class constant of a chain of depth one. -/
theorem IsChainConst.exists_levelOne {d : ℕ} {𝔟 : CompactBase} {cN : ℝ → ℕ → ℝ}
    (hcN : IsChainConst d 𝔟 cN) {c : ℝ} (hc : 1 ≤ c) {n : ℕ} {S : Type} [MeasurableSpace S]
    [StandardBorelSpace S] {V : CellEnv d S} {K : ℝ} (hn : 1 ≤ n) (hK : 1 < K)
    (hV : IsCellEnv 𝔟 K V) {F : Level d n S} (hF : IsLevel V c F) :
    ∃ G : Level d n S, G.U = 1 ∧ IsLevel V (cN c 1) G ∧ IsReduction V 𝔟.compare G F := by
  obtain ⟨G, hG0, hG, hred⟩ := hcN.chain c 1 hc n S V K hn hK hV F hF
    (fun j => if j = 0 then F.U else 1) (by simp)
    (by
      intro i j hij
      by_cases hi : i = 0
      · by_cases hj : j = 0
        · simp [hi, hj]
        · simpa [hi, hj] using hF.one_le
      · have hj : j ≠ 0 := by omega
        simp [hi, hj])
    (by intro j; by_cases hj : j = 0 <;> simp [hj, hF.one_le])
  have h1 := hG 1 le_rfl
  have h0 := hred 0 one_pos
  rw [hG0] at h0
  exact ⟨G 1, by simpa using h1.1, h1.2, h0⟩

/-- The numbers in the last step: the bound of Proposition 9.1 and the remainder of C18.2 at the
time of E24d are together at most a power of `2K` times `U^{-4 s₀}`. -/
theorem thin_sum_le {k U C₁ C₂ ρ : ℝ} (hk : 2 ≤ k) (hU : 1 ≤ U) (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 ≤ C₂) (hρ : ρ ≤ U ^ (-(Exterior.alp / 3))) :
    C₁ * (k ^ C₂ * U ^ (-(1 / 200) : ℝ)) + k ^ C₁ * U ^ Exterior.sig * ρ ≤
      k ^ (C₁ + C₂ + 1) * U ^ (-(4 * Exterior.sig)) := by
  have hk0 : 0 < k := by linarith
  have hk1 : 1 ≤ k := by linarith
  have hU0 : 0 < U := by linarith
  have hP : 0 ≤ U ^ (-(4 * Exterior.sig)) := Real.rpow_nonneg hU0.le _
  have h1 : C₁ ≤ k ^ C₁ := by
    have hlog : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (x := 2) two_pos
      norm_num at this ⊢
      linarith
    have hq := Real.quadratic_le_exp_of_nonneg (x := C₁ * Real.log 2) (by positivity)
    have h2 : C₁ ≤ (2 : ℝ) ^ C₁ := by
      rw [Real.rpow_def_of_pos two_pos, mul_comm (Real.log 2)]
      nlinarith [sq_nonneg (C₁ * Real.log 2 - 1), mul_nonneg hC₁ (sub_nonneg.2 hlog)]
    exact h2.trans (Real.rpow_le_rpow two_pos.le hk hC₁)
  have h2 : U ^ (-(1 / 200) : ℝ) ≤ U ^ (-(4 * Exterior.sig)) :=
    Real.rpow_le_rpow_of_exponent_le hU (by norm_num [Exterior.sig])
  have h3 : U ^ Exterior.sig * ρ ≤ U ^ (-(4 * Exterior.sig)) := by
    calc U ^ Exterior.sig * ρ ≤ U ^ Exterior.sig * U ^ (-(Exterior.alp / 3)) := by gcongr
      _ = U ^ (Exterior.sig + -(Exterior.alp / 3)) := (Real.rpow_add hU0 _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hU (by norm_num [Exterior.sig, Exterior.alp])
  have h4 : k ^ C₁ * k ^ C₂ = k ^ (C₁ + C₂) := (Real.rpow_add hk0 _ _).symm
  have h5 : k ^ C₁ ≤ k ^ (C₁ + C₂) := Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
  have h6 : k ^ (C₁ + C₂ + 1) = k ^ (C₁ + C₂) * k := by
    rw [Real.rpow_add hk0, Real.rpow_one]
  have h7 : 0 ≤ k ^ (C₁ + C₂) := Real.rpow_nonneg hk0.le _
  calc C₁ * (k ^ C₂ * U ^ (-(1 / 200) : ℝ)) + k ^ C₁ * U ^ Exterior.sig * ρ
      ≤ k ^ C₁ * (k ^ C₂ * U ^ (-(4 * Exterior.sig))) +
          k ^ C₁ * U ^ (-(4 * Exterior.sig)) := by
        rw [mul_assoc (k ^ C₁) (U ^ Exterior.sig)]
        gcongr
    _ = (k ^ (C₁ + C₂) + k ^ C₁) * U ^ (-(4 * Exterior.sig)) := by rw [← h4]; ring
    _ ≤ (k ^ (C₁ + C₂) * k) * U ^ (-(4 * Exterior.sig)) := by
        gcongr
        nlinarith
    _ = _ := by rw [h6]

/-! ## E24c -/

/-- **E24c.** The bound (9.3) for the levels of `𝔑₄` with `m_U^{(2)} < U^κ`, from Proposition 9.1,
`ThinVariance`. For bounded levels it is C18.1; for large levels C16b gives DEC for the mass of
`PairEnvironment`, the time is that of E24d and `ObservedVariance` is C18.2. -/
theorem thinVarianceBound_of (hch : ChainExistence.Stmt) (hpair : PairEnvironment.Stmt)
    (hdecay : EarlierDecay.Stmt) (hlast : LastTime.Stmt) (hobs : ObservedVariance.Stmt)
    (hmeans : LowerLevelMeans.Stmt) (hthin : ThinVariance.Stmt) {𝔟 : CompactBase}
    {E₀ : ℝ → ℝ → ℝ} {m₀ : ℕ} (hκ : 2000 ≤ 𝔟.compare) (hE₀ : IsThreshold 4 𝔟 E₀) (hm : 2 ≤ m₀)
    (hcomp : CompactBound 4 𝔟 E₀ Exterior.bet (1 / 4) m₀) {γ : ℝ} {a₀ b : ℕ} {c₄ : ℝ}
    (hγ : 0 ≤ γ) (hγ1 : γ < 1) (hab : IsNodeScales 4 γ a₀ b) (hc₄ : 1 ≤ c₄) :
    HasVarianceBound 4 𝔟 E₀ (LevelClass.thin 4 γ b c₄) (m₀ + 6) := by
  intro c E hc hE
  have hsh : IsShape Exterior.bet (1 / 4) :=
    ⟨by norm_num [Exterior.bet, Exterior.eps], by norm_num [Exterior.bet, Exterior.eps], le_rfl,
      by norm_num⟩
  obtain ⟨cN, hcN⟩ := hch 4 𝔟 (by norm_num) hκ
  have hc₁ : 1 ≤ cN c 1 := by
    have := hcN.mono c hc (Nat.zero_le 1)
    rw [hcN.zero c hc] at this
    linarith
  obtain ⟨s, hs⟩ := hpair 4 𝔟 c (cN c 1) (by norm_num) hκ hc hc₁
  obtain ⟨C₀, δ₁, cw, hδ₁, -, hdec⟩ := hdecay 4 𝔟 E₀ Exterior.bet (1 / 4) m₀ le_rfl hκ hE₀ hsh
    (by norm_num [Exterior.bet, Exterior.eps]) hm hcomp c E hc hE s (1 / 2) (by norm_num)
    (by norm_num)
  obtain ⟨C₁, hC₁, hobs⟩ := hobs 4 𝔟 E₀ Exterior.bet (1 / 4) m₀ (by norm_num) hκ hE₀ hsh hm
    hcomp c E hc hE s 1 4 Exterior.sig (1 / 2) C₀ δ₁ cw (by norm_num) (by norm_num [Exterior.sig])
    (by norm_num) hδ₁
  obtain ⟨C₂, hC₂, hthin⟩ := hthin 𝔟 E₀ m₀ hκ hE₀ hm hcomp γ a₀ b c₄ hγ hγ1 hab hc₄ c (cN c 1) E
    s hc hc₁ hE
  obtain ⟨C₃, hC₃, hlast⟩ := hlast 4 𝔟 E₀ (by norm_num) hE₀ c E hc hE
  obtain ⟨ρ, hρ⟩ := exists_isBump 4
  obtain ⟨C₄, hC₄, hmeans⟩ := hmeans 4 𝔟 E₀ Exterior.bet (1 / 4) m₀ (by norm_num) hκ hE₀ hsh hm
    hcomp c E hc hE ρ hρ 1 4 1 (by norm_num) one_pos
  refine ⟨C₁ + C₂ + 1 + (C₄ + 2 * C₃), by positivity, ?_⟩
  intro n S _ _ V K hn hK hV F W hF hW hred hWU hcl hM b' u₁ u₂ hb hu l χ y hχ hl hl'
  have hk : (2 : ℝ) ≤ 2 * K := by linarith
  have hk0 : (0 : ℝ) < 2 * K := by linarith
  have hk1 : (1 : ℝ) ≤ 2 * K := by linarith
  have hU : 1 ≤ F.U := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have hP : 0 ≤ F.U ^ (-(4 * Exterior.sig)) := Real.rpow_nonneg hU0.le _
  have hchain : IsChainBelow V 𝔟.compare c 1 F W := ⟨W, hW, hred, rfl⟩
  have hkU : 2 * F.U ≤ 2 * K * F.U := by nlinarith
  have hkU1 : 1 ≤ 2 * K * F.U := by nlinarith
  -- powers `2 U^e` with `e ≤ 3` are at most `(2 K U)^4`
  have hpow : ∀ e : ℝ, 0 ≤ e → e ≤ 3 → 2 * F.U ^ e ≤ (2 * K * F.U) ^ (4 : ℝ) := by
    intro e he0 he
    calc 2 * F.U ^ e ≤ (2 * K * F.U) * (2 * K * F.U) ^ (3 : ℝ) := by
          refine mul_le_mul (by nlinarith) ?_ (by positivity) (by positivity)
          exact (Real.rpow_le_rpow_of_exponent_le hU he).trans
            (Real.rpow_le_rpow hU0.le (by nlinarith) (by norm_num))
      _ = (2 * K * F.U) ^ (4 : ℝ) := by
          rw [show (4 : ℝ) = 1 + 3 by norm_num, Real.rpow_add (by positivity), Real.rpow_one]
  have hlM : l ≤ (2 * K * F.U) ^ (4 : ℝ) :=
    hl'.trans (hpow _ (by norm_num [Exterior.sig]) (by norm_num [Exterior.sig]))
  rcases lt_or_ge F.U ((2 * K) ^ C₃) with hsmall | hlarge
  · -- bounded levels, C18.1
    refine (hmeans n S V K hn hK hV F W hF hW hchain b' u₁ u₂ hb hu l χ y hl hlM hχ).1.trans
      (ENNReal.ofReal_le_ofReal ?_)
    have h1 : F.U ^ (1 : ℝ) = F.U ^ (1 + 4 * Exterior.sig) * F.U ^ (-(4 * Exterior.sig)) := by
      rw [← Real.rpow_add hU0]
      ring_nf
    have h2 : F.U ^ (1 + 4 * Exterior.sig) ≤ (2 * K) ^ (2 * C₃) := by
      calc F.U ^ (1 + 4 * Exterior.sig) ≤ F.U ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hU (by norm_num [Exterior.sig])
        _ ≤ ((2 * K) ^ C₃) ^ (2 : ℝ) := Real.rpow_le_rpow hU0.le hsmall.le (by norm_num)
        _ = (2 * K) ^ (2 * C₃) := by rw [← Real.rpow_mul hk0.le, mul_comm C₃]
    calc (2 * K) ^ C₄ * F.U ^ (1 : ℝ)
        ≤ (2 * K) ^ C₄ * ((2 * K) ^ (2 * C₃) * F.U ^ (-(4 * Exterior.sig))) := by
          rw [h1]; gcongr
      _ = (2 * K) ^ (C₄ + 2 * C₃) * F.U ^ (-(4 * Exterior.sig)) := by
          rw [Real.rpow_add hk0]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)) hP
  · -- large levels
    obtain ⟨-, hT, -, hlen, hrem⟩ := hlast n S V K hn hK hV F hF hlarge hM
    have hr1 : 1 ≤ F.radius Exterior.bet (1 / 4) E K :=
      (Real.one_le_rpow hU (by norm_num [Exterior.bet, Exterior.eps])).trans
        (hE₀.one_level _ _ c E hsh hc hE n S V K hn hK hV F hF).1
    have hexp : min (1 / 40 : ℝ) ((2 * Exterior.bet - 1) / 20) / 3 = Exterior.eps / 30 := by
      rw [min_eq_right (by norm_num [Exterior.bet, Exterior.eps])]
      simp only [Exterior.bet]
      ring
    set T₀ := F.U * F.radius Exterior.bet (1 / 4) E K ^ 2 * F.U ^ (-(Exterior.eps / 30)) with hT₀
    have hT1 : 1 ≤ T₀ := by
      have h1 : T₀ = F.U ^ (1 + -(Exterior.eps / 30)) *
          F.radius Exterior.bet (1 / 4) E K ^ 2 := by
        rw [hT₀, Real.rpow_add hU0, Real.rpow_one]; ring
      rw [h1]
      exact one_le_mul_of_one_le_of_one_le
        (Real.one_le_rpow hU (by norm_num [Exterior.eps])) (one_le_pow₀ hr1)
    have hT0 : 0 < T₀ := by linarith
    obtain ⟨j, hj, hj'⟩ := exists_dyadicTime hT0 hT
    obtain ⟨G, hG1, hG, hGF⟩ := hcN.exists_levelOne hc hn hK hV hF
    obtain ⟨m, κ₀, hlevel⟩ := hs n S V K hn hK hV F G hF hG hG1 hGF
    have hdec' := hdec n S V K hn hK F m κ₀ hlevel.massLevel
    rw [hexp] at hdec'
    have hWr : 0 ≤ W.radius Exterior.bet (1 / 4) E K :=
      (Real.rpow_nonneg (by linarith [hW.one_le]) _).trans
        (hE₀.one_level _ _ c E hsh hc hE n S V K hn hK hV W hW).1
    have ht1 : F.U * W.radius Exterior.bet (1 / 4) E K ^ 2 ≤ dyadicTime T₀ j := by
      refine le_trans ?_ (hlen.trans hj)
      gcongr
      exact hl.trans hl'
    have ht2 : dyadicTime T₀ j ≤ (2 * K * F.U) ^ (4 : ℝ) :=
      hj'.trans (hpow _ (by norm_num [Exterior.alp]) (by norm_num [Exterior.alp]))
    have hvar := hobs n S V K hn hK F W m κ₀ hlevel.massLevel hW hchain T₀ hT1 hdec' b' u₁ u₂ hb hu
      l χ y j hl hlM hχ ht1 ht2 (ENNReal.ofReal ((2 * K) ^ C₂ * F.U ^ (-(1 / 200) : ℝ)))
      (fun σ hσ b₁ hb₁ p hp => hthin n S V K hn hK F W G m κ₀ hlevel hW hred hWU hcl hM l χ y
        (dyadicTime T₀ j) hχ hl hl' hj hj' σ hσ b₁ hb₁ p hp)
    refine hvar.trans ?_
    have hτ : 0 < F.U ^ (2 + Exterior.alp) := Real.rpow_pos_of_pos hU0 _
    have hrem' : (T₀ / dyadicTime T₀ j) ^ (1 / 2 : ℝ) ≤ F.U ^ (-(Exterior.alp / 3)) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hT0.le hτ hj)).trans hrem
    have ht0 : 0 < dyadicTime T₀ j := hτ.trans_le hj
    rw [lossFactor, ← ENNReal.ofReal_mul hC₁, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (thin_sum_le hk hU hC₁ hC₂ hrem').trans ?_
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)) hP

/-! ## The case d = 4 of E32b -/

/-- The hypothesis `hfour` of `surfaceEstimateHigh_of`: the class `𝔑₄` has a surface family, and
(9.3) holds for it by E24b for the wide levels and by E24c for the others. -/
theorem nodalFamily_of (hsurf : SurfaceLevelsFour.Stmt) (hvol : VolumeBoundFour.Stmt)
    (hch : ChainExistence.Stmt) (hpair : PairEnvironment.Stmt) (hdecay : EarlierDecay.Stmt)
    (hlast : LastTime.Stmt) (hobs : ObservedVariance.Stmt) (hmeans : LowerLevelMeans.Stmt)
    (hthin : ThinVariance.Stmt) (γ : ℝ) (hγ : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ (𝔟 : CompactBase) (𝒩 : LevelClass 4) (c : ℝ),
      2000 ≤ 𝔟.compare ∧ 1 ≤ c ∧ HasSurfaceFamily 4 γ 𝔟 𝒩 c ∧
      ∀ (E₀ : ℝ → ℝ → ℝ) (m₀ : ℕ), IsThreshold 4 𝔟 E₀ → 2 ≤ m₀ →
        CompactBound 4 𝔟 E₀ Exterior.bet (1 / 4) m₀ → ∃ m, HasVarianceBound 4 𝔟 E₀ 𝒩 m := by
  obtain ⟨𝔟, a₀, b, c₄, c, hκ, hab, hc₄, hc, hfam⟩ := hsurf γ hγ hγ1
  refine ⟨𝔟, LevelClass.nodal 4 γ b c₄, c, hκ, hc, hfam, ?_⟩
  intro E₀ m₀ hE₀ hm hcomp
  refine ⟨_, (hvol 𝔟 E₀ m₀ hκ hE₀ hm hcomp).union (thinVarianceBound_of hch hpair hdecay hlast hobs
    hmeans hthin hκ hE₀ hm hcomp hγ hγ1 hab hc₄) ?_⟩
  intro n S _ V K F h
  by_cases hw : LevelClass.wide 4 n S V K F
  · exact Or.inl hw
  · exact Or.inr ⟨h, hw⟩

/-- E32b for `d ≥ 4` from named statements only, with Proposition 9.1 among them. -/
theorem surfaceEstimateHigh_of_thin (hmeas : CubeMeasurable.Stmt)
    (hwell : CubeWellPosed.Stmt) (hsol : StartSolutions.Stmt) (hlev : LevelEnvironment.Stmt)
    (hshape : ShapeAxioms.Stmt) (hcompact : CompactFour.Stmt) (htail : TailFour.Stmt)
    (htr : OneLevelCube.Stmt) (hlarge : LargeLevels.Stmt) (hsurf : SurfaceLevels.Stmt)
    (hch : ChainExistence.Stmt) (hvol : VolumeBoundHigh.Stmt) (hsurf' : SurfaceLevelsFour.Stmt)
    (hvol' : VolumeBoundFour.Stmt) (hpair : PairEnvironment.Stmt) (hdecay : EarlierDecay.Stmt)
    (hlast : LastTime.Stmt) (hobs : ObservedVariance.Stmt) (hmeans : LowerLevelMeans.Stmt)
    (hthin : ThinVariance.Stmt) : SurfaceEstimateHigh.Stmt :=
  surfaceEstimateHigh_of hmeas hwell hsol hlev hshape hcompact htail htr hlarge hsurf hch hvol
    (nodalFamily_of hsurf' hvol' hch hpair hdecay hlast hobs hmeans hthin)

end HDHC
