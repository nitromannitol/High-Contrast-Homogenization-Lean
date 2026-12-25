module

public import HDHC.Defs.Exterior.Class
public import HDHC.Proofs.Compact.ChainBounds
public import HDHC.Proofs.Compact.ChainMoments
public import HDHC.Proofs.Compact.Closing
public import HDHC.Proofs.Compact.FieldIdentities.Potential
public import HDHC.Proofs.Exterior.StripSlope.Levels
public import HDHC.Proofs.Exterior.StripSlope.Term
public import HDHC.Proofs.Exterior.TrialMeasurable

/-!
# One difference of a chain of means

Helper of `StripSlope.Stmt`. The width of the strip against the lengths of a level below `U^{1-η₉}`,
and the cost of the term `(I - P') P` of the first slope from bounds of the second moments of its
potential and skew potential: the higher moments are those of C21, and the rest is
`exists_term_cost`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.X7.Slope

variable {d n : ℕ} {S : Type} [MeasurableSpace S]


/-- The voltage `φ(z) ∇ξ(z) · (x - z)` of the difference `(I - P_{out}) P_{in}`. -/
noncomputable def diffVolt (χ ξ : Vec d → ℝ) (Lin Lout : Mat d) (b : BlockVec d)
    (u₁ u₂ : Sample d S → Contact d n → ℝ) (x : Sample d S) (z : Fin d → ℤ)
    (a : Terminal d n) : ℝ :=
  TrialLoad.termPhi χ Lin Lout b u₁ u₂ x (intVec z) * cellFlatVolt (vecGrad ξ (intVec z)) a

/-- The current `face(φ K' ∇ξ + σ ∇ξ)` of the difference `(I - P_{out}) P_{in}`. -/
noncomputable def diffCurr (F : Level d n S) (ρ χ ξ : Vec d → ℝ) (Lin Lout K' : Mat d)
    (b : BlockVec d) (u₁ u₂ : Sample d S → Contact d n → ℝ) (x : Sample d S) (z : Fin d → ℤ)
    (a : Terminal d n) : ℝ :=
  faceFlux (fun y => TrialLoad.termPhi χ Lin Lout b u₁ u₂ x y • (K' *ᵥ vecGrad ξ y) +
    TrialLoad.termSigma F ρ χ Lin Lout K' b u₁ u₂ x y *ᵥ vecGrad ξ y) z a

omit [MeasurableSpace S] in
/-- The width `(2K)^{C_w} U^{1-η₉/8}` against a level `Z ≤ U^{1-η₉}`. -/
theorem width_facts {K U Cw G Cl E w : ℝ} {Z : Level d n S} (hK : 1 < K) (hU : 1 ≤ U)
    (hZ1 : 1 ≤ Z.U) (hZ : Z.U ≤ U ^ (1 - Exterior.eta)) (hG : 0 ≤ G) (hCl : 0 ≤ Cl)
    (hCw : G + Cl + 2 ≤ Cw) (hw : w = (2 * K) ^ Cw * U ^ (1 - Exterior.eta / 8))
    (hlen : opNorm (Z.L Exterior.bet (1 / 4) E K) ≤ (2 * K) ^ Cl * Z.U ^ (Exterior.bet + 1 / 2)) :
    1 ≤ w ∧ U ≤ w ^ 2 ∧ U ^ (2 - Exterior.eta / 4) ≤ w ^ 2 ∧
      ((2 * K) ^ G + 2) * opNorm (Z.L Exterior.bet (1 / 4) E K) < w ∧
      4 * opNorm (Z.L Exterior.bet (1 / 4) E K) ≤ w := by
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K2 : 2 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have hU0 : 0 < U := by linarith
  have hη : (0 : ℝ) < Exterior.eta := by norm_num [Exterior.eta]
  have hη1 : Exterior.eta < 1 := by norm_num [Exterior.eta]
  have hCw0 : 0 ≤ Cw := by linarith
  have hK1 : 1 ≤ (2 * K) ^ Cw := Real.one_le_rpow h2K hCw0
  have hU1 : 1 ≤ U ^ (1 - Exterior.eta / 8) := Real.one_le_rpow hU (by linarith)
  have hwU : U ^ (1 - Exterior.eta / 8) ≤ w := hw ▸ le_mul_of_one_le_left (by positivity) hK1
  have hw1 : 1 ≤ w := hU1.trans hwU
  have h2 : U ^ (2 - Exterior.eta / 4) ≤ w ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hwU 2
    rw [← Real.rpow_natCast (U ^ (1 - Exterior.eta / 8)), ← Real.rpow_mul hU0.le] at h
    refine le_trans (le_of_eq ?_) h
    congr 1
    push_cast
    ring
  have hUw : U ≤ w ^ 2 := by
    refine le_trans ?_ h2
    nth_rw 1 [← Real.rpow_one U]
    exact Real.rpow_le_rpow_of_exponent_le hU (by linarith)
  have hexp : (1 - Exterior.eta) * (Exterior.bet + 1 / 2) ≤ 1 - Exterior.eta / 8 := by
    norm_num [Exterior.eta, Exterior.bet, Exterior.eps]
  have hbet : 0 ≤ Exterior.bet + 1 / 2 := by norm_num [Exterior.bet, Exterior.eps]
  have hZpow : Z.U ^ (Exterior.bet + 1 / 2) ≤ U ^ (1 - Exterior.eta / 8) := by
    refine (Real.rpow_le_rpow (by linarith) hZ hbet).trans ?_
    rw [← Real.rpow_mul hU0.le]
    exact Real.rpow_le_rpow_of_exponent_le hU hexp
  have hL : opNorm (Z.L Exterior.bet (1 / 4) E K) ≤
      (2 * K) ^ Cl * U ^ (1 - Exterior.eta / 8) :=
    hlen.trans (mul_le_mul_of_nonneg_left hZpow (by positivity))
  have hGK : 1 ≤ (2 * K) ^ G := Real.one_le_rpow h2K hG
  have hbig : ((2 * K) ^ G + 2) * (2 * K) ^ Cl < (2 * K) ^ Cw := by
    have h3 : (2 * K) ^ G + 2 < (2 * K) ^ (G + 2) := by
      rw [Real.rpow_add h2K0, Real.rpow_two]
      have h4 : (4 : ℝ) ≤ (2 * K) ^ 2 :=
        (by norm_num : (4 : ℝ) = 2 ^ 2).trans_le (pow_le_pow_left₀ zero_le_two h2K2 2)
      have h5 := mul_le_mul_of_nonneg_left h4 (le_trans zero_le_one hGK)
      linarith
    refine (mul_lt_mul_of_pos_right h3 (Real.rpow_pos_of_pos h2K0 _)).trans_le ?_
    rw [← Real.rpow_add h2K0]
    exact Real.rpow_le_rpow_of_exponent_le h2K (by linarith)
  have h3 : ((2 * K) ^ G + 2) * opNorm (Z.L Exterior.bet (1 / 4) E K) < w := by
    refine (mul_le_mul_of_nonneg_left hL (by positivity)).trans_lt ?_
    rw [← mul_assoc, hw]
    exact mul_lt_mul_of_pos_right hbig (by positivity)
  have h4 : 4 * (2 * K) ^ Cl ≤ (2 * K) ^ Cw := by
    have h5 : (4 : ℝ) ≤ (2 * K) ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      exact (by norm_num : (4 : ℝ) = 2 ^ 2).trans_le (pow_le_pow_left₀ zero_le_two h2K2 2)
    refine (mul_le_mul_of_nonneg_right h5 (by positivity)).trans ?_
    rw [← Real.rpow_add h2K0]
    exact Real.rpow_le_rpow_of_exponent_le h2K (by linarith)
  refine ⟨hw1, hUw, h2, h3, (mul_le_mul_of_nonneg_left hL zero_le_four).trans ?_⟩
  rw [← mul_assoc, hw]
  exact mul_le_mul_of_nonneg_right h4 (by positivity)

/-- The term `ς (I - P_{out}) P_{in}` with the coordinates of `r A_Z`, from the bounds of the second
moments `U D²` and `(U / Z) D²`. -/
theorem exists_diff_cost (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (m₀ : ℕ)
    (hd : 3 ≤ d) (h𝔟 : 2000 ≤ 𝔟.compare) (hE₀ : IsThreshold d 𝔟 E₀)
    (hm₀ : 2 ≤ m₀) (hCB : CompactBound d 𝔟 E₀ Exterior.bet (1 / 4) m₀) (c E : ℝ) (hc : 1 ≤ c)
    (hE : E₀ (1 / 4) c ≤ E) (Cl : ℝ) (hCl : 0 ≤ Cl) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (s : WalkConst) (C₀ δ₁ MT : ℝ) (cw : ℝ → ℝ → ℕ → ℝ → ℝ), 0 < δ₁ →
    ∀ ρ χ : Vec d → ℝ, IsBump ρ → IsBump χ → ∀ (M : ℕ → ℝ) (B a κ δ : ℝ), 0 ≤ B → 0 ≤ a →
      0 ≤ κ → 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ (F Z : Level d n S), IsLevel V c F → Z.U ≤ F.U →
      ∀ (mF mZ : Sample d S → Contact d n → ℝ) (κF κZ T₀ : ℝ), IsMassLevel 𝔟 s K c V F mF κF →
      IsMassLevel 𝔟 s K c V Z mZ κZ → 1 ≤ T₀ → T₀ ≤ (2 * K * F.U) ^ MT →
      HasDecay (F.walkEnv V mF κF) K F.U T₀ (1 / 4) C₀ δ₁ cw →
      (∀ᵐ x ∂V.law, ∀ z, ∀ f k : Terminal d n → ℝ, IsZeroTotal k →
        unitPrice F.U (F.field x z) f k ≤ κ * unitPrice Z.U (Z.field x z) f k) →
      ∀ b u₁ u₂, F.form b = 1 → IsMinimizer V F b u₁ u₂ →
      ∀ (z₀ : Fin d → ℤ) (L : ℕ) (ξ : Vec d → ℝ) (Cw w r D : ℝ), 1 ≤ L → G + Cl + 2 ≤ Cw →
      w = (2 * K) ^ Cw * F.U ^ (1 - Exterior.eta / 8) → Z.U ≤ F.U ^ (1 - Exterior.eta) →
      IsStrip z₀ L w M ξ → IsLevelData Exterior.bet E K Cl F.U Z →
      Z.radius Exterior.bet (1 / 4) E K ≤ r → 0 < D →
      F.U / Z.U * (D ^ 2 * opNorm Z.M / w ^ 2) ≤ (2 * K) ^ a * F.U ^ (δ / 3) →
      ∀ Lin Lout : Mat d, Lin.PosDef → Lout.PosDef →
      opNorm Lin + opNorm Lin⁻¹ ≤ (2 * K * F.U) ^ B →
      opNorm Lout + opNorm Lout⁻¹ ≤ (2 * K * F.U) ^ B → opNorm (r • Z.A) ≤ (2 * K * F.U) ^ B →
      (∀ y ν : Vec d, vecNormSq ν = 1 → ∀ k ≤ m₀ + d + 1, ∀ j : Fin k → Fin d,
        ∫⁻ x, ENNReal.ofReal (coordDeriv (r • Z.A) j
            (TrialLoad.termPhi χ Lin Lout b u₁ u₂ x) y ^ 2) ∂V.law ≤
          ENNReal.ofReal (F.U * D ^ 2) ∧
        meanNormSq V (fun x => coordDeriv (r • Z.A) j (fun y' => (Z.A⁻¹ *
            TrialLoad.termSigma F ρ χ Lin Lout Z.Km b u₁ u₂ x y' * Z.A⁻¹) *ᵥ ν) y) ≤
          ENNReal.ofReal (F.U / Z.U * D ^ 2)) →
      HasTrialCost V F z₀ L (diffVolt χ ξ Lin Lout b u₁ u₂)
        (diffCurr F ρ χ ξ Lin Lout Z.Km b u₁ u₂)
        (lossFactor K F.U C δ * ENNReal.ofReal (w * (L : ℝ) ^ (d - 1))) := by
  have hd1 : 1 ≤ d := by omega
  have : NeZero d := ⟨by omega⟩
  have hβ : IsShape Exterior.bet (1 / 4) := by
    refine ⟨?_, ?_, le_rfl, by norm_num⟩ <;> norm_num [Exterior.bet, Exterior.eps]
  obtain ⟨G, hG, hterm⟩ := exists_term_cost d 𝔟 E₀ Exterior.bet (1 / 4) m₀ hd h𝔟 hE₀ hβ hm₀ hCB
    c E hc hE
  refine ⟨G, hG, fun s C₀ δ₁ MT cw hδ₁ ρ χ hρ hχ M B a κ δ hB ha hκ hδ => ?_⟩
  obtain ⟨p₁, hp₁, hPM⟩ := TrialLoad.term_moments PotentialMoments.proof d 𝔟 s c (1 / 4) C₀ δ₁ MT
    cw hd hc (by norm_num) hδ₁
  obtain ⟨Cm, hCm, hPM⟩ := hPM ρ χ hρ hχ (m₀ + d + 1) (B + Cl) (add_nonneg hB hCl)
  have hp1 : 1 < p₁ / 2 := by linarith
  obtain ⟨C, hC, hterm⟩ := hterm s M (p₁ / 2) a (Cm + Cl) κ δ hp1 ha (add_nonneg hCm hCl) hκ hδ
  refine ⟨C, hC, ?_⟩
  intro n S _ _ V K hn hK hV F Z hF hZU mF mZ κF κZ T₀ hmF hmZ hT1 hTM hdec htr b u₁ u₂ hb hu
    z₀ L ξ Cw w r D hL hCw hw hZη hξ hZd hr hD hX Lin Lout hLin hLout hnin hnout hnr hmean
  have := hV.isProbabilityMeasure
  have hZ := hmZ.level
  have hU := hF.one_le
  have hZ1 := hZ.one_le
  have hU0 : 0 < F.U := by linarith
  have hZ0 : 0 < Z.U := by linarith
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have h2KU : 1 ≤ 2 * K * F.U := one_le_mul_of_one_le_of_one_le h2K hU
  have h2KU0 : 0 < 2 * K * F.U := by linarith
  obtain ⟨hw1, hUw, -, hwG, hw4⟩ := width_facts hK hU hZ1 hZη hG hCl hCw hw hZd.norm_length
  have hw0 : 0 < w := by linarith
  have hr1 : 1 ≤ r := hZd.one_le_radius.trans hr
  have hZr : Z.U ≤ r ^ 2 :=
    hZd.le_radius_sq.trans (pow_le_pow_left₀ (le_trans zero_le_one hZd.one_le_radius) hr 2)
  set D' : ℝ := √((2 * K * F.U) ^ Cm) with hD'
  have hD'0 : 0 < D' := Real.sqrt_pos.2 (Real.rpow_pos_of_pos h2KU0 _)
  have hD'2 : D' ^ 2 = (2 * K * F.U) ^ Cm := Real.sq_sqrt (Real.rpow_nonneg h2KU0.le _)
  have hX' : F.U / Z.U * (D' ^ 2 * opNorm Z.M / w ^ 2) ≤ (2 * K * F.U) ^ (Cm + Cl) := by
    have h1 : opNorm Z.M / Z.U ≤ (2 * K * F.U) ^ Cl := by
      rw [div_le_iff₀ hZ0]
      refine hZd.norm_le.trans (mul_le_mul_of_nonneg_right ?_ hZ0.le)
      exact Real.rpow_le_rpow h2K0.le (le_mul_of_one_le_right h2K0.le hU) hCl
    have h2 : F.U / w ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact hUw
    have e : F.U / Z.U * (D' ^ 2 * opNorm Z.M / w ^ 2) =
        D' ^ 2 * (opNorm Z.M / Z.U) * (F.U / w ^ 2) := by
      field_simp
    rw [e, hD'2, Real.rpow_add h2KU0]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg h2KU0.le _)) h2
      (by positivity) (by positivity)).trans_eq (mul_one _)
  have hinv : opNorm Z.A⁻¹ ≤ (2 * K) ^ (B + Cl) :=
    hZd.norm_inv.trans (Real.rpow_le_rpow_of_exponent_le h2K (by linarith))
  have hBCl : ∀ {t : ℝ}, t ≤ (2 * K * F.U) ^ B → t ≤ (2 * K * F.U) ^ (B + Cl) := fun h =>
    h.trans (Real.rpow_le_rpow_of_exponent_le h2KU (by linarith))
  have hskew : opNorm Z.Km ≤ (2 * K * F.U) ^ (B + Cl) :=
    hZd.norm_skew.trans (Real.rpow_le_rpow_of_exponent_le h2KU (by linarith))
  -- the fields
  have hv : ∀ y, Measurable fun x => (u₁ x + u₂ x) y := TrialLoad.measurable_minimizer_volt hu
  have hu₁ : ∀ y, Measurable fun x => u₁ x y :=
    fun y => WalkEnv.IsSolution.measurable_volt' hu.forward y
  have hu₂ : ∀ y, Measurable fun x => u₂ x y :=
    fun y => WalkEnv.IsSolution.measurable_volt' hu.adjoint y
  have hHm : ∀ z a, Measurable fun x => pairCurrent F (u₁ x) (u₂ x) x z a := fun z a =>
    PotentialMoments.measurable_pairCurrent F hF.measurable_net hu₁ hu₂ z a
  have hJ0 : Measurable fun p : Sample d S × Vec d =>
      fluxField ρ b.2 (pairCurrent F (u₁ p.1) (u₂ p.1) p.1) p.2 :=
    X5.measurable_fluxField_joint hρ b.2 (H := fun x => pairCurrent F (u₁ x) (u₂ x) x) hHm
  have hJm : ∀ y, Measurable fun x => minFlux F ρ b u₁ u₂ x y := fun y => by
    have h : Measurable fun x => (fun p : Sample d S × Vec d =>
        fluxField ρ b.2 (pairCurrent F (u₁ p.1) (u₂ p.1) p.1) p.2) (x, y) :=
      hJ0.comp measurable_prodMk_right
    exact h
  have hFm : Measurable fun p : Sample d S × Vec d => minGrad b u₁ u₂ p.1 p.2 :=
    PairFields.measurable_gradField_param (Ω := Sample d S) b.1 (v := fun x => u₁ x + u₂ x) hv
  have hσs : ∀ x i j, ContDiff ℝ ∞ fun y =>
      TrialLoad.termSigma F ρ χ Lin Lout Z.Km b u₁ u₂ x y i j := fun x i j =>
    TrialLoad.contDiff_termSigma FieldRegularity.proof hd1 F hρ hχ hLin hLout Z.Km b u₁ u₂ x i j
  have hmom := hPM n S V K hn hK F mF κF T₀ hmF hT1 hTM hdec b u₁ u₂ hb hu Lin Lout Z.Km
    (r • Z.A) Z.A⁻¹ hLin hLout (hBCl hnin) (hBCl hnout) hZ.isMeanMatrix.skew hskew (hBCl hnr)
    hinv hσs
  have hUZ : 1 ≤ F.U / Z.U := (one_le_div hZ0).2 hZU
  have h1D : (2 * K * F.U) ^ Cm ≤ F.U * D' ^ 2 := by
    rw [hD'2]
    exact le_mul_of_one_le_left (Real.rpow_nonneg h2KU0.le _) hU
  have h2D : (2 * K * F.U) ^ Cm ≤ F.U / Z.U * D' ^ 2 := by
    rw [hD'2]
    exact le_mul_of_one_le_left (Real.rpow_nonneg h2KU0.le _) hUZ
  refine hterm n S V K hn hK hV F Z hF hZU mF mZ κF κZ hmF hmZ htr z₀ L ξ w r D D' hL hw1 hUw hξ
    hr hZr hwG hw4 hZd.root hZd.symm hZd.norm_pos hD hD'0 hX hX'
    (TrialLoad.termPhi χ Lin Lout b u₁ u₂) (TrialLoad.termSigma F ρ χ Lin Lout Z.Km b u₁ u₂)
    (fun y => TrialLoad.measurable_termPhi FieldRegularity.proof hd1 hρ hχ Lin Lout hu y)
    (fun y i j => TrialLoad.measurable_termSigma FieldRegularity.proof hd1 F hρ hχ Lin Lout Z.Km
      hJm hFm y i j)
    (fun x => TrialLoad.contDiff_termPhi FieldRegularity.proof hd1 hρ hχ hLin hLout b u₁ u₂ x)
    hσs ?_ ?_
  · intro y ν hν k hk j
    rw [TrialLoad.lqNorm_one, TrialLoad.lqNorm_one]
    exact hmean y ν hν k hk j
  · intro y ν hν k hk j
    have h := hmom y ν hν k hk j
    exact ⟨h.1.trans (ENNReal.ofReal_le_ofReal h1D), h.2.trans (ENNReal.ofReal_le_ofReal h2D)⟩

end HDHC.X7.Slope
