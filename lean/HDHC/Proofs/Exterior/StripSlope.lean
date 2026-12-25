module

public import HDHC.Proofs.Exterior.StripLocal
public import HDHC.Proofs.Exterior.StripLocal.Linear
public import HDHC.Proofs.Exterior.StripLocal.Load
public import HDHC.Proofs.Exterior.StripLocal.Means
public import HDHC.Proofs.Exterior.StripSlope.Normalized
public import HDHC.Statements.Exterior.StripSlope

/-!
# The first slope of a strip

`StripSlope.proof : StripSlope.Stmt`.

The terms are linear in the load, so the statement follows for every load from the loads with
`𝒢_U(b) = 1` (`exists_normalized_cost`); for `𝒢_U(b) = 0` the load is zero, the solutions are
constants by (6.19), and the first slope vanishes.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.X7.Slope

variable {d n : ℕ} {S : Type}

/-- For the data of a constant potential and no current the terms of the first slope vanish. -/
theorem slope_eq_zero {m : ℕ} (X : CutData d n m) (hχ : IsBump X.χ) (hL : ∀ i, (X.L i).PosDef)
    {κ : ℝ} (hΦ : X.Φ = fun _ => κ) (hJ : X.J = 0) (z : Fin d → ℤ) (a : Terminal d n) :
    X.slopeVolt z a = 0 ∧ X.slopeCurrent z a = 0 := by
  have hF : X.F = 0 := by
    funext v
    change vecGrad X.Φ v = 0
    rw [hΦ]
    funext i
    simp [vecGrad]
  have hmean : ∀ i, kernelMean X.χ (X.L i) (fun _ => κ) = fun _ => κ := fun i =>
    HDHC.X7.kernelMean_const hχ (hL i) κ
  have h0 : ∀ L' : Mat d, kernelMean X.χ L' (0 : Vec d → Vec d) = 0 := by
    intro L'
    funext x
    simp [kernelMean]
  have hterm : ∀ k, X.termPot k = 0 ∧ X.termField k = 0 := by
    intro k
    have hcase : ((chainTerm X.L X.K k).inner = none ∨
        ∃ i, (chainTerm X.L X.K k).inner = some (X.L i)) ∧
        ∃ j, (chainTerm X.L X.K k).outer = X.L j := by
      rcases k with _ | ⟨i, _ | _⟩
      · exact ⟨Or.inl rfl, 0, rfl⟩
      · exact ⟨Or.inr ⟨i.succ, rfl⟩, i.castSucc, rfl⟩
      · exact ⟨Or.inr ⟨i.castSucc, rfl⟩, i.succ, rfl⟩
    obtain ⟨hin, j, hout⟩ := hcase
    have hdiff : meanDiff X.χ (chainTerm X.L X.K k).inner (chainTerm X.L X.K k).outer X.Φ =
        0 := by
      funext x
      rw [hΦ, hout]
      rcases hin with h | ⟨i, h⟩ <;> rw [h]
      · change κ - kernelMean X.χ (X.L j) (fun _ => κ) x = 0
        rw [hmean, sub_self]
      · change kernelMean X.χ (X.L i) (fun _ => κ) x -
          kernelMean X.χ (X.L j) (kernelMean X.χ (X.L i) (fun _ => κ)) x = 0
        rw [hmean, hmean, sub_self]
    have hdrift : driftField X.χ (chainTerm X.L X.K k).inner (chainTerm X.L X.K k).skew X.F
        X.J = 0 := by
      have e : (fun x => X.J x - (chainTerm X.L X.K k).skew *ᵥ X.F x) = 0 := by
        funext x
        rw [hJ, hF, Pi.zero_apply, mulVec_zero, sub_zero]
      unfold driftField
      rw [e]
      rcases hin with h | ⟨i, h⟩ <;> rw [h]
      · rfl
      · exact h0 _
    refine ⟨hdiff, ?_⟩
    funext x
    change cutField X.χ (chainTerm X.L X.K k).inner (chainTerm X.L X.K k).outer
      (chainTerm X.L X.K k).skew X.θ X.Φ X.F X.J x = 0
    have hskew : skewPotential X.χ (chainTerm X.L X.K k).outer (0 : Vec d → Vec d) x = 0 := by
      ext i j
      simp [skewPotential]
    unfold cutField
    rw [hdiff, hdrift, hskew, Pi.zero_apply, zero_smul, zero_mulVec, add_zero]
  constructor
  · refine Finset.sum_eq_zero fun k _ => ?_
    rw [(hterm k).1, Pi.zero_apply, mul_zero, zero_mul]
  · refine Finset.sum_eq_zero fun k _ => ?_
    have h : faceFlux (X.termField k) z a = 0 := by
      have h1 := HDHC.X7.faceFlux_smul (n := n) (0 : ℝ) (0 : Vec d → Vec d) z a
      rw [zero_smul, zero_mul] at h1
      rw [(hterm k).2]
      exact h1
    rw [h, mul_zero]

end HDHC.X7.Slope

namespace HDHC

open X7 X7.Slope

theorem StripSlope.proof : StripSlope.Stmt := by
  intro d 𝔟 E₀ m₀ m 𝒩 hd h𝔟 hE₀ hm₀ hCB hVar ρ χ hρ hχ
  obtain ⟨N₀, hN₀, h⟩ := exists_normalized_cost d 𝔟 E₀ m₀ m 𝒩 hd h𝔟 hE₀ hm₀ hCB hVar ρ χ hρ hχ
  refine ⟨N₀, hN₀, fun N₁ c E hN hc hE => ?_⟩
  obtain ⟨C₁, hC₁, h⟩ := h N₁ c E hN hc hE
  refine ⟨C₁, hC₁, fun Cw M δ hCw hδ => ?_⟩
  obtain ⟨C, hC, h⟩ := h Cw M δ hCw hδ
  refine ⟨C, hC, ?_⟩
  intro n S _ _ V K hn hK hV F hF _ h𝒩 hUC G i₀ hchain b u₁ u₂ hu z₀ L ξ hL w hξ X
  have hd1 : 1 ≤ d := by omega
  have hd3 : 3 ≤ d := by omega
  have : NeZero d := ⟨by omega⟩
  obtain ⟨c₁, e, -, -, hcell⟩ := HDHC.X6.exists_cellData 𝔟 hd3 hc
  have hdata := hcell n S V K hn hK hV F hF
  rcases (Level.form_nonneg hF b).lt_or_eq with hpos | hzero
  · -- the load is normalized
    set t : ℝ := √(F.form b) with ht
    have ht0 : 0 < t := Real.sqrt_pos.2 hpos
    have htt : t ^ 2 = F.form b := Real.sq_sqrt hpos.le
    have hform : F.form (t⁻¹ • b) = 1 := by
      have e1 : F.form (t⁻¹ • b) = t⁻¹ ^ 2 * F.form b := by
        rw [HDHC.X7.form_eq_levelForm, HDHC.X7.form_eq_levelForm, map_smul, map_smul,
          LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, sq, mul_assoc]
      rw [e1, ← htt, ← mul_pow, inv_mul_cancel₀ ht0.ne', one_pow]
    obtain ⟨y, h', hcorr, g, hg, hgint, hgle⟩ := h n S V K hn hK hV F hF h𝒩 hUC G i₀ hchain
      (t⁻¹ • b) (t⁻¹ • u₁) (t⁻¹ • u₂) hform (HDHC.X6.isMinimizer_smul hu t⁻¹) z₀ L ξ hL hξ
    have hb : t • (t⁻¹ • b) = b := smul_inv_smul₀ ht0.ne' b
    have h1 : t • (t⁻¹ • u₁) = u₁ := smul_inv_smul₀ ht0.ne' u₁
    have h2 : t • (t⁻¹ • u₂) = u₂ := smul_inv_smul₀ ht0.ne' u₂
    have hX : ∀ x, X x = HDHC.X7.scaled
        (stripCut F ρ χ ξ (t⁻¹ • b) (t⁻¹ • u₁) (t⁻¹ • u₂) E K N₁ G i₀ x) t := by
      intro x
      have h3 := HDHC.X7.minCut_smul F ρ χ ξ (t⁻¹ • b) (t⁻¹ • u₁) (t⁻¹ • u₂)
        (stripMean E K N₁ G (m := N₁ + i₀)) (stripSkew N₁ G) t x
      rw [hb, h1, h2] at h3
      exact h3
    refine ⟨fun x => t • y x, fun x => t • h' x, ⟨fun a => (hcorr.measurable_volt a).const_smul t,
      fun z a => (hcorr.measurable_current z a).const_smul t, ?_⟩, ?_⟩
    · filter_upwards [hcorr.isCorrection] with x hx
      exact HDHC.X7.isCorrection_smul hx t
    refine ⟨fun x => ENNReal.ofReal (t ^ 2) * g x, hg.const_mul _, ?_, ?_⟩
    · rw [lintegral_const_mul _ hg]
      refine (mul_le_mul_right hgint _).trans_eq ?_
      rw [mul_left_comm, ← ENNReal.ofReal_mul (sq_nonneg _), htt]
      change lossFactor K F.U C δ * ENNReal.ofReal (F.form b * (w * (L : ℝ) ^ (d - 1))) =
        lossFactor K F.U C δ * ENNReal.ofReal (w * F.form b * (L : ℝ) ^ (d - 1))
      congr 2
      ring
    · filter_upwards [hgle, hdata.1] with x hx hcx
      refine le_trans (le_of_eq ?_) (mul_le_mul_right hx _)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← ENNReal.ofReal_mul (sq_nonneg _), ← HDHC.X7.centeredPrice_smul (hcx z).2.isNetwork
        (hcx z).2.isIrreducible]
      congr 2
      · funext a
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [hX, HDHC.X7.scaled_slopeVolt]
        have e1 : cellVolt (t • y x) z a = t * cellVolt (y x) z a := rfl
        rw [e1]
        ring
      · funext a
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [hX, HDHC.X7.scaled_slopeCurrent]
        ring
  · -- the load vanishes
    have hb0 : b = 0 := by
      have h1 := hdata.2 b
      rw [← hzero, mul_zero] at h1
      have h2 := vecNormSq_nonneg b.1
      have h3 := vecNormSq_nonneg b.2
      have hz : ∀ v : Vec d, vecNormSq v = 0 → v = 0 := by
        intro v hv
        funext i
        unfold vecNormSq vecDot at hv
        have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (v j)).1 hv i
          (Finset.mem_univ i)
        exact mul_self_eq_zero.1 this
      exact Prod.ext (hz _ (by linarith)) (hz _ (by linarith))
    subst hb0
    have hLpos := HDHC.X7.posDef_stripMean hE₀ hd3 hc hE hn hK hV hchain
    have hsample : ∀ᵐ x ∂V.law, ∀ z a, (X x).slopeVolt z a = 0 ∧ (X x).slopeCurrent z a = 0 := by
      filter_upwards [HDHC.X7.zero_load hd3 hc hn hK hV hF hu] with x hx z a
      obtain ⟨⟨κ, hκ⟩, hH⟩ := hx
      have hv : (X x).v = fun _ => κ := hκ
      have ha : (X x).a = 0 := rfl
      have hc0 : (X x).c = 0 := rfl
      have hH0 : (X x).H = 0 := hH
      have hΦ : (X x).Φ = fun _ => κ := by
        funext v
        unfold CutData.Φ
        rw [ha, hv]
        exact HDHC.X7.potential_const hd1 κ v
      have hJ : (X x).J = 0 := by
        unfold CutData.J
        have h1 := HDHC.X7.fluxField_smul (n := n) (0 : ℝ) (X x).ρ (0 : Vec d) 0
        rw [zero_smul, zero_smul, zero_smul] at h1
        rw [hc0, hH0]
        exact h1
      exact slope_eq_zero (X x) hχ hLpos hΦ hJ z a
    refine ⟨fun _ _ => 0, fun _ _ _ => 0, isCubeCorrection_zero V z₀ L, fun _ => 0,
      measurable_const, by simp, ?_⟩
    filter_upwards [hsample] with x hx
    refine le_of_eq (Finset.sum_eq_zero fun z _ => ?_)
    have e1 : (fun a => (X x).slopeVolt z a + cellVolt (0 : Contact d n → ℝ) z a) = 0 := by
      funext a
      rw [(hx z a).1]
      simp [cellVolt]
    have e2 : (fun a => (X x).slopeCurrent z a + (0 : ℝ)) = 0 := by
      funext a
      rw [(hx z a).2, add_zero, Pi.zero_apply]
    change ENNReal.ofReal (centeredPrice F.U (F.field x z)
      (fun a => (X x).slopeVolt z a + cellVolt (0 : Contact d n → ℝ) z a)
      fun a => (X x).slopeCurrent z a + (0 : ℝ)) = 0
    rw [e1, e2, HDHC.X7.centeredPrice_zero, ENNReal.ofReal_zero]

end HDHC
