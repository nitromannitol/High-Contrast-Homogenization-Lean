module

public import HDHC.Proofs.Exterior.StripLocal.Normalized
public import HDHC.Statements.Exterior.StripLocal

/-!
# The local terms and the last pair of a strip

`StripLocal.Stmt`. It is proved here from `LastFields.Stmt`; the other inputs are used with their
proofs. The bound for the loads with `𝒢_U(b) = 1` is `X7.normalized`. A general load is a multiple
of such a load, or it vanishes, and then the fields are constants.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff
open HDHC.X6 (exists_cellData isMinimizer_smul)

namespace HDHC.X7

open TrialLoad HDHC.MeanPotential

variable {d n : ℕ}

theorem isCorrection_smul {Z : Set (Fin d → ℤ)} {y : Contact d n → ℝ}
    {h : (Fin d → ℤ) → Terminal d n → ℝ} (hy : IsCorrection Z y h) (t : ℝ) :
    IsCorrection Z (t • y) (t • h) := by
  refine ⟨⟨fun z => ?_, fun x => ?_⟩, fun z hz => ?_, fun z hz => ?_⟩
  · have h1 := hy.isCurrentField.1 z
    unfold IsZeroTotal at h1 ⊢
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, h1, mul_zero]
  · have h1 := hy.isCurrentField.2 x
    have e : glueSum (t • h) x = t * glueSum h x := by
      unfold glueSum
      rw [← tsum_mul_left]
      refine tsum_congr fun z => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, mul_ite, mul_zero]
    rw [e, h1, mul_zero]
  · rw [Pi.smul_apply, hy.current_eq_zero z hz, smul_zero]
  · have e : cellVolt (t • y) z = t • cellVolt y z := rfl
    rw [e, hy.volt_eq_zero z hz, smul_zero]


end HDHC.X7

namespace HDHC

open X7 in
/-- E28 from `LastFields`. -/
theorem StripLocal.proof_of (hfields : LastFields.Stmt) : StripLocal.Stmt := by
  intro d 𝔟 E₀ m₀ hd h𝔟 hE₀ hm₀ hCB ρ χ hρ hχ
  obtain ⟨N₀, hN₀, h⟩ := normalized hfields d 𝔟 E₀ m₀ hd h𝔟 hE₀ hm₀ hCB ρ χ hρ hχ
  refine ⟨N₀, hN₀, fun N₁ c E hN hc hE => ?_⟩
  obtain ⟨C₁, hC₁, h⟩ := h N₁ c E hN hc hE
  refine ⟨C₁, hC₁, fun Cw M δ hCw hδ => ?_⟩
  obtain ⟨C, hC, h⟩ := h Cw M δ hCw hδ
  refine ⟨C, hC, ?_⟩
  intro n S _ _ V K hn hK hV F hF hchild hUC G i₀ hchain b u₁ u₂ hu z₀ L ξ hL w hξ X
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hd3 : 3 ≤ d := by omega
  have : NeZero d := ⟨by omega⟩
  obtain ⟨c₁, e, -, -, hcell⟩ := exists_cellData 𝔟 hd3 hc
  have hdata := hcell n S V K hn hK hV F hF
  have hLpos := posDef_stripMean hE₀ hd3 hc hE hn hK hV hchain
  rcases (Level.form_nonneg hF b).lt_or_eq with hpos | hzero
  · -- the load is normalized
    set t : ℝ := √(F.form b) with ht
    have ht0 : 0 < t := Real.sqrt_pos.2 hpos
    have htt : t ^ 2 = F.form b := Real.sq_sqrt hpos.le
    have hform : F.form (t⁻¹ • b) = 1 := by
      have e1 : F.form (t⁻¹ • b) = t⁻¹ ^ 2 * F.form b := by
        rw [form_eq_levelForm, form_eq_levelForm, map_smul, map_smul, LinearMap.smul_apply,
          smul_eq_mul, smul_eq_mul, sq, mul_assoc]
      rw [e1, ← htt, ← mul_pow, inv_mul_cancel₀ ht0.ne', one_pow]
    obtain ⟨y, h', hcorr, g, hg, hgint, hgle⟩ := h n S V K hn hK hV F hF hchild hUC G i₀ hchain
      (t⁻¹ • b) (t⁻¹ • u₁) (t⁻¹ • u₂) hform (isMinimizer_smul hu t⁻¹) z₀ L ξ hL hξ
    have hb : t • (t⁻¹ • b) = b := smul_inv_smul₀ ht0.ne' b
    have h1 : t • (t⁻¹ • u₁) = u₁ := smul_inv_smul₀ ht0.ne' u₁
    have h2 : t • (t⁻¹ • u₂) = u₂ := smul_inv_smul₀ ht0.ne' u₂
    have hX : ∀ x, X x = scaled (stripCut F ρ χ ξ (t⁻¹ • b) (t⁻¹ • u₁) (t⁻¹ • u₂) E K N₁ G i₀ x)
        t := by
      intro x
      have h3 := minCut_smul F ρ χ ξ (t⁻¹ • b) (t⁻¹ • u₁) (t⁻¹ • u₂) (stripMean E K N₁ G (m :=
        N₁ + i₀)) (stripSkew N₁ G) t x
      rw [hb, h1, h2] at h3
      exact h3
    refine ⟨fun x => t • y x, fun x => t • h' x, ⟨fun a => (hcorr.measurable_volt a).const_smul t,
      fun z a => (hcorr.measurable_current z a).const_smul t, ?_⟩, ?_⟩
    · filter_upwards [hcorr.isCorrection] with x hx
      exact isCorrection_smul hx t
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
      rw [← ENNReal.ofReal_mul (sq_nonneg _), ← centeredPrice_smul (hcx z).2.isNetwork
        (hcx z).2.isIrreducible]
      congr 2
      · funext a
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [hX, scaled_stripVolt, scaled_slopeVolt]
        have e1 : cellVolt (t • y x) z a = t * cellVolt (y x) z a := rfl
        rw [e1]
        ring
      · funext a
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [hX, scaled_stripCurrent, scaled_slopeCurrent]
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
    have hsample : ∀ᵐ x ∂V.law, ∀ z a, (X x).stripVolt z a - (X x).slopeVolt z a = 0 ∧
        (X x).stripCurrent z a - (X x).slopeCurrent z a = 0 := by
      filter_upwards [zero_load hd3 hc hn hK hV hF hu] with x hx z a
      obtain ⟨⟨κ, hκ⟩, hH⟩ := hx
      have hv : (X x).v = fun _ => κ := hκ
      have ha : (X x).a = 0 := rfl
      have hc0 : (X x).c = 0 := rfl
      have hH0 : (X x).H = 0 := hH
      have hΦ : (X x).Φ = fun _ => κ := by
        funext v
        unfold CutData.Φ
        rw [ha, hv]
        exact potential_const hd1 κ v
      have hL' : ∀ i, ((X x).L i).PosDef := hLpos
      have hMP : (X x).meanPot = fun _ => κ := by
        unfold CutData.meanPot
        rw [hΦ]
        exact kernelMean_const hχ (hL' _) κ
      have hJ : (X x).J = 0 := by
        unfold CutData.J
        have h1 := fluxField_smul (n := n) (0 : ℝ) (X x).ρ (0 : Vec d) 0
        rw [zero_smul, zero_smul, zero_smul] at h1
        rw [hc0, hH0]
        exact h1
      have hMF : (X x).meanFlux = 0 := by
        unfold CutData.meanFlux
        rw [hJ]
        have h1 := kernelMean_smul_fun (E := Vec d) (X x).χ ((X x).L (Fin.last _)) (0 : ℝ) 0
        rwa [zero_smul, zero_smul] at h1
      have hsum := sum_termPot hd2 (X x) hχ hL'
        (by rw [hΦ]; exact continuous_const.locallyIntegrable)
      have hslope : (X x).slopeVolt z a = 0 := by
        unfold CutData.slopeVolt
        rw [← Finset.sum_mul, hsum, hΦ, hMP, sub_self, zero_mul]
      have hshift : (X x).shift z a = 0 := by
        have h1 : ∀ (z' : Fin d → ℤ) (v : Vec d),
            cellFlux (X x).ρ (X x).c ((X x).H z') z' v = 0 := by
          intro z' v
          have h2 := cellFlux_smul (n := n) (0 : ℝ) (X x).ρ (0 : Vec d) 0 z' v
          rw [zero_smul, zero_smul, zero_smul] at h2
          rw [hc0, hH0]
          exact h2
        by_contra hne
        obtain ⟨z', w', hq, -⟩ := CutCorrection.exists_of_transferCurrent_ne_zero hne
        refine hq (setIntegral_eq_zero_of_forall_eq_zero fun v _ => ?_)
        rw [h1]
        exact zero_dotProduct _
      have hface : faceFlux (fun v => (X x).θ v • (X x).meanFlux v) z a = 0 := by
        have h1 := faceFlux_smul (n := n) (0 : ℝ) (0 : Vec d → Vec d) z a
        rw [zero_smul, zero_mul] at h1
        have e1 : (fun v => (X x).θ v • (X x).meanFlux v) = 0 := by
          funext v
          rw [hMF, Pi.zero_apply, smul_zero]
        rw [e1]
        exact h1
      refine ⟨?_, ?_⟩
      · rw [hslope, sub_zero, CutData.stripVolt, hv, ha, hMP]
        have e1 : vecDot (0 : Vec d) (intVec z) = 0 := zero_dotProduct _
        rw [e1]
        simp
      · rw [stripCurrent_sub_slopeCurrent, hshift, hface, hH0]
        simp
    refine ⟨fun _ _ => 0, fun _ _ _ => 0, isCubeCorrection_zero V z₀ L, fun _ => 0,
      measurable_const, by simp, ?_⟩
    filter_upwards [hsample] with x hx
    refine le_of_eq (Finset.sum_eq_zero fun z _ => ?_)
    have e1 : (fun a => (X x).stripVolt z a - (X x).slopeVolt z a +
        cellVolt (0 : Contact d n → ℝ) z a) = 0 := by
      funext a
      rw [(hx z a).1]
      simp [cellVolt]
    have e2 : (fun a => (X x).stripCurrent z a - (X x).slopeCurrent z a + (0 : ℝ)) = 0 := by
      funext a
      rw [(hx z a).2, add_zero, Pi.zero_apply]
    change ENNReal.ofReal (centeredPrice F.U (F.field x z)
      (fun a => (X x).stripVolt z a - (X x).slopeVolt z a + cellVolt (0 : Contact d n → ℝ) z a)
      fun a => (X x).stripCurrent z a - (X x).slopeCurrent z a + (0 : ℝ)) = 0
    rw [e1, e2, centeredPrice_zero, ENNReal.ofReal_zero]

end HDHC
