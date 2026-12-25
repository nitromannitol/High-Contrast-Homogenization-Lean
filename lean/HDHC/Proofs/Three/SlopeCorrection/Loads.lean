module

public import HDHC.Defs.Compact.Patches
public import HDHC.Proofs.Three.SlopeCorrection.Jets
public import HDHC.Proofs.Compact.LocalMeasurement.Load
import HDHC.Proofs.Compact.LocalMeasurement.Sample
import HDHC.Proofs.Compact.CoordDeriv

/-!
# The correction of a load `(f, K f)`

Helpers for `SlopeCorrection.Stmt`: the sum of the corrections of a family of `LowerLevelLoads.Stmt`
for the load `(f, K f)`, its support, its price and its mass, through the derivatives of `A f`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.H11

variable {d n : ℕ} {S : Type*}

/-- The load `(f, K f)`. -/
@[expose] noncomputable def pairLoad (K : Mat d) (f : Vec d → Vec d) : Vec d → BlockVec d :=
  fun y => (f y, K *ᵥ f y)

/-- The squared jets of `G` of the orders at most `h`. -/
@[expose] noncomputable def sqJets (L : Mat d) (h : ℕ) (G : Vec d → Vec d) (x : Vec d) : ℝ :=
  ∑ i ∈ Finset.range (h + 1), jet L G i x ^ 2

theorem sqJets_nonneg (L : Mat d) (h : ℕ) (G : Vec d → Vec d) (x : Vec d) :
    0 ≤ sqJets L h G x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem vecNormSq_le_norm (v : Vec d) : vecNormSq v ≤ d * ‖v‖ ^ 2 := by
  unfold vecNormSq vecDot
  refine (Finset.sum_le_card_nsmul _ _ (‖v‖ ^ 2) fun i _ => ?_).trans_eq (by
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  have h1 : |v i| ≤ ‖v‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm v i
  rw [← abs_mul_abs_self, sq]
  exact mul_le_mul h1 h1 (abs_nonneg _) (norm_nonneg _)

theorem continuous_meanForm (T K : Mat d) : Continuous fun b : BlockVec d =>
    meanForm T K b.1 b.2 := by
  unfold meanForm
  have h1 : Continuous fun v : Vec d => mclm T v := (mclm T).continuous
  have h2 : Continuous fun v : Vec d => mclm T⁻¹ v := (mclm T⁻¹).continuous
  have h3 : Continuous fun v : Vec d => mclm K v := (mclm K).continuous
  have h4 : ∀ {f g : BlockVec d → Vec d}, Continuous f → Continuous g →
      Continuous fun b => f b ⬝ᵥ g b := fun hf hg => by
    unfold dotProduct
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp hf).mul ((continuous_apply i).comp hg)
  have h5 : Continuous fun b : BlockVec d => b.2 - K *ᵥ b.1 :=
    continuous_snd.sub (h3.comp continuous_fst)
  exact (h4 continuous_fst (h1.comp continuous_fst)).add (h4 h5 (h2.comp h5))

theorem form_zero [MeasurableSpace S] (W : Level d n S) : W.form 0 = 0 := by
  simp [Level.form, meanForm]

/-- The price and the mass of the correction of a load `(f, K f)` supported in `𝒰`. -/
theorem load_bound [MeasurableSpace S] (hd : 1 ≤ d) (V : CellEnv d S) (F W : Level d n S)
    (m : Contact d n → ℝ) {t : ℝ} {L : Mat d} (hL : IsUnit L.det) {Γ : ℝ}
    {h : ℕ} {Y : LoadFamily d n S} {Z : (Fin d → ℤ) → Sample d S → ℝ≥0∞} {x : Sample d S}
    (hcorr : ∀ k b, IsLoadField h b →
      IsCorrection (patchCells L Γ k) (Y.volt k b x) (Y.current k b x))
    (hzero : ∀ k b, IsLoadField h b → Disjoint (patch L k) (tsupport b) →
      Y.volt k b x = 0 ∧ Y.current k b x = 0)
    (hbound : ∀ b, IsLoadField h b →
      massCost V F m t 0 x b (Y.sumVolt b x) (Y.sumCurrent b x) ≤
        ∑' k, Z k x * patchIntegral W.form L h b k)
    {K A : Mat d} {κ : ℝ} (hκ : 0 ≤ κ) (hU : 0 < W.U)
    (hform : ∀ p : Vec d, W.form (p, K *ᵥ p) ≤ κ * vecNormSq (A *ᵥ p) / W.U)
    {f : Vec d → Vec d} (hf : ContDiff ℝ ∞ f) {𝒰 : Set (Vec d)} (hsupp : tsupport f ⊆ 𝒰)
    (hcpt : HasCompactSupport f) {Λ : ℝ≥0∞} (hZ : ∀ k, (patch L k ∩ 𝒰).Nonempty → Z k x ≤ Λ)
    {Nc : Set (Fin d → ℤ)} (hNc : ∀ k, (patch L k ∩ 𝒰).Nonempty → patchCells L Γ k ⊆ Nc)
    {I : ℝ≥0∞} (hI : ∫⁻ y in 𝒰, ENNReal.ofReal (sqJets L h (fun y => A *ᵥ f y) y) ≤ I) :
    ∃ (y : Contact d n → ℝ) (g : (Fin d → ℤ) → Terminal d n → ℝ), IsCorrection Nc y g ∧
      ∑' z, loadPrice F x (pairLoad K f) y g z ≤
        Λ * ENNReal.ofReal (((16 * d + 1) ^ d : ℕ) * K11.numIdx d h * κ * d / W.U) * I ∧
      ∑' z, ENNReal.ofReal (t⁻¹ * faceSum z fun y' => m y' * y y' ^ 2) ≤
        Λ * ENNReal.ofReal (((16 * d + 1) ^ d : ℕ) * K11.numIdx d h * κ * d / W.U) * I := by
  set b : Vec d → BlockVec d := pairLoad K f with hb
  set T : Vec d →L[ℝ] BlockVec d := (ContinuousLinearMap.id ℝ (Vec d)).prod (mclm K) with hT
  have hbT : b = fun y => T (f y) := rfl
  have hbs : ContDiff ℝ ∞ b := by
    rw [hbT]
    exact T.contDiff.comp hf
  have hbsupp : tsupport b ⊆ tsupport f := by
    refine closure_mono fun y hy h0 => hy ?_
    rw [hbT]
    simp only [h0, map_zero]
  have hbc : HasCompactSupport b :=
    hcpt.of_isClosed_subset (isClosed_tsupport _) hbsupp
  have hload : IsLoadField h b := ⟨hbs.of_le (by exact_mod_cast le_top), hbc⟩
  have hmeet : ∀ k, (patch L k ∩ tsupport b).Nonempty → (patch L k ∩ 𝒰).Nonempty :=
    fun k hk => hk.mono (Set.inter_subset_inter_right _ (hbsupp.trans hsupp))
  refine ⟨Y.sumVolt b x, Y.sumCurrent b x, ?_, ?_⟩
  · exact K11.isCorrection_sum hcorr hzero hload (K11.finite_patches hd hL hbc)
      fun k hk => hNc k (hmeet k hk)
  set G : Vec d → Vec d := fun y => A *ᵥ f y with hG
  set c : ℝ := κ * d / W.U with hc
  have hc0 : 0 ≤ c := div_nonneg (mul_nonneg hκ (Nat.cast_nonneg _)) hU.le
  set Qf : Vec d → ℝ≥0∞ := fun y => ENNReal.ofReal (c * sqJets L h G y) with hQf
  have hQ : ∀ y, ∀ i ∈ Finset.range (h + 1), ∀ j : Fin i → Fin d,
      ENNReal.ofReal (W.form (coordDeriv L j b y)) ≤ (tsupport b).indicator Qf y := by
    intro y i hi j
    by_cases hy : y ∈ tsupport b
    · rw [Set.indicator_of_mem hy]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : coordDeriv L j b y = (coordDeriv L j f y, K *ᵥ coordDeriv L j f y) := by
        rw [hbT, coordDeriv_clm L j hf T y]
        rfl
      have h2 : A *ᵥ coordDeriv L j f y = coordDeriv L j G y :=
        (coordDeriv_clm L j hf (mclm A) y).symm
      rw [h1]
      refine (hform _).trans ?_
      rw [h2, hc, div_mul_eq_mul_div, mul_assoc]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hκ) hU.le
      refine (vecNormSq_le_norm _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_coordDeriv_le_jet L j G y) 2).trans ?_
      exact Finset.single_le_sum (f := fun i => jet L G i y ^ 2) (fun _ _ => sq_nonneg _) hi
    · rw [Set.indicator_of_notMem hy, K11.coordDeriv_eq_zero hy, form_zero, ENNReal.ofReal_zero]
  have h1 := (hbound b hload).trans (K11.tsum_patchIntegral_le hd hL (form := W.form)
    (show Continuous W.form from (continuous_meanForm _ _).div_const _) (form_zero W) hbs
    (Z := fun k => Z k x) (Λ := Λ) (fun k hk => hZ k (hmeet k hk)) hQ)
  have h2 : ∫⁻ y in tsupport b, Qf y ≤ ENNReal.ofReal c * I := by
    refine (lintegral_mono_set (hbsupp.trans hsupp)).trans ?_
    have e : (fun y => Qf y) = fun y => ENNReal.ofReal c * ENNReal.ofReal (sqJets L h G y) :=
      funext fun y => ENNReal.ofReal_mul hc0
    rw [e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul' le_rfl hI
  have h3 : massCost V F m t 0 x b (Y.sumVolt b x) (Y.sumCurrent b x) ≤
      Λ * ENNReal.ofReal (((16 * d + 1) ^ d : ℕ) * K11.numIdx d h * κ * d / W.U) * I := by
    refine h1.trans ?_
    have e : (((16 * d + 1) ^ d : ℕ) : ℝ) * K11.numIdx d h * κ * d / W.U =
        (((16 * d + 1) ^ d : ℕ) : ℝ) * ((K11.numIdx d h : ℝ) * c) := by
      rw [hc]
      ring
    rw [e, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl h2))).trans_eq ?_
    ring
  have h4 : massCost V F m t 0 x b (Y.sumVolt b x) (Y.sumCurrent b x) =
      ∑' z, loadPrice F x b (Y.sumVolt b x) (Y.sumCurrent b x) z +
        ∑' z, ENNReal.ofReal (t⁻¹ * faceSum z fun y' => m y' * Y.sumVolt b x y' ^ 2) := by
    rw [massCost, ← ENNReal.tsum_add]
    refine tsum_congr fun z => ?_
    rw [Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  rw [h4] at h3
  exact ⟨le_self_add.trans h3, le_add_self.trans h3⟩

end HDHC.H11
