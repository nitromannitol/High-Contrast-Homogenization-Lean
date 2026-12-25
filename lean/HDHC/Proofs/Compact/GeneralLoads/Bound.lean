module

public import HDHC.Proofs.Compact.GeneralLoads.Series
public import HDHC.Proofs.Compact.GeneralLoads.Quadratic
public import HDHC.Defs.Cube.Sanity
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

/-!
# The bound of the cost of the series

Helper of `GeneralLoads.Stmt`: the weighted sum of the squares of the coefficients against the
integrals of the derivatives of the load, the bound for one patch, and the sum over the patches.
-/

@[expose] public section

open Matrix MeasureTheory
open scoped ENNReal ContDiff

namespace HDHC.LoadK6

variable {d n : ℕ} {L : Mat d} {β : BlockVec d →L[ℝ] (Fin (2 * d) → ℝ)} {k : Fin d → ℤ}

/-! ## Derivatives along one direction -/

private theorem iteratedDeriv_line {m : ℕ} {f : Vec d → ℝ} (hf : ContDiff ℝ m f) (j : Fin d)
    (ξ : Vec d) :
    iteratedDeriv m (fun t : ℝ => f (ξ + t • Pi.single j 1)) 0 = dirDeriv j m f ξ := by
  set Φ : ℝ →L[ℝ] Vec d := ContinuousLinearMap.toSpanSingleton ℝ (Pi.single j 1) with hΦ
  have h : (fun t : ℝ => f (ξ + t • Pi.single j 1)) = (fun w => f (ξ + w)) ∘ Φ := by
    funext t
    simp [hΦ]
  have hs : ContDiff ℝ m fun w => f (ξ + w) := hf.comp (contDiff_const.add contDiff_id)
  rw [h, iteratedDeriv_eq_iteratedFDeriv, Φ.iteratedFDeriv_comp_right hs 0 le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left, map_zero,
    add_zero]
  simp only [hΦ, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  rfl

/-- Leibniz for the derivative of a product in one direction. -/
private theorem abs_dirDeriv_mul_le {m : ℕ} {f g : Vec d → ℝ} (hf : ContDiff ℝ m f)
    (hg : ContDiff ℝ m g) (j : Fin d) (ξ : Vec d) :
    |dirDeriv j m (fun x => f x * g x) ξ| ≤
      ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * |dirDeriv j i f ξ| *
        |dirDeriv j (m - i) g ξ| := by
  have hline : ∀ F : Vec d → ℝ, ContDiff ℝ m F →
      ContDiff ℝ m fun t : ℝ => F (ξ + t • Pi.single j 1) := fun F hF =>
    hF.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have h := norm_iteratedFDeriv_mul_le (N := (m : ℕ∞ω)) (hline f hf) (hline g hg) (0 : ℝ)
    (n := m) le_rfl
  have e : ∀ (F : Vec d → ℝ) (i : ℕ), i ≤ m → ContDiff ℝ m F →
      ‖iteratedFDeriv ℝ i (fun t : ℝ => F (ξ + t • Pi.single j 1)) 0‖ = |dirDeriv j i F ξ| := by
    intro F i hi hF
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs,
      iteratedDeriv_line (hF.of_le (by exact_mod_cast hi))]
  rw [e (fun x => f x * g x) m le_rfl (hf.mul hg)] at h
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_))
  rw [e f i (by rw [Finset.mem_range] at hi; omega) hf, e g (m - i) (Nat.sub_le _ _) hg]

/-- The components of the load, without the bump. -/
private noncomputable def rawFn (L : Mat d) (β : BlockVec d →L[ℝ] (Fin (2 * d) → ℝ))
    (k : Fin d → ℤ) (b : Vec d → BlockVec d) (l : Fin (2 * d)) (ξ : Vec d) : ℝ :=
  β (b (patchCenter L k + L *ᵥ ξ)) l

private theorem contDiff_rawFn {m : ℕ} {b : Vec d → BlockVec d} (hb : ContDiff ℝ m b)
    (l : Fin (2 * d)) : ContDiff ℝ m (rawFn L β k b l) := by
  have h : ContDiff ℝ m fun ξ : Vec d => patchCenter L k + L *ᵥ ξ :=
    contDiff_const.add (LinearMap.toContinuousLinearMap (Matrix.mulVecLin L)).contDiff
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * d) => ℝ) l).comp
    β).contDiff.comp (hb.comp h)

private theorem dirDeriv_rawFn {m : ℕ} {b : Vec d → BlockVec d} (hb : ContDiff ℝ m b)
    (l : Fin (2 * d)) (j : Fin d) (ξ : Vec d) :
    dirDeriv j m (rawFn L β k b l) ξ =
      β (coordDeriv L (fun _ : Fin m => j) b (patchCenter L k + L *ᵥ ξ)) l := by
  set Φ : Vec d →L[ℝ] Vec d := LinearMap.toContinuousLinearMap (Matrix.mulVecLin L) with hΦ
  set g : Vec d → BlockVec d := fun w => b (patchCenter L k + Φ w) with hg
  have hgc : ContDiff ℝ m g := hb.comp (contDiff_const.add Φ.contDiff)
  set ℓ : BlockVec d →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * d) => ℝ) l).comp β with hℓ
  have h1 : rawFn L β k b l = ℓ ∘ g := rfl
  have h2 : (fun w : Vec d => b (patchCenter L k + L *ᵥ ξ + L *ᵥ w)) = fun w => g (ξ + w) := by
    funext w
    rw [hg]
    dsimp only
    rw [map_add, ← add_assoc]
    rfl
  unfold dirDeriv coordDeriv
  rw [h1, h2, iteratedFDeriv_comp_add_left, add_zero,
    ℓ.iteratedFDeriv_comp_left hgc.contDiffAt le_rfl]
  rfl

private theorem sq_sum_mul_le' {ι : Type*} (s : Finset ι) (a v : ι → ℝ) :
    (∑ i ∈ s, a i * v i) ^ 2 ≤ (∑ i ∈ s, a i ^ 2) * ∑ i ∈ s, v i ^ 2 :=
  Finset.sum_mul_sq_le_sq_mul_sq s a v

/-- The closed ball that contains the support of the bump. -/
private def bumpBall (d : ℕ) : Set (Vec d) := {ξ | vecNormSq ξ ≤ 9 / 64}

private theorem isCompact_bumpBall : IsCompact (bumpBall d) := by
  refine (isCompact_closedBall (0 : Vec d) 1).of_isClosed_subset
    (isClosed_le contDiff_vecNormSq.continuous continuous_const) fun ξ hξ => ?_
  have h := (sq_norm_le_vecNormSq ξ).trans hξ
  rw [mem_closedBall_zero_iff]
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 (h.trans (by norm_num))

private theorem dirDeriv_loadBump_eq_zero (hd : 1 ≤ d) (i : ℕ) (j : Fin d) {ξ : Vec d}
    (h : ξ ∉ bumpBall d) : dirDeriv j i loadBump ξ = 0 := by
  have h1 : ξ ∉ tsupport (loadBump : Vec d → ℝ) := by
    refine fun hc => h (closure_minimal (s := Function.support (loadBump : Vec d → ℝ))
      (fun x hx => vecNormSq_le_of_loadBump_ne_zero hd hx)
      (isClosed_le contDiff_vecNormSq.continuous continuous_const) hc)
  have h2 : iteratedFDeriv ℝ i (loadBump : Vec d → ℝ) ξ = 0 := by
    by_contra hne
    exact h1 (support_iteratedFDeriv_subset (𝕜 := ℝ) i hne)
  simp [dirDeriv, h2]

/-- The derivatives of the bump are bounded. -/
private theorem exists_dirDeriv_loadBump_bound (hd : 1 ≤ d) (i : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (j : Fin d) (ξ : Vec d), |dirDeriv j i loadBump ξ| ≤ B := by
  have hn : IsNear (loadBump : Vec d → ℝ) :=
    ⟨(contDiff_loadBump hd).continuous, fun _ h => norm_le_of_loadBump_ne_zero hd h⟩
  have hc : ContDiff ℝ i (loadBump : Vec d → ℝ) :=
    (contDiff_loadBump hd).of_le (by exact_mod_cast le_top)
  have h : ∀ j : Fin d, ∃ B : ℝ, ∀ ξ, ‖dirDeriv j i loadBump ξ‖ ≤ B := fun j =>
    (isNear_dirDeriv hn hc j).continuous.bounded_above_of_compact_support
      (isNear_dirDeriv hn hc j).hasCompactSupport
  choose B hB using h
  have hB0 : ∀ j, 0 ≤ B j := fun j => (norm_nonneg _).trans (hB j 0)
  exact ⟨∑ j, B j, Finset.sum_nonneg fun j _ => hB0 j, fun j ξ =>
    (hB j ξ).trans (Finset.single_le_sum (fun j _ => hB0 j) (Finset.mem_univ j))⟩

/-! ## The coefficients against the integrals of the load -/

/-- The squares of the derivatives of the components are integrable over the ball. -/
private theorem integrableOn_sq_rawFn {m : ℕ} {b : Vec d → BlockVec d} (hb : ContDiff ℝ m b)
    (l : Fin (2 * d)) (j : Fin d) :
    IntegrableOn (fun ξ => dirDeriv j m (rawFn L β k b l) ξ ^ 2) (bumpBall d) := by
  have h : Continuous (dirDeriv j m (rawFn L β k b l)) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Vec d) ℝ
      fun _ => Pi.single j 1).continuous.comp
      ((contDiff_rawFn hb l).continuous_iteratedFDeriv le_rfl)
  exact (h.pow 2).continuousOn.integrableOn_compact isCompact_bumpBall

private theorem continuous_coordDeriv {h : ℕ} {b : Vec d → BlockVec d} (hb : ContDiff ℝ h b)
    {m : ℕ} (hm : m ≤ h) (j : Fin m → Fin d) : Continuous (coordDeriv L j b) := by
  set Φ : Vec d →L[ℝ] Vec d := LinearMap.toContinuousLinearMap (Matrix.mulVecLin L) with hΦ
  have hbm : ContDiff ℝ m b := hb.of_le (by exact_mod_cast hm)
  have e : coordDeriv L j b = fun x =>
      (iteratedFDeriv ℝ m b x).compContinuousLinearMap (fun _ => Φ)
        (fun i => Pi.single (j i) 1) := by
    funext x
    have h1 : (fun w : Vec d => b (x + L *ᵥ w)) = (fun w => b (x + w)) ∘ Φ := rfl
    have hs : ContDiff ℝ m fun w => b (x + w) := hbm.comp (contDiff_const.add contDiff_id)
    unfold coordDeriv
    rw [h1, Φ.iteratedFDeriv_comp_right hs 0 le_rfl,
      iteratedFDeriv_comp_add_left, map_zero, add_zero]
  rw [e]
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Vec d) (BlockVec d)
    fun i => Φ (Pi.single (j i) 1)).continuous.comp (hbm.continuous_iteratedFDeriv le_rfl)

private theorem volume_image_mulVec (s : Set (Vec d)) :
    volume ((fun w : Vec d => L *ᵥ w) '' s) = ENNReal.ofReal |L.det| * volume s := by
  have h := Measure.addHaar_image_linearMap (volume : Measure (Vec d)) (Matrix.mulVecLin L) s
  rw [show LinearMap.det (Matrix.mulVecLin L) = L.det by
    rw [← Matrix.toLin'_apply', LinearMap.det_toLin']] at h
  exact h

/-- The volume of an ellipsoid. -/
theorem volume_ellipsoid (x₀ : Vec d) (L : Mat d) :
    volume (ellipsoid x₀ L) =
      ENNReal.ofReal |L.det| * volume (ellipsoid (0 : Vec d) (1 : Mat d)) := by
  have h1 : ellipsoid (0 : Vec d) (1 : Mat d) = {w | vecNormSq w < 1} := by
    ext x
    simp [ellipsoid]
  have h2 : ellipsoid x₀ L =
      (fun v => x₀ + v) '' ((fun w => L *ᵥ w) '' ellipsoid (0 : Vec d) (1 : Mat d)) := by
    rw [h1, Set.image_image]
    ext x
    simp only [ellipsoid, Set.mem_ofPred_eq, Set.mem_image]
    exact exists_congr fun w => and_congr_right fun _ => eq_comm
  rw [h2, Set.image_add_left, measure_preimage_add, volume_image_mulVec]

theorem volume_unit_ellipsoid_ne_top : volume (ellipsoid (0 : Vec d) (1 : Mat d)) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (measure_closedBall_lt_top (x := (0 : Vec d)) (r := 1)).ne
    (measure_mono ?_)
  rintro x ⟨w, hw, rfl⟩
  rw [zero_add, one_mulVec, mem_closedBall_zero_iff]
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 ((sq_norm_le_vecNormSq w).trans hw.le)

theorem volume_unit_ellipsoid_ne_zero : volume (ellipsoid (0 : Vec d) (1 : Mat d)) ≠ 0 := by
  have h : ellipsoid (0 : Vec d) (1 : Mat d) = {w | vecNormSq w < 1} := by
    ext x
    simp [ellipsoid]
  rw [h]
  refine (IsOpen.measure_pos volume (isOpen_lt contDiff_vecNormSq.continuous continuous_const)
    ⟨0, ?_⟩).ne'
  simp [vecNormSq, vecDot]

/-- One term of `patchIntegral` bounds the integral in the coordinates of the patch. -/
private theorem ofReal_setIntegral_le_patchIntegral (hL : L.PosDef) (form : BlockVec d → ℝ)
    (hform : ∀ v, form v = ∑ l, β v l ^ 2) {h : ℕ} {b : Vec d → BlockVec d} (hb : ContDiff ℝ h b)
    {m : ℕ} (hm : m ≤ h) (j : Fin d) :
    ENNReal.ofReal (∫ ξ in bumpBall d, ∑ l, dirDeriv j m (rawFn L β k b l) ξ ^ 2) ≤
      ENNReal.ofReal |L.det|⁻¹ * patchIntegral form L h b k := by
  set B := bumpBall d with hB
  set G : Vec d → ℝ := fun x => form (coordDeriv L (fun _ : Fin m => j) b x) with hG
  have hbm : ContDiff ℝ m b := hb.of_le (by exact_mod_cast hm)
  have hG0 : ∀ x, 0 ≤ G x := fun x => by
    rw [hG]
    dsimp only
    rw [hform]
    positivity
  have hGc : Continuous G := by
    have : G = fun x => ∑ l, β (coordDeriv L (fun _ : Fin m => j) b x) l ^ 2 :=
      funext fun x => hform _
    rw [this]
    exact continuous_finsetSum _ fun l _ => ((continuous_apply l).comp
      (β.continuous.comp (continuous_coordDeriv hb hm _))).pow 2
  have e : (fun ξ => ∑ l, dirDeriv j m (rawFn L β k b l) ξ ^ 2) =
      fun ξ => G (patchCenter L k + L *ᵥ ξ) := by
    funext ξ
    rw [hG]
    dsimp only
    rw [hform]
    exact Finset.sum_congr rfl fun l _ => by rw [dirDeriv_rawFn hbm]
  have hc : Continuous fun ξ : Vec d => G (patchCenter L k + L *ᵥ ξ) :=
    hGc.comp (continuous_const.add (continuous_const.matrix_mulVec continuous_id))
  rw [e, ofReal_integral_eq_lintegral_ofReal
    (hc.continuousOn.integrableOn_compact isCompact_bumpBall)
    (Filter.Eventually.of_forall fun _ => hG0 _)]
  -- the change of variables
  have hdet : L.det ≠ 0 := hL.det_pos.ne'
  have hemb : MeasurableEmbedding fun ξ : Vec d => patchCenter L k + L *ᵥ ξ := by
    refine (continuous_const.add
      (continuous_const.matrix_mulVec continuous_id)).measurableEmbedding
      fun a c (h : patchCenter L k + L *ᵥ a = patchCenter L k + L *ᵥ c) => ?_
    have := congrArg (patchCoord L k) h
    rwa [patchCoord_add_mulVec hL, patchCoord_add_mulVec hL] at this
  have hmap : (volume : Measure (Vec d)).map (fun ξ => patchCenter L k + L *ᵥ ξ) =
      ENNReal.ofReal |L.det|⁻¹ • volume := by
    have h1 : (fun ξ => patchCenter L k + L *ᵥ ξ) =
        (fun v => patchCenter L k + v) ∘ Matrix.toLin' L := rfl
    have h2 : Measurable (Matrix.toLin' L) :=
      (continuous_const.matrix_mulVec continuous_id).measurable
    rw [h1, ← Measure.map_map (measurable_const_add _) h2,
      Real.map_matrix_volume_pi_eq_smul_volume_pi hdet, Measure.map_smul, map_add_left_eq_self,
      abs_inv]
    exact (measurable_const_add _).aemeasurable
  have hsub : (fun ξ => patchCenter L k + L *ᵥ ξ) '' B ⊆ patch L k := by
    rintro _ ⟨ξ, hξ, rfl⟩
    refine ⟨(2 : ℝ)⁻¹ • ξ, ?_, ?_⟩
    · have e : vecNormSq ((2 : ℝ)⁻¹ • ξ) = (2 : ℝ)⁻¹ ^ 2 * vecNormSq ξ := by
        rw [← norm_toLp_sq, ← norm_toLp_sq, WithLp.toLp_smul, norm_smul, mul_pow,
          Real.norm_eq_abs, sq_abs]
      have h1 : vecNormSq ξ ≤ 9 / 64 := hξ
      rw [e]
      linarith
    · rw [smul_mulVec, mulVec_smul, smul_smul, mul_inv_cancel₀ (two_ne_zero' ℝ), one_smul]
  have h3 : ∫⁻ ξ in B, ENNReal.ofReal (G (patchCenter L k + L *ᵥ ξ)) =
      ∫⁻ x in (fun ξ => patchCenter L k + L *ᵥ ξ) '' B, ENNReal.ofReal (G x)
        ∂(volume.map fun ξ => patchCenter L k + L *ᵥ ξ) := by
    rw [hemb.restrict_map, hemb.lintegral_map, Set.preimage_image_eq _ hemb.injective]
  rw [h3, hmap, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  refine mul_le_mul' le_rfl ((lintegral_mono_set hsub).trans ?_)
  unfold patchIntegral
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hm)))
  exact Finset.single_le_sum (f := fun j : Fin m → Fin d =>
    ∫⁻ x in patch L k, ENNReal.ofReal (form (coordDeriv L j b x))) (fun _ _ => zero_le)
    (Finset.mem_univ fun _ => j)

/-! ## The weighted sum of the squares of the coefficients -/

/-- The weight `(1 + |n|)^{2h}`. -/
noncomputable def modeWeight (h : ℕ) (m : Fin d → ℤ) : ℝ := freqSize m ^ (2 * h)

theorem modeWeight_pos (h : ℕ) (m : Fin d → ℤ) : 0 < modeWeight h m :=
  pow_pos (freqSize_pos _) _

/-- **Parseval**: the weighted sum of the squares of the coefficients of the load on a patch is at
most `C |det L|⁻¹` times the integral of the load and its derivatives over the patch. -/
theorem exists_modeCoef_sq_bound (hd : 1 ≤ d) (h : ℕ) (hh : 1 ≤ h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : Mat d), L.PosDef → ∀ (β : BlockVec d →L[ℝ] (Fin (2 * d) → ℝ))
      (form : BlockVec d → ℝ), (∀ v, form v = ∑ l, β v l ^ 2) →
      ∀ (k : Fin d → ℤ) (b : Vec d → BlockVec d), IsLoadField h b →
        (Summable fun ν : ModeIndex d => modeCoef L β k b ν ^ 2 * modeWeight h ν.1) ∧
          ENNReal.ofReal (∑' ν : ModeIndex d, modeCoef L β k b ν ^ 2 * modeWeight h ν.1) ≤
            ENNReal.ofReal C * (ENNReal.ofReal |L.det|⁻¹ * patchIntegral form L h b k) := by
  choose B hB0 hB using fun i => exists_dirDeriv_loadBump_bound (d := d) hd i
  set K : ℝ := ∑ i ∈ Finset.range (h + 1), ((h.choose i : ℝ) * B i) ^ 2 with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ => sq_nonneg _
  set c : ℝ := 4 ^ h * ((2 : ℝ) ^ d)⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨c * (B 0 ^ 2 + K * (d * (h + 1))), by positivity,
    fun L hL β form hform k b hb => ?_⟩
  have hbc : ContDiff ℝ h b := hb.contDiff
  set I : Fin d → ℕ → ℝ := fun j m =>
    ∫ ξ in bumpBall d, ∑ l, dirDeriv j m (rawFn L β k b l) ξ ^ 2 with hI
  set P := ENNReal.ofReal |L.det|⁻¹ * patchIntegral form L h b k with hP
  have hIP : ∀ j m, m ≤ h → ENNReal.ofReal (I j m) ≤ P := fun j m hm =>
    ofReal_setIntegral_le_patchIntegral hL form hform hbc hm j
  have hI0 : ∀ j m, 0 ≤ I j m := fun j m =>
    integral_nonneg fun ξ => Finset.sum_nonneg fun l _ => sq_nonneg _
  have hint : ∀ j m l, m ≤ h →
      IntegrableOn (fun ξ => dirDeriv j m (rawFn L β k b l) ξ ^ 2) (bumpBall d) :=
    fun j m l hm => integrableOn_sq_rawFn (hbc.of_le (by exact_mod_cast hm)) l j
  have hsumI : ∀ j m, m ≤ h →
      ∑ l, ∫ ξ in bumpBall d, dirDeriv j m (rawFn L β k b l) ξ ^ 2 = I j m := fun j m hm =>
    (integral_finsetSum _ fun l _ => hint j m l hm).symm
  have hBm : MeasurableSet (bumpBall d) := isCompact_bumpBall.isClosed.measurableSet
  have hn : ∀ l, IsNear (loadFn L β k b l) := fun l => isNear_loadFn hd hbc.continuous l
  have hm : ∀ l, ContDiff ℝ h (loadFn L β k b l) := fun l => contDiff_loadFn hd hbc l
  have hraw : ∀ l, ContDiff ℝ h (rawFn L β k b l) := fun l => contDiff_rawFn hbc l
  -- the derivatives of the product
  have hprod : ∀ (j : Fin d) (l) (ξ : Vec d), dirDeriv j h (loadFn L β k b l) ξ ^ 2 ≤
      (bumpBall d).indicator (fun ξ => K * ∑ i ∈ Finset.range (h + 1),
        dirDeriv j (h - i) (rawFn L β k b l) ξ ^ 2) ξ := by
    intro j l ξ
    have h1 := abs_dirDeriv_mul_le
      ((contDiff_loadBump hd).of_le (by exact_mod_cast le_top) : ContDiff ℝ h loadBump)
      (hraw l) j ξ
    change |dirDeriv j h (loadFn L β k b l) ξ| ≤ _ at h1
    by_cases hξ : ξ ∈ bumpBall d
    · rw [Set.indicator_of_mem hξ]
      have h2 : |dirDeriv j h (loadFn L β k b l) ξ| ≤
          ∑ i ∈ Finset.range (h + 1), ((h.choose i : ℝ) * B i) *
            |dirDeriv j (h - i) (rawFn L β k b l) ξ| := by
        refine h1.trans (Finset.sum_le_sum fun i _ => ?_)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hB i j ξ) (Nat.cast_nonneg _)) (abs_nonneg _)
      have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      rw [sq_abs] at h3
      refine h3.trans ((sq_sum_mul_le' _ _ _).trans_eq ?_)
      simp only [sq_abs, hK]
    · rw [Set.indicator_of_notMem hξ]
      have h2 : |dirDeriv j h (loadFn L β k b l) ξ| ≤ 0 := by
        refine h1.trans (le_of_eq (Finset.sum_eq_zero fun i _ => ?_))
        rw [dirDeriv_loadBump_eq_zero hd i j hξ, abs_zero, mul_zero, zero_mul]
      rw [abs_nonpos_iff] at h2
      rw [h2, zero_pow two_ne_zero]
  have hD : ∀ (j : Fin d) (l), ∫ ξ, dirDeriv j h (loadFn L β k b l) ξ ^ 2 ≤
      K * ∑ i ∈ Finset.range (h + 1),
        ∫ ξ in bumpBall d, dirDeriv j (h - i) (rawFn L β k b l) ξ ^ 2 := by
    intro j l
    have h1 : IntegrableOn (fun ξ => K * ∑ i ∈ Finset.range (h + 1),
        dirDeriv j (h - i) (rawFn L β k b l) ξ ^ 2) (bumpBall d) :=
      (integrable_finsetSum _ fun i _ => hint j _ l (Nat.sub_le _ _)).const_mul _
    refine (integral_mono (isNear_dirDeriv (hn l) (hm l) j).integrable_sq
      ((integrable_indicator_iff hBm).2 h1) (hprod j l)).trans_eq ?_
    rw [integral_indicator hBm, integral_const_mul,
      integral_finsetSum _ fun i _ => hint j _ l (Nat.sub_le _ _)]
  have hF : ∀ (j : Fin d) (l), ∫ ξ, loadFn L β k b l ξ ^ 2 ≤
      B 0 ^ 2 * ∫ ξ in bumpBall d, rawFn L β k b l ξ ^ 2 := by
    intro j l
    have h0 : ∀ f : Vec d → ℝ, dirDeriv j 0 f = f := fun f => by
      funext ξ
      simp [dirDeriv]
    have h1 : IntegrableOn (fun ξ => B 0 ^ 2 * rawFn L β k b l ξ ^ 2) (bumpBall d) := by
      have := hint j 0 l (Nat.zero_le _)
      rw [h0] at this
      exact this.const_mul _
    have h2 : ∀ ξ, loadFn L β k b l ξ ^ 2 ≤
        (bumpBall d).indicator (fun ξ => B 0 ^ 2 * rawFn L β k b l ξ ^ 2) ξ := by
      intro ξ
      have e : loadFn L β k b l ξ = loadBump ξ * rawFn L β k b l ξ := rfl
      rw [e, mul_pow]
      by_cases hξ : ξ ∈ bumpBall d
      · rw [Set.indicator_of_mem hξ]
        have h3 := hB 0 j ξ
        rw [h0] at h3
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h3 2
      · rw [Set.indicator_of_notMem hξ]
        have h3 := dirDeriv_loadBump_eq_zero hd 0 j hξ
        rw [h0] at h3
        rw [h3, zero_pow two_ne_zero, zero_mul]
    refine (integral_mono (hn l).integrable_sq ((integrable_indicator_iff hBm).2 h1) h2).trans_eq ?_
    rw [integral_indicator hBm, integral_const_mul]
  -- one component
  set T : Fin (2 * d) → ℝ := fun l => ∑' m, modeWeight h m * coefSq (loadFn L β k b l) m with hT
  have hpar := fun l => tsum_weight_coefSq hd (hn l) (hm l)
  have hfib : ∀ l, HasSum (fun p : (Fin d → ℤ) × Bool =>
      modeCoef L β k b (p.1, p.2, l) ^ 2 * modeWeight h p.1) (T l) := by
    intro l
    have h1 : ∀ m : Fin d → ℤ, HasSum (fun i : Bool =>
        modeCoef L β k b (m, i, l) ^ 2 * modeWeight h m)
        (modeWeight h m * coefSq (loadFn L β k b l) m) := by
      intro m
      have : modeWeight h m * coefSq (loadFn L β k b l) m =
          ∑ i : Bool, modeCoef L β k b (m, i, l) ^ 2 * modeWeight h m := by
        rw [Fintype.sum_bool, coefSq, mul_comm, add_mul]
        rfl
      rw [this]
      exact hasSum_fintype _
    have h2 : Summable fun p : (Fin d → ℤ) × Bool =>
        modeCoef L β k b (p.1, p.2, l) ^ 2 * modeWeight h p.1 := by
      refine (summable_prod_of_nonneg fun p =>
        mul_nonneg (sq_nonneg _) (modeWeight_pos _ _).le).2 ⟨fun m => (h1 m).summable, ?_⟩
      exact (hpar l).1.congr fun m => (h1 m).tsum_eq.symm
    have h3 := h2.hasSum.prod_fiberwise h1
    rw [show T l = ∑' p : (Fin d → ℤ) × Bool,
      modeCoef L β k b (p.1, p.2, l) ^ 2 * modeWeight h p.1 from h3.tsum_eq]
    exact h2.hasSum
  set σ : Fin (2 * d) × ((Fin d → ℤ) × Bool) ≃ ModeIndex d :=
    (Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _) with hσ
  set F : ModeIndex d → ℝ := fun ν => modeCoef L β k b ν ^ 2 * modeWeight h ν.1 with hFdef
  have hF0 : ∀ ν, 0 ≤ F ν := fun ν => mul_nonneg (sq_nonneg _) (modeWeight_pos _ _).le
  have hFσ : ∀ l, HasSum (fun p => (F ∘ σ) (l, p)) (T l) := fun l => (hfib l).congr_fun fun p => rfl
  have hsF : Summable (F ∘ σ) :=
    (summable_prod_of_nonneg fun p => hF0 _).2 ⟨fun l => (hFσ l).summable, Summable.of_finite⟩
  have hsum : Summable F := σ.summable_iff.1 hsF
  have htot : ∑' ν, F ν = ∑ l, T l := by
    rw [← σ.tsum_eq F]
    exact (hsF.hasSum.prod_fiberwise hFσ).unique (hasSum_fintype _)
  refine ⟨hsum, ?_⟩
  rw [htot]
  set j₀ : Fin d := ⟨0, hd⟩ with hj₀
  have hraw0 : ∑ l, ∫ ξ in bumpBall d, rawFn L β k b l ξ ^ 2 = I j₀ 0 := by
    rw [← hsumI j₀ 0 (Nat.zero_le _)]
    refine Finset.sum_congr rfl fun l _ => ?_
    have : dirDeriv j₀ 0 (rawFn L β k b l) = rawFn L β k b l := by
      funext ξ
      simp [dirDeriv]
    rw [this]
  have hbound : ∑ l, T l ≤
      c * (B 0 ^ 2 * I j₀ 0 + K * ∑ j, ∑ i ∈ Finset.range (h + 1), I j (h - i)) := by
    have h1 : ∀ l, T l ≤ c * ((∫ ξ, loadFn L β k b l ξ ^ 2) +
        ∑ j, ∫ ξ, dirDeriv j h (loadFn L β k b l) ξ ^ 2) := fun l => (hpar l).2
    refine (Finset.sum_le_sum fun l _ => h1 l).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hc0
    · rw [← hraw0, Finset.mul_sum]
      exact Finset.sum_le_sum fun l _ => hF j₀ l
    · rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      refine (Finset.sum_le_sum fun l _ => hD j l).trans_eq ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      exact Finset.sum_congr rfl fun i _ => hsumI j _ (Nat.sub_le _ _)
  refine (ENNReal.ofReal_le_ofReal hbound).trans ?_
  have hS0 : ∀ j, 0 ≤ ∑ i ∈ Finset.range (h + 1), I j (h - i) :=
    fun j => Finset.sum_nonneg fun i _ => hI0 _ _
  have hS : ENNReal.ofReal (∑ j, ∑ i ∈ Finset.range (h + 1), I j (h - i)) ≤
      ENNReal.ofReal (d * (h + 1)) * P := by
    have h1 : ∀ j, ENNReal.ofReal (∑ i ∈ Finset.range (h + 1), I j (h - i)) ≤
        ((h + 1 : ℕ) : ℝ≥0∞) * P := by
      intro j
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ => hI0 _ _]
      refine (Finset.sum_le_sum fun i _ => hIP j (h - i) (Nat.sub_le _ _)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => hS0 j]
    refine (Finset.sum_le_sum fun j _ => h1 j).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    congr 1
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ← Nat.cast_add_one, ENNReal.ofReal_natCast]
  rw [ENNReal.ofReal_mul hc0, ENNReal.ofReal_mul hc0, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  rw [ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) (hI0 _ _))
      (mul_nonneg hK0 (Finset.sum_nonneg fun j _ => hS0 j)),
    ENNReal.ofReal_add (sq_nonneg _) (by positivity), add_mul, ENNReal.ofReal_mul (sq_nonneg _),
    ENNReal.ofReal_mul hK0, ENNReal.ofReal_mul hK0, mul_assoc]
  exact add_le_add (mul_le_mul' le_rfl (hIP _ _ (Nat.zero_le _))) (mul_le_mul' le_rfl hS)

end HDHC.LoadK6
