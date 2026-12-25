module

public import HDHC.Proofs.Walk.IterationLimit.Weighted
public import HDHC.Defs.Walk.Pairs

/-!
# The limit voltage is a solution

Helpers for `IterationLimit.Stmt`: the convergence in mean square of all differences, `𝖠u = 0`, and
`u` with its physical currents belongs to `𝒮_U`.
-/

public section

open MeasureTheory Filter Topology Matrix
open scoped ENNReal

namespace HDHC.W9

variable {d n : ℕ} {S : Type*} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst}
  {K U T₀ ca cq : ℝ} {p : Vec d} {u : Sample d S → Contact d n → ℝ}

theorem shiftContact_glue (a z : Fin d → ℤ) (b : Terminal d n) :
    shiftContact a (glue z b) = glue (z + a) b := by
  simp only [shiftContact, glue, Prod.mk.injEq, and_true]
  split_ifs
  · rfl
  · abel

theorem memLp_two_of_lintegral_lt_top {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) (h : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂Q < ∞) :
    MemLp f 2 Q := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  exact (lintegral_ofReal_ne_top_iff_integrable (hf.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun x => sq_nonneg _)).1 h.ne

/-- The mean square of the difference of `u_{T_j} - u` over two terminals. -/
noncomputable abbrev diffSq (E : WalkEnv d n S) (p : Vec d) (T₀ : ℝ)
    (u : Sample d S → Contact d n → ℝ) (j : ℕ) (y y' : Contact d n) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal ((E.volt p (dyadicTime T₀ j) x y - E.volt p (dyadicTime T₀ j) x y' -
    (u x y - u x y')) ^ 2) ∂E.law

/-- Convergence in mean square on the cell `C_0` gives it for all pairs of terminals. -/
theorem tendsto_diffSq (hE : E.IsEnvironment s K U) (hf : MassiveFacts E p K U ca cq)
    (hT : 1 ≤ T₀) (hum : ∀ y, Measurable fun x => u x y) (hust : HasStationaryDiff E.law u)
    (h0 : ∀ a b : Terminal d n,
      Tendsto (fun j => diffSq E p T₀ u j (glue 0 a) (glue 0 b)) atTop (𝓝 0))
    (y y' : Contact d n) : Tendsto (fun j => diffSq E p T₀ u j y y') atTop (𝓝 0) := by
  have htj : ∀ j, 1 ≤ dyadicTime T₀ j := fun j => hT.trans (dyadicTime_ge hT j)
  have hm : ∀ j (y y' : Contact d n), Measurable fun x => ENNReal.ofReal
      ((E.volt p (dyadicTime T₀ j) x y - E.volt p (dyadicTime T₀ j) x y' -
        (u x y - u x y')) ^ 2) := fun j y y' =>
    ((((hf.measurable_volt (htj j) y).sub (hf.measurable_volt (htj j) y')).sub
      ((hum y).sub (hum y'))).pow_const 2).ennreal_ofReal
  refine rel_of_cells (fun y y' => Tendsto (fun j => diffSq E p T₀ u j y y') atTop (𝓝 0))
    ⟨fun y => ?_, fun {y y'} h => ?_, fun {y y' y''} h h' => ?_⟩ (fun z a b => ?_) y y'
  · simp [diffSq]
  · refine h.congr fun j => lintegral_congr fun x => ?_
    congr 1
    ring
  · have hb : Tendsto (fun j => 2 * diffSq E p T₀ u j y y' + 2 * diffSq E p T₀ u j y' y'')
        atTop (𝓝 0) := by
      simpa using (ENNReal.Tendsto.const_mul h (Or.inr (by simp : (2 : ℝ≥0∞) ≠ ∞))).add
        (ENNReal.Tendsto.const_mul h' (Or.inr (by simp : (2 : ℝ≥0∞) ≠ ∞)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => zero_le)
      fun j => ?_
    simp only [diffSq]
    rw [← lintegral_const_mul _ (hm j y y'), ← lintegral_const_mul _ (hm j y' y''),
      ← lintegral_add_left ((hm j y y').const_mul _)]
    refine lintegral_mono fun x => ?_
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add
        (mul_nonneg zero_le_two (sq_nonneg _)) (mul_nonneg zero_le_two (sq_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [sq_nonneg ((E.volt p (dyadicTime T₀ j) x y - E.volt p (dyadicTime T₀ j) x y' -
      (u x y - u x y')) - (E.volt p (dyadicTime T₀ j) x y' -
        E.volt p (dyadicTime T₀ j) x y'' - (u x y' - u x y'')))]
  · refine (h0 a b).congr fun j => ?_
    have hae : ∀ᵐ x ∂E.law, ENNReal.ofReal ((E.volt p (dyadicTime T₀ j) (shiftSample z x)
          (glue 0 a) - E.volt p (dyadicTime T₀ j) (shiftSample z x) (glue 0 b) -
          (u (shiftSample z x) (glue 0 a) - u (shiftSample z x) (glue 0 b))) ^ 2) =
        ENNReal.ofReal ((E.volt p (dyadicTime T₀ j) x (glue z a) -
          E.volt p (dyadicTime T₀ j) x (glue z b) - (u x (glue z a) - u x (glue z b))) ^ 2) := by
      filter_upwards [hf.diff _ (htj j) z, hust z] with x h1 h2
      rw [h1, h2, shiftContact_glue, shiftContact_glue, zero_add]
    exact ((measurePreserving_shift hE z).lintegral_comp (hm j (glue 0 a) (glue 0 b))).symm.trans
      (lintegral_congr_ae hae)

/-- `𝖠u = 0`. -/
theorem ae_op_eq_zero (hE : E.IsEnvironment s K U) (hf : MassiveFacts E p K U ca cq)
    (hT : 1 ≤ T₀) {σ M : ℝ} (hσ : 0 < σ) (hL : Levels E p T₀ σ M)
    (hlim : ∀ᵐ x ∂E.law, ∀ y y', Tendsto (fun j =>
      E.volt p (dyadicTime T₀ j) x y - E.volt p (dyadicTime T₀ j) x y') atTop
        (𝓝 (u x y - u x y'))) :
    ∀ᵐ x ∂E.law, ∀ y, (globalNet (E.field x)).op (u x) y = 0 := by
  have htj : ∀ j, 1 ≤ dyadicTime T₀ j := fun j => hT.trans (dyadicTime_ge hT j)
  set q : ℝ := 2 ^ (-σ) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set F : (Fin d → ℤ) → ℕ → Sample d S → ℝ≥0∞ := fun z j x =>
    ENNReal.ofReal ((dyadicTime T₀ j)⁻¹ *
      faceSum z fun y => E.mass x y * E.corr p (dyadicTime T₀ j) x y ^ 2) with hF
  have hFm : ∀ z j, Measurable (F z j) := fun z j =>
    ((measurable_faceMass hE (hf.meas _ (htj j)) z).const_mul _).ennreal_ofReal
  have hfin : ∀ z, ∀ᵐ x ∂E.law, ∑' j, F z j x < ∞ := by
    intro z
    refine ae_lt_top (Measurable.tsum (hFm z)) (ne_of_lt ?_)
    rw [lintegral_tsum fun j => (hFm z j).aemeasurable]
    have h1 : ∀ j, ∫⁻ x, F z j x ∂E.law ≤ ENNReal.ofReal (M * q ^ j) := by
      intro j
      have h2 : ∫⁻ x, F z j x ∂E.law = E.corrLevel p T₀ j := by
        have hg : Measurable fun r : ℝ => ENNReal.ofReal ((dyadicTime T₀ j)⁻¹ * r) :=
          (measurable_id.const_mul _).ennreal_ofReal
        rw [hF]
        refine (lintegral_faceMass_comp hE (hf.meas _ (htj j)) (hf.stat _ (htj j)) z hg).trans ?_
        simp only [ENNReal.ofReal_mul (inv_nonneg.2 (zero_le_one.trans (htj j)))]
        exact lintegral_const_mul _
          (measurable_faceMass hE (hf.meas _ (htj j)) 0).ennreal_ofReal
      rw [h2]
      refine (hL.corr j).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      rw [mul_comm, hq, ← Real.rpow_natCast (2 ^ (-σ)) j, ← Real.rpow_mul zero_le_two, neg_mul]
    refine (ENNReal.tsum_le_tsum h1).trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg hL.nonneg (by positivity))
      ((summable_geometric_of_lt_one hq0.le hq1).mul_left M)]
    exact ENNReal.ofReal_lt_top
  have heq : ∀ᵐ x ∂E.law, ∀ j y, (globalNet (E.field x)).op (E.volt p (dyadicTime T₀ j) x) y =
      -((dyadicTime T₀ j)⁻¹ * E.mass x y * E.corr p (dyadicTime T₀ j) x y) :=
    ae_all_iff.2 fun j => hf.equation _ (htj j)
  filter_upwards [ae_all_iff.2 hfin, heq, hlim, hE.isNetworkField, hE.isSpeedMass]
    with x hx heq hlim hnet hmass y
  have hn : ∀ z, IsNetwork (E.field x z) := fun z => (hnet.regular z).isNetwork
  have hm0 : ∀ y, 0 ≤ E.mass x y := fun y => (contactArea_pos d n).le.trans (hmass.area_le y)
  -- the operator depends on the differences only
  have hop : ∀ v : Contact d n → ℝ, (globalNet (E.field x)).op v y =
      (∑ b, E.field x y.1 (W3.posTerm y) b * (v (glue y.1 b) - v y)) +
        ∑ b, E.field x (W3.nextCell y) (W3.negTerm y) b * (v (glue (W3.nextCell y) b) - v y) := by
    intro v
    have h : ∀ (z : Fin d → ℤ) (a : Terminal d n), (E.field x z *ᵥ cellVolt v z) a =
        ∑ b, E.field x z a b * (v (glue z b) - v y) := by
      intro z a
      simp only [mulVec, dotProduct, cellVolt, mul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_mul, (hn z).row_sum, zero_mul, sub_zero]
    rw [W3.op_globalNet hn, W3.glueSum_eq, h, h]
  have h1 : Tendsto (fun j => (globalNet (E.field x)).op (E.volt p (dyadicTime T₀ j) x) y) atTop
      (𝓝 ((globalNet (E.field x)).op (u x) y)) := by
    simp only [hop]
    exact (tendsto_finsetSum _ fun b _ => (hlim _ _).const_mul _).add
      (tendsto_finsetSum _ fun b _ => (hlim _ _).const_mul _)
  have h2 : Tendsto (fun j => (globalNet (E.field x)).op (E.volt p (dyadicTime T₀ j) x) y) atTop
      (𝓝 0) := by
    set z := y.1 with hz
    have h3 : Tendsto (fun j => F z j x) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top (hx z).ne
    have h4 : Tendsto (fun j => (dyadicTime T₀ j)⁻¹ *
        faceSum z fun y => E.mass x y * E.corr p (dyadicTime T₀ j) x y ^ 2) atTop (𝓝 0) := by
      have h5 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h3
      refine h5.congr fun j => ?_
      exact ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.2 (zero_le_one.trans (htj j)))
        (Finset.sum_nonneg fun _ _ => mul_nonneg (hm0 _) (sq_nonneg _)))
    have h6 : Tendsto (fun j => ((dyadicTime T₀ j)⁻¹ * E.mass x y *
        E.corr p (dyadicTime T₀ j) x y) ^ 2) atTop (𝓝 0) := by
      have h7 := h4.const_mul (E.mass x y)
      rw [mul_zero] at h7
      refine squeeze_zero (fun j => sq_nonneg _) (fun j => ?_) h7
      have hi : 0 ≤ (dyadicTime T₀ j)⁻¹ := inv_nonneg.2 (zero_le_one.trans (htj j))
      have hi1 : (dyadicTime T₀ j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (htj j)
      have hle : E.mass x y * E.corr p (dyadicTime T₀ j) x y ^ 2 ≤
          faceSum z fun y => E.mass x y * E.corr p (dyadicTime T₀ j) x y ^ 2 :=
        Finset.single_le_sum (f := fun c => E.mass x (z, c) *
          E.corr p (dyadicTime T₀ j) x (z, c) ^ 2)
          (fun _ _ => mul_nonneg (hm0 _) (sq_nonneg _)) (Finset.mem_univ y.2)
      have h8 : (dyadicTime T₀ j)⁻¹ ^ 2 ≤ (dyadicTime T₀ j)⁻¹ := by
        rw [sq]
        exact mul_le_of_le_one_left hi hi1
      have h9 : 0 ≤ E.mass x y * E.corr p (dyadicTime T₀ j) x y ^ 2 :=
        mul_nonneg (hm0 _) (sq_nonneg _)
      calc ((dyadicTime T₀ j)⁻¹ * E.mass x y * E.corr p (dyadicTime T₀ j) x y) ^ 2
          = E.mass x y * ((dyadicTime T₀ j)⁻¹ ^ 2 *
              (E.mass x y * E.corr p (dyadicTime T₀ j) x y ^ 2)) := by ring
        _ ≤ E.mass x y * ((dyadicTime T₀ j)⁻¹ *
              faceSum z fun y => E.mass x y * E.corr p (dyadicTime T₀ j) x y ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h8 hle h9 hi) (hm0 _)
    have h10 := h6.sqrt
    rw [Real.sqrt_zero] at h10
    simp only [Real.sqrt_sq_eq_abs] at h10
    have h11 := (tendsto_zero_iff_abs_tendsto_zero _).2 h10
    have h12 := h11.neg
    rw [neg_zero] at h12
    exact h12.congr fun j => (heq j y).symm
  exact tendsto_nhds_unique h1 h2

/-- `u` with its physical currents belongs to `𝒮_U`. -/
theorem isSolution_of_limit (hE : E.IsEnvironment s K U)
    (hf : MassiveFacts E p K U ca cq) (hT : 1 ≤ T₀)
    (hum : ∀ y, Measurable fun x => u x y) (hust : HasStationaryDiff E.law u)
    (hop : ∀ᵐ x ∂E.law, ∀ y, (globalNet (E.field x)).op (u x) y = 0)
    (hL2 : ∀ y y', Tendsto (fun j => diffSq E p T₀ u j y y') atTop (𝓝 0)) :
    E.IsSolution U p u := by
  have := hE.isProbabilityMeasure
  have htj : ∀ j, 1 ≤ dyadicTime T₀ j := fun j => hT.trans (dyadicTime_ge hT j)
  have hcur : ∀ x z a, E.physCurrent U u x z a =
      √U * ∑ b, E.map (x z) a b * u x (glue z b) := fun x z a => rfl
  have hcm : ∀ z a, Measurable fun x => E.physCurrent U u x z a := by
    intro z a
    simp only [hcur]
    exact (Finset.measurable_sum _ fun b _ => ((hE.measurable_map a b).comp
      (measurable_pi_apply z)).mul (hum _)).const_mul _
  -- the differences of `u` are square integrable
  have hsq : ∀ y y', MemLp (fun x => u x y - u x y') 2 E.law := by
    intro y y'
    obtain ⟨j, hj⟩ := ((hL2 y y').eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
    have hvm : Measurable fun x =>
        E.volt p (dyadicTime T₀ j) x y - E.volt p (dyadicTime T₀ j) x y' :=
      (hf.measurable_volt (htj j) y).sub (hf.measurable_volt (htj j) y')
    have h1 : MemLp (fun x => E.volt p (dyadicTime T₀ j) x y -
        E.volt p (dyadicTime T₀ j) x y' - (u x y - u x y')) 2 E.law :=
      memLp_two_of_lintegral_lt_top (hvm.sub ((hum y).sub (hum y'))) hj
    have h2 : MemLp (fun x => E.volt p (dyadicTime T₀ j) x y -
        E.volt p (dyadicTime T₀ j) x y') 2 E.law := by
      obtain ⟨c, hc⟩ := hf.bdd _ (htj j)
      refine MemLp.of_bound hvm.aestronglyMeasurable
        (c + c + |vecDot p y.point - vecDot p y'.point|) ?_
      filter_upwards [hc] with x hx
      have h3 : E.volt p (dyadicTime T₀ j) x y - E.volt p (dyadicTime T₀ j) x y' =
          E.corr p (dyadicTime T₀ j) x y - E.corr p (dyadicTime T₀ j) x y' +
            (vecDot p y.point - vecDot p y'.point) := by
        simp only [WalkEnv.corr]
        ring
      rw [Real.norm_eq_abs, h3]
      exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
        (add_le_add (hx y) (hx y'))) le_rfl)
    refine (h2.sub h1).ae_eq (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]
    ring
  refine
    { measurable_volt := hum
      measurable_current := hcm
      volt_diff := hust
      current_stationary := fun a => ?_
      volt_sq := fun a b => hsq _ _
      current_sq := fun a => ?_
      isCurrentField := ?_
      approx := ?_ }
  · filter_upwards [hust a, hE.isNetworkField] with x hx hnet z b
    have hn : IsNetwork (E.map (x (z + a))) := (hnet.regular (z + a)).isNetwork
    obtain ⟨δ, hc⟩ : ∃ δ : ℝ, ∀ c, u (shiftSample a x) (glue z c) =
        u x (glue (z + a) c) + δ := by
      refine ⟨u (shiftSample a x) (glue z b) - u x (glue (z + a) b), fun c => ?_⟩
      have h := hx (glue z c) (glue z b)
      rw [shiftContact_glue, shiftContact_glue] at h
      linear_combination h
    have hmap : E.map (shiftSample a x z) = E.map (x (z + a)) := rfl
    rw [hcur, hcur, hmap]
    congr 1
    simp only [hc, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hn.row_sum, zero_mul,
      add_zero]
  · set κ : ℝ := |E.rateBound * contactArea d n| with hκ
    have hg : MemLp (fun x => √U * ∑ b : Terminal d n,
        κ * |u x (glue 0 b) - u x (glue 0 a)|) 2 E.law :=
      (memLp_finsetSum _ fun b _ => ((hsq (glue 0 b) (glue 0 a)).abs).const_mul κ).const_mul _
    refine hg.mono (hcm 0 a).aestronglyMeasurable ?_
    filter_upwards [hE.isNetworkField] with x hnet
    have hn : IsNetwork (E.map (x 0)) := (hnet.regular 0).isNetwork
    have h1 : ∑ b, E.map (x 0) a b * u x (glue 0 b) =
        ∑ b, E.map (x 0) a b * (u x (glue 0 b) - u x (glue 0 a)) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hn.row_sum, zero_mul,
        sub_zero]
    have h2 : ∀ b, b ≠ a → |E.map (x 0) a b| ≤ κ := by
      intro b hb
      have h3 : -E.map (x 0) a b ≤ E.map (x 0) a a := by
        have h4 := hn.row_sum a
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)] at h4
        have h5 : -E.map (x 0) a b ≤ ∑ c ∈ Finset.univ.erase a, -E.map (x 0) a c :=
          Finset.single_le_sum (f := fun c => -E.map (x 0) a c)
            (fun c hc => neg_nonneg.2 (hn.offDiag_nonpos a c (Finset.ne_of_mem_erase hc).symm))
            (Finset.mem_erase.2 ⟨hb, Finset.mem_univ b⟩)
        rw [Finset.sum_neg_distrib] at h5
        linarith
      rw [abs_of_nonpos (hn.offDiag_nonpos a b hb.symm)]
      exact h3.trans ((hnet.rate_le 0 a).trans (le_abs_self _))
    have hr : 0 ≤ ∑ b : Terminal d n, κ * |u x (glue 0 b) - u x (glue 0 a)| :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
    rw [hcur, h1, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_of_nonneg hr]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [abs_mul]
    by_cases hb : b = a
    · simp [hb]
    · exact mul_le_mul_of_nonneg_right (h2 b hb) (abs_nonneg _)
  · filter_upwards [hop, hE.isNetworkField] with x hx hnet
    have hn : ∀ z, IsNetwork (E.field x z) := fun z => (hnet.regular z).isNetwork
    refine ⟨fun z => ?_, fun y => ?_⟩
    · change ∑ a, √U * ∑ b, E.field x z a b * u x (glue z b) = 0
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [← Finset.sum_mul, (hn z).col_sum, zero_mul, Finset.sum_const_zero, mul_zero]
    · have h := hx y
      rw [W3.op_globalNet hn, W3.glueSum_eq] at h
      rw [W3.glueSum_eq]
      simp only [WalkEnv.physCurrent, Pi.smul_apply, smul_eq_mul]
      rw [← mul_add, h, mul_zero]
  · have hcorr : ∀ k y, MemLp (fun x => E.corr p (dyadicTime T₀ k) x y) 2 E.law := by
      intro k y
      obtain ⟨c, hc⟩ := hf.bdd _ (htj k)
      refine MemLp.of_bound (hf.meas _ (htj k) y).aestronglyMeasurable c ?_
      filter_upwards [hc] with x hx
      exact hx y
    refine ⟨fun k => E.corr p (dyadicTime T₀ k), hcorr, fun k => hf.stat _ (htj k),
      fun a b => ?_⟩
    refine (hL2 (glue 0 a) (glue 0 b)).congr fun k => lintegral_congr fun x => ?_
    have hpt : ∀ c : Terminal d n, (glue 0 c).point = c.point := fun c => by
      rw [glue_point]
      have : intVec (0 : Fin d → ℤ) = 0 := by
        funext i
        simp [intVec]
      rw [this, zero_add]
    have hsub : vecDot p (a.point - b.point) = vecDot p a.point - vecDot p b.point := by
      simp only [vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    congr 1
    simp only [cellVolt, WalkEnv.corr, hpt, hsub]
    ring

end HDHC.W9
