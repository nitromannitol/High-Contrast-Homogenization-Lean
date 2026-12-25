module

public import HDHC.Proofs.Exterior.FaceLoads.Level
public import HDHC.Proofs.Exterior.FaceLoads.Price
public import HDHC.Proofs.Exterior.StripSlope.Cells

/-!
# The correction of a load near the boundary of a cube

Helper of `StripSlope.Stmt`. `RandomLoads` (C3c) applied at a level `Z` to a load that lives in the
part of the cube at distance at least `r` from the boundary and at most `w`, with a bound `X` for
the derivatives of the load in the norm of `Z`. The correction is supported in cells of the cube and
costs `ω X L^{d-1}`, where `ω ≥ w + r`.

The argument is that of `X3.level_piece` in `Proofs/Exterior/FaceLoads/Level.lean`, with the chain
of length zero and with the hypotheses in the norm of the level where the loads are applied.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.X7.Slope

variable {d : ℕ}

theorem exists_level_correction (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ)
    (hd : 3 ≤ d) (h𝔟 : 2000 ≤ 𝔟.compare) (hThr : IsThreshold d 𝔟 E₀) (hsh : IsShape β e)
    (hm₀ : 2 ≤ m₀) (hCB : CompactBound d 𝔟 E₀ β e m₀) (hrl : RandomLoads.Stmt)
    (c E : ℝ) (hc : 1 ≤ c) (hE : E₀ e c ≤ E) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (s : WalkConst) (ζ M δ : ℝ), 0 < ζ → 0 ≤ M → 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
      1 ≤ n → 1 < K → ∀ (W : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ T : ℝ),
      IsMassLevel 𝔟 s K c V W m κ₀ → W.U ≤ T →
      ∀ (z₀ : Fin d → ℤ) (L : ℕ) (X r w om : ℝ) (b : Sample d S → Vec d → BlockVec d),
      1 ≤ L → 0 < X → (∀ y, Measurable fun x => b x y) → (∀ x, ContDiff ℝ (m₀ + d + 1) (b x)) →
      (∀ x y, b x y ≠ 0 → y ∈ X3.innerBox z₀ L r ∩ X3.collar z₀ L w) →
      0 ≤ om → ((X3.innerBox z₀ L r ∩ X3.collar z₀ L w).Nonempty → w + r ≤ om) →
      ((2 * K) ^ G + 2) * opNorm (W.L β e E K) < r → 4 * opNorm (W.L β e E K) ≤ r →
      (∀ y, ∀ k ≤ m₀ + d + 1, ∀ j : Fin k → Fin d,
        ∫⁻ x, ENNReal.ofReal (W.form (coordDeriv (W.L β e E K) j (b x) y)) ∂V.law ≤
            ENNReal.ofReal X ∧
          lqNorm (1 + ζ) (fun x => ENNReal.ofReal
              (W.form (coordDeriv (W.L β e E K) j (b x) y))) V.law ≤
            ENNReal.ofReal ((2 * K * T) ^ M * X)) →
      ∃ (y : Sample d S → Contact d n → ℝ) (h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ),
        IsCubeCorrection V z₀ L y h ∧
        AEMeasurable (fun x => ∑ z ∈ cubeCells z₀ L, loadPrice W x (b x) (y x) (h x) z) V.law ∧
        ∫⁻ x, ∑ z ∈ cubeCells z₀ L, loadPrice W x (b x) (y x) (h x) z ∂V.law ≤
          lossFactor K T C δ * ENNReal.ofReal (om * X * (L : ℝ) ^ (d - 1)) := by
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  obtain ⟨G, hG, hrl⟩ := hrl d 𝔟 E₀ β e m₀ hd h𝔟 hThr hsh hm₀ hCB c E hc hE
  obtain ⟨Nd, hNd, hover⟩ := X3.exists_sum_volume_patch_le (d := d) hd1
  refine ⟨G, hG, fun s ζ M δ hζ hM hδ => ?_⟩
  obtain ⟨C, hC, hrl⟩ := hrl s 0 0 1 ζ M δ le_rfl le_rfl hζ hM hδ
  set h : ℕ := m₀ + d + 1 with hh
  set N : ℝ := ((X3.lists d h).card : ℝ) with hNl
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set Cg : ℝ := (N + (2 + d) ^ d) * Nd * (2 * d) with hCg
  have hCg0 : 0 ≤ Cg := by positivity
  refine ⟨C + Cg, add_nonneg hC hCg0, ?_⟩
  intro n S _ _ V K hn hK W m κ₀ T hm hWT z₀ L X r w om b hL hX hbm hbc hsupp hom hwr hrG hr4 hyp
  have hV := hm.cellEnv
  have hW := hm.level
  have := hV.isProbabilityMeasure
  have hK1 : 1 ≤ K := hK.le
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hWU : 1 ≤ W.U := hW.one_le
  have hWU0 : 0 < W.U := by linarith
  have hT0 : 0 < T := by linarith
  set Lm := W.L β e E K with hLm
  have hthr := hThr.one_level β e c E hsh hc hE n S V K hn hK hV W hW
  have hrad : HasRadiusGE Lm 1 := by
    refine CompactK5.hasRadiusGE_mono hthr.2.1 zero_le_one ?_
    have h1 : (1 : ℝ) ≤ W.U ^ β := Real.one_le_rpow hWU (by linarith [hsh.half_lt])
    have h2 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    nlinarith only [h1, h2]
  have hdet := CompactK2.det_ne_zero_of_hasRadiusGE hrad
  have hR0 : 0 < W.radius β e E K :=
    (Real.rpow_pos_of_pos hWU0 _).trans_le hthr.1
  have hPD : Lm.PosDef := by
    have h1 : (W.radius β e E K • W.A).det ≠ 0 := hdet
    rw [det_smul] at h1
    have h2 : W.A.PosDef :=
      (psdSqrt_posSemidef W.M).posDef_iff_det_ne_zero.2 (right_ne_zero_of_mul h1)
    exact h2.smul hR0
  set D : Set (Vec d) := X3.innerBox z₀ L r ∩ X3.collar z₀ L w with hDdef
  have hDc : IsCompact D := X3.isCompact_innerBox_inter_collar w
  have hbD : ∀ x, tsupport (b x) ⊆ D := fun x =>
    closure_minimal (fun y hy => hsupp x y hy) hDc.isClosed
  have hbc' : ∀ x, ContDiff ℝ h (b x) := fun x => by exact_mod_cast hbc x
  have hbl : ∀ x, IsLoadField h (b x) := fun x =>
    ⟨hbc' x, hDc.of_isClosed_subset (isClosed_tsupport _) (hbD x)⟩
  obtain ⟨X₁, hX₁⟩ : ∃ X₁ : (Σ i : ℕ, Fin i → Fin d) → Vec d → Sample d S → ℝ≥0∞,
      X₁ = fun p y x => ENNReal.ofReal (W.form (coordDeriv Lm p.2 (b x) y)) := ⟨_, rfl⟩
  have hlen : ∀ p ∈ X3.lists d h, p.1 ≤ h := fun p hp =>
    Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_sigma.1 hp).1)
  have hX₁m : ∀ p, p.1 ≤ h → Measurable fun q : Vec d × Sample d S => X₁ p q.1 q.2 := by
    intro p hp
    rw [hX₁]
    exact ((CompactK5.measurable_form W).comp
      ((CompactK5.measurable_coordDeriv hbc' hbm Lm hp p.2).comp measurable_swap)).ennreal_ofReal
  have hzero : ∀ p : Σ i : ℕ, Fin i → Fin d, ∀ y x, y ∉ D → X₁ p y x = 0 := by
    intro p y x hy
    have h1 : coordDeriv Lm p.2 (b x) y = 0 :=
      K11.coordDeriv_eq_zero (fun h' => hy (hbD x h')) Lm p.2
    have h2 : W.form 0 = 0 := by simp [Level.form, meanForm]
    simp only [hX₁, h1, h2, ENNReal.ofReal_zero]
  have hmean : ∀ p ∈ X3.lists d h, ∀ y, ∫⁻ x, X₁ p y x ∂V.law ≤ ENNReal.ofReal X := by
    intro p hp y
    rw [hX₁]
    exact (hyp y p.1 (hlen p hp) p.2).1
  have h1ζ : (1 : ℝ) < 1 + ζ := by linarith
  have h1ζ' : (1 : ℝ) ≤ 1 + ζ := h1ζ.le
  set B : ℝ≥0∞ := ENNReal.ofReal ((2 * K * T) ^ M * X) with hB
  have hKT0 : 0 ≤ (2 * K * T) ^ M := Real.rpow_nonneg (mul_nonneg h2K0.le hT0.le) _
  have hmom : ∀ p ∈ X3.lists d h, ∀ y, lqNorm (1 + ζ) (X₁ p y) V.law ≤ B := by
    intro p hp y
    rw [hX₁]
    exact (hyp y p.1 (hlen p hp) p.2).2
  -- the numbers `g_k`
  set g : (Fin d → ℤ) → ℝ≥0∞ := fun k => Set.indicator {k | (patch Lm k ∩ D).Nonempty}
    (fun k => ENNReal.ofReal (X * (N + (2 + d) ^ d)) * volume (patch Lm k)) k with hg
  have hPI : ∀ x k, patchIntegral W.form Lm h (b x) k =
      ∑ p ∈ X3.lists d h, ∫⁻ y in patch Lm k, X₁ p y x := by
    intro x k
    rw [hX₁, patchIntegral,
      X3.sum_lists d h fun i J =>
        ∫⁻ y in patch Lm k, ENNReal.ofReal (W.form (coordDeriv Lm J (b x) y))]
  have hout : ∀ k, ¬(patch Lm k ∩ D).Nonempty → ∀ y ∈ patch Lm k, y ∉ D :=
    fun k hk y hy hyD => hk ⟨y, hy, hyD⟩
  have hcellz : ∀ x y, y ∉ D → ENNReal.ofReal (W.form (b x y)) = 0 := by
    intro x y hy
    have h1 : b x y = 0 := image_eq_zero_of_notMem_tsupport fun h' => hy (hbD x h')
    have h2 : W.form 0 = 0 := by simp [Level.form, meanForm]
    rw [h1, h2, ENNReal.ofReal_zero]
  have hPI0 : ∀ x k, ¬(patch Lm k ∩ D).Nonempty → patchIntegral W.form Lm h (b x) k = 0 := by
    intro x k hk
    rw [hPI]
    refine Finset.sum_eq_zero fun p _ => ?_
    exact setLIntegral_eq_zero (K11.isOpen_patch (isUnit_iff_ne_zero.2 hdet) k).measurableSet
      fun y hy => hzero p y x (hout k hk y hy)
  have hvt : ∀ k, volume (patch Lm k) ≠ ⊤ := fun k => volume_ellipsoid_ne_top _ _
  have hgk : ∀ k, (patch Lm k ∩ D).Nonempty →
      g k = ENNReal.ofReal (X * (N + (2 + d) ^ d)) * volume (patch Lm k) := fun k hk => by
    rw [hg]
    exact Set.indicator_of_mem (s := {k | (patch Lm k ∩ D).Nonempty}) hk _
  have hg1 : ∀ k, ∫⁻ x, patchIntegral W.form Lm h (b x) k ∂V.law ≤ g k := by
    intro k
    by_cases hk : (patch Lm k ∩ D).Nonempty
    swap
    · simp [hPI0 _ k hk]
    have hmp : ∀ p ∈ X3.lists d h, Measurable fun x => ∫⁻ y in patch Lm k, X₁ p y x := fun p hp =>
      (hX₁m p (hlen p hp)).lintegral_prod_left'
    have h1 : ∀ p ∈ X3.lists d h, ∫⁻ x, (∫⁻ y in patch Lm k, X₁ p y x) ∂V.law ≤
        volume (patch Lm k) * ENNReal.ofReal X := by
      intro p hp
      have hsw : Measurable (Function.uncurry fun x y => X₁ p y x) :=
        (hX₁m p (hlen p hp)).comp measurable_swap
      rw [lintegral_lintegral_swap hsw.aemeasurable]
      refine (lintegral_mono fun y => hmean p hp y).trans (le_of_eq ?_)
      rw [setLIntegral_const, mul_comm]
    simp only [hPI]
    rw [lintegral_finsetSum _ hmp, hgk k hk]
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← hNl, mul_left_comm,
      ← ENNReal.ofReal_mul hN0, mul_comm]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have h2 : 0 ≤ X * (2 + d) ^ d := mul_nonneg hX.le (by positivity)
    nlinarith only [h2]
  have hg2 : ∀ k, lqNorm (1 + ζ) (fun x => patchIntegral W.form Lm h (b x) k +
      ∑' z : {z : Fin d → ℤ | intVec z ∈ patch Lm k},
        ENNReal.ofReal (W.form (b x (intVec z)))) V.law ≤
      ENNReal.ofReal ((2 * K * T) ^ M) * g k := by
    intro k
    by_cases hk : (patch Lm k ∩ D).Nonempty
    swap
    · have e : (fun x => patchIntegral W.form Lm h (b x) k +
          ∑' z : {z : Fin d → ℤ | intVec z ∈ patch Lm k},
            ENNReal.ofReal (W.form (b x (intVec z)))) = fun _ => 0 := by
        funext x
        rw [hPI0 x k hk, zero_add, ENNReal.tsum_eq_zero]
        exact fun z => hcellz x _ (hout k hk _ z.2)
      have h0 : (0 : ℝ) < 1 + ζ := by linarith
      rw [e]
      simp [lqNorm, ENNReal.zero_rpow_of_pos h0, ENNReal.zero_rpow_of_pos (inv_pos.2 h0)]
    have : IsFiniteMeasure (volume.restrict (patch Lm k)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (hvt k).lt_top⟩
    have hvL : volume (ellipsoid (patchCenter Lm k) Lm) ≤ volume (patch Lm k) := by
      rw [patch, HDHC.volume_ellipsoid_smul _ _ zero_le_two]
      refine le_mul_of_one_le_left bot_le ?_
      rw [ENNReal.one_le_ofReal]
      exact one_le_pow₀ one_le_two
    set Tc : Set (Fin d → ℤ) := {z | intVec z ∈ patch Lm k} with hTc
    have hTcb : ∑' _z : Tc, (1 : ℝ≥0∞) ≤
        ENNReal.ofReal ((2 + d) ^ d) * volume (patch Lm k) :=
      (tsum_cells_le hPD hrad two_pos Tc fun z hz => hz).trans (mul_le_mul_right hvL _)
    have hmp : ∀ p ∈ X3.lists d h, Measurable fun x => ∫⁻ y in patch Lm k, X₁ p y x := fun p hp =>
      (hX₁m p (hlen p hp)).lintegral_prod_left'
    have hXz : ∀ z : Tc, Measurable fun x => ENNReal.ofReal (W.form (b x (intVec z))) := fun z =>
      ((CompactK5.measurable_form W).comp (hbm _)).ennreal_ofReal
    have hcell : lqNorm (1 + ζ) (fun x => ∑' z : Tc, ENNReal.ofReal (W.form (b x (intVec z))))
        V.law ≤ ENNReal.ofReal ((2 + d) ^ d) * volume (patch Lm k) * B := by
      refine TrialLoad.lqNorm_tsum_le (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hvt k)) hTcb h1ζ
        hXz fun z => ?_
      have h1 := hmom ⟨0, Fin.elim0⟩ (Finset.mem_sigma.2
        ⟨Finset.mem_range.2 (Nat.succ_pos _), Finset.mem_univ _⟩) (intVec z)
      simp only [hX₁, coordDeriv_zero] at h1
      exact h1
    have hpatch : lqNorm (1 + ζ) (fun x => patchIntegral W.form Lm h (b x) k) V.law ≤
        ENNReal.ofReal N * (volume (patch Lm k) * B) := by
      simp only [hPI]
      refine (LocalMin.lqNorm_sum_le h1ζ' (X3.lists d h) fun p hp => ?_).trans ?_
      · exact hmp p hp
      have h1 : ∀ p ∈ X3.lists d h, lqNorm (1 + ζ) (fun x => ∫⁻ y in patch Lm k, X₁ p y x) V.law ≤
          volume (patch Lm k) * B := by
        intro p hp
        have h2 := TrialLoad.lqNorm_lintegral_le (Q := V.law) (μ := volume.restrict (patch Lm k))
          h1ζ (X := X₁ p) (hX₁m p (hlen p hp)) (B := B) (.of_forall fun y => hmom p hp y)
        rwa [Measure.restrict_apply_univ] at h2
      refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← hNl]
    have hmc : Measurable fun x => ∑' z : Tc, ENNReal.ofReal (W.form (b x (intVec z))) :=
      Measurable.tsum hXz
    have hmP : Measurable fun x => patchIntegral W.form Lm h (b x) k := by
      simp only [hPI]
      exact Finset.measurable_sum _ hmp
    refine (HDHC.lqNorm_add_le h1ζ' hmP.aemeasurable hmc.aemeasurable).trans ?_
    refine (add_le_add hpatch hcell).trans (le_of_eq ?_)
    have e : ENNReal.ofReal N * (volume (patch Lm k) * B) +
        ENNReal.ofReal ((2 + d) ^ d) * volume (patch Lm k) * B =
        ENNReal.ofReal (N + (2 + d) ^ d) * (volume (patch Lm k) * B) := by
      rw [ENNReal.ofReal_add hN0 (by positivity)]
      ring
    have e2 : ENNReal.ofReal (N + (2 + d) ^ d) * B =
        ENNReal.ofReal ((2 * K * T) ^ M) * ENNReal.ofReal (X * (N + (2 + d) ^ d)) := by
      have h0 : (0 : ℝ) ≤ N + (2 + d) ^ d := add_nonneg hN0 (by positivity)
      rw [hB, ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul hKT0]
      congr 1
      ring
    rw [e, hgk k hk]
    calc ENNReal.ofReal (N + (2 + d) ^ d) * (volume (patch Lm k) * B)
        = ENNReal.ofReal (N + (2 + d) ^ d) * B * volume (patch Lm k) := by ring
      _ = _ := by rw [e2, mul_assoc]
  -- apply C3c
  obtain ⟨y, j, hym, hjm, hcor, hcost⟩ := hrl n S V K hn hK W W m κ₀
    (W.U * W.radius β e E K ^ 2) T hm hW rfl
    (by rw [neg_zero, Real.rpow_zero, one_mul])
    (mul_pos hWU0 (pow_pos hR0 2)) hWT b D g hbm hDc hbl hbD hg1 hg2
  have hcorr : IsCubeCorrection V z₀ L y j := by
    refine ⟨hym, hjm, ?_⟩
    filter_upwards [hcor] with x hx
    refine hx.mono (Set.iUnion₂_subset fun k hk => ?_)
    have h1 : (patch Lm k ∩ D).Nonempty := by
      obtain ⟨q, hq1, hq2⟩ := Set.not_disjoint_iff.1 hk
      exact ⟨q, hq1, hbD x hq2⟩
    exact X3.patchCells_subset_cubeCells hdet (Real.rpow_pos_of_pos h2K0 _) hrG
      (h1.mono (Set.inter_subset_inter_right _ Set.inter_subset_left))
  have hzt : ∀ᵐ x ∂V.law, ∀ z, IsZeroTotal (j x z) := by
    filter_upwards [hcorr.isCorrection] with x hx z using hx.isCurrentField.1 z
  refine ⟨y, j, hcorr, ?_, ?_⟩
  · exact Finset.aemeasurable_fun_sum _ fun z _ =>
      X3.aemeasurable_loadPrice hW hbm hym hjm hzt z
  -- the price is at most the cost with the mass
  have hmass : ∀ᵐ x ∂V.law, ∑ z ∈ cubeCells z₀ L, loadPrice W x (b x) (y x) (j x) z ≤
      massCost V W (m x) (W.U * W.radius β e E K ^ 2) 1 x (b x) (y x) (j x) := by
    filter_upwards [hV.one_le_weight] with x hx
    refine (Finset.sum_le_sum fun z _ => ?_).trans (ENNReal.sum_le_tsum (cubeCells z₀ L))
    rw [Real.rpow_one]
    exact le_self_add.trans (le_mul_of_one_le_left bot_le (ENNReal.one_le_ofReal.2 (hx z)))
  refine (lintegral_mono_ae hmass).trans (hcost.trans ?_)
  -- the sum of the `g_k`
  obtain ⟨Kf, hKf⟩ := CompactK5.exists_finset_patches_compact hd1 hrad hDc
  have hsum : ∑' k, g k ≤ ENNReal.ofReal (Cg * (om * X * (L : ℝ) ^ (d - 1))) := by
    classical
    set Tk := Kf.filter fun k => (patch Lm k ∩ D).Nonempty with hTd
    have h1 : ∑' k, g k = ∑ k ∈ Tk, g k := by
      refine tsum_eq_sum fun k hk => ?_
      rw [hg]
      refine Set.indicator_of_notMem (fun h' => hk ?_) _
      exact Finset.mem_filter.2 ⟨hKf k h', h'⟩
    have h2 : ∑ k ∈ Tk, g k =
        ENNReal.ofReal (X * (N + (2 + d) ^ d)) * ∑ k ∈ Tk, volume (patch Lm k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k hk => hgk k (Finset.mem_filter.1 hk).2
    have h3 := X3.sum_volume_meeting_le (z₀ := z₀) (L := L) hL hover hNd hdet (r := r) (w := w)
      hom hr4 hwr Tk fun k hk => (Finset.mem_filter.1 hk).2
    rw [h1, h2]
    refine (mul_le_mul_right h3 _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (mul_nonneg hX.le (add_nonneg hN0 (by positivity)))]
    congr 1
    rw [hCg]
    ring
  refine (mul_le_mul_right hsum _).trans ?_
  rw [lossFactor, lossFactor, ENNReal.ofReal_mul hCg0, ← mul_assoc,
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hT0.le _))]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  rw [Real.rpow_add h2K0, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (CompactK2.le_two_mul_rpow hK1 hCg0) (Real.rpow_nonneg h2K0.le _))
    (Real.rpow_nonneg hT0.le _)

end HDHC.X7.Slope
