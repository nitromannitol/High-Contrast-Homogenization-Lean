module

public import HDHC.Proofs.Compact.PointwiseLoads
public import HDHC.Proofs.Compact.SmoothedGradient.Loads
public import HDHC.Proofs.Exterior.FaceLoads.Level
public import HDHC.Proofs.Three.WideStripSlope.Geometry

/-!
# Random loads supported in the strip

Helper of `WideStripSlope.Stmt`. A smooth random load supported in the strip `innerBox w \ openBox
(6w)`, with bounds for the means and the higher moments of its derivatives at every point, is
realized by a correction supported in the cube; its price is at most the loss times `w L^{d-1}`. It
follows from `RandomLoads.Stmt` with the patches meeting the strip.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.H8

open TrialLoad HDHC.CompactK2 HDHC.CompactK10

variable {d n : ℕ}

theorem abs_sub_le_of_mem_patch {Lm : Mat d} (hdet : Lm.det ≠ 0) {k : Fin d → ℤ} {p q : Vec d}
    (hp : p ∈ patch Lm k) (hq : q ∈ patch Lm k) (i : Fin d) : |p i - q i| ≤ 4 * opNorm Lm := by
  have h : ∀ y ∈ patch Lm k, |y i - patchCenter Lm k i| ≤ 2 * opNorm Lm := by
    intro y hy
    rw [patch, CompactK2.mem_ellipsoid_smul_iff hdet two_pos] at hy
    have h1 := CompactK2.abs_apply_le_eLen (y - patchCenter Lm k) i
    rw [Pi.sub_apply] at h1
    refine h1.trans ?_
    have h2 : y - patchCenter Lm k = Lm *ᵥ (Lm⁻¹ *ᵥ (y - patchCenter Lm k)) :=
      (CompactK2.mulVec_inv_mulVec hdet _).symm
    conv_lhs => rw [h2]
    refine (CompactK5.eLen_mulVec_le _ _).trans ?_
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left hy.le (CompactK5.opNorm_nonneg' _)
  have h1 := h p hp
  have h2 := h q hq
  rw [abs_sub_comm] at h2
  have := abs_sub_le (p i) (patchCenter Lm k i) (q i)
  linarith

theorem overlapConst_nonneg (hd : 1 ≤ d) : 0 ≤ overlapConst d := by
  have h := TrialLoad.patchMesh_pos hd
  unfold overlapConst
  positivity

theorem two_mul_le_of_stripSet {z₀ : Fin d → ℤ} {L : ℕ} {w : ℝ} (hd : 1 ≤ d)
    (h : (stripSet z₀ L w).Nonempty) : 2 * w ≤ L := by
  obtain ⟨y, hy⟩ := h
  have h1 := hy.1 ⟨0, hd⟩
  linarith [h1.1, h1.2]

/-- The volume of the patches meeting the strip. -/
theorem tsum_volume_strip_le (hd : 1 ≤ d) {z₀ : Fin d → ℤ} {L : ℕ} {w : ℝ} (hw : 0 ≤ w)
    {Lm : Mat d} (hdet : Lm.det ≠ 0) (hLm : opNorm Lm ≤ w) :
    ∑' k, (patchesMeeting Lm (stripSet z₀ L w)).indicator (fun k => volume (patch Lm k)) k ≤
      ENNReal.ofReal (overlapConst d * (26 * d * 4 ^ (d - 1)) * (w * (L : ℝ) ^ (d - 1))) := by
  rcases (stripSet z₀ L w).eq_empty_or_nonempty with he | hne
  · have h0 : ∀ k, (patchesMeeting Lm (stripSet z₀ L w)).indicator
        (fun k => volume (patch Lm k)) k = 0 := by
      intro k
      refine Set.indicator_of_notMem (fun hk => ?_) _
      refine (show ¬ Disjoint (patch Lm k) (stripSet z₀ L w) from hk) ?_
      rw [he]
      exact disjoint_bot_right
    rw [ENNReal.tsum_eq_zero.2 h0]
    exact zero_le
  have h2w := two_mul_le_of_stripSet hd hne
  set f : Vec d → ℝ≥0∞ := (wideShell z₀ L w).indicator fun _ => 1 with hf
  have hfm : Measurable f := measurable_const.indicator measurableSet_wideShell
  have hsub : ∀ k ∈ patchesMeeting Lm (stripSet z₀ L w), patch Lm k ⊆ wideShell z₀ L w := by
    intro k hk y hy
    obtain ⟨p, hp, hps⟩ := Set.not_disjoint_iff.1 hk
    refine mem_wideShell hw hps fun i => ?_
    exact (abs_sub_le_of_mem_patch hdet hy hp i).trans (by linarith)
  have hpm : ∀ k, MeasurableSet (patch Lm k) := fun k =>
    measurableSet_ellipsoid_smul hdet two_pos _
  set Z : (Fin d → ℤ) → ℝ≥0∞ := (patchesMeeting Lm (stripSet z₀ L w)).indicator fun _ => 1
    with hZ
  have h1 : ∀ k, (patchesMeeting Lm (stripSet z₀ L w)).indicator
      (fun k => volume (patch Lm k)) k = Z k * ∫⁻ y in patch Lm k, f y := by
    intro k
    by_cases hk : k ∈ patchesMeeting Lm (stripSet z₀ L w)
    · rw [hZ, Set.indicator_of_mem hk, Set.indicator_of_mem hk, one_mul]
      have h : ∫⁻ y in patch Lm k, f y = ∫⁻ _ in patch Lm k, 1 :=
        setLIntegral_congr_fun (hpm k) fun y hy => Set.indicator_of_mem (hsub k hk hy) _
      rw [h, setLIntegral_one]
    · rw [hZ, Set.indicator_of_notMem hk, Set.indicator_of_notMem hk, zero_mul]
  rw [tsum_congr h1]
  refine (tsum_patch_le hd hdet hfm (Z := Z) (Λ := 1) fun k _ => ?_).trans ?_
  · rw [hZ]
    exact Set.indicator_le (fun _ _ => le_rfl) k
  have h2 : ∫⁻ y, f y = volume (wideShell z₀ L w) := by
    rw [hf, lintegral_indicator measurableSet_wideShell, setLIntegral_one]
  rw [one_mul, h2]
  have h3 := volume_wideShell_le (z₀ := z₀) (L := L) hw h2w
  refine (mul_le_mul_right h3 _).trans ?_
  rw [← ENNReal.ofReal_mul (overlapConst_nonneg hd)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [mul_pow]
  ring

/-- **Loads in the strip.** -/
theorem stripLoads (hRL : RandomLoads.Stmt) (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ)
    (β e : ℝ) (m₀ : ℕ) (hd : 3 ≤ d) (hκ : 2000 ≤ 𝔟.compare) (hE₀ : IsThreshold d 𝔟 E₀)
    (hβ : IsShape β e) (hm₀ : 2 ≤ m₀) (hCB : CompactBound d 𝔟 E₀ β e m₀) (c E : ℝ) (hc : 1 ≤ c)
    (hE : E₀ e c ≤ E) : ∃ G : ℝ, 0 ≤ G ∧ ∀ (s : WalkConst) (N : ℕ) (ζ Mm C₁ δ : ℝ), 0 < ζ →
      0 ≤ Mm → 0 ≤ C₁ → 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
      1 ≤ n → 1 < K → ∀ (F W : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ : ℝ),
      IsMassLevel 𝔟 s K c V F m κ₀ → IsLevel V c W → IsChainBelow V 𝔟.compare c N F W →
      ∀ (z₀ : Fin d → ℤ) (L : ℕ) (w : ℝ), 0 ≤ w → opNorm (W.L β e E K) ≤ w →
      ((2 * K) ^ G + 2) * opNorm (W.L β e E K) < w →
      ∀ b : Sample d S → Vec d → BlockVec d,
        (∀ y, Measurable fun x => b x y) → (∀ x, ContDiff ℝ ∞ (b x)) →
        (∀ x, tsupport (b x) ⊆ stripSet z₀ L w) →
        (∀ y, ∀ i ≤ m₀ + d + 1, ∀ J : Fin i → Fin d,
          ∫⁻ x, ENNReal.ofReal (W.form (coordDeriv (W.L β e E K) J (b x) y)) ∂V.law ≤
            lossFactor K F.U C₁ (δ / 2)) →
        (∀ y, ∀ i ≤ m₀ + d + 1, ∀ J : Fin i → Fin d,
          lqNorm (1 + ζ) (fun x => ENNReal.ofReal
            (W.form (coordDeriv (W.L β e E K) J (b x) y))) V.law ≤
            ENNReal.ofReal ((2 * K * F.U) ^ Mm)) →
        ∃ (y : Sample d S → Contact d n → ℝ) (j : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ),
          (∀ y', Measurable fun x => y x y') ∧ (∀ z a, Measurable fun x => j x z a) ∧
          (∀ᵐ x ∂V.law, IsCorrection (cubeCells z₀ L) (y x) (j x)) ∧
          ∫⁻ x, ∑ z ∈ cubeCells z₀ L, loadPrice F x (b x) (y x) (j x) z ∂V.law ≤
            lossFactor K F.U C δ * ENNReal.ofReal (w * (L : ℝ) ^ (d - 1)) := by
  obtain ⟨G, hG, hRL⟩ := hRL d 𝔟 E₀ β e m₀ hd hκ hE₀ hβ hm₀ hCB c E hc hE
  have hd1 : 1 ≤ d := by omega
  refine ⟨G, hG, fun s N ζ Mm C₁ δ hζ hMm hC₁ hδ => ?_⟩
  set h := m₀ + d + 1 with hh
  set NJ : ℝ := (listCount d h : ℝ) with hNJ
  have hNJ1 : 1 ≤ NJ := by rw [hNJ]; exact_mod_cast one_le_listCount d h
  set κ : ℝ := 1 + (2 + d) ^ d with hκd
  have hκ1 : 1 ≤ κ := le_add_of_nonneg_right (by positivity)
  obtain ⟨CR, hCR, hRL⟩ := hRL s N 0 1 ζ (κ + Mm) (δ / 2) le_rfl le_rfl hζ
    (by positivity) (by positivity)
  set κ' : ℝ := 1 + NJ * (overlapConst d * (26 * d * 4 ^ (d - 1))) with hκ'
  have ho : 0 ≤ overlapConst d := overlapConst_nonneg hd1
  have hκ'1 : 1 ≤ κ' := le_add_of_nonneg_right
    (mul_nonneg (by linarith) (mul_nonneg ho (by positivity)))
  refine ⟨CR + C₁ + κ', by positivity, ?_⟩
  intro n S _ _ V K hn hK F W m κ₀ hml hW hch z₀ L w hw hLw hGw b hbm hbs hbD hB1 hB2
  have hU := hml.level.one_le
  have hU0 : 0 < F.U := by linarith
  have h2K : 1 ≤ 2 * K := by linarith
  have hKU : 2 * K ≤ 2 * K * F.U := le_mul_of_one_le_right (by linarith) hU
  have := hml.cellEnv.isProbabilityMeasure
  set Lm := W.L β e E K with hLm
  set D := stripSet z₀ L w with hD
  have hDc : IsCompact D := isCompact_stripSet
  obtain ⟨hS1, hS2, -⟩ := hE₀.one_level β e c E hβ hc hE n S V K hn hK hml.cellEnv W hW
  have hSβ : 1 ≤ W.U ^ β := Real.one_le_rpow hW.one_le (by linarith [hβ.half_lt])
  have hS0 : 0 < W.radius β e E K := by linarith
  have hLr : HasRadiusGE Lm 1 := by
    refine hS2.of_le zero_le_one ?_
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hLp : Lm.PosDef := (Level.posDef_A hW).smul hS0
  have hdet : Lm.det ≠ 0 := hLp.det_pos.ne'
  set T := patchesMeeting Lm D with hT
  set ℓ := lossFactor K F.U C₁ (δ / 2) with hℓ
  have hℓ1 : 1 ≤ ℓ := one_le_lossFactor hK hU hC₁ (by linarith)
  let g : (Fin d → ℤ) → ℝ≥0∞ := T.indicator fun k =>
    ENNReal.ofReal NJ * (volume (patch Lm k) * ℓ)
  have hNJe : (listCount d h : ℝ≥0∞) = ENNReal.ofReal NJ := (ENNReal.ofReal_natCast _).symm
  have hoff : ∀ k ∉ T, ∀ x, patchIntegral W.form Lm h (b x) k = 0 ∧
      ∑' z : {z : Fin d → ℤ | intVec z ∈ patch Lm k},
        ENNReal.ofReal (W.form (b x (intVec z))) = 0 := by
    intro k hk x
    have hk' : Disjoint (patch Lm k) D := by
      by_contra h0
      exact hk h0
    have hnot : ∀ y ∈ patch Lm k, y ∉ tsupport (b x) := fun y hy h1 =>
      Set.disjoint_left.1 hk' hy (hbD x h1)
    constructor
    · unfold patchIntegral
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun J _ => ?_
      refine le_antisymm ?_ bot_le
      refine (setLIntegral_mono' (measurableSet_ellipsoid_smul hdet two_pos _)
        (g := fun _ => 0) fun y hy => ?_).trans (by simp)
      rw [coordDeriv_eq_zero_of_notMem Lm J (hbs x) (hnot y hy), form_zero, ENNReal.ofReal_zero]
    · refine ENNReal.tsum_eq_zero.2 fun z => ?_
      rw [image_eq_zero_of_notMem_tsupport (hnot _ z.2), form_zero, ENNReal.ofReal_zero]
  have hmass : (2 * K) ^ (-(0 : ℝ)) * (F.U * W.radius β e E K ^ 2) ≤
      F.U * W.radius β e E K ^ 2 := by
    rw [neg_zero, Real.rpow_zero, one_mul]
  have ht : 0 < F.U * W.radius β e E K ^ 2 := by positivity
  obtain ⟨y, j, hy, hj, hcor, hcost⟩ := hRL n S V K hn hK F W m κ₀
    (F.U * W.radius β e E K ^ 2) F.U hml hW hch hmass ht le_rfl b D g hbm hDc
    (fun x => ⟨(hbs x).of_le (by exact_mod_cast le_top),
      hDc.of_isClosed_subset (isClosed_tsupport _) (hbD x)⟩) hbD
    (fun k => by
      by_cases hk : k ∈ T
      · rw [show g k = ENNReal.ofReal NJ * (volume (patch Lm k) * ℓ) from
          Set.indicator_of_mem hk _, ← hNJe]
        exact lintegral_patchIntegral_le Lm h hbs hbm hB1 k
      · exact (lintegral_congr fun x => (hoff k hk x).1).trans_le (by simp))
    (fun k => by
      by_cases hk : k ∈ T
      · refine (lqNorm_patchIntegral_le hLp hLr h hbs hbm (by linarith) hB2 k).trans ?_
        rw [show g k = ENNReal.ofReal NJ * (volume (patch Lm k) * ℓ) from
          Set.indicator_of_mem hk _]
        have hκ2 : κ ≤ (2 * K * F.U) ^ κ :=
          (HDHC.le_two_mul_rpow hK hκ1).trans (Real.rpow_le_rpow (by linarith) hKU (by linarith))
        have h1 : (listCount d h : ℝ≥0∞) + ENNReal.ofReal ((2 + d) ^ d) ≤
            ENNReal.ofReal κ * ENNReal.ofReal NJ := by
          rw [hNJe, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have : (0 : ℝ) ≤ (2 + d) ^ d := by positivity
          nlinarith
        have h2 : ENNReal.ofReal κ * ENNReal.ofReal ((2 * K * F.U) ^ Mm) ≤
            ENNReal.ofReal ((2 * K * F.U) ^ (κ + Mm)) := by
          rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_add (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by gcongr)
        calc _ ≤ ENNReal.ofReal κ * ENNReal.ofReal NJ *
              (volume (patch Lm k) * ENNReal.ofReal ((2 * K * F.U) ^ Mm)) := by gcongr
          _ = ENNReal.ofReal κ * ENNReal.ofReal ((2 * K * F.U) ^ Mm) *
              (ENNReal.ofReal NJ * (volume (patch Lm k) * 1)) := by ring
          _ ≤ _ := by gcongr
      · have : (fun x => patchIntegral W.form Lm h (b x) k +
            ∑' z : {z : Fin d → ℤ | intVec z ∈ patch Lm k},
              ENNReal.ofReal (W.form (b x (intVec z)))) = fun _ => 0 := by
          funext x
          rw [(hoff k hk x).1, (hoff k hk x).2, add_zero]
        rw [this, lqNorm]
        simp [ENNReal.zero_rpow_of_pos (by linarith : 0 < 1 + ζ), show 0 < 1 + ζ by linarith])
  have hΓ : (0 : ℝ) < (2 * K) ^ G := Real.rpow_pos_of_pos (by linarith) _
  have hcor' : ∀ᵐ x ∂V.law, IsCorrection (cubeCells z₀ L) (y x) (j x) := by
    filter_upwards [hcor] with x hx
    refine hx.mono (Set.iUnion₂_subset fun k hk => ?_)
    obtain ⟨p, hp, hps⟩ := Set.not_disjoint_iff.1 hk
    exact X3.patchCells_subset_cubeCells hdet hΓ hGw ⟨p, hp, X3.mem_innerBox_iff.2 (hbD x hps).1⟩
  refine ⟨y, j, hy, hj, hcor', ?_⟩
  have h1 : ∀ᵐ x ∂V.law, ∑ z ∈ cubeCells z₀ L, loadPrice F x (b x) (y x) (j x) z ≤
      massCost V F (m x) (F.U * W.radius β e E K ^ 2) 1 x (b x) (y x) (j x) := by
    filter_upwards [hml.cellEnv.one_le_weight] with x hx
    unfold massCost
    refine le_trans (Finset.sum_le_sum fun z _ => ?_) (ENNReal.sum_le_tsum (cubeCells z₀ L))
    rw [Real.rpow_one]
    refine le_trans ?_ (mul_le_mul_left (ENNReal.one_le_ofReal.2 (hx z)) _)
    rw [one_mul]
    exact le_self_add
  have hg : ∑' k, g k ≤ ENNReal.ofReal NJ * ℓ *
      ENNReal.ofReal (overlapConst d * (26 * d * 4 ^ (d - 1)) * (w * (L : ℝ) ^ (d - 1))) := by
    have e : ∀ k, g k = ENNReal.ofReal NJ * ℓ *
        T.indicator (fun k => volume (patch Lm k)) k := by
      intro k
      by_cases hk : k ∈ T
      · simp only [g, Set.indicator_of_mem hk]
        ring
      · simp only [g, Set.indicator_of_notMem hk, mul_zero]
    rw [tsum_congr e, ENNReal.tsum_mul_left]
    exact mul_le_mul_right (tsum_volume_strip_le hd1 hw hdet hLw) _
  refine (lintegral_mono_ae h1).trans (hcost.trans ((mul_le_mul_right hg _).trans ?_))
  set R := ENNReal.ofReal (w * (L : ℝ) ^ (d - 1)) with hR
  have e : ENNReal.ofReal (overlapConst d * (26 * d * 4 ^ (d - 1)) * (w * (L : ℝ) ^ (d - 1))) =
      ENNReal.ofReal (overlapConst d * (26 * d * 4 ^ (d - 1))) * R :=
    ENNReal.ofReal_mul (mul_nonneg ho (by positivity))
  have e2 : lossFactor K F.U CR (δ / 2) * (ENNReal.ofReal NJ * ℓ *
      (ENNReal.ofReal (overlapConst d * (26 * d * 4 ^ (d - 1))) * R)) =
      ENNReal.ofReal (NJ * (overlapConst d * (26 * d * 4 ^ (d - 1)))) *
        (lossFactor K F.U CR (δ / 2) * ℓ) * R := by
    rw [ENNReal.ofReal_mul (by linarith : 0 ≤ NJ)]
    ring
  rw [e, e2]
  refine mul_le_mul_left ?_ _
  rw [hℓ, lossFactor_mul_lossFactor hK hU0, add_halves]
  refine le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (show NJ * (overlapConst d * (26 * d * 4 ^ (d - 1))) ≤ κ' by linarith)) _) ?_
  exact const_mul_lossFactor_le hK hU0.le hκ'1

end HDHC.H8
