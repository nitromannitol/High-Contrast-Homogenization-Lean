module

public import HDHC.Statements.Compact.RandomLoads
public import HDHC.Proofs.Compact.PointwiseLoads
public import HDHC.Proofs.Compact.FlatPriceMoments.LevelBounds
public import HDHC.Proofs.Closing.Walk
public import HDHC.Proofs.Exterior.FaceLoads.Box
public import HDHC.Proofs.Exterior.FaceLoads.Form

/-!
# The correction of one level

Helper of `FaceLoads.Stmt`: `RandomLoads` (C3c) applied to a load `χ b'` that lives in the part of
the cube at distance at least `r` from the boundary and at most `w`. The correction is supported in
cells of the cube, and costs `(U/Z) ω X L^{d-1}`, where `ω ≥ w + r`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.X3

variable {d : ℕ}

/-- Two points of a patch differ by at most `4 |L|` in each coordinate. -/
theorem abs_sub_le_of_mem_patch {Lm : Mat d} (hdet : Lm.det ≠ 0) {k : Fin d → ℤ} {p q : Vec d}
    (hp : p ∈ patch Lm k) (hq : q ∈ patch Lm k) (i : Fin d) : |p i - q i| ≤ 4 * opNorm Lm := by
  rw [patch, CompactK2.mem_ellipsoid_smul_iff hdet two_pos] at hp hq
  have h1 := CompactK2.eLen_sub_le (Lm⁻¹ *ᵥ (p - patchCenter Lm k)) 0
    (Lm⁻¹ *ᵥ (q - patchCenter Lm k))
  rw [sub_zero, zero_sub] at h1
  have h2 : CompactK2.eLen (-(Lm⁻¹ *ᵥ (q - patchCenter Lm k))) =
      CompactK2.eLen (Lm⁻¹ *ᵥ (q - patchCenter Lm k)) := by
    rw [← neg_one_smul ℝ, TrialLoad.eLen_smul, abs_neg, abs_one, one_mul]
  rw [h2, ← mulVec_sub, sub_sub_sub_cancel_right] at h1
  have h3 : p - q = Lm *ᵥ (Lm⁻¹ *ᵥ (p - q)) := (CompactK2.mulVec_inv_mulVec hdet _).symm
  have h4 := (CompactK2.abs_apply_le_eLen (p - q) i)
  rw [Pi.sub_apply] at h4
  refine h4.trans ?_
  conv_lhs => rw [h3]
  refine (CompactK5.eLen_mulVec_le _ _).trans ?_
  rw [mul_comm (4 : ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith) (CompactK5.opNorm_nonneg' _)

/-- A point of the region of a patch is close to each point of the patch. -/
theorem abs_sub_le_of_mem_patchCells {Lm : Mat d} (hdet : Lm.det ≠ 0) {k z : Fin d → ℤ} {Γ : ℝ}
    (hΓ : 0 < Γ) (hz : z ∈ patchCells Lm Γ k) {q : Vec d} (hq : q ∈ patch Lm k) (i : Fin d) :
    |(z i : ℝ) - q i| ≤ (Γ + 2) * opNorm Lm + 1 / 2 := by
  obtain ⟨y, hy, hm⟩ := hz
  rw [CompactK2.mem_ellipsoid_smul_iff hdet hΓ] at hm
  rw [patch, CompactK2.mem_ellipsoid_smul_iff hdet two_pos] at hq
  set p := intVec z + y with hp
  have h1 := CompactK2.eLen_sub_le (Lm⁻¹ *ᵥ (p - patchCenter Lm k)) 0
    (Lm⁻¹ *ᵥ (q - patchCenter Lm k))
  rw [sub_zero, zero_sub] at h1
  have h2 : CompactK2.eLen (-(Lm⁻¹ *ᵥ (q - patchCenter Lm k))) =
      CompactK2.eLen (Lm⁻¹ *ᵥ (q - patchCenter Lm k)) := by
    rw [← neg_one_smul ℝ, TrialLoad.eLen_smul, abs_neg, abs_one, one_mul]
  rw [h2, ← mulVec_sub, sub_sub_sub_cancel_right] at h1
  have h3 : p - q = Lm *ᵥ (Lm⁻¹ *ᵥ (p - q)) := (CompactK2.mulVec_inv_mulVec hdet _).symm
  have h4 : |p i - q i| ≤ (Γ + 2) * opNorm Lm := by
    have h5 := CompactK2.abs_apply_le_eLen (p - q) i
    rw [Pi.sub_apply] at h5
    refine h5.trans ?_
    conv_lhs => rw [h3]
    refine (CompactK5.eLen_mulVec_le _ _).trans ?_
    rw [mul_comm (Γ + 2)]
    exact mul_le_mul_of_nonneg_left (by linarith) (CompactK5.opNorm_nonneg' _)
  have h6 : |(z i : ℝ) - p i| ≤ 1 / 2 := by
    have : (z i : ℝ) - p i = -(y i) := by
      rw [hp]
      simp [intVec]
    rw [this, abs_neg]
    exact hy i
  calc |(z i : ℝ) - q i| ≤ |(z i : ℝ) - p i| + |p i - q i| := abs_sub_le _ _ _
    _ ≤ _ := by linarith

variable {z₀ : Fin d → ℤ} {L : ℕ}

theorem faceCoord_sub_le {p q : Vec d} {s : ℝ} (h : ∀ i, |p i - q i| ≤ s) (f : Fin d × Bool) :
    faceCoord z₀ L q f - s ≤ faceCoord z₀ L p f ∧
      faceCoord z₀ L p f ≤ faceCoord z₀ L q f + s := by
  obtain ⟨i, b⟩ := f
  have h1 := abs_le.1 (h i)
  cases b <;> simp only [faceCoord, ite_true, Bool.false_eq_true, ite_false] <;>
    exact ⟨by linarith, by linarith⟩

/-- The region of a patch that meets the part of the cube at distance at least `r` from the
boundary lies in the cube, if `r > (Γ + 2) |L|`. -/
theorem patchCells_subset_cubeCells {Lm : Mat d} (hdet : Lm.det ≠ 0) {k : Fin d → ℤ} {Γ r : ℝ}
    (hΓ : 0 < Γ) (hr : (Γ + 2) * opNorm Lm < r)
    (hq : (patch Lm k ∩ innerBox z₀ L r).Nonempty) :
    patchCells Lm Γ k ⊆ (cubeCells z₀ L : Set (Fin d → ℤ)) := by
  intro z hz
  obtain ⟨q, hqp, hqb⟩ := hq
  rw [Finset.mem_coe]
  simp only [cubeCells, Fintype.mem_piFinset, Finset.mem_Ico]
  intro i
  have h1 := abs_le.1 (abs_sub_le_of_mem_patchCells hdet hΓ hz hqp i)
  have h2 := (mem_innerBox_iff.1 hqb) i
  have h3 : (z₀ i : ℝ) < z i + 1 := by linarith [h1.1, h2.1]
  have h4 : (z i : ℝ) < z₀ i + L := by linarith [h1.2, h2.2]
  norm_cast at h3 h4
  omega

/-- The total volume of the patches that meet the part of the cube at distance between `r` and
`w` of the boundary. -/
theorem sum_volume_meeting_le (hL : 1 ≤ L) {Nd : ℝ}
    (hN : ∀ (Lm : Mat d), Lm.det ≠ 0 → ∀ (E : Set (Vec d)), MeasurableSet E →
      ∀ T : Finset (Fin d → ℤ), (∀ k ∈ T, patch Lm k ⊆ E) →
        ∑ k ∈ T, volume (patch Lm k) ≤ ENNReal.ofReal Nd * volume E)
    (hNd : 0 ≤ Nd) {Lm : Mat d} (hdet : Lm.det ≠ 0) {r w om : ℝ} (hom : 0 ≤ om)
    (h4 : 4 * opNorm Lm ≤ r)
    (hD : (innerBox z₀ L r ∩ collar z₀ L w).Nonempty → w + r ≤ om)
    (T : Finset (Fin d → ℤ))
    (hT : ∀ k ∈ T, (patch Lm k ∩ (innerBox z₀ L r ∩ collar z₀ L w)).Nonempty) :
    ∑ k ∈ T, volume (patch Lm k) ≤
      ENNReal.ofReal (Nd * (2 * d * om * (L : ℝ) ^ (d - 1))) := by
  have hsub : ∀ k ∈ T, patch Lm k ⊆ innerBox z₀ L 0 ∩ collar z₀ L om := by
    intro k hk p hp
    obtain ⟨q, hqp, hqb, f, hf⟩ := hT k hk
    have hwr := hD ⟨q, hqb, f, hf⟩
    have h1 : ∀ i, |p i - q i| ≤ r := fun i =>
      (abs_sub_le_of_mem_patch hdet hp hqp i).trans h4
    have hr : 0 ≤ r := le_trans (mul_nonneg (by norm_num) (CompactK5.opNorm_nonneg' _)) h4
    refine ⟨fun g => ?_, f, ?_⟩
    · linarith [(faceCoord_sub_le (z₀ := z₀) (L := L) h1 g).1, hqb g]
    · linarith [(faceCoord_sub_le (z₀ := z₀) (L := L) h1 f).2]
  have hE : MeasurableSet (innerBox z₀ L 0 ∩ collar z₀ L om) :=
    ((isClosed_innerBox 0).inter (isClosed_collar om)).measurableSet
  refine (hN Lm hdet _ hE T hsub).trans ?_
  rw [ENNReal.ofReal_mul hNd]
  exact mul_le_mul_right (volume_collar_le hL hom) _

/-- **One level.** The correction of the load `χ b'` of the lower level `W`, from C3c. -/
theorem level_piece (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ)
    (hd : 3 ≤ d) (h𝔟 : 2000 ≤ 𝔟.compare) (hThr : IsThreshold d 𝔟 E₀) (hsh : IsShape β e)
    (hm₀ : 2 ≤ m₀) (hCB : CompactBound d 𝔟 E₀ β e m₀) (hrl : RandomLoads.Stmt)
    (c E : ℝ) (hc : 1 ≤ c) (hE : E₀ e c ≤ E) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (s : WalkConst) (a ζ M δ Cζ : ℝ), 1 ≤ a → 0 < ζ → 0 ≤ M → 0 < δ →
      0 ≤ Cζ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
      1 ≤ n → 1 < K → ∀ (F W : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ : ℝ),
      IsMassLevel 𝔟 s K c V F m κ₀ → IsLevel V c W → IsReduction V 𝔟.compare W F →
      ∀ (z₀ : Fin d → ℤ) (L : ℕ) (X r w om : ℝ) (χ : Vec d → ℝ)
        (b' : Sample d S → Vec d → BlockVec d),
      1 ≤ L → 0 < X → (∀ y, Measurable fun x => b' x y) →
      (∀ x, ContDiff ℝ (m₀ + d + 1) (b' x)) → ContDiff ℝ ∞ χ →
      (∀ i ≤ m₀ + d + 1, ∀ y,
        ‖iteratedFDeriv ℝ i (fun u => χ (y + W.L β e E K *ᵥ u)) 0‖ ≤ Cζ) →
      (∀ x y, χ y • b' x y ≠ 0 → y ∈ innerBox z₀ L r ∩ collar z₀ L w) →
      0 ≤ om → ((innerBox z₀ L r ∩ collar z₀ L w).Nonempty → w + r ≤ om) →
      ((2 * K) ^ G + 2) * opNorm (W.L β e E K) < r → 4 * opNorm (W.L β e E K) ≤ r →
      (∀ y ∈ innerBox z₀ L 0, ∀ k ≤ m₀ + d + 1, ∀ j : Fin k → Fin d,
        ∫⁻ x, ENNReal.ofReal (F.form (coordDeriv (W.L β e E K) j (b' x) y)) ∂V.law ≤
            ENNReal.ofReal X ∧
          lqNorm (1 + ζ) (fun x => ENNReal.ofReal
              (F.form (coordDeriv (W.L β e E K) j (b' x) y))) V.law ≤
            ENNReal.ofReal ((2 * K * F.U) ^ M * X)) →
      ∃ (y : Sample d S → Contact d n → ℝ) (h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ),
        (∀ y', Measurable fun x => y x y') ∧ (∀ z i, Measurable fun x => h x z i) ∧
        (∀ᵐ x ∂V.law, IsCorrection (cubeCells z₀ L : Set (Fin d → ℤ)) (y x) (h x)) ∧
        ∫⁻ x, massCost V F (m x) (F.U * W.radius β e E K ^ 2) a x
            (fun v => χ v • b' x v) (y x) (h x) ∂V.law ≤
          lossFactor K F.U C δ *
            ENNReal.ofReal (F.U / W.U * om * X * (L : ℝ) ^ (d - 1)) := by
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  obtain ⟨G, hG, hrl⟩ := hrl d 𝔟 E₀ β e m₀ hd h𝔟 hThr hsh hm₀ hCB c E hc hE
  obtain ⟨cm, hform⟩ := LocalMin.exists_level_form_bounds LevelEnvironment.proof
    StartSolutions.proof hd 𝔟 hc
  obtain ⟨Nd, hNd, hover⟩ := exists_sum_volume_patch_le (d := d) hd1
  refine ⟨G, hG, fun s a ζ M δ Cζ ha hζ hM hδ hCζ => ?_⟩
  obtain ⟨C, hC, hrl⟩ := hrl s 1 0 a ζ M δ le_rfl ha hζ hM hδ
  set h : ℕ := m₀ + d + 1 with hh
  set N : ℝ := ((lists d h).card : ℝ) with hNl
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have h𝔟0 : 0 ≤ 𝔟.compare := by linarith
  have h𝔟1 : 1 ≤ 𝔟.compare := by linarith
  set Aq : ℝ := 𝔟.compare * (2 ^ h * Cζ) ^ 2 * N * N with hAq
  have hAq0 : 0 ≤ Aq := by positivity
  set Cg : ℝ := Aq * (N + (2 + d) ^ d) * Nd * (2 * d) with hCg
  have hCg0 : 0 ≤ Cg := by positivity
  refine ⟨C + Cg, add_nonneg hC hCg0, ?_⟩
  intro n S _ _ V K hn hK F W m κ₀ hm hW hred z₀ L X r w om χ b' hL hX hbm hbc hχ hχd hsupp
    hom hwr hrG hr4 hyp
  have hV := hm.cellEnv
  have hF := hm.level
  have := hV.isProbabilityMeasure
  have hK1 : 1 ≤ K := hK.le
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hFU : 1 ≤ F.U := hF.one_le
  have hWU : 1 ≤ W.U := hW.one_le
  have hFU0 : 0 < F.U := by linarith
  have hWU0 : 0 < W.U := by linarith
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
  set D : Set (Vec d) := innerBox z₀ L r ∩ collar z₀ L w with hDdef
  have hDc : IsCompact D := isCompact_innerBox_inter_collar w
  -- the load
  set b : Sample d S → Vec d → BlockVec d := fun x v => χ v • b' x v with hb
  have hbc' : ∀ x, ContDiff ℝ h (b x) := fun x =>
    (hχ.of_le (by exact_mod_cast le_top)).smul (by exact_mod_cast hbc x)
  have hbD : ∀ x, tsupport (b x) ⊆ D := fun x =>
    closure_minimal (fun y hy => hsupp x y hy) hDc.isClosed
  have hbl : ∀ x, IsLoadField h (b x) := fun x =>
    ⟨hbc' x, hDc.of_isClosed_subset (isClosed_tsupport _) (hbD x)⟩
  have hbm' : ∀ y, Measurable fun x => b x y := fun y => (hbm y).const_smul (χ y)
  -- the pointwise bound of the derivatives
  obtain ⟨X₁, hX₁⟩ : ∃ X₁ : (Σ i : ℕ, Fin i → Fin d) → Vec d → Sample d S → ℝ≥0∞,
      X₁ = fun p y x => ENNReal.ofReal (W.form (coordDeriv Lm p.2 (b x) y)) := ⟨_, rfl⟩
  have hX₁m : ∀ p, p.1 ≤ h → Measurable fun q : Vec d × Sample d S => X₁ p q.1 q.2 := by
    intro p hp
    rw [hX₁]
    exact ((CompactK5.measurable_form W).comp
      ((CompactK5.measurable_coordDeriv hbc' hbm' Lm hp p.2).comp measurable_swap)).ennreal_ofReal
  set Fm : (Σ i : ℕ, Fin i → Fin d) → Vec d → Sample d S → ℝ≥0∞ := fun q y x =>
    ENNReal.ofReal (F.form (coordDeriv Lm q.2 (b' x) y)) with hFm
  have hFmm : ∀ q ∈ lists d h, ∀ y, Measurable (Fm q y) := by
    intro q hq y
    have hq1 : q.1 ≤ h := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_sigma.1 hq).1)
    exact ((CompactK5.measurable_form F).comp
      ((CompactK5.measurable_coordDeriv (h := h) (fun x => by exact_mod_cast hbc x) hbm Lm hq1
        q.2).comp measurable_prodMk_right)).ennreal_ofReal
  set c₁ : ℝ := 𝔟.compare * (F.U / W.U) * (2 ^ h * Cζ) ^ 2 * N with hc₁
  have hq0 : 0 ≤ F.U / W.U := div_nonneg hFU0.le hWU0.le
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hFform := (hform n S V K hn hK hV F hF).1
  have hWform := (hform n S V K hn hK hV W hW).1
  have hpt : ∀ p ∈ lists d h, ∀ y x, y ∈ D →
      X₁ p y x ≤ ENNReal.ofReal c₁ * ∑ q ∈ lists d h, Fm q y x := by
    intro p hp y x _
    have hp1 : p.1 ≤ h := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_sigma.1 hp).1)
    have h1 := (hform n S V K hn hK hV F hF).2 W hW 𝔟.compare h𝔟1 hred
      (coordDeriv Lm p.2 (b x) y)
    have h2 := form_coordDeriv_smul_le (levelForm F.T F.Km F.U)
      (levelForm_symm hF.isMeanMatrix.posDef F.Km F.U)
      (fun v => (hFform v).1) hp1 hχ (f := b' x) (by exact_mod_cast hbc x) Lm p.2 y
      (fun i hi => hχd i hi y)
    simp only [levelForm_self] at h2
    have h3 : W.form (coordDeriv Lm p.2 (b x) y) ≤
        c₁ * ∑ q ∈ lists d h, F.form (coordDeriv Lm q.2 (b' x) y) := by
      refine h1.trans ?_
      refine (mul_le_mul_of_nonneg_left h2 (mul_nonneg h𝔟0 hq0)).trans (le_of_eq ?_)
      rw [hc₁, hNl]
      simp only [Level.form]
      ring
    simp only [hX₁, hFm]
    rw [← ENNReal.ofReal_sum_of_nonneg fun q _ => (hFform _).1, ← ENNReal.ofReal_mul hc₁0]
    exact ENNReal.ofReal_le_ofReal h3
  have hzero : ∀ p : Σ i : ℕ, Fin i → Fin d, ∀ y x, y ∉ D → X₁ p y x = 0 := by
    intro p y x hy
    have h1 : coordDeriv Lm p.2 (b x) y = 0 :=
      K11.coordDeriv_eq_zero (fun h' => hy (hbD x h')) Lm p.2
    have h2 : W.form 0 = 0 := by simp [Level.form, meanForm]
    simp only [hX₁, h1, h2, ENNReal.ofReal_zero]
  have hDbox : D ⊆ innerBox z₀ L 0 := by
    intro y hy
    have h1 : 0 ≤ r := le_trans (mul_nonneg (by norm_num) (CompactK5.opNorm_nonneg' _)) hr4
    exact innerBox_mono h1 hy.1
  set Aq₁ : ℝ := c₁ * N with hAq₁
  have hAq₁0 : 0 ≤ Aq₁ := mul_nonneg hc₁0 hN0
  have hmean : ∀ p ∈ lists d h, ∀ y, ∫⁻ x, X₁ p y x ∂V.law ≤ ENNReal.ofReal (Aq₁ * X) := by
    intro p hp y
    by_cases hy : y ∈ D
    swap
    · simp [hzero p y _ hy]
    refine (lintegral_mono fun x => hpt p hp y x hy).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_finsetSum _ fun q hq => hFmm q hq y]
    have h1 : ∀ q ∈ lists d h, ∫⁻ x, Fm q y x ∂V.law ≤ ENNReal.ofReal X := fun q hq =>
      (hyp y (hDbox hy) q.1
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_sigma.1 hq).1)) q.2).1
    refine (mul_le_mul_right (Finset.sum_le_sum h1) _).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← hNl,
      ← ENNReal.ofReal_mul hN0, ← ENNReal.ofReal_mul hc₁0]
    congr 1
    rw [hAq₁, hc₁]
    ring
  have h1ζ : (1 : ℝ) < 1 + ζ := by linarith
  have h1ζ' : (1 : ℝ) ≤ 1 + ζ := h1ζ.le
  set B : ℝ≥0∞ := ENNReal.ofReal (Aq₁ * ((2 * K * F.U) ^ M * X)) with hB
  have hKU0 : 0 ≤ (2 * K * F.U) ^ M := Real.rpow_nonneg (mul_nonneg h2K0.le hFU0.le) _
  have hmom : ∀ p ∈ lists d h, ∀ y, lqNorm (1 + ζ) (X₁ p y) V.law ≤ B := by
    intro p hp y
    by_cases hy : y ∈ D
    swap
    · have e : X₁ p y = fun _ => 0 := funext fun x => hzero p y x hy
      have h0 : (0 : ℝ) < 1 + ζ := by linarith
      simp [e, lqNorm, ENNReal.zero_rpow_of_pos h0, ENNReal.zero_rpow_of_pos (inv_pos.2 h0)]
    refine (LocalMin.lqNorm_mono_ae (by linarith) (.of_forall fun x => hpt p hp y x hy)).trans ?_
    rw [LocalMin.lqNorm_const_mul (by linarith) ENNReal.ofReal_ne_top]
    have h1 := LocalMin.lqNorm_sum_le (Q := V.law) h1ζ' (lists d h) (f := fun q x => Fm q y x)
      fun q hq => hFmm q hq y
    have h2 : ∀ q ∈ lists d h, lqNorm (1 + ζ) (fun x => Fm q y x) V.law ≤
        ENNReal.ofReal ((2 * K * F.U) ^ M * X) := fun q hq =>
      (hyp y (hDbox hy) q.1
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_sigma.1 hq).1)) q.2).2
    refine (mul_le_mul_right (h1.trans (Finset.sum_le_sum h2)) _).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← hNl,
      ← ENNReal.ofReal_mul hN0, ← ENNReal.ofReal_mul hc₁0, hB]
    congr 1
    rw [hAq₁, hc₁]
    ring
  -- the numbers `g_k`
  set g : (Fin d → ℤ) → ℝ≥0∞ := fun k => Set.indicator {k | (patch Lm k ∩ D).Nonempty}
    (fun k => ENNReal.ofReal (Aq₁ * X * (N + (2 + d) ^ d)) * volume (patch Lm k)) k with hg
  have hPI : ∀ x k, patchIntegral W.form Lm h (b x) k =
      ∑ p ∈ lists d h, ∫⁻ y in patch Lm k, X₁ p y x := by
    intro x k
    rw [hX₁, patchIntegral,
      sum_lists d h fun i J =>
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
      g k = ENNReal.ofReal (Aq₁ * X * (N + (2 + d) ^ d)) * volume (patch Lm k) := fun k hk => by
    rw [hg]
    exact Set.indicator_of_mem (s := {k | (patch Lm k ∩ D).Nonempty}) hk _
  have hg1 : ∀ k, ∫⁻ x, patchIntegral W.form Lm h (b x) k ∂V.law ≤ g k := by
    intro k
    by_cases hk : (patch Lm k ∩ D).Nonempty
    swap
    · simp [hPI0 _ k hk]
    have hmp : ∀ p ∈ lists d h, Measurable fun x => ∫⁻ y in patch Lm k, X₁ p y x := fun p hp => by
      have hp1 : p.1 ≤ h := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_sigma.1 hp).1)
      exact (hX₁m p hp1).lintegral_prod_left'
    have h1 : ∀ p ∈ lists d h, ∫⁻ x, (∫⁻ y in patch Lm k, X₁ p y x) ∂V.law ≤
        volume (patch Lm k) * ENNReal.ofReal (Aq₁ * X) := by
      intro p hp
      have hp1 : p.1 ≤ h := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_sigma.1 hp).1)
      have hsw : Measurable (Function.uncurry fun x y => X₁ p y x) :=
        (hX₁m p hp1).comp measurable_swap
      rw [lintegral_lintegral_swap hsw.aemeasurable]
      refine (lintegral_mono fun y => hmean p hp y).trans (le_of_eq ?_)
      rw [setLIntegral_const, mul_comm]
    simp only [hPI]
    rw [lintegral_finsetSum _ hmp, hgk k hk]
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← hNl, mul_left_comm,
      ← ENNReal.ofReal_mul hN0, mul_comm]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have h2 : 0 ≤ Aq₁ * X * (2 + d) ^ d := mul_nonneg (mul_nonneg hAq₁0 hX.le) (by positivity)
    nlinarith only [h2]
  have hg2 : ∀ k, lqNorm (1 + ζ) (fun x => patchIntegral W.form Lm h (b x) k +
      ∑' z : {z : Fin d → ℤ | intVec z ∈ patch Lm k},
        ENNReal.ofReal (W.form (b x (intVec z)))) V.law ≤
      ENNReal.ofReal ((2 * K * F.U) ^ M) * g k := by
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
    set T : Set (Fin d → ℤ) := {z | intVec z ∈ patch Lm k} with hT
    have hTc : ∑' _z : T, (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((2 + d) ^ d) * volume (patch Lm k) :=
      (tsum_cells_le hPD hrad two_pos T fun z hz => hz).trans (mul_le_mul_right hvL _)
    have hp1 : ∀ p ∈ lists d h, p.1 ≤ h := fun p hp =>
      Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_sigma.1 hp).1)
    have hmp : ∀ p ∈ lists d h, Measurable fun x => ∫⁻ y in patch Lm k, X₁ p y x := fun p hp =>
      (hX₁m p (hp1 p hp)).lintegral_prod_left'
    have hXz : ∀ z : T, Measurable fun x => ENNReal.ofReal (W.form (b x (intVec z))) := fun z =>
      ((CompactK5.measurable_form W).comp (hbm' _)).ennreal_ofReal
    have hcell : lqNorm (1 + ζ) (fun x => ∑' z : T, ENNReal.ofReal (W.form (b x (intVec z))))
        V.law ≤ ENNReal.ofReal ((2 + d) ^ d) * volume (patch Lm k) * B := by
      refine TrialLoad.lqNorm_tsum_le (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hvt k)) hTc h1ζ
        hXz fun z => ?_
      have h1 := hmom ⟨0, Fin.elim0⟩ (Finset.mem_sigma.2
        ⟨Finset.mem_range.2 (Nat.succ_pos _), Finset.mem_univ _⟩) (intVec z)
      simp only [hX₁, coordDeriv_zero] at h1
      exact h1
    have hpatch : lqNorm (1 + ζ) (fun x => patchIntegral W.form Lm h (b x) k) V.law ≤
        ENNReal.ofReal N * (volume (patch Lm k) * B) := by
      simp only [hPI]
      refine (LocalMin.lqNorm_sum_le h1ζ' (lists d h) fun p hp => ?_).trans ?_
      · exact hmp p hp
      have h1 : ∀ p ∈ lists d h, lqNorm (1 + ζ) (fun x => ∫⁻ y in patch Lm k, X₁ p y x) V.law ≤
          volume (patch Lm k) * B := by
        intro p hp
        have h2 := TrialLoad.lqNorm_lintegral_le (Q := V.law) (μ := volume.restrict (patch Lm k))
          h1ζ (X := X₁ p) (hX₁m p (hp1 p hp)) (B := B) (.of_forall fun y => hmom p hp y)
        rwa [Measure.restrict_apply_univ] at h2
      refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← hNl]
    have hmc : Measurable fun x => ∑' z : T, ENNReal.ofReal (W.form (b x (intVec z))) :=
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
        ENNReal.ofReal ((2 * K * F.U) ^ M) * ENNReal.ofReal (Aq₁ * X * (N + (2 + d) ^ d)) := by
      have h0 : (0 : ℝ) ≤ N + (2 + d) ^ d := add_nonneg hN0 (by positivity)
      rw [hB, ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul hKU0]
      congr 1
      ring
    rw [e, hgk k hk]
    calc ENNReal.ofReal (N + (2 + d) ^ d) * (volume (patch Lm k) * B)
        = ENNReal.ofReal (N + (2 + d) ^ d) * B * volume (patch Lm k) := by ring
      _ = _ := by rw [e2, mul_assoc]
  -- apply C3c
  obtain ⟨y, j, hym, hjm, hcor, hcost⟩ := hrl n S V K hn hK F W m κ₀
    (F.U * W.radius β e E K ^ 2) F.U hm hW ⟨W, hW, hred, rfl⟩
    (by rw [neg_zero, Real.rpow_zero, one_mul])
    (mul_pos hFU0 (pow_pos hR0 2)) le_rfl b D g hbm' hDc hbl hbD hg1 hg2
  refine ⟨y, j, hym, hjm, ?_, ?_⟩
  · filter_upwards [hcor] with x hx
    refine hx.mono (Set.iUnion₂_subset fun k hk => ?_)
    have h1 : (patch Lm k ∩ D).Nonempty := by
      obtain ⟨q, hq1, hq2⟩ := Set.not_disjoint_iff.1 hk
      exact ⟨q, hq1, hbD x hq2⟩
    exact patchCells_subset_cubeCells hdet (Real.rpow_pos_of_pos h2K0 _) hrG
      (h1.mono (Set.inter_subset_inter_right _ Set.inter_subset_left))
  -- the sum of the `g_k`
  obtain ⟨Kf, hKf⟩ := CompactK5.exists_finset_patches_compact hd1 hrad hDc
  have hsum : ∑' k, g k ≤
      ENNReal.ofReal (Cg * (F.U / W.U * om * X * (L : ℝ) ^ (d - 1))) := by
    classical
    set T := Kf.filter fun k => (patch Lm k ∩ D).Nonempty with hTd
    have h1 : ∑' k, g k = ∑ k ∈ T, g k := by
      refine tsum_eq_sum fun k hk => ?_
      rw [hg]
      refine Set.indicator_of_notMem (fun h' => hk ?_) _
      exact Finset.mem_filter.2 ⟨hKf k h', h'⟩
    have h2 : ∑ k ∈ T, g k =
        ENNReal.ofReal (Aq₁ * X * (N + (2 + d) ^ d)) * ∑ k ∈ T, volume (patch Lm k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k hk => hgk k (Finset.mem_filter.1 hk).2
    have h3 := sum_volume_meeting_le (z₀ := z₀) (L := L) hL hover hNd hdet (r := r) (w := w) hom
      hr4 hwr T fun k hk => (Finset.mem_filter.1 hk).2
    rw [h1, h2]
    refine (mul_le_mul_right h3 _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hAq₁0 hX.le)
      (add_nonneg hN0 (by positivity)))]
    congr 1
    rw [hCg, hAq, hAq₁, hc₁]
    ring
  refine hcost.trans ((mul_le_mul_right hsum _).trans ?_)
  rw [lossFactor, lossFactor, ENNReal.ofReal_mul hCg0, ← mul_assoc,
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hFU0.le _))]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  rw [Real.rpow_add h2K0, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (CompactK2.le_two_mul_rpow hK1 hCg0) (Real.rpow_nonneg h2K0.le _))
    (Real.rpow_nonneg hFU0.le _)

end HDHC.X3
