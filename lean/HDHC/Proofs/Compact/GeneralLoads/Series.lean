module

public import HDHC.Proofs.Compact.GeneralLoads.Geometry
public import HDHC.Statements.Compact.GeneralLoads
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# The family of corrections for smooth loads, as a Fourier series

Helper of `GeneralLoads.Stmt`. The load times the bump of one patch is expanded in the modes; the
correction of the patch is the same series of the given corrections of the modes. It converges for
every sample and every load.
-/

@[expose] public section

open Matrix MeasureTheory
open scoped ENNReal ContDiff

namespace HDHC.LoadK6

variable {d n : ℕ} {S : Type*}

/-- The index of a mode: frequency, cosine or sine, and the vector of the basis of loads. -/
abbrev ModeIndex (d : ℕ) := (Fin d → ℤ) × Bool × Fin (2 * d)

/-- The `l`-th component of the load times the bump, in the coordinates of the patch `k`. -/
noncomputable def loadFn (L : Mat d) (β : BlockVec d →L[ℝ] (Fin (2 * d) → ℝ)) (k : Fin d → ℤ)
    (b : Vec d → BlockVec d) (l : Fin (2 * d)) (ξ : Vec d) : ℝ :=
  loadBump ξ * β (b (patchCenter L k + L *ᵥ ξ)) l

/-- The coefficient of the mode `ν`. -/
noncomputable def modeCoef (L : Mat d) (β : BlockVec d →L[ℝ] (Fin (2 * d) → ℝ))
    (k : Fin d → ℤ) (b : Vec d → BlockVec d) (ν : ModeIndex d) : ℝ :=
  fourierCoef (loadFn L β k b ν.2.2) ν.2.1 ν.1

variable {L : Mat d} {β : BlockVec d →L[ℝ] (Fin (2 * d) → ℝ)} {k : Fin d → ℤ}

theorem isNear_loadFn (hd : 1 ≤ d) {b : Vec d → BlockVec d} (hb : Continuous b)
    (l : Fin (2 * d)) : IsNear (loadFn L β k b l) where
  continuous := by
    refine (contDiff_loadBump hd).continuous.mul ((continuous_apply l).comp (β.continuous.comp
      (hb.comp (continuous_const.add (continuous_const.matrix_mulVec continuous_id)))))
  norm_le ξ h := norm_le_of_loadBump_ne_zero hd fun h0 => h (by rw [loadFn, h0, zero_mul])

private noncomputable def mulVecCLM (L : Mat d) : Vec d →L[ℝ] Vec d :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin L)

private noncomputable def compCLM (β : BlockVec d →L[ℝ] (Fin (2 * d) → ℝ)) (l : Fin (2 * d)) :
    BlockVec d →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * d) => ℝ) l).comp β

private theorem loadFn_eq (b : Vec d → BlockVec d) (l : Fin (2 * d)) :
    loadFn L β k b l = fun ξ =>
      loadBump ξ * (compCLM β l ∘ ((fun w => b (patchCenter L k + w)) ∘ mulVecCLM L)) ξ :=
  rfl

theorem contDiff_loadFn (hd : 1 ≤ d) {m : ℕ} {b : Vec d → BlockVec d} (hb : ContDiff ℝ m b)
    (l : Fin (2 * d)) : ContDiff ℝ m (loadFn L β k b l) := by
  rw [loadFn_eq]
  refine ((contDiff_loadBump hd).of_le (by exact_mod_cast le_top)).mul ?_
  exact (compCLM β l).contDiff.comp
    ((hb.comp (contDiff_const.add contDiff_id)).comp (mulVecCLM L).contDiff)

/-- The derivatives of the components are bounded by the derivatives of the load. -/
private theorem exists_loadFn_bound (hd : 1 ≤ d) (L : Mat d)
    (β : BlockVec d →L[ℝ] (Fin (2 * d) → ℝ)) (k : Fin d → ℤ) (h : ℕ) (l : Fin (2 * d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Vec d → BlockVec d) (M : ℝ), ContDiff ℝ h b →
      (∀ i ≤ h, ∀ y, ‖iteratedFDeriv ℝ i b y‖ ≤ M) →
      ∀ m ≤ h, ∀ ξ, ‖iteratedFDeriv ℝ m (loadFn L β k b l) ξ‖ ≤ C * M := by
  have hχ : HasCompactSupport (loadBump : Vec d → ℝ) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Vec d) (3 / 8)) fun ξ hξ => by
      by_contra hne
      exact hξ (by simpa using norm_le_of_loadBump_ne_zero hd hne)
  have hB : ∀ i : ℕ, ∃ B : ℝ, ∀ ξ : Vec d, ‖iteratedFDeriv ℝ i loadBump ξ‖ ≤ B := fun i =>
    ((contDiff_loadBump hd).continuous_iteratedFDeriv (by exact_mod_cast le_top)
      ).bounded_above_of_compact_support (hχ.iteratedFDeriv i)
  choose B hB using hB
  have hB0 : ∀ i, 0 ≤ B i := fun i => (norm_nonneg _).trans (hB i 0)
  set R : ℝ := 1 + ‖mulVecCLM L‖ with hR
  have hR1 : 1 ≤ R := le_add_of_nonneg_right (norm_nonneg _)
  set C : ℕ → ℝ := fun m => ∑ i ∈ Finset.range (m + 1),
    (m.choose i : ℝ) * B i * (‖compCLM β l‖ * R ^ h) with hC
  have hC0 : ∀ m, 0 ≤ C m := fun m => Finset.sum_nonneg fun i _ => by
    have := hB0 i
    positivity
  refine ⟨∑ m ∈ Finset.range (h + 1), C m, Finset.sum_nonneg fun m _ => hC0 m,
    fun b M hb hbM m hm ξ => ?_⟩
  have hM : 0 ≤ M := (norm_nonneg _).trans (hbM 0 (Nat.zero_le _) 0)
  set g := compCLM β l ∘ ((fun w => b (patchCenter L k + w)) ∘ mulVecCLM L) with hg
  have hshift : ContDiff ℝ h fun w => b (patchCenter L k + w) :=
    hb.comp (contDiff_const.add contDiff_id)
  have hgc : ContDiff ℝ h g := (compCLM β l).contDiff.comp (hshift.comp (mulVecCLM L).contDiff)
  have hgb : ∀ i ≤ h, ‖iteratedFDeriv ℝ i g ξ‖ ≤ ‖compCLM β l‖ * R ^ h * M := by
    intro i hi
    have hi' : (i : ℕ∞ω) ≤ (h : ℕ∞ω) := by exact_mod_cast hi
    have h1 := (compCLM β l).norm_iteratedFDeriv_comp_left
      (f := (fun w => b (patchCenter L k + w)) ∘ mulVecCLM L) (x := ξ)
      (hshift.comp (mulVecCLM L).contDiff).contDiffAt hi'
    have h2 : ‖iteratedFDeriv ℝ i ((fun w => b (patchCenter L k + w)) ∘ mulVecCLM L) ξ‖ ≤
        M * R ^ h := by
      rw [(mulVecCLM L).iteratedFDeriv_comp_right hshift ξ hi']
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [iteratedFDeriv_comp_add_left, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      refine mul_le_mul (hbM i hi _) ?_ (by positivity) hM
      exact (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) i).trans
        (pow_le_pow_right₀ hR1 hi)
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans_eq ?_)
    ring
  have h3 := norm_iteratedFDeriv_mul_le (N := (h : ℕ∞ω)) (f := loadBump) (g := g)
    ((contDiff_loadBump hd).of_le (by exact_mod_cast le_top)) hgc ξ (n := m)
    (by exact_mod_cast hm)
  rw [loadFn_eq]
  have h4 : ‖iteratedFDeriv ℝ m (fun ξ => loadBump ξ * g ξ) ξ‖ ≤ C m * M := by
    refine h3.trans ?_
    rw [hC]
    dsimp only
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have h5 := hgb (m - i) ((Nat.sub_le _ _).trans hm)
    have h6 := hB i ξ
    have h7 := hB0 i
    calc (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i loadBump ξ‖ * ‖iteratedFDeriv ℝ (m - i) g ξ‖
        ≤ (m.choose i : ℝ) * B i * (‖compCLM β l‖ * R ^ h * M) := by gcongr
      _ = (m.choose i : ℝ) * B i * (‖compCLM β l‖ * R ^ h) * M := by ring
  refine h4.trans (mul_le_mul_of_nonneg_right ?_ hM)
  exact Finset.single_le_sum (fun i _ => hC0 i) (Finset.mem_range.2 (by omega))

private theorem abs_dirDeriv_le (j : Fin d) (m : ℕ) (f : Vec d → ℝ) (ξ : Vec d) :
    |dirDeriv j m f ξ| ≤ ‖iteratedFDeriv ℝ m f ξ‖ := by
  have h := (iteratedFDeriv ℝ m f ξ).le_opNorm fun _ => Pi.single j 1
  have h1 : ∏ _i : Fin m, ‖(Pi.single j 1 : Vec d)‖ = 1 := by
    refine Finset.prod_eq_one fun _ _ => ?_
    rw [Pi.norm_single, norm_one]
  rwa [h1, mul_one, Real.norm_eq_abs] at h

private theorem integral_abs_le_of_isNear {f : Vec d → ℝ} (hf : IsNear f) {C : ℝ}
    (hC : ∀ ξ, |f ξ| ≤ C) :
    ∫ ξ, |f ξ| ≤ C * volume.real (Metric.closedBall (0 : Vec d) (3 / 8)) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Metric.closedBall (0 : Vec d) (3 / 8)) fun ξ hξ => by
      rw [hf.eq_zero (by simpa using hξ), abs_zero]]
  refine le_trans (le_abs_self _) ?_
  rw [← Real.norm_eq_abs]
  refine norm_setIntegral_le_of_norm_le_const (measure_closedBall_lt_top) fun ξ _ => ?_
  rw [Real.norm_eq_abs, abs_abs]
  exact hC ξ

/-- **The decay of the coefficients** of a load with bounded derivatives. -/
theorem exists_modeCoef_bound (hd : 1 ≤ d) (L : Mat d)
    (β : BlockVec d →L[ℝ] (Fin (2 * d) → ℝ)) (k : Fin d → ℤ) (h : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Vec d → BlockVec d) (M : ℝ), ContDiff ℝ h b →
      (∀ i ≤ h, ∀ y, ‖iteratedFDeriv ℝ i b y‖ ≤ M) →
      ∀ ν : ModeIndex d, |modeCoef L β k b ν| ≤ C * M * (freqSize ν.1 ^ h)⁻¹ := by
  choose C hC0 hC using fun l => exists_loadFn_bound hd L β k h l
  set V := volume.real (Metric.closedBall (0 : Vec d) (3 / 8)) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  set D : Fin (2 * d) → ℝ := fun l => 2 ^ (h + 1) * (C l * V + d * (C l * V)) with hD
  have hD0 : ∀ l, 0 ≤ D l := fun l => by
    have := hC0 l
    positivity
  refine ⟨∑ l, D l, Finset.sum_nonneg fun l _ => hD0 l, fun b M hb hbM ν => ?_⟩
  obtain ⟨m, i, l⟩ := ν
  have hM : 0 ≤ M := (norm_nonneg _).trans (hbM 0 (Nat.zero_le _) 0)
  have hbc : Continuous b := hb.continuous
  have hn : IsNear (loadFn L β k b l) := isNear_loadFn hd hbc l
  have hm : ContDiff ℝ h (loadFn L β k b l) := contDiff_loadFn hd hb l
  have h1 := freqSize_pow_mul_abs_fourierCoef_le hd hn hm i m
  have h2 : ∫ ξ, |loadFn L β k b l ξ| ≤ C l * M * V := by
    refine integral_abs_le_of_isNear hn fun ξ => ?_
    have := hC l b M hb hbM 0 (Nat.zero_le _) ξ
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  have h3 : ∀ j, ∫ ξ, |dirDeriv j h (loadFn L β k b l) ξ| ≤ C l * M * V := fun j =>
    integral_abs_le_of_isNear (isNear_dirDeriv hn hm j) fun ξ =>
      (abs_dirDeriv_le j h _ ξ).trans (hC l b M hb hbM h le_rfl ξ)
  have h4 : freqSize m ^ h * |modeCoef L β k b (m, i, l)| ≤ D l * M := by
    refine h1.trans ?_
    have h5 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h3 j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
    refine (mul_le_mul_of_nonneg_left (add_le_add h2 h5) (by positivity)).trans_eq ?_
    rw [hD]
    ring
  have h6 : D l ≤ ∑ l, D l := Finset.single_le_sum (fun l _ => hD0 l) (Finset.mem_univ l)
  rw [le_mul_inv_iff₀ (pow_pos (freqSize_pos _) _), mul_comm]
  exact h4.trans (mul_le_mul_of_nonneg_right h6 hM)

/-- A load field has bounded derivatives up to its order. -/
theorem exists_loadField_bound {h : ℕ} {b : Vec d → BlockVec d} (hb : IsLoadField h b) :
    ∃ M : ℝ, ∀ i ≤ h, ∀ y, ‖iteratedFDeriv ℝ i b y‖ ≤ M := by
  have h1 : ∀ i : ℕ, ∃ M : ℝ, i ≤ h → ∀ y, ‖iteratedFDeriv ℝ i b y‖ ≤ M := by
    intro i
    by_cases hi : i ≤ h
    · obtain ⟨M, hM⟩ := (hb.contDiff.continuous_iteratedFDeriv (by exact_mod_cast hi)
        ).bounded_above_of_compact_support (hb.hasCompactSupport.iteratedFDeriv i)
      exact ⟨M, fun _ => hM⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose M hM using h1
  refine ⟨∑ i ∈ Finset.range (h + 1), |M i|, fun i hi y => (hM i hi y).trans ?_⟩
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |M i|)
    (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega)))

/-- Summability over the modes of functions of the frequency. -/
theorem summable_modes {f : (Fin d → ℤ) → ℝ} (hf : Summable f) (hf0 : ∀ m, 0 ≤ f m) :
    Summable fun ν : ModeIndex d => f ν.1 := by
  refine (summable_prod_of_nonneg fun ν => hf0 ν.1).2 ⟨fun _ => Summable.of_finite, ?_⟩
  simp only [tsum_fintype, Finset.sum_const, nsmul_eq_mul]
  exact hf.mul_left _

theorem summable_abs_modeCoef (hd : 1 ≤ d) {h : ℕ} (hh : d + 1 ≤ h) {b : Vec d → BlockVec d}
    (hb : IsLoadField h b) : Summable fun ν => |modeCoef L β k b ν| := by
  obtain ⟨C, -, hC⟩ := exists_modeCoef_bound hd L β k h
  obtain ⟨M, hM⟩ := exists_loadField_bound hb
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (hC b M hb.contDiff hM) ?_
  exact (summable_modes (summable_freqSize hd hh)
    fun m => inv_nonneg.2 (pow_nonneg (freqSize_pos m).le _)).mul_left _

/-- **The expansion** of the load times the bump in the modes. -/
theorem hasSum_mode_expansion (hd : 1 ≤ d) (hL : L.PosDef) {h : ℕ} (hh : d + 1 ≤ h)
    {e : Fin (2 * d) → BlockVec d} (hβ : ∀ v, ∑ l, β v l • e l = v)
    {b : Vec d → BlockVec d} (hb : IsLoadField h b) (y : Vec d) :
    HasSum (fun ν : ModeIndex d =>
        modeCoef L β k b ν • (patchMode loadPlateau L k ν.1 ν.2.1 y • e ν.2.2))
      (loadBump (patchCoord L k y) • b y) := by
  set ξ := patchCoord L k y with hξ
  have hbc : Continuous b := hb.contDiff.continuous
  have hmode : ∀ ν : ModeIndex d,
      patchMode loadPlateau L k ν.1 ν.2.1 y = loadPlateau ξ * trig ν.2.1 ν.1 ξ := fun _ => rfl
  have hsum := summable_abs_modeCoef (L := L) (β := β) (k := k) hd hh hb
  have hF : Summable fun ν : ModeIndex d =>
      modeCoef L β k b ν • (patchMode loadPlateau L k ν.1 ν.2.1 y • e ν.2.2) := by
    refine Summable.of_norm_bounded (hsum.mul_right (∑ l, ‖e l‖)) fun ν => ?_
    rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs, hmode, abs_mul,
      abs_of_nonneg (loadPlateau_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h1 : loadPlateau ξ * |trig ν.2.1 ν.1 ξ| ≤ 1 :=
      (mul_le_mul (loadPlateau_le_one _) (abs_trig_le _ _ _) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul 1)
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans
      (Finset.single_le_sum (f := fun l => ‖e l‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ ν.2.2))
  have hfib : ∀ l : Fin (2 * d), HasSum
      (fun p : (Fin d → ℤ) × Bool =>
        modeCoef L β k b (p.1, p.2, l) * (loadPlateau ξ * trig p.2 p.1 ξ))
      (loadFn L β k b l ξ) := by
    intro l
    have hn : IsNear (loadFn L β k b l) := isNear_loadFn hd hbc l
    have hzero : loadPlateau ξ = 0 → loadFn L β k b l ξ = 0 := by
      intro h0
      have : loadBump ξ = 0 := by
        rw [← loadPlateau_mul_loadBump hd, h0, zero_mul]
      rw [loadFn, this, zero_mul]
    by_cases hζ : loadPlateau ξ = 0
    · simp only [hζ, zero_mul, mul_zero, hzero hζ]
      exact hasSum_zero
    have hξ1 : ∀ i, |ξ i| ≤ 1 := by
      intro i
      have h1 := (sq_norm_le_vecNormSq ξ).trans (vecNormSq_lt_of_loadPlateau_ne_zero hζ).le
      have h2 : ‖ξ‖ ≤ 1 := by nlinarith [norm_nonneg ξ]
      exact (norm_le_pi_norm ξ i).trans h2
    have hs : ∀ i, Summable fun m => |fourierCoef (loadFn L β k b l) i m| := by
      intro i
      exact hsum.comp_injective (i := fun m : Fin d → ℤ => ((m, i, l) : ModeIndex d))
        fun _ _ h => (Prod.ext_iff.1 h).1
    have h1 := hasSum_fourier hn hs hξ1
    have h2 : Summable fun p : (Fin d → ℤ) × Bool =>
        modeCoef L β k b (p.1, p.2, l) * trig p.2 p.1 ξ := by
      refine Summable.of_norm_bounded (hsum.comp_injective
        (i := fun p : (Fin d → ℤ) × Bool => ((p.1, p.2, l) : ModeIndex d)) ?_) fun p => ?_
      · intro p q hpq
        simp only [Prod.mk.injEq] at hpq
        exact Prod.ext hpq.1 hpq.2.1
      · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_trig_le _ _ _)
    have h3 : HasSum (fun p : (Fin d → ℤ) × Bool =>
        modeCoef L β k b (p.1, p.2, l) * trig p.2 p.1 ξ) (loadFn L β k b l ξ) := by
      have h4 := h2.hasSum.prod_fiberwise fun m => hasSum_fintype _
      have h5 := h4.unique (h1.congr_fun fun m => by rw [Fintype.sum_bool]; rfl)
      rw [← h5]
      exact h2.hasSum
    have h6 : loadPlateau ξ * loadFn L β k b l ξ = loadFn L β k b l ξ := by
      rw [loadFn, ← mul_assoc, loadPlateau_mul_loadBump hd]
    rw [← h6]
    exact (h3.mul_left (loadPlateau ξ)).congr_fun fun p => by ring
  set σ : Fin (2 * d) × ((Fin d → ℤ) × Bool) ≃ ModeIndex d :=
    (Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _) with hσ
  have h1 := (σ.hasSum_iff (f := fun ν : ModeIndex d =>
    modeCoef L β k b ν • (patchMode loadPlateau L k ν.1 ν.2.1 y • e ν.2.2))).2 hF.hasSum
  have h2 : ∀ l : Fin (2 * d), HasSum (fun p : (Fin d → ℤ) × Bool =>
      ((fun ν : ModeIndex d => modeCoef L β k b ν •
        (patchMode loadPlateau L k ν.1 ν.2.1 y • e ν.2.2)) ∘ σ) (l, p))
      (loadFn L β k b l ξ • e l) := by
    intro l
    refine ((hfib l).smul_const (e l)).congr_fun fun p => ?_
    simp only [Function.comp_apply, hσ, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
      Equiv.prodAssoc_apply, hmode, smul_smul]
  have h3 := (h1.prod_fiberwise h2).unique (hasSum_fintype _)
  have h4 : ∑ l, loadFn L β k b l ξ • e l = loadBump ξ • b y := by
    simp only [loadFn, mul_smul, ← Finset.smul_sum]
    rw [hξ, add_mulVec_patchCoord hL, hβ]
  rw [← h4, ← h3]
  exact hF.hasSum

/-! ## The family -/

/-- `𝖸_k(b)`: the series of the given corrections of the modes, with the coefficients of the load
on the patch `k`. -/
noncomputable def seriesFamily (L : Mat d) (β : BlockVec d →L[ℝ] (Fin (2 * d) → ℝ))
    (y : (Fin d → ℤ) → ModeIndex d → Sample d S → Contact d n → ℝ)
    (j : (Fin d → ℤ) → ModeIndex d → Sample d S → (Fin d → ℤ) → Terminal d n → ℝ) :
    LoadFamily d n S where
  volt k b x c := ∑' ν, modeCoef L β k b ν * y k ν x c
  current k b x z a := ∑' ν, modeCoef L β k b ν * j k ν x z a
  bump k v := loadBump (patchCoord L k v)

variable {y : (Fin d → ℤ) → ModeIndex d → Sample d S → Contact d n → ℝ}
  {j : (Fin d → ℤ) → ModeIndex d → Sample d S → (Fin d → ℤ) → Terminal d n → ℝ}

private theorem summable_coef_mul {c f : ModeIndex d → ℝ} (hc : Summable fun ν => |c ν|) {M : ℝ}
    (hf : ∀ ν, |f ν| ≤ M) : Summable fun ν => c ν * f ν := by
  refine Summable.of_norm_bounded (hc.mul_right M) fun ν => ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hf ν) (abs_nonneg _)

variable (hbd : ∀ k x, ∃ M : ℝ, ∀ ν, (∀ y', |y k ν x y'| ≤ M) ∧ ∀ z a, |j k ν x z a| ≤ M)
include hbd

theorem hasSum_volt (hd : 1 ≤ d) {h : ℕ} (hh : d + 1 ≤ h) {b : Vec d → BlockVec d}
    (hb : IsLoadField h b) (x : Sample d S) (c : Contact d n) :
    HasSum (fun ν => modeCoef L β k b ν * y k ν x c) ((seriesFamily L β y j).volt k b x c) := by
  obtain ⟨M, hM⟩ := hbd k x
  exact (summable_coef_mul (summable_abs_modeCoef hd hh hb) fun ν => (hM ν).1 c).hasSum

theorem hasSum_current (hd : 1 ≤ d) {h : ℕ} (hh : d + 1 ≤ h) {b : Vec d → BlockVec d}
    (hb : IsLoadField h b) (x : Sample d S) (z : Fin d → ℤ) (a : Terminal d n) :
    HasSum (fun ν => modeCoef L β k b ν * j k ν x z a)
      ((seriesFamily L β y j).current k b x z a) := by
  obtain ⟨M, hM⟩ := hbd k x
  exact (summable_coef_mul (summable_abs_modeCoef hd hh hb) fun ν => (hM ν).2 z a).hasSum

omit hbd in
/-- The cells at a terminal. -/
private theorem glueSum_eq_sum (g : (Fin d → ℤ) → Terminal d n → ℝ) (c : Contact d n) :
    glueSum g c = ∑ z ∈ insert c.1 (Finset.univ.image fun i : Fin d => c.1 + Pi.single i 1),
      ∑ a, if glue z a = c then g z a else 0 := by
  refine tsum_eq_sum fun z hz => Finset.sum_eq_zero fun a _ => ite_eq_right_iff.2 fun h => ?_
  refine absurd ?_ hz
  have h1 := congrArg Prod.fst h
  unfold glue at h1
  dsimp only at h1
  split_ifs at h1 with ha
  · rw [h1]
    exact Finset.mem_insert_self _ _
  · refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨a.dir, Finset.mem_univ _, ?_⟩)
    rw [← h1, sub_add_cancel]

theorem isCorrection_series (hd : 1 ≤ d) {h : ℕ} (hh : d + 1 ≤ h) {Γ : ℝ}
    (hc : ∀ k ν x, IsCorrection (patchCells L Γ k) (y k ν x) (j k ν x))
    {b : Vec d → BlockVec d} (hb : IsLoadField h b) (x : Sample d S) (k : Fin d → ℤ) :
    IsCorrection (patchCells L Γ k) ((seriesFamily L β y j).volt k b x)
      ((seriesFamily L β y j).current k b x) := by
  have hj : ∀ z a, HasSum (fun ν => modeCoef L β k b ν * j k ν x z a)
      ((seriesFamily L β y j).current k b x z a) := hasSum_current hbd hd hh hb x
  refine ⟨⟨fun z => ?_, fun c => ?_⟩, fun z hz => ?_, fun z hz => ?_⟩
  · have h1 := hasSum_sum (s := Finset.univ) fun a _ => hj z a
    have h2 : ∀ ν, ∑ a, modeCoef L β k b ν * j k ν x z a = 0 := by
      intro ν
      rw [← Finset.mul_sum, (hc k ν x).isCurrentField.1 z, mul_zero]
    simp only [h2] at h1
    exact h1.unique hasSum_zero
  · rw [glueSum_eq_sum]
    have h1 : HasSum (fun ν => ∑ z ∈ insert c.1 (Finset.univ.image fun i : Fin d =>
          c.1 + Pi.single i 1),
          ∑ a, if glue z a = c then modeCoef L β k b ν * j k ν x z a else 0)
        (∑ z ∈ insert c.1 (Finset.univ.image fun i : Fin d => c.1 + Pi.single i 1),
          ∑ a, if glue z a = c then (seriesFamily L β y j).current k b x z a else 0) := by
      refine hasSum_sum fun z _ => hasSum_sum fun a _ => ?_
      split_ifs
      · exact hj z a
      · exact hasSum_zero
    have h2 : ∀ ν, (∑ z ∈ insert c.1 (Finset.univ.image fun i : Fin d => c.1 + Pi.single i 1),
        ∑ a, if glue z a = c then modeCoef L β k b ν * j k ν x z a else 0) = 0 := by
      intro ν
      have h3 := (hc k ν x).isCurrentField.2 c
      rw [glueSum_eq_sum] at h3
      have h4 : ∀ z a, (if glue z a = c then modeCoef L β k b ν * j k ν x z a else 0) =
          modeCoef L β k b ν * if glue z a = c then j k ν x z a else 0 := by
        intro z a
        rw [mul_ite, mul_zero]
      simp only [h4, ← Finset.mul_sum]
      rw [h3, mul_zero]
    simp only [h2] at h1
    exact h1.unique hasSum_zero
  · funext a
    have h1 : ∀ ν, modeCoef L β k b ν * j k ν x z a = 0 := by
      intro ν
      rw [(hc k ν x).current_eq_zero z hz, Pi.zero_apply, mul_zero]
    have h2 := hj z a
    simp only [h1] at h2
    exact h2.unique hasSum_zero
  · funext a
    have h1 : ∀ ν, modeCoef L β k b ν * y k ν x (glue z a) = 0 := by
      intro ν
      have h3 := congrFun ((hc k ν x).volt_eq_zero z hz) a
      rw [cellVolt] at h3
      rw [h3, Pi.zero_apply, mul_zero]
    have h2 := hasSum_volt (j := j) (L := L) (β := β) (k := k) hbd hd hh hb x (glue z a)
    simp only [h1] at h2
    exact h2.unique hasSum_zero

omit hbd in
private theorem modeCoef_eq_zero_of_disjoint (hd : 1 ≤ d) (hL : L.PosDef)
    {b : Vec d → BlockVec d} (hdis : Disjoint (patch L k) (tsupport b)) (ν : ModeIndex d) :
    modeCoef L β k b ν = 0 := by
  have h : loadFn L β k b ν.2.2 = fun _ => 0 := by
    funext ξ
    by_cases h0 : loadBump ξ = 0
    · rw [loadFn, h0, zero_mul]
    have h1 : patchCenter L k + L *ᵥ ξ ∈ patch L k := by
      refine ⟨(2 : ℝ)⁻¹ • ξ, ?_, ?_⟩
      · have h2 := vecNormSq_le_of_loadBump_ne_zero hd h0
        have e : vecNormSq ((2 : ℝ)⁻¹ • ξ) = (2 : ℝ)⁻¹ ^ 2 * vecNormSq ξ := by
          rw [← norm_toLp_sq, ← norm_toLp_sq, WithLp.toLp_smul, norm_smul, mul_pow,
            Real.norm_eq_abs, sq_abs]
        rw [e]
        linarith
      · rw [smul_mulVec, mulVec_smul, smul_smul, mul_inv_cancel₀ (two_ne_zero' ℝ), one_smul]
    have h3 : b (patchCenter L k + L *ᵥ ξ) = 0 :=
      image_eq_zero_of_notMem_tsupport (Set.disjoint_left.1 hdis h1)
    rw [loadFn, h3, map_zero, Pi.zero_apply, mul_zero]
  have _ := hL
  simp [modeCoef, h, fourierCoef]

omit hbd in
private theorem modeCoef_add_smul (hd : 1 ≤ d) {b b' : Vec d → BlockVec d} (hb : Continuous b)
    (hb' : Continuous b') (t : ℝ) (ν : ModeIndex d) :
    modeCoef L β k (b + t • b') ν = modeCoef L β k b ν + t * modeCoef L β k b' ν := by
  have h : loadFn L β k (b + t • b') ν.2.2 =
      fun ξ => loadFn L β k b ν.2.2 ξ + t * loadFn L β k b' ν.2.2 ξ := by
    funext ξ
    simp only [loadFn, Pi.add_apply, Pi.smul_apply, map_add, map_smul, smul_eq_mul]
    ring
  rw [modeCoef, h]
  exact fourierCoef_add (isNear_loadFn hd hb _) (isNear_loadFn hd hb' _) t _ _

/-- **The family has the properties of C2** that do not involve a price. -/
theorem isLoadFamily_series [MeasurableSpace S] (hd : 1 ≤ d) (hL : L.PosDef) {h : ℕ}
    (hh : d + 1 ≤ h) {Γ : ℝ} (Q : Measure (Sample d S)) (net : S → CellMap d n)
    (hym : ∀ k ν c, Measurable fun x => y k ν x c)
    (hjm : ∀ k ν z a, Measurable fun x => j k ν x z a)
    (hc : ∀ k ν x, IsCorrection (patchCells L Γ k) (y k ν x) (j k ν x))
    (hloc : ∀ k ν (x x' : Sample d S), (∀ z ∈ patchCells L Γ k, net (x z) = net (x' z)) →
      y k ν x = y k ν x' ∧ j k ν x = j k ν x') :
    IsLoadFamily Q net L Γ h (seriesFamily L β y j) where
  contDiff_bump k := (contDiff_loadBump hd).comp
    (mulVecCLM L⁻¹ |>.contDiff.comp (contDiff_id.sub contDiff_const))
  support_bump k := by
    have h1 : tsupport ((seriesFamily L β y j).bump k) ⊆
        {v | vecNormSq (patchCoord L k v) ≤ 9 / 64} :=
      closure_minimal (fun v hv => vecNormSq_le_of_loadBump_ne_zero hd hv)
        (isClosed_le (contDiff_vecNormSq.continuous.comp (continuous_patchCoord L k))
          continuous_const)
    refine h1.trans fun v hv => (mem_ellipsoid_iff hL k v).2 (lt_of_le_of_lt hv (by norm_num))
  nonneg_bump k v := loadBump_nonneg _
  sum_bump v := by
    have h1 := (hasSum_loadBump hd (L⁻¹ *ᵥ v)).tsum_eq
    refine Eq.trans (tsum_congr fun k => ?_) h1
    change loadBump (patchCoord L k v) = _
    rw [patchCoord_eq_sub hL]
  isCorrection := Filter.Eventually.of_forall fun x k b hb =>
    isCorrection_series hbd hd hh hc hb x k
  eq_zero := Filter.Eventually.of_forall fun x k b _ hdis => by
    constructor
    · funext c
      change ∑' ν, modeCoef L β k b ν * y k ν x c = 0
      simp [modeCoef_eq_zero_of_disjoint hd hL hdis]
    · funext z a
      change ∑' ν, modeCoef L β k b ν * j k ν x z a = 0
      simp [modeCoef_eq_zero_of_disjoint hd hL hdis]
  linear := Filter.Eventually.of_forall fun x k b b' t hb hb' => by
    have hbc : Continuous b := hb.contDiff.continuous
    have hbc' : Continuous b' := hb'.contDiff.continuous
    have hsum : IsLoadField h (b + t • b') :=
      ⟨hb.contDiff.add (hb'.contDiff.const_smul t),
        hb.hasCompactSupport.add (hb'.hasCompactSupport.smul_left (f := fun _ => t))⟩
    constructor
    · funext c
      have h1 := hasSum_volt (j := j) (L := L) (β := β) (k := k) hbd hd hh hsum x c
      have h2 := (hasSum_volt (j := j) (L := L) (β := β) (k := k) hbd hd hh hb x c).add
        ((hasSum_volt (j := j) (L := L) (β := β) (k := k) hbd hd hh hb' x c).mul_left t)
      refine h1.unique (h2.congr_fun fun ν => ?_)
      rw [modeCoef_add_smul hd hbc hbc']
      ring
    · funext z a
      have h1 := hasSum_current (y := y) (L := L) (β := β) (k := k) hbd hd hh hsum x z a
      have h2 := (hasSum_current (y := y) (L := L) (β := β) (k := k) hbd hd hh hb x z a).add
        ((hasSum_current (y := y) (L := L) (β := β) (k := k) hbd hd hh hb' x z a).mul_left t)
      refine h1.unique (h2.congr_fun fun ν => ?_)
      rw [modeCoef_add_smul hd hbc hbc']
      ring
  congr_sample k b _ x x' hx := by
    constructor
    · funext c
      exact tsum_congr fun ν => by rw [(hloc k ν x x' hx).1]
    · funext z a
      exact tsum_congr fun ν => by rw [(hloc k ν x x' hx).2]
  measurable_volt k b hb c :=
    measurable_of_tendsto_metrizable' Filter.atTop
      (fun s => Finset.measurable_sum s fun ν _ => (hym k ν c).const_mul _)
      (tendsto_pi_nhds.2 fun x => hasSum_volt (j := j) hbd hd hh hb x c)
  measurable_current k b hb z a :=
    measurable_of_tendsto_metrizable' Filter.atTop
      (fun s => Finset.measurable_sum s fun ν _ => (hjm k ν z a).const_mul _)
      (tendsto_pi_nhds.2 fun x => hasSum_current (y := y) hbd hd hh hb x z a)
  bound k := Filter.Eventually.of_forall fun x => by
    obtain ⟨C, hC0, hC⟩ := exists_modeCoef_bound hd L β k h
    obtain ⟨M₀, hM₀⟩ := hbd k x
    have hw : Summable fun ν : ModeIndex d => (freqSize ν.1 ^ h)⁻¹ :=
      summable_modes (summable_freqSize hd hh)
        fun m => inv_nonneg.2 (pow_nonneg (freqSize_pos m).le _)
    set T := ∑' ν : ModeIndex d, (freqSize ν.1 ^ h)⁻¹ with hT
    refine ⟨C * |M₀| * T, fun b M hb hbM => ?_⟩
    have key : ∀ f : ModeIndex d → ℝ, (∀ ν, |f ν| ≤ M₀) →
        |∑' ν, modeCoef L β k b ν * f ν| ≤ C * |M₀| * T * M := by
      intro f hf
      have hM : 0 ≤ M := (norm_nonneg _).trans (hbM 0 (Nat.zero_le _) 0)
      have h1 : ∀ ν, ‖modeCoef L β k b ν * f ν‖ ≤ C * M * |M₀| * (freqSize ν.1 ^ h)⁻¹ := by
        intro ν
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        have h2 := hC b M hb.contDiff hbM ν
        have h3 := (hf ν).trans (le_abs_self _)
        have h4 : 0 ≤ C * M * (freqSize ν.1 ^ h)⁻¹ :=
          mul_nonneg (mul_nonneg hC0 hM) (inv_nonneg.2 (pow_nonneg (freqSize_pos _).le _))
        refine (mul_le_mul h2 h3 (abs_nonneg _) h4).trans_eq ?_
        ring
      rw [← Real.norm_eq_abs]
      refine (tsum_of_norm_bounded (hw.hasSum.mul_left (C * M * |M₀|)) h1).trans_eq ?_
      rw [← hT]
      ring
    exact ⟨fun c => key _ fun ν => (hM₀ ν).1 c, fun z a => key _ fun ν => (hM₀ ν).2 z a⟩

end HDHC.LoadK6
