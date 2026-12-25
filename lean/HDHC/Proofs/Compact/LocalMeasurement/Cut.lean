module

public import HDHC.Proofs.Compact.LocalMeasurement.Jet

/-!
# The cutoff in the eigenvectors of `A`

Helper of `LocalMeasurement.Stmt`. If the columns of `O` are eigenvectors of `A` with positive
eigenvalues `a` and the transition widths are `g a_i`, the product cutoff has all derivatives in the
coordinates `w ↦ A w` of order `g^{-k}`.
-/

@[expose] public section

open Matrix
open scoped ContDiff

namespace HDHC.K11

variable {d : ℕ}

/-! ## Derivatives of a function after a linear change of variables -/

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E']

theorem fderiv_comp_add_clm {η : Vec d → ℝ} (hη : ContDiff ℝ ∞ η) (T : E →L[ℝ] Vec d)
    (y : Vec d) (p e : E) :
    fderiv ℝ (fun p => η (y + T p)) p e = fderiv ℝ η (y + T p) (T e) := by
  have h : HasFDerivAt (fun p => η (y + T p)) ((fderiv ℝ η (y + T p)).comp T) p :=
    (hη.differentiable (by simp) _).hasFDerivAt.comp p (T.hasFDerivAt.const_add y)
  rw [h.fderiv, ContinuousLinearMap.comp_apply]

theorem norm_iteratedFDeriv_fderiv_apply_le {F : E → ℝ} (hF : ContDiff ℝ ∞ F) (ι : E' →L[ℝ] E)
    (hι : ‖ι‖ ≤ 1) {e : E} (he : ‖e‖ ≤ 1) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun w => fderiv ℝ F (ι w) e) 0‖ ≤
      ‖iteratedFDeriv ℝ (m + 1) F 0‖ := by
  have hdF : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (m := ∞) (by exact_mod_cast le_top)
  have hc : ContDiff ℝ ∞ fun w => fderiv ℝ F (ι w) := hdF.comp ι.contDiff
  have h1 := norm_iteratedFDeriv_clm_apply_const (c := e) (x := (0 : E'))
    (f := fun w => fderiv ℝ F (ι w)) (N := ∞) (n := m) hc.contDiffAt (by exact_mod_cast le_top)
  refine h1.trans ((mul_le_of_le_one_left (norm_nonneg _) he).trans ?_)
  refine (norm_iteratedFDeriv_comp_clm_le hdF ι m 0).trans ?_
  rw [map_zero, norm_iteratedFDeriv_fderiv]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hι)

/-! ## Eigenvectors -/

theorem abs_orthogonal_mulVec_le {A O : Mat d} {a : Fin d → ℝ} (h : IsEigenbasis A O a)
    (ha : ∀ i, 0 ≤ a i) (hA : IsUnit A.det) (u : Vec d) (i : Fin d) :
    |(Oᵀ *ᵥ u) i| ≤ a i * elen (A⁻¹ *ᵥ u) := by
  have h1 : Oᵀ * A = diagonal a * Oᵀ := by
    conv_lhs => rw [h.2]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.1, Matrix.one_mul]
  have h2 : (Oᵀ *ᵥ u) i = a i * (Oᵀ *ᵥ (A⁻¹ *ᵥ u)) i := by
    conv_lhs => rw [show u = A *ᵥ (A⁻¹ *ᵥ u) by
      rw [mulVec_mulVec, mul_nonsing_inv _ hA, one_mulVec]]
    rw [mulVec_mulVec, h1, ← mulVec_mulVec, mulVec_diagonal]
  have h3 : Oᵀᵀ * Oᵀ = 1 := by
    rw [transpose_transpose]; exact mul_eq_one_comm.1 h.1
  rw [h2, abs_mul, abs_of_nonneg (ha i)]
  refine mul_le_mul_of_nonneg_left ((abs_apply_le_elen _ i).trans_eq ?_) (ha i)
  exact elen_orthogonal_mulVec h3 _

/-! ## The cutoff has the properties that are used -/

/-- For every order `n` there is a constant, depending only on `d` and `n`, with which all these
product cutoffs are cutoffs. -/
theorem exists_isCut (d n : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (A O : Mat d) (a r : Fin d → ℝ) (y₁ : Vec d) (g : ℝ),
      IsEigenbasis A O a → (∀ i, 0 < a i) → IsUnit A.det → 0 < g → (∀ i, 0 ≤ r i) →
      IsCut A (boxCutoff O y₁ r fun i => g * a i) C g n := by
  obtain ⟨B, hB1, hB⟩ := exists_bound_smoothTransition (n + 2)
  have h12 : (1 : ℝ) ≤ 12 * d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set C : ℝ := B ^ (2 * d) * (12 * d) ^ (n + 2) with hC
  have hBd : 1 ≤ B ^ (2 * d) := one_le_pow₀ hB1
  have hC1 : 1 ≤ C := one_le_mul_of_one_le_of_one_le hBd (one_le_pow₀ h12)
  refine ⟨C, hC1, fun A O a r y₁ g hE ha hA hg hr => ?_⟩
  set w : Fin d → ℝ := fun i => g * a i with hw
  have hwpos : ∀ i, 0 < w i := fun i => mul_pos hg (ha i)
  set η := boxCutoff O y₁ r w with hη
  have hsm : ContDiff ℝ ∞ η := contDiff_boxCutoff _ _ _ _
  -- the bound after a linear change of variables
  have key : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (T : X →L[ℝ] Vec d) (τ : ℝ),
      0 ≤ τ → (∀ v, elen (A⁻¹ *ᵥ T v) ≤ τ * ‖v‖) → ∀ (y : Vec d), ∀ k ≤ n + 2, ∀ v : X,
        ‖iteratedFDeriv ℝ k (fun v => η (y + T v)) v‖ ≤ B ^ (2 * d) * (6 * d * (τ / g)) ^ k := by
    intro X _ _ T τ hτ hT y k hk v
    refine norm_iteratedFDeriv_boxCutoff_le hB1 hB hwpos T (div_nonneg hτ hg.le) (fun u i => ?_)
      y hk v
    refine (abs_orthogonal_mulVec_le hE (fun i => (ha i).le) hA (T u) i).trans ?_
    refine (mul_le_mul_of_nonneg_left (hT u) (ha i).le).trans_eq ?_
    simp only [hw]
    field_simp
  have hd0 : (0 : ℝ) ≤ 6 * d := by positivity
  have hCk : ∀ k ≤ n + 2, ∀ x : ℝ, 0 ≤ x →
      B ^ (2 * d) * (6 * d * (2 * x)) ^ k ≤ C * x ^ k := by
    intro k hk x hx
    have h1 : (6 * d * (2 * x)) ^ k = (12 * d) ^ k * x ^ k := by
      rw [← mul_pow]; ring_nf
    rw [h1, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx _)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h12 hk) (by positivity)
  have hzero : ∀ v : Vec d, elen (A⁻¹ *ᵥ v) = 0 → v = 0 := by
    intro v hv
    have h1 := congrArg (A *ᵥ ·) (elen_eq_zero.1 hv)
    simpa only [mulVec_mulVec, mul_nonsing_inv _ hA, one_mulVec, mulVec_zero] using h1
  refine
    { smooth := hsm
      compact := ?_
      nonneg := boxCutoff_nonneg
      le_one := boxCutoff_le_one
      d1 := ?_
      d2 := ?_
      jet_dir := ?_ }
  · -- compact support
    set R : ℝ := ∑ i, (r i + 2 * w i / 3) with hR
    refine HasCompactSupport.intro (isCompact_closedBall y₁ (√d * R)) fun y hy => ?_
    by_contra hne
    apply hy
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hterm : ∀ i, 0 ≤ r i + 2 * w i / 3 := fun i => by
      have := hr i; have := hwpos i; positivity
    have h1 : ∀ i, |(Oᵀ *ᵥ (y - y₁)) i| ≤ R := fun i =>
      (abs_le_of_boxCutoff_ne_zero hwpos hne i).trans
        (Finset.single_le_sum (f := fun i => r i + 2 * w i / 3) (fun j _ => hterm j)
          (Finset.mem_univ i))
    have h3 : Oᵀᵀ * Oᵀ = 1 := by
      rw [transpose_transpose]; exact mul_eq_one_comm.1 hE.1
    refine (norm_le_elen _).trans ?_
    rw [← elen_orthogonal_mulVec h3]
    exact elen_le_of_abs_le (Finset.sum_nonneg fun i _ => hterm i) h1
  · intro y v
    set T : ℝ →L[ℝ] Vec d := (1 : ℝ →L[ℝ] ℝ).smulRight v with hT
    have h1 := key T (elen (A⁻¹ *ᵥ v)) (elen_nonneg _) (fun s => by
      have : T s = s • v := by simp [hT]
      rw [this, mulVec_smul, elen_smul, Real.norm_eq_abs, mul_comm]) y 1 (by lia) 0
    rw [norm_iteratedFDeriv_one] at h1
    have h2 := (fderiv ℝ (fun p => η (y + T p)) 0).le_opNorm 1
    rw [fderiv_comp_add_clm hsm, map_zero, add_zero, norm_one, mul_one, Real.norm_eq_abs] at h2
    have h3 : T 1 = v := by simp [hT]
    rw [h3] at h2
    refine h2.trans (h1.trans ?_)
    rw [pow_one]
    have h4 : 6 * (d : ℝ) ≤ (12 * d) ^ (n + 2) := by
      refine le_trans ?_ (le_self_pow₀ h12 (by lia))
      linarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg d]
    calc B ^ (2 * d) * (6 * d * (elen (A⁻¹ *ᵥ v) / g))
        = (B ^ (2 * d) * (6 * d)) / g * elen (A⁻¹ *ᵥ v) := by ring
      _ ≤ C / g * elen (A⁻¹ *ᵥ v) := by
          refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hg.le) (elen_nonneg _)
          exact mul_le_mul_of_nonneg_left h4 (by positivity)
  · intro y v u
    set α := elen (A⁻¹ *ᵥ v) with hα
    set β := elen (A⁻¹ *ᵥ u) with hβ
    have hα0 : 0 ≤ α := elen_nonneg _
    have hβ0 : 0 ≤ β := elen_nonneg _
    have hdv : ContDiff ℝ ∞ fun y => fderiv ℝ η y v :=
      (hsm.fderiv_right (m := ∞) (by exact_mod_cast le_top)).clm_apply contDiff_const
    have hrhs : 0 ≤ C / g ^ 2 * α * β := by
      have : 0 ≤ C := zero_le_one.trans hC1
      positivity
    rcases eq_or_lt_of_le hα0 with h0 | hαpos
    · have hv : v = 0 := hzero v h0.symm
      simpa only [hv, map_zero, fderiv_const_apply, _root_.zero_apply, abs_zero,
        hv] using hrhs
    rcases eq_or_lt_of_le hβ0 with h0 | hβpos
    · have hu : u = 0 := hzero u h0.symm
      rw [hu, map_zero, abs_zero]
      exact hrhs
    set v' := α⁻¹ • v with hv'
    set u' := β⁻¹ • u with hu'
    set T : ℝ × ℝ →L[ℝ] Vec d :=
      ((1 : ℝ →L[ℝ] ℝ).smulRight v').coprod ((1 : ℝ →L[ℝ] ℝ).smulRight u') with hT
    have hTa : ∀ p : ℝ × ℝ, T p = p.1 • v' + p.2 • u' := fun p => by simp [hT]
    have hunit : ∀ x : Vec d, 0 < elen (A⁻¹ *ᵥ x) →
        elen (A⁻¹ *ᵥ ((elen (A⁻¹ *ᵥ x))⁻¹ • x)) = 1 := fun x hx => by
      rw [mulVec_smul, elen_smul, abs_of_pos (inv_pos.2 hx), inv_mul_cancel₀ hx.ne']
    have hτ : ∀ p : ℝ × ℝ, elen (A⁻¹ *ᵥ T p) ≤ 2 * ‖p‖ := by
      intro p
      rw [hTa, mulVec_add]
      refine (elen_add_le _ _).trans ?_
      rw [mulVec_smul, mulVec_smul (A⁻¹) p.2, elen_smul, elen_smul, hv', hu',
        hunit v hαpos, hunit u hβpos, mul_one, mul_one, two_mul]
      exact add_le_add (norm_fst_le p) (norm_snd_le p)
    have h1 := key T 2 zero_le_two hτ y 2 (by lia) 0
    set F : ℝ × ℝ → ℝ := fun p => η (y + T p) with hF
    have hFs : ContDiff ℝ ∞ F := hsm.comp (contDiff_const.add T.contDiff)
    have h2 := norm_iteratedFDeriv_fderiv_apply_le hFs (ContinuousLinearMap.id ℝ (ℝ × ℝ))
      ContinuousLinearMap.norm_id_le (e := ((1, 0) : ℝ × ℝ)) (by simp [Prod.norm_def]) 1
    simp only [ContinuousLinearMap.id_apply] at h2
    rw [norm_iteratedFDeriv_one] at h2
    have h3 := (fderiv ℝ (fun p => fderiv ℝ F p (1, 0)) 0).le_opNorm ((0, 1) : ℝ × ℝ)
    have h4 : ‖((0, 1) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
    have h5 : (fun p => fderiv ℝ F p (1, 0)) = fun p => (fun y => fderiv ℝ η y v') (y + T p) := by
      funext p
      rw [hF, fderiv_comp_add_clm hsm, hTa (1, 0)]
      simp
    have hdv' : ContDiff ℝ ∞ fun y => fderiv ℝ η y v' :=
      (hsm.fderiv_right (m := ∞) (by exact_mod_cast le_top)).clm_apply contDiff_const
    rw [h4, mul_one, Real.norm_eq_abs] at h3
    have h6 := h3.trans (h2.trans h1)
    rw [h5, fderiv_comp_add_clm hdv', map_zero, add_zero, hTa (0, 1)] at h6
    simp only [zero_smul, one_smul, zero_add] at h6
    have h7 : fderiv ℝ (fun y => fderiv ℝ η y v') y u' =
        α⁻¹ * β⁻¹ * fderiv ℝ (fun y => fderiv ℝ η y v) y u := by
      have h8 : (fun y => fderiv ℝ η y v') = fun y => α⁻¹ • fderiv ℝ η y v := by
        funext z
        rw [hv', map_smul]
      rw [h8, fderiv_fun_const_smul (hdv.differentiable (by simp) y), hu', map_smul,
        _root_.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    rw [h7, abs_mul, abs_of_nonneg (by positivity : 0 ≤ α⁻¹ * β⁻¹)] at h6
    have h9 : B ^ (2 * d) * (6 * d * (2 / g)) ^ 2 ≤ C * (1 / g) ^ 2 := by
      have := hCk 2 (by lia) (1 / g) (by positivity)
      rwa [show 2 * (1 / g) = 2 / g by ring] at this
    have h10 := mul_le_mul_of_nonneg_left (h6.trans h9) (mul_nonneg hα0 hβ0)
    have hα1 : α ≠ 0 := hαpos.ne'
    have hβ1 : β ≠ 0 := hβpos.ne'
    calc |fderiv ℝ (fun y => fderiv ℝ η y v) y u|
        = α * β * (α⁻¹ * β⁻¹ * |fderiv ℝ (fun y => fderiv ℝ η y v) y u|) := by field_simp
      _ ≤ α * β * (C * (1 / g) ^ 2) := h10
      _ = C / g ^ 2 * α * β := by ring
  · intro L ρ hρ hL e he x k hk
    set lam : ℝ := ρ + 1 with hlam
    have hlam0 : 0 < lam := by positivity
    set T : Vec d × ℝ →L[ℝ] Vec d :=
      (mclm L).coprod ((1 : ℝ →L[ℝ] ℝ).smulRight (lam • (A *ᵥ e))) with hT
    have hTa : ∀ p : Vec d × ℝ, T p = L *ᵥ p.1 + p.2 • (lam • (A *ᵥ e)) := fun p => by
      simp [hT, mclm_apply]
    have hτ : ∀ p : Vec d × ℝ, elen (A⁻¹ *ᵥ T p) ≤ (2 * lam) * ‖p‖ := by
      intro p
      rw [hTa, mulVec_add]
      refine (elen_add_le _ _).trans ?_
      have h1 : elen (A⁻¹ *ᵥ (p.2 • (lam • (A *ᵥ e)))) ≤ lam * ‖p‖ := by
        rw [mulVec_smul, mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ hA, one_mulVec, elen_smul,
          elen_smul, abs_of_pos hlam0, ← Real.norm_eq_abs, mul_comm lam]
        refine mul_le_mul (norm_snd_le p) (mul_le_of_le_one_left hlam0.le he)
          (mul_nonneg (elen_nonneg _) hlam0.le) (norm_nonneg _) |>.trans_eq (mul_comm _ _)
      have h2 : elen (A⁻¹ *ᵥ (L *ᵥ p.1)) ≤ lam * ‖p‖ :=
        (hL p.1).trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) (norm_fst_le p)
          (norm_nonneg _) hlam0.le)
      linarith
    set F : Vec d × ℝ → ℝ := fun p => η (x + T p) with hF
    have hFs : ContDiff ℝ ∞ F := hsm.comp (contDiff_const.add T.contDiff)
    have h1 := key T (2 * lam) (by positivity) hτ x (k + 1) (by lia) 0
    have h2 := norm_iteratedFDeriv_fderiv_apply_le hFs (ContinuousLinearMap.inl ℝ (Vec d) ℝ)
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
        simp [Prod.norm_def]) (e := ((0, 1) : Vec d × ℝ)) (by simp [Prod.norm_def]) k
    have h3 : (fun w => fderiv ℝ F (ContinuousLinearMap.inl ℝ (Vec d) ℝ w) (0, 1)) =
        fun w => lam • (fun y => fderiv ℝ η y (A *ᵥ e)) (x + L *ᵥ w) := by
      funext w
      rw [hF, fderiv_comp_add_clm hsm, hTa (0, 1), hTa]
      simp [map_smul]
    have hde : ContDiff ℝ ∞ fun y => fderiv ℝ η y (A *ᵥ e) :=
      (hsm.fderiv_right (m := ∞) (by exact_mod_cast le_top)).clm_apply contDiff_const
    have h4 : iteratedFDeriv ℝ k (fun w => lam • (fun y => fderiv ℝ η y (A *ᵥ e)) (x + L *ᵥ w)) 0 =
        lam • iteratedFDeriv ℝ k (fun w => (fun y => fderiv ℝ η y (A *ᵥ e)) (x + L *ᵥ w)) 0 :=
      iteratedFDeriv_const_smul_apply'
        ((contDiff_coord hde L x).contDiffAt.of_le (by exact_mod_cast le_top))
    rw [h3, h4, norm_smul, Real.norm_of_nonneg hlam0.le] at h2
    have h5 := h2.trans h1
    have h6 : B ^ (2 * d) * (6 * d * (2 * lam / g)) ^ (k + 1) ≤ C * (lam / g) ^ (k + 1) := by
      have := hCk (k + 1) (by lia) (lam / g) (by positivity)
      rwa [show 2 * (lam / g) = 2 * lam / g by ring] at this
    have h7 := h5.trans h6
    change lam * jet L k (fun y => fderiv ℝ η y (A *ᵥ e)) x ≤ _ at h7
    have h8 : C * (lam / g) ^ (k + 1) = lam * (C * lam ^ k / g ^ (k + 1)) := by
      rw [div_pow, pow_succ lam]; ring
    rw [h8] at h7
    exact le_of_mul_le_mul_left h7 hlam0

end HDHC.K11
