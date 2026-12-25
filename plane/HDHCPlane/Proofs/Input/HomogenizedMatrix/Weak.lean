import HDHCPlane.Proofs.Input.CorrectorEnergy.Norms

/-!
# The weak estimate (c) of `p:input` without the square root of `s̄`

Helper of `HomogenizedMatrix.Stmt`. The matrix `𝐪` of a positive definite `s̄` satisfies `I ≤ 𝐪 ≤ Λ
I`, and (c) of `p:input` gives (e:pl.weak0) for `∇φ_e` and the same bound for the error of the flux,
`𝐚 (e + ∇φ_e) - ā e`.
-/

open MeasureTheory Matrix

namespace HDHC.Plane.P5

/-! ## Operator norms -/

theorem opNorm_nonneg (M : Mat 2) : 0 ≤ opNorm M := by
  unfold opNorm
  exact norm_nonneg _

theorem vecLen_mulVec_le (M : Mat 2) (x : Vec 2) :
    √(vecNormSq (matVecMul M x)) ≤ opNorm M * √(vecNormSq x) := by
  have h := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M).le_opNorm (WithLp.toLp 2 x)
  have e : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M (WithLp.toLp 2 x) =
      WithLp.toLp 2 (matVecMul M x) := rfl
  rw [e] at h
  have h2 : ∀ v : Vec 2, √(vecNormSq v) = ‖WithLp.toLp 2 v‖ := fun v => by
    rw [← norm_toLp_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [h2, h2]
  exact h

theorem abs_vecDot_le_sqrt (x y : Vec 2) :
    |vecDot x y| ≤ √(vecNormSq x) * √(vecNormSq y) := by
  rw [← Real.sqrt_mul (vecNormSq_nonneg _)]
  exact Real.abs_le_sqrt (vecDot_sq_le x y)

theorem vecDot_mulVec_le (M : Mat 2) (x : Vec 2) :
    vecDot x (matVecMul M x) ≤ opNorm M * vecNormSq x := by
  refine (le_abs_self _).trans ((abs_vecDot_le_sqrt _ _).trans ?_)
  refine (mul_le_mul_of_nonneg_left (vecLen_mulVec_le M x) (Real.sqrt_nonneg _)).trans
    (le_of_eq ?_)
  rw [mul_left_comm, Real.mul_self_sqrt (vecNormSq_nonneg _)]

theorem vecDot_matVecMul_transpose (M : Mat 2) (x y : Vec 2) :
    vecDot x (matVecMul M y) = vecDot (matVecMul Mᵀ x) y := by
  rw [vecDot_eq_dotProduct, vecDot_eq_dotProduct, matVecMul_eq_mulVec, matVecMul_eq_mulVec,
    mulVec_transpose, dotProduct_mulVec]

/-! ## The matrix `𝐪` -/

theorem isShape_shape {s : Mat 2} (hs : s.PosDef) : ∃ Λ : ℝ, 1 ≤ Λ ∧ IsShape (shape s) Λ := by
  refine ⟨max 1 (opNorm (shape s)), le_max_left _ _, ?_, fun x => ?_, fun x => ?_⟩
  · rw [shape, transpose_smul, psdSqrt_transpose]
  · set S := psdSqrt s with hS
    set R := psdSqrt S with hR
    have hRR : R * R = S := psdSqrt_mul_self (psdSqrt_posSemidef s)
    have hRT : Rᵀ = R := psdSqrt_transpose S
    have hST : Sᵀ = S := psdSqrt_transpose s
    have hSu : IsUnit S.det := P1.isUnit_det_psdSqrt hs
    have hRu : IsUnit R.det := by
      have h : S.det = R.det * R.det := by rw [← hRR, det_mul]
      rw [h] at hSu
      exact isUnit_of_mul_isUnit_left hSu
    set c : ℝ := √(opNorm s⁻¹) with hc
    have hc0 : 0 ≤ c := Real.sqrt_nonneg _
    have hx0 : 0 ≤ vecNormSq x := vecNormSq_nonneg _
    have e1 : vecDot x (matVecMul (shape s) x) = c * vecDot x (matVecMul S x) := by
      simp only [shape, vecDot_eq_dotProduct, matVecMul_eq_mulVec, smul_mulVec,
        dotProduct_smul, smul_eq_mul, hS, hc]
    -- the two halves of the Cauchy-Schwarz inequality
    have h1 : vecNormSq (matVecMul R x) = vecDot x (matVecMul S x) := by
      rw [vecNormSq, ← hRR, show matVecMul (R * R) x = matVecMul R (matVecMul R x) by
        simp only [matVecMul_eq_mulVec, mulVec_mulVec], vecDot_matVecMul_transpose R x, hRT]
    have h2 : vecNormSq (matVecMul R⁻¹ x) = vecDot x (matVecMul S⁻¹ x) := by
      have hT : (R⁻¹)ᵀ = R⁻¹ := by rw [transpose_nonsing_inv, hRT]
      have hSS : R⁻¹ * R⁻¹ = S⁻¹ := by rw [← Matrix.mul_inv_rev, hRR]
      rw [vecNormSq, ← hSS, show matVecMul (R⁻¹ * R⁻¹) x = matVecMul R⁻¹ (matVecMul R⁻¹ x) by
        simp only [matVecMul_eq_mulVec, mulVec_mulVec], vecDot_matVecMul_transpose R⁻¹ x, hT]
    have h3 : vecDot (matVecMul R x) (matVecMul R⁻¹ x) = vecNormSq x := by
      have hT : (R⁻¹)ᵀ = R⁻¹ := by rw [transpose_nonsing_inv, hRT]
      rw [vecDot_matVecMul_transpose R⁻¹, hT,
        show matVecMul R⁻¹ (matVecMul R x) = x by
          simp only [matVecMul_eq_mulVec, mulVec_mulVec, nonsing_inv_mul _ hRu, one_mulVec]]
      rfl
    have h4 : vecDot x (matVecMul S⁻¹ x) ≤ c * vecNormSq x := by
      have hT : (S⁻¹)ᵀ = S⁻¹ := by rw [transpose_nonsing_inv, hST]
      have hSS : S⁻¹ * S⁻¹ = s⁻¹ := by
        rw [← Matrix.mul_inv_rev, hS, psdSqrt_mul_self hs.posSemidef]
      have h5 : vecNormSq (matVecMul S⁻¹ x) = vecDot x (matVecMul s⁻¹ x) := by
        rw [vecNormSq, ← hSS, show matVecMul (S⁻¹ * S⁻¹) x =
          matVecMul S⁻¹ (matVecMul S⁻¹ x) by simp only [matVecMul_eq_mulVec, mulVec_mulVec],
          vecDot_matVecMul_transpose S⁻¹ x, hT]
      refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (mul_nonneg hc0 hx0))
      refine (vecDot_sq_le _ _).trans ?_
      rw [h5, mul_pow, hc, Real.sq_sqrt (opNorm_nonneg _), sq (vecNormSq x),
        mul_left_comm (opNorm s⁻¹)]
      exact mul_le_mul_of_nonneg_left (vecDot_mulVec_le _ _) hx0
    have h6 := vecDot_sq_le (matVecMul R x) (matVecMul R⁻¹ x)
    rw [h3, h1, h2] at h6
    have h7 : 0 ≤ vecDot x (matVecMul S x) := h1 ▸ vecNormSq_nonneg _
    have h8 := h6.trans (mul_le_mul_of_nonneg_left h4 h7)
    rw [e1]
    rcases hx0.eq_or_lt with h0 | h0
    · rw [← h0]
      exact mul_nonneg hc0 h7
    · refine le_of_mul_le_mul_right ?_ h0
      rw [← sq]
      refine h8.trans (le_of_eq ?_)
      ring
  · exact (vecDot_mulVec_le _ _).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (vecNormSq_nonneg _))

/-! ## The weak estimate -/

private theorem memLp_matVecMul (M : Mat 2) {μ : Measure (Vec 2)} {F : Vec 2 → Vec 2}
    (hF : MemLp F 2 μ) : MemLp (fun x => matVecMul M (F x)) 2 μ := by
  refine MemLp.of_eval fun i => ?_
  have e : (fun x => matVecMul M (F x) i) = fun x => M i 0 * F x 0 + M i 1 * F x 1 := by
    funext x
    rw [matVecMul_eq_mulVec]
    simp only [mulVec, dotProduct, Fin.sum_univ_two]
  rw [e]
  exact ((hF.eval 0).const_mul _).add ((hF.eval 1).const_mul _)

private theorem integrable_mul_vecDot {μ : Measure (Vec 2)} {ψ : Vec 2 → ℝ} (hψ : MemLp ψ 2 μ)
    (η : Vec 2) {F : Vec 2 → Vec 2} (hF : MemLp F 2 μ) :
    Integrable (fun x => ψ x * vecDot η (F x)) μ := by
  have h : MemLp (fun x => vecDot η (F x)) 2 μ := by
    have e : (fun x => vecDot η (F x)) = fun x => η 0 * F x 0 + η 1 * F x 1 := by
      funext x
      simp only [vecDot, Fin.sum_univ_two]
    rw [e]
    exact ((hF.eval 0).const_mul _).add ((hF.eval 1).const_mul _)
  exact hψ.integrable_mul h

/-- (c) of `p:input` for `∇φ_e` and for `𝐚 (e + ∇φ_e) - ā e`. The constant depends on `ā` and on
the constant of (c). -/
theorem exists_weak_bound {κ C X : ℝ} {abar : Mat 2} {φ : Potential} {a : CoeffSpace 2}
    (hs : (symmPart abar).PosDef) (h : IsCorrector κ C abar X φ a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (e : Vec 2) (r : ℝ), X ≤ r →
      ∀ (ψ : H10Function (ellipse (shape (symmPart abar)) 0 r)) (η : Vec 2),
        |∫ x in ellipse (shape (symmPart abar)) 0 r, ψ.toFun x * vecDot η (φ.gradAt e x)| ≤
            K * vecLen e * (X / r) ^ κ * r * vecLen η *
              (intNorm (ellipse (shape (symmPart abar)) 0 r) ψ.toFun +
                r * intNormVec (ellipse (shape (symmPart abar)) 0 r) ψ.grad) ∧
          |∫ x in ellipse (shape (symmPart abar)) 0 r, ψ.toFun x *
              vecDot η (matVecMul (a.field x) (e + φ.gradAt e x) - matVecMul abar e)| ≤
            K * vecLen e * (X / r) ^ κ * r * vecLen η *
              (intNorm (ellipse (shape (symmPart abar)) 0 r) ψ.toFun +
                r * intNormVec (ellipse (shape (symmPart abar)) 0 r) ψ.grad) := by
  set s : Mat 2 := symmPart abar with hsdef
  set k : Mat 2 := skewPart abar with hkdef
  set S : Mat 2 := psdSqrt s with hS
  have hSu : IsUnit S.det := P1.isUnit_det_psdSqrt hs
  have hST : Sᵀ = S := psdSqrt_transpose s
  obtain ⟨Λ, hΛ, hq⟩ := isShape_shape hs
  set σ : ℝ := opNorm S⁻¹ + opNorm S + opNorm S⁻¹ * opNorm kᵀ with hσ
  have hσ0 : 0 ≤ σ := by
    have h1 := opNorm_nonneg S⁻¹
    have h2 := opNorm_nonneg S
    have h3 := opNorm_nonneg kᵀ
    positivity
  set K : ℝ := |C| * √(opNorm s) * (3 * Λ) * σ with hK
  have hK0 : 0 ≤ K := by
    have : 0 ≤ Λ := zero_le_one.trans hΛ
    positivity
  refine ⟨K, hK0, fun e r hr => ?_⟩
  have hr0 : 0 < r := (one_pos.trans_le h.one_le).trans_le hr
  set E : Set (Vec 2) := ellipse (shape s) 0 r with hE
  intro ψ η
  obtain ⟨hdom, hbd⟩ := ellipse_isDomain hq r
  have : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.2 hbd.measure_lt_top.ne
  set N : ℝ := intNorm E ψ.toFun + r * intNormVec E ψ.grad with hN
  have hN0 : 0 ≤ N := add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hr0.le (Real.sqrt_nonneg _))
  have hξ : 0 ≤ (X / r) ^ κ :=
    Real.rpow_nonneg (div_nonneg (zero_le_one.trans h.one_le) hr0.le) _
  set g : Vec 2 → Vec 2 := fun x => e + φ.gradAt e x with hg
  have hgm : MemLp g 2 (volume.restrict E) := (memLp_potential hdom hbd h.isH1Loc e).2
  have hgrad : MemLp (φ.gradAt e) 2 (volume.restrict E) := by
    have h1 := hgm.sub (memLp_const e)
    refine h1.ae_eq (Filter.Eventually.of_forall fun x => ?_)
    simp [hg]
  have hflux : MemLp (fun x => matVecMul (a.field x) (g x)) 2 (volume.restrict E) := by
    have hsub : E ⊆ (square (3 * Λ * r)).toSet := by
      refine ellipse_subset_square hq (zero_le_one.trans hΛ) hr0.le ?_
      have : 0 < Λ * r := mul_pos (one_pos.trans_le hΛ) hr0
      linarith
    have h0 : 0 < 3 * Λ * r := by
      have : 0 < Λ := one_pos.trans_le hΛ
      positivity
    exact (P3.energy_of_subset_cube a (square (3 * Λ * r)) h0 hdom.1.measurableSet hsub hgm).1
  set err : Vec 2 → Vec 2 := fun x =>
    matVecMul (a.field x - k) (g x) - matVecMul s e with herr
  have herrm : MemLp err 2 (volume.restrict E) := by
    have h1 := (hflux.sub (memLp_matVecMul k hgm)).sub (memLp_const (matVecMul s e))
    refine h1.ae_eq (Filter.Eventually.of_forall fun x => ?_)
    simp only [herr, Pi.sub_apply, matVecMul_eq_mulVec, sub_mulVec]
  -- the common right side of (c)
  set R : Vec 2 → ℝ := fun v =>
    C * √(vecDot e (matVecMul s e)) * (X / r) ^ κ * √(volume E).toReal * vecLen v * N with hR
  have hc : ∀ v : Vec 2,
      |∫ x in E, ψ.toFun x * vecDot v (matVecMul S (φ.gradAt e x))| ≤ R v ∧
        |∫ x in E, ψ.toFun x * vecDot v (matVecMul S⁻¹ (err x))| ≤ R v := by
    intro v
    have h1 := h.weak r hr ψ v e
    exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans h1,
      (le_add_of_nonneg_left (abs_nonneg _)).trans h1⟩
  have hsqrt : √(vecDot e (matVecMul s e)) ≤ √(opNorm s) * vecLen e := by
    rw [vecLen, ← Real.sqrt_mul (opNorm_nonneg _)]
    exact Real.sqrt_le_sqrt (vecDot_mulVec_le _ _)
  have hvol : √(volume E).toReal ≤ 3 * Λ * r := by
    have h0 : 0 ≤ 3 * Λ * r := by
      have : 0 ≤ Λ := zero_le_one.trans hΛ
      positivity
    exact (Real.sqrt_le_left h0).2 (volume_ellipse_le hq hΛ hr0)
  set W : ℝ := |C| * (√(opNorm s) * vecLen e) * (X / r) ^ κ * (3 * Λ * r) with hW
  have hW0 : 0 ≤ W := by
    have : 0 ≤ Λ := zero_le_one.trans hΛ
    have := vecLen_nonneg e
    positivity
  have hRle : ∀ v : Vec 2, R v ≤ W * vecLen v * N := by
    intro v
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (vecLen_nonneg _)) hN0
    refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ hξ) hvol (Real.sqrt_nonneg _) ?_
    · exact mul_le_mul (le_abs_self _) hsqrt (Real.sqrt_nonneg _) (abs_nonneg _)
    · have := vecLen_nonneg e
      positivity
  have hfin : ∀ t : ℝ, t ≤ σ * vecLen η → W * t * N ≤
      K * vecLen e * (X / r) ^ κ * r * vecLen η * N := by
    intro t ht
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hW0) hN0).trans
      (le_of_eq ?_)
    rw [hW, hK]
    ring
  have hmul : ∀ (M : Mat 2) (v : Vec 2), vecLen (matVecMul M v) ≤ opNorm M * vecLen v :=
    vecLen_mulVec_le
  -- `(S⁻¹ v) · S w = v · w` and `(S v) · S⁻¹ w = v · w`
  have h1 : ∀ v w : Vec 2, vecDot (matVecMul S⁻¹ v) (matVecMul S w) = vecDot v w := by
    intro v w
    rw [vecDot_matVecMul_transpose S, hST]
    congr 1
    simp only [matVecMul_eq_mulVec, mulVec_mulVec, mul_nonsing_inv _ hSu, one_mulVec]
  have h2 : ∀ v w : Vec 2, vecDot (matVecMul S v) (matVecMul S⁻¹ w) = vecDot v w := by
    intro v w
    have hT : (S⁻¹)ᵀ = S⁻¹ := by rw [transpose_nonsing_inv, hST]
    rw [vecDot_matVecMul_transpose S⁻¹, hT]
    congr 1
    simp only [matVecMul_eq_mulVec, mulVec_mulVec, nonsing_inv_mul _ hSu, one_mulVec]
  have hgradbound : ∀ v : Vec 2, |∫ x in E, ψ.toFun x * vecDot v (φ.gradAt e x)| ≤
      R (matVecMul S⁻¹ v) := by
    intro v
    have h3 := (hc (matVecMul S⁻¹ v)).1
    simp only [h1] at h3
    exact h3
  have hopS : ∀ v : Vec 2, vecLen v ≤ opNorm kᵀ * vecLen η →
      opNorm S⁻¹ * vecLen v ≤ opNorm S⁻¹ * opNorm kᵀ * vecLen η := fun v hv => by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hv (opNorm_nonneg _)
  have hn := vecLen_nonneg η
  have hsum1 : 0 ≤ opNorm S * vecLen η := mul_nonneg (opNorm_nonneg _) hn
  have hsum2 : 0 ≤ opNorm S⁻¹ * vecLen η := mul_nonneg (opNorm_nonneg _) hn
  have hsum3 : 0 ≤ opNorm S⁻¹ * opNorm kᵀ * vecLen η :=
    mul_nonneg (mul_nonneg (opNorm_nonneg _) (opNorm_nonneg _)) hn
  have hσe : σ * vecLen η = opNorm S⁻¹ * vecLen η + opNorm S * vecLen η +
      opNorm S⁻¹ * opNorm kᵀ * vecLen η := by
    rw [hσ]
    ring
  refine ⟨?_, ?_⟩
  · refine (hgradbound η).trans ((hRle _).trans (hfin _ ?_))
    refine (hmul _ _).trans ?_
    linarith
  · set v1 := matVecMul S η with hv1
    set v2 := matVecMul kᵀ η with hv2
    have hsplit : (fun x => ψ.toFun x *
          vecDot η (matVecMul (a.field x) (g x) - matVecMul abar e)) =
        fun x => ψ.toFun x * vecDot v1 (matVecMul S⁻¹ (err x)) +
          ψ.toFun x * vecDot v2 (φ.gradAt e x) := by
      funext x
      rw [← mul_add, hv1, h2, hv2, ← vecDot_matVecMul_transpose]
      congr 1
      have e1 : matVecMul (a.field x) (g x) - matVecMul abar e =
          err x + matVecMul k (φ.gradAt e x) := by
        have e2 : abar = s + k := by
          ext i j
          simp only [hsdef, hkdef, symmPart, skewPart, Matrix.add_apply]
          ring
        simp only [herr, hg, matVecMul_eq_mulVec]
        conv_lhs => rw [e2]
        simp only [sub_mulVec, add_mulVec, mulVec_add]
        abel
      rw [e1]
      simp only [vecDot, Pi.add_apply, Fin.sum_univ_two]
      ring
    have hi1 : Integrable (fun x => ψ.toFun x * vecDot v1 (matVecMul S⁻¹ (err x)))
        (volume.restrict E) :=
      integrable_mul_vecDot ψ.memL2 _ (memLp_matVecMul _ herrm)
    have hi2 : Integrable (fun x => ψ.toFun x * vecDot v2 (φ.gradAt e x))
        (volume.restrict E) := integrable_mul_vecDot ψ.memL2 _ hgrad
    rw [hsplit, integral_add hi1 hi2]
    refine (abs_add_le _ _).trans ?_
    have h3 := ((hc v1).2).trans (hRle _)
    have h4 := (hgradbound v2).trans (hRle _)
    refine (add_le_add h3 h4).trans ?_
    rw [← add_mul, ← mul_add]
    refine hfin _ ?_
    have h5 : vecLen v1 ≤ opNorm S * vecLen η := hmul _ _
    have h6 : vecLen (matVecMul S⁻¹ v2) ≤ opNorm S⁻¹ * opNorm kᵀ * vecLen η :=
      (hmul _ _).trans (hopS _ (hmul _ _))
    linarith

end HDHC.Plane.P5
