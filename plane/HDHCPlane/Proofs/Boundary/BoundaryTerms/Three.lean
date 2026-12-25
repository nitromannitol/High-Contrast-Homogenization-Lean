import HDHCPlane.Proofs.Boundary.BoundaryTerms.Cell
import HDHCPlane.Proofs.Boundary.BoundaryTerms.Tail

/-!
# The term `ℓ_3` on one cell

`|∫_{C_n} (integrand of ℓ_3)| ≤ C Λ^m H_n 𝒳(n)² ⟨Z_v⟩_{C_n}`.
-/

open MeasureTheory Set
open scoped ContDiff

namespace HDHC.Plane.P12

/-- `|s̄ p|² ≤ Λ² |p|²`. -/
theorem vecNormSq_matVecMul_le_of_isHomMatrix' {Λ : ℝ} {s : Mat 2} (h : IsHomMatrix Λ s)
    (e : Vec 2) : vecNormSq (matVecMul s e) ≤ Λ ^ 2 * vecNormSq e := by
  have hΛ : 0 < Λ := one_pos.trans_le h.one_le
  have h01 : s 1 0 = s 0 1 := by
    have := congrFun (congrFun h.isSymm 0) 1
    simpa using this
  have hpos : ∀ x : Vec 2, 0 ≤ vecDot x (matVecMul s x) := fun x =>
    (mul_nonneg (inv_nonneg.2 hΛ.le) (vecNormSq_nonneg x)).trans (h.ge x)
  set z := matVecMul s e with hz
  set A := vecDot z (matVecMul s z) with hA
  set B := vecNormSq z with hB
  set C := vecDot e (matVecMul s e) with hC
  have hB0 : 0 ≤ B := vecNormSq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ A * (t * t) + 2 * B * t + C := by
    intro t
    have := hpos (e + t • z)
    have e1 : vecDot (e + t • z) (matVecMul s (e + t • z)) = A * (t * t) + 2 * B * t + C := by
      simp only [hA, hB, hC, hz, vecNormSq, vecDot, matVecMul, Fin.sum_univ_two, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, h01]
      ring
    linarith [e1]
  have hd := discrim_le_zero hquad
  rw [discrim] at hd
  have hA' : A ≤ Λ * B := h.le z
  have hC' : C ≤ Λ * vecNormSq e := h.le e
  have hC0 : 0 ≤ C := hpos e
  have h1 : B * B ≤ (Λ ^ 2 * vecNormSq e) * B := by
    have h2 : A * C ≤ (Λ * B) * (Λ * vecNormSq e) :=
      mul_le_mul hA' hC' hC0 (mul_nonneg hΛ.le hB0)
    nlinarith
  rcases hB0.eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg (sq_nonneg _) (vecNormSq_nonneg _)
  · exact le_of_mul_le_mul_right h1 h0

/-- The facts on one sample and one cell that do not involve the solution `v`: the constants of
`Growth.Stmt` on `E_r(n)` and the energy of the corrector on the cell. -/
theorem corrector_on_cell {c : Consts} {Λ : ℝ} {sbar : Mat 2} {a : CoeffSpace 2} {φ σ : Potential}
    {X H : (Fin 2 → ℤ) → ℝ} (hs : IsHomSample c Λ sbar a φ σ X H) (hc : c.IsValid)
    (n : Fin 2 → ℤ) {p : Vec 2} (hp : vecLen p = 1) :
    pairNorm a.field (unitCell n).toSet (solPair a.field fun x => φ.gradAt p x + p) ≤
      2 * Λ * X n * (c.C * Λ ^ c.m) := by
  have hq : IsShape (shape sbar) Λ := hs.isHomMatrix.isShape
  have hΛ1 : 1 ≤ Λ := hs.isHomMatrix.one_le
  have hΛ : 0 ≤ Λ := zero_le_one.trans hΛ1
  set r := X n with hr
  have hr1 : 1 ≤ r := hs.one_le_X n
  have hr0 : 0 ≤ r := zero_le_one.trans hr1
  have hC0 : 0 ≤ c.C := zero_le_one.trans hc.one_le_C
  set g : Vec 2 → Vec 2 := fun x => φ.gradAt p x + p with hg
  set E := ellipse (shape sbar) (intVec n) r with hE
  have hsub : (unitCell n).toSet ⊆ E := cell_subset_ellipse hq n hr1
  set Q : Cube 2 := ⟨intVec n, 2 * (Λ * r) + 2⟩ with hQ
  have hQs : 0 < Q.side := by
    change 0 < 2 * (Λ * r) + 2
    have := mul_nonneg hΛ hr0
    linarith
  have hEQ : E ⊆ Q.toSet := by
    intro x hx i
    have h1 := abs_le.1 (P3.abs_sub_le_of_mem_ellipse hq hΛ hr0 hx i)
    change intVec n i - (2 * (Λ * r) + 2) / 2 < x i ∧ x i < intVec n i + (2 * (Λ * r) + 2) / 2
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hEm : MeasurableSet E := P1.measurableSet_ellipse _ _ _
  have hEb : Bornology.IsBounded E := Q.isBounded.subset hEQ
  have gm : MemLp g 2 (volume.restrict E) := by
    have h := (isH1Loc_valAt hs.isH1Loc p).gradMemL2 _ hEb.isCompact_closure (subset_univ _)
    have hfin := isFiniteMeasure_restrict_of_isBounded hEb
    exact (h.mono_measure (Measure.restrict_mono subset_closure le_rfl)).add (memLp_const p)
  obtain ⟨-, hint, hpos⟩ := P3.energy_of_subset_cube a Q hQs hEm hEQ gm
  have hen := hs.energy (intVec n) r (by rw [nearest_intVec]) p
  have e : corrPair a.field φ p = solPair a.field g := by
    have : (fun x => p + φ.gradAt p x) = g := funext fun x => add_comm _ _
    rw [corrPair, this]
  rw [hp, mul_one, e, ← hE] at hen
  have hfin := isFiniteMeasure_restrict_of_isBounded hEb
  have hvol : volume.real E ≤ (2 * (Λ * r)) ^ 2 := by
    have hsub' : E ⊆ Metric.closedBall (intVec n) (Λ * r) := by
      intro x hx
      rw [mem_closedBall_iff_norm, pi_norm_le_iff_of_nonneg (mul_nonneg hΛ hr0)]
      intro i
      rw [Real.norm_eq_abs, Pi.sub_apply]
      exact P3.abs_sub_le_of_mem_ellipse hq hΛ hr0 hx i
    refine (measureReal_mono hsub' measure_closedBall_lt_top.ne).trans (le_of_eq ?_)
    rw [measureReal_def, Real.volume_pi_closedBall _ (mul_nonneg hΛ hr0), Fintype.card_fin,
      ENNReal.toReal_ofReal (by positivity)]
  have hE0 : 0 < volume.real E := by
    have h1 : volume.real (unitCell n).toSet ≤ volume.real E :=
      measureReal_mono hsub hEb.measure_lt_top.ne
    rw [measureReal_def, volume_cell, ENNReal.toReal_one] at h1
    linarith
  have hC1 : (unitCell n).toSet ⊆ Q.toSet := hsub.trans hEQ
  have hposC := ae_restrict_of_ae_restrict_of_subset hsub hpos
  have h1 : pairNorm a.field (unitCell n).toSet (solPair a.field g) ^ 2 ≤
      volume.real E * pairNorm a.field E (solPair a.field g) ^ 2 := by
    rw [P3.pairNorm_sq hposC, P3.pairNorm_sq hpos, volumeAverage_cell, volumeAverage,
      ← measureReal_def, ← mul_assoc, mul_inv_cancel₀ hE0.ne', one_mul]
    exact setIntegral_mono_set hint hpos (LE.le.eventuallySubset hsub)
  have h2 : pairNorm a.field (unitCell n).toSet (solPair a.field g) ^ 2 ≤
      (2 * Λ * r * (c.C * Λ ^ c.m)) ^ 2 := by
    refine h1.trans ?_
    have h3 := pow_le_pow_left₀ (show 0 ≤ pairNorm a.field E (solPair a.field g) from
      Real.sqrt_nonneg _) hen 2
    refine (mul_le_mul hvol h3 (sq_nonneg _) (sq_nonneg _)).trans (le_of_eq ?_)
    ring
  exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1 h2

/-- The integral of the integrand of `ℓ_3` over one cell. The constants `Cd, Cp` are those of
`DualCube.Stmt` and `ProductCube.Stmt`, `Cg, mg` those of `Growth.Stmt`, and `S₀` that of
`exists_heat_tail`. -/
theorem abs_integral_cell_three {c : Consts} (hc : c.IsValid) {Cd Cp Cg S₀ D₀ : ℝ} {mg : ℕ}
    (hCd : ∀ (Λ : ℝ) (Q : Cube 2) (a : CoeffSpace 2), IsGood c.γ Λ Q a →
      ∀ w : H1Function Q.toSet, IsWeakSol a.field Q.toSet w.grad →
        ∀ (ψ : H1Function Q.toSet) (b : BlockVec 2),
          |volumeAverage Q.toSet
              fun x => ψ.toFun x * blockVecDot b (solPair a.field w.grad x)| ≤
            Cd * √Λ * pairLen b *
              (|volumeAverage Q.toSet ψ.toFun| + Q.side * l2NormVec Q.toSet ψ.grad) *
              pairNorm a.field Q.toSet (solPair a.field w.grad))
    (hCd0 : 0 ≤ Cd)
    (hCp : ∀ (Λ : ℝ) (Q : Cube 2) (a a' : CoeffSpace 2), IsGood c.γ Λ Q a →
      a' = a ∨ a' = transposeCoeff a →
      ∀ w w' f : H1Function Q.toSet, IsWeakSol a.field Q.toSet w.grad →
        IsWeakSol a'.field Q.toSet w'.grad →
        (f.grad =ᵐ[volume.restrict Q.toSet] w'.grad ∨
          (fun x => matVecMul rot (f.grad x)) =ᵐ[volume.restrict Q.toSet]
            fun x => matVecMul (a'.field x) (w'.grad x)) →
        ∀ (p : Vec 2) (c₀ N L : ℝ) (η : Vec 2 → ℝ), (∀ x ∈ Q.toSet, |η x| ≤ N) →
          (∀ x ∈ Q.toSet, ∀ y ∈ Q.toSet, |η x - η y| ≤ L * vecLen (x - y)) →
          ∀ b : BlockVec 2,
            let v : Vec 2 → ℝ := fun x => f.toFun x + vecDot p x + c₀
            let A : ℝ := N * l2Norm Q.toSet v
            let B : ℝ := √Λ * Q.side *
              (N * (pairNorm a'.field Q.toSet (solPair a'.field w'.grad) + vecLen p) +
                L * l2Norm Q.toSet v)
            |volumeAverage Q.toSet
                fun x => η x * v x * blockVecDot b (solPair a.field w.grad x)| ≤
              Cp * √Λ * pairLen b * pairNorm a.field Q.toSet (solPair a.field w.grad) *
                (A + A ^ (1 - 1 / (2 - c.γ)) * B ^ (1 / (2 - c.γ))))
    (hCp0 : 0 ≤ Cp) (hCg : 1 ≤ Cg) (hS₀ : 0 ≤ S₀)
    (htail : ∀ (Λ : ℝ) (q : Mat 2), IsShape q Λ → ∀ (n : Vec 2) (X K c : ℝ)
      (u : Vec 2 → ℝ), 1 ≤ X → 0 ≤ K → P7.Moderate u →
      (∀ r : ℝ, IntegrableOn (fun x => (u x - c) ^ 2) (ellipse q n r)) →
      (∀ r : ℝ, X ≤ r → ∫ x in ellipse q n r, (u x - c) ^ 2 ≤ K * r ^ 4) →
      ∀ x : Vec 2, gaugeSq q (x - n) ≤ 1 →
        |heat q 4 u x - c| ≤ S₀ * √K * X ^ 2 ∧
          ∀ k, |grad (heat q 4 u) x k| ≤ S₀ * √K * X ^ 2)
    {Λ : ℝ} {sbar : Mat 2} {a : CoeffSpace 2} {Φ Ψ : Potential} {X H : (Fin 2 → ℤ) → ℝ}
    (hs : IsHomSample c Λ sbar a Φ Ψ X H) (n : Fin 2 → ℤ) {p : Vec 2} (hp : vecLen p = 1)
    (gφ : HasGrowth (shape sbar) Φ) (gσ : HasGrowth (shape sbar) Ψ) {c₁ c₂ : ℝ}
    (hcc : ∀ r : ℝ, X n ≤ r →
      ∫ x in ellipse (shape sbar) (intVec n) r,
          ((Φ.valAt p x - c₁) ^ 2 + (Ψ.valAt p x - c₂) ^ 2) ≤
        Cg * Λ ^ mg * vecNormSq p * r ^ 4)
    (hD0 : 0 ≤ D₀) {η : Vec 2 → ℝ} (sη : ContDiff ℝ ∞ η) (hηg : ∀ x i, |grad η x i| ≤ D₀)
    (hηh : ∀ x i j, |hess η x i j| ≤ D₀) (w : H1Function (unitCell n).toSet)
    (hwsol : IsWeakSol (transposeCoeff a).field (unitCell n).toSet w.grad) :
    |∫ x in (unitCell n).toSet,
        ((Ψ.valAt p x - heat (shape sbar) 4 (Ψ.valAt p) x) *
            vecDot (w.grad x) (matVecMul rot (grad η x)) -
          (Φ.valAt p x - heat (shape sbar) 4 (Φ.valAt p) x) *
            vecDot (matVecMul ((transposeCoeff a).field x) (w.grad x)) (grad η x))| ≤
      4 * (D₀ * (5 * Cd * S₀ * √Cg + Cp * (4 * √Cg + (2 * c.C + 1)))) *
        Λ ^ (mg + c.m + 1 + 1) * (H n * X n ^ 2) *
          pairNorm (transposeCoeff a).field (unitCell n).toSet
            (solPair (transposeCoeff a).field w.grad) := by
  have hq : IsShape (shape sbar) Λ := hs.isHomMatrix.isShape
  have hΛ1 : 1 ≤ Λ := hs.isHomMatrix.one_le
  have hΛ : 0 ≤ Λ := zero_le_one.trans hΛ1
  have hcC : 0 ≤ c.C := zero_le_one.trans hc.one_le_C
  have mφ : P7.Moderate (Φ.valAt p) := P7.moderate_valAt hq gφ p
  have mσ : P7.Moderate (Ψ.valAt p) := P7.moderate_valAt hq gσ p
  set q := shape sbar with hqdef
  set φ := Φ.valAt p with hφ
  set σ := Ψ.valAt p with hσ
  set N := mg + c.m + 1 with hN
  set G₀ := √Cg with hG₀
  have hG0 : 0 ≤ G₀ := Real.sqrt_nonneg _
  set K₃ := D₀ * (5 * Cd * S₀ * G₀ + Cp * (4 * G₀ + (2 * c.C + 1))) with hK₃
  let C : Cube 2 := unitCell n
  have hCb : Bornology.IsBounded C.toSet := C.isBounded
  have hCm : MeasurableSet C.toSet := C.measurableSet
  have hfinC := isFiniteMeasure_restrict_of_isBounded hCb
  have hH1 : 1 ≤ H n := hs.one_le_H n
  have hX1 : 1 ≤ X n := hs.one_le_X n
  have hX2 : 1 ≤ X n ^ 2 := one_le_pow₀ hX1
  have hΛH : 1 ≤ Λ * H n := one_le_mul_of_one_le_of_one_le hΛ1 hH1
  have hr1 : 1 ≤ √(Λ * H n) := Real.one_le_sqrt.2 hΛH
  have hr2 : √(Λ * H n) * √(Λ * H n) = Λ * H n := Real.mul_self_sqrt (zero_le_one.trans hΛH)
  have hgood : IsGood c.γ (Λ * H n) C (transposeCoeff a) := (hs.cell_good n).transpose
  set z := pairNorm (transposeCoeff a).field C.toSet
    (solPair (transposeCoeff a).field w.grad) with hz
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have sφ : ContDiff ℝ ∞ (heat q 4 φ) := contDiff_heat hq mφ (by norm_num)
  have sσ : ContDiff ℝ ∞ (heat q 4 σ) := contDiff_heat hq mσ (by norm_num)
  have hφH := isH1Loc_valAt hs.isH1Loc p
  have hσH := isH1Loc_valAt hs.stream_isH1Loc p
  have mem : ∀ {u : Vec 2 → ℝ} {du : Vec 2 → Vec 2}, IsH1Loc univ u du →
      ∀ {U : Set (Vec 2)}, Bornology.IsBounded U → MemLp u 2 (volume.restrict U) :=
    fun hu _ hU => (hu.memL2 _ hU.isCompact_closure (subset_univ _)).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)
  have hp1 : vecNormSq p = 1 := by
    have h := congrArg (· ^ 2) hp
    simpa [vecLen, Real.sq_sqrt (vecNormSq_nonneg p)] using h
  have hsp : vecNormSq (matVecMul sbar p) ≤ Λ ^ 2 := by
    have := vecNormSq_matVecMul_le_of_isHomMatrix' hs.isHomMatrix p
    rwa [hp1, mul_one] at this
  set Kg := Cg * Λ ^ mg with hKg
  have hKg0 : 0 ≤ Kg := mul_nonneg (zero_le_one.trans hCg) (pow_nonneg hΛ _)
  have hbd : ∀ r : ℝ, Bornology.IsBounded (ellipse q (intVec n) r) := fun r =>
    P3.isBounded_ellipse_of_isUnit (P3.isUnit_det_of_isShape hq) _ _
  have sq : ∀ {u : Vec 2 → ℝ} {du : Vec 2 → Vec 2}, IsH1Loc univ u du → ∀ (d r : ℝ),
      IntegrableOn (fun x => (u x - d) ^ 2) (ellipse q (intVec n) r) := by
    intro u du hu d r
    have := isFiniteMeasure_restrict_of_isBounded (hbd r)
    exact ((mem hu (hbd r)).sub (memLp_const d)).integrable_sq
  have growth : ∀ r : ℝ, X n ≤ r →
      ∫ x in ellipse q (intVec n) r, (φ x - c₁) ^ 2 ≤ Kg * r ^ 4 ∧
        ∫ x in ellipse q (intVec n) r, (σ x - c₂) ^ 2 ≤ Kg * r ^ 4 := by
    intro r hr
    have h := hcc r hr
    rw [hp1, mul_one] at h
    change ∫ x in ellipse q (intVec n) r, ((φ x - c₁) ^ 2 + (σ x - c₂) ^ 2) ≤ _ at h
    rw [integral_add (sq hφH c₁ r) (sq hσH c₂ r)] at h
    have n1 : 0 ≤ ∫ x in ellipse q (intVec n) r, (φ x - c₁) ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    have n2 : 0 ≤ ∫ x in ellipse q (intVec n) r, (σ x - c₂) ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    exact ⟨by linarith, by linarith⟩
  have l2 : ∀ {u : Vec 2 → ℝ} {du : Vec 2 → Vec 2}, IsH1Loc univ u du → ∀ d : ℝ,
      (∫ x in ellipse q (intVec n) (X n), (u x - d) ^ 2 ≤ Kg * X n ^ 4) →
        l2Norm C.toSet (fun x => u x - d) ≤ √Kg * X n ^ 2 := by
    intro u du hu d h
    rw [l2Norm, volumeAverage_cell]
    have h1 : ∫ x in C.toSet, (u x - d) ^ 2 ≤ Kg * X n ^ 4 :=
      (setIntegral_mono_set (sq hu d _) (ae_of_all _ fun _ => sq_nonneg _)
        (LE.le.eventuallySubset (cell_subset_ellipse hq n hX1))).trans h
    refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
    rw [Real.sqrt_mul hKg0, show X n ^ 4 = (X n ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg _)]
  have tail := fun x (hx : x ∈ C.toSet) =>
    (gaugeSq_le_one_of_mem_cell hq (n := n) hx).le
  have tφ := fun x hx => htail Λ q hq (intVec n) (X n) Kg c₁ φ hX1 hKg0 mφ
    (sq hφH c₁) (fun r hr => (growth r hr).1) x (tail x hx)
  have tσ := fun x hx => htail Λ q hq (intVec n) (X n) Kg c₂ σ hX1 hKg0 mσ
    (sq hσH c₂) (fun r hr => (growth r hr).2) x (tail x hx)
  -- the two functions `w'` and `f` of the product estimate
  obtain ⟨w', w'f, w'g⟩ := exists_h1_add_linear hCb hCm hφH p
  set s := matVecMul sbar p with hsdef
  set pσ : Vec 2 := ![s 1, -s 0] with hpσ
  obtain ⟨fσ, fσf, fσg⟩ := exists_h1_add_linear hCb hCm hσH pσ
  have htt : transposeCoeff (transposeCoeff a) = a := transposeCoeff_transposeCoeff a
  have hw'sol : IsWeakSol a.field C.toSet w'.grad := by
    have h := P3.isWeakSol_mono (hs.equation p) (subset_univ C.toSet)
    have e : (fun x => p + Φ.gradAt p x) = w'.grad := by
      rw [w'g]
      exact funext fun x => add_comm _ _
    rwa [e] at h
  have hrot : (fun x => matVecMul rot (fσ.grad x)) =ᵐ[volume.restrict C.toSet]
      fun x => matVecMul (a.field x) (w'.grad x) := by
    refine ae_restrict_of_ae ?_
    filter_upwards [hs.stream p] with x hx
    have h1 : matVecMul rot pσ = s := by
      funext i
      fin_cases i <;> simp [matVecMul, rot, hpσ, Fin.sum_univ_two]
    have h2 : matVecMul rot (fσ.grad x) =
        matVecMul rot (Ψ.gradAt p x) + s := by
      rw [fσg, ← h1]
      funext i
      simp only [matVecMul, Pi.add_apply, ← Finset.sum_add_distrib, mul_add]
    rw [h2, ← hx, w'g]
    simp only [fluxError, add_comm p]
    exact sub_add_cancel _ _
  have hP1 : pairNorm a.field C.toSet (solPair a.field w'.grad) ≤
      2 * Λ * X n * (c.C * Λ ^ c.m) := by
    rw [w'g]
    exact corrector_on_cell hs hc n hp
  have hlp : vecLen (-p) ≤ Λ := by
    have : vecLen (-p) = vecLen p := by simp [vecLen, vecNormSq, vecDot]
    rw [this, hp]
    exact hΛ1
  have hlσ : vecLen (-pσ) ≤ Λ := by
    have h1 : vecNormSq (-pσ) = vecNormSq s := by
      simp [hpσ, vecNormSq, vecDot, Fin.sum_univ_two]
      ring
    rw [vecLen, h1]
    exact (Real.sqrt_le_left hΛ).2 hsp
  -- one term
  set S := S₀ * √Kg * X n ^ 2 with hSdef
  set T := √Kg * X n ^ 2 with hTdef
  set P₁ := 2 * Λ * X n * (c.C * Λ ^ c.m) with hP₁
  have hS0 : 0 ≤ S := by positivity
  set R := √(Λ * H n) *
    (5 * Cd * D₀ * S + Cp * (2 * (D₀ * T) + √(Λ * H n) * (D₀ * (P₁ + Λ) + 2 * D₀ * T)))
    with hR
  have hRle : R ≤ K₃ * Λ ^ (N + 1) * (H n * X n ^ 2) := by
    have hroot : √Kg ≤ G₀ * Λ ^ N := by
      rw [hKg, Real.sqrt_mul (zero_le_one.trans hCg)]
      refine mul_le_mul_of_nonneg_left ?_ hG0
      refine (Real.sqrt_le_left (pow_nonneg hΛ _)).2 ?_
      rw [← pow_mul]
      exact pow_le_pow_right₀ hΛ1 (by omega)
    have hT' : T ≤ G₀ * (Λ ^ N * X n ^ 2) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hroot (sq_nonneg _)
    have hS' : S ≤ S₀ * G₀ * (Λ ^ N * X n ^ 2) := by
      have e : S = S₀ * T := by rw [hSdef, hTdef, mul_assoc]
      rw [e, mul_assoc]
      exact mul_le_mul_of_nonneg_left hT' hS₀
    have hP' : P₁ + Λ ≤ (2 * c.C + 1) * (Λ ^ N * X n ^ 2) := by
      have a1 : Λ * Λ ^ c.m ≤ Λ ^ N := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ hΛ1 (by omega)
      have a2 : X n ≤ X n ^ 2 := le_self_pow₀ hX1 two_ne_zero
      have a3 : P₁ ≤ 2 * c.C * (Λ ^ N * X n ^ 2) := by
        have e : P₁ = 2 * c.C * ((Λ * Λ ^ c.m) * X n) := by rw [hP₁]; ring
        rw [e]
        exact mul_le_mul_of_nonneg_left (mul_le_mul a1 a2 (zero_le_one.trans hX1)
          (pow_nonneg hΛ _)) (by positivity)
      have a4 : Λ ≤ Λ ^ N * X n ^ 2 :=
        (le_self_pow₀ hΛ1 (by omega : N ≠ 0)).trans
          (le_mul_of_one_le_right (pow_nonneg hΛ _) hX2)
      linarith
    set Y := Λ ^ N * X n ^ 2 with hY
    have hY0 : 0 ≤ Y := mul_nonneg (pow_nonneg hΛ _) (sq_nonneg _)
    set r := √(Λ * H n) with hr
    have inner : 5 * Cd * D₀ * S + Cp * (2 * (D₀ * T) + r * (D₀ * (P₁ + Λ) + 2 * D₀ * T)) ≤
        r * (K₃ * Y) := by
      have b1 : 5 * Cd * D₀ * S ≤ r * (5 * Cd * D₀ * (S₀ * G₀ * Y)) := by
        refine (mul_le_mul_of_nonneg_left hS' (by positivity)).trans ?_
        exact le_mul_of_one_le_left (by positivity) hr1
      have b2 : 2 * (D₀ * T) ≤ r * (2 * (D₀ * (G₀ * Y))) := by
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT' hD0)
          zero_le_two).trans ?_
        exact le_mul_of_one_le_left (by positivity) hr1
      have b3 : D₀ * (P₁ + Λ) + 2 * D₀ * T ≤
          D₀ * ((2 * c.C + 1) * Y) + 2 * D₀ * (G₀ * Y) :=
        add_le_add (mul_le_mul_of_nonneg_left hP' hD0)
          (mul_le_mul_of_nonneg_left hT' (by positivity))
      have b4 := add_le_add b2 (mul_le_mul_of_nonneg_left b3 (zero_le_one.trans hr1))
      refine (add_le_add b1 (mul_le_mul_of_nonneg_left b4 hCp0)).trans (le_of_eq ?_)
      rw [hK₃]
      ring
    have e : r * (r * (K₃ * Y)) = K₃ * Λ ^ (N + 1) * (H n * X n ^ 2) := by
      rw [← mul_assoc, hr2, hY, pow_succ]
      ring
    rw [hR, ← e]
    exact mul_le_mul_of_nonneg_left inner (zero_le_one.trans hr1)
  -- the four terms
  have term : ∀ {κ u U : Vec 2 → ℝ} {d c₀ : ℝ} {p' : Vec 2} {f : H1Function C.toSet}
      {β : BlockVec 2}, ContDiff ℝ ∞ κ → ContDiff ℝ ∞ U →
      (∀ x, |κ x| ≤ D₀) → (∀ x i, |grad κ x i| ≤ D₀) →
      (∀ x ∈ C.toSet, |U x - d| ≤ S) → (∀ x ∈ C.toSet, ∀ i, |grad U x i| ≤ S) →
      MemLp u 2 (volume.restrict C.toSet) →
      (∀ x, f.toFun x + vecDot p' x + c₀ = u x - d) →
      (f.grad =ᵐ[volume.restrict C.toSet] w'.grad ∨
        (fun x => matVecMul rot (f.grad x)) =ᵐ[volume.restrict C.toSet]
          fun x => matVecMul (a.field x) (w'.grad x)) →
      l2Norm C.toSet (fun x => u x - d) ≤ T → vecLen p' ≤ Λ → pairLen β = 1 →
      |∫ x in C.toSet, κ x * (u x - U x) *
          blockVecDot β (solPair (transposeCoeff a).field w.grad x)| ≤ R * z ∧
        IntegrableOn (fun x => κ x * (u x - U x) *
          blockVecDot β (solPair (transposeCoeff a).field w.grad x)) C.toSet := by
    intro κ u U d c₀ p' f β sκ sU hκ0 hκ1 hU0 hU1 hu hv' hf hT hp' hβ
    refine ⟨?_, ?_⟩
    · have h := abs_integral_term_le hCd hCd0 hCp hCp0 hc.γ_lt_one hgood
        (a' := a) (Or.inr htt.symm) (w := w) (w' := w') (f := f) hwsol hw'sol hf
        hD0 hS0 sκ sU (fun x _ => hκ0 x) (fun x _ i => hκ1 x i) hU0 hU1 hu hv' hT hP1 hp' hβ
      exact h
    · exact (memLp_cont_mul hCb hCm sκ.continuous
        (hu.sub (memLp_two_of_continuous hCb hCm sU.continuous))).integrable_mul
          (memLp_blockVecDot_cell (transposeCoeff a) w β)
  have κ1 : ∀ j k : Fin 2, ∀ x, |grad (fun z => grad η z j) x k| ≤ D₀ := fun j k x =>
    hηh x k j
  have len : ∀ j : Fin 2, pairLen ((Pi.single j 1, 0) : BlockVec 2) = 1 ∧
      pairLen ((0, Pi.single j 1) : BlockVec 2) = 1 := by
    intro j
    have h : vecNormSq (Pi.single j 1 : Vec 2) = 1 := by
      fin_cases j <;> simp [vecNormSq, vecDot]
    have h0 : vecNormSq (0 : Vec 2) = 0 := by simp [vecNormSq, vecDot]
    constructor <;> simp [pairLen, h, h0]
  have tφj := fun j : Fin 2 => term (κ := fun x => grad η x j) (u := φ)
    (U := heat q 4 φ) (d := c₁) (c₀ := -c₁) (p' := -p) (f := w')
    (β := (0, Pi.single j 1)) (contDiff_grad_apply sη j) sφ (fun x => hηg x j)
    (fun x i => κ1 j i x) (fun x hx => (tφ x hx).1) (fun x hx => (tφ x hx).2) (mem hφH hCb)
    (fun x => by
      rw [w'f]
      simp only [vecDot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, hφ]
      ring)
    (Or.inl (ae_eq_refl _)) (l2 hφH c₁ (growth _ le_rfl).1) hlp (len j).2
  have sκ0 : ContDiff ℝ ∞ fun x => -grad η x 1 := (contDiff_grad_apply sη 1).neg
  have tσj := fun (κ : Vec 2 → ℝ) (sκ : ContDiff ℝ ∞ κ) (hκ0 : ∀ x, |κ x| ≤ D₀)
    (hκ1 : ∀ x i, |grad κ x i| ≤ D₀) (j : Fin 2) =>
    term (κ := κ) (u := σ) (U := heat q 4 σ) (d := c₂) (c₀ := -c₂) (p' := -pσ) (f := fσ)
    (β := (Pi.single j 1, 0)) sκ sσ hκ0 hκ1
    (fun x hx => (tσ x hx).1) (fun x hx => (tσ x hx).2) (mem hσH hCb)
    (fun x => by
      rw [fσf]
      simp only [vecDot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, hσ]
      ring)
    (Or.inr hrot) (l2 hσH c₂ (growth _ le_rfl).2) hlσ (len j).1
  have σ0 := tσj (fun x => -grad η x 1) sκ0 (fun x => by rw [abs_neg]; exact hηg x 1)
    (fun x i => by
      have e : grad (fun x => -grad η x 1) x i = -grad (fun z => grad η z 1) x i := by
        simp only [grad, fderiv_fun_neg]
        rfl
      rw [e, abs_neg]
      exact hηh x i 1) 0
  have σ1 := tσj (fun x => grad η x 0) (contDiff_grad_apply sη 0) (fun x => hηg x 0)
    (fun x i => κ1 0 i x) 1
  have φ0 := tφj 0
  have φ1 := tφj 1
  have dec : ∀ x, (σ x - heat q 4 σ x) * vecDot (w.grad x) (matVecMul rot (grad η x)) -
      (φ x - heat q 4 φ x) *
        vecDot (matVecMul ((transposeCoeff a).field x) (w.grad x)) (grad η x) =
      (-grad η x 1 * (σ x - heat q 4 σ x) *
            blockVecDot (Pi.single 0 1, 0) (solPair (transposeCoeff a).field w.grad x) +
          grad η x 0 * (σ x - heat q 4 σ x) *
            blockVecDot (Pi.single 1 1, 0) (solPair (transposeCoeff a).field w.grad x)) -
        (grad η x 0 * (φ x - heat q 4 φ x) *
            blockVecDot (0, Pi.single 0 1) (solPair (transposeCoeff a).field w.grad x) +
          grad η x 1 * (φ x - heat q 4 φ x) *
            blockVecDot (0, Pi.single 1 1) (solPair (transposeCoeff a).field w.grad x)) := by
    intro x
    simp only [blockVecDot, solPair]
    simp [vecDot, matVecMul, rot, Fin.sum_univ_two]
    ring
  have jσ := σ0.2.add σ1.2
  have jφ := φ0.2.add φ1.2
  simp only [IntegrableOn, Pi.add_def] at jσ jφ
  have eI := integral_congr_ae (μ := volume.restrict C.toSet) (ae_of_all _ dec)
  rw [integral_sub jσ jφ, integral_add σ0.2 σ1.2, integral_add φ0.2 φ1.2] at eI
  rw [eI]
  have h4 : ∀ {a b c d M : ℝ}, |a| ≤ M → |b| ≤ M → |c| ≤ M → |d| ≤ M →
      |a + b - (c + d)| ≤ 4 * M := by
    intro a b c d M ha hb hc hd
    rw [abs_le] at ha hb hc hd ⊢
    exact ⟨by linarith [ha.1, hb.1, hc.2, hd.2], by linarith [ha.2, hb.2, hc.1, hd.1]⟩
  refine (h4 σ0.1 σ1.1 φ0.1 φ1.1).trans ?_
  have h5 : 4 * R ≤ 4 * K₃ * Λ ^ (N + 1) * (H n * X n ^ 2) := by
    have := mul_le_mul_of_nonneg_left hRle (show (0 : ℝ) ≤ 4 by norm_num)
    refine this.trans (le_of_eq ?_)
    ring
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h5 hz0

end HDHC.Plane.P12
