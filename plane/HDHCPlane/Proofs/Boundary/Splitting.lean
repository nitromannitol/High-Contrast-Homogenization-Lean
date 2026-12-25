import HDHCPlane.Statements.Boundary.Splitting
import HDHCPlane.Proofs.Boundary.Splitting.Basic
import HDHCPlane.Proofs.Boundary.Splitting.Compact
import HDHC.Defs.SanityUnit
import HDHC.Defs.FoundationMaps

/-!
# Lemma `l:split`: proof of `Splitting.Stmt` from `Growth.Stmt`

From `s̄ p - 𝐚ᵀ p = 𝐚ᵀ ∇φ - R ∇σ` we get the integrand of `ℓ(v)`; the products `η (φ - f_1)` and `η
(σ - f_2)` are in `H¹` with compact support in `Q_L`, and on the support of `∇η` one has `t = 2`.
-/

open MeasureTheory Set
open scoped ContDiff

namespace HDHC.Plane

namespace P12

/-- `η (u - f) ∈ H¹(U)` for `u ∈ H¹_loc(ℝ²)`, smooth `f` and `η`, and a bounded set `U`. -/
theorem exists_h1_mul_sub {U : Set (Vec 2)} (hU : Bornology.IsBounded U) (hUm : MeasurableSet U)
    {u : Vec 2 → ℝ} {g : Vec 2 → Vec 2} (h : IsH1Loc univ u g) {f η : Vec 2 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hη : ContDiff ℝ ∞ η) :
    ∃ w : H1Function U, (w.toFun = fun x => η x * (u x - f x)) ∧
      w.grad = fun x => η x • (g x - grad f x) + (u x - f x) • grad η x := by
  have hfin := isFiniteMeasure_restrict_of_isBounded hU
  have hu : MemLp u 2 (volume.restrict U) :=
    (h.memL2 _ hU.isCompact_closure (subset_univ _)).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)
  have hg : MemLp g 2 (volume.restrict U) :=
    (h.gradMemL2 _ hU.isCompact_closure (subset_univ _)).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)
  have hfm : MemLp f 2 (volume.restrict U) := memLp_two_of_continuous hU hUm hf.continuous
  have hd : MemLp (fun x => u x - f x) 2 (volume.restrict U) := hu.sub hfm
  have hgf : ∀ i, MemLp (fun x => g x i - grad f x i) 2 (volume.restrict U) := fun i =>
    (hg.eval i).sub (memLp_two_of_continuous hU hUm (contDiff_grad_apply hf i).continuous)
  have hcomp : ∀ i, MemLp (fun x => η x * (g x i - grad f x i) + grad η x i * (u x - f x)) 2
      (volume.restrict U) := fun i =>
    (memLp_cont_mul hU hUm hη.continuous (hgf i)).add
      (memLp_cont_mul hU hUm (contDiff_grad_apply hη i).continuous hd)
  refine ⟨{ toFun := fun x => η x * (u x - f x)
            grad := fun x => η x • (g x - grad f x) + (u x - f x) • grad η x
            memL2 := memLp_cont_mul hU hUm hη.continuous hd
            gradMemL2 := fun i => (hcomp i).ae_eq (ae_of_all _ fun x => by
              simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring)
            hasWeakGradient := fun i ψ h1 h2 h3 => ?_ }, rfl, rfl⟩
  have hηψ : ContDiff ℝ ∞ fun x => η x * ψ x := hη.mul h1
  have hηψc : HasCompactSupport fun x => η x * ψ x := h2.mul_left
  have hηψs : tsupport (fun x => η x * ψ x) ⊆ U :=
    (tsupport_mul_subset_right (f := η) (g := ψ)).trans h3
  have hsupp : ∀ (F : Vec 2 → ℝ), (∀ x, x ∉ U → F x = 0) → ∫ x in U, F x = ∫ x, F x :=
    fun F hF => setIntegral_eq_integral_of_forall_compl_eq_zero hF
  have hdηψ : ∀ x, fderiv ℝ (fun x => η x * ψ x) x (Pi.single i 1) =
      η x * fderiv ℝ ψ x (Pi.single i 1) + ψ x * grad η x i := by
    intro x
    rw [fderiv_fun_mul ((hη.differentiable (by simp)) x) ((h1.differentiable (by simp)) x)]
    simp [grad]
  -- the weak derivative of `u` and the integration by parts for `f`
  have e1 := h.hasWeakGradient i _ hηψ hηψc (subset_univ _)
  have e2 := setIntegral_mul_fderiv hf hηψ hηψc hηψs i
  simp only [Measure.restrict_univ] at e1
  rw [← hsupp _ fun x hx => by
      simp [fderiv_of_notMem_tsupport ℝ fun h' => hx (hηψs h')],
    ← hsupp (fun x => g x i * (η x * ψ x)) fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport fun h' => hx (h3 h')]] at e1
  have mψ : MemLp ψ 2 (volume.restrict U) := memLp_two_of_continuous hU hUm h1.continuous
  have mdψ : Continuous fun x => fderiv ℝ ψ x (Pi.single i 1) :=
    (h1.continuous_fderiv (by simp)).clm_apply continuous_const
  have mηψ : MemLp (fun x => η x * ψ x) 2 (volume.restrict U) :=
    memLp_two_of_continuous hU hUm hηψ.continuous
  have mdηψ : MemLp (fun x => fderiv ℝ (fun x => η x * ψ x) x (Pi.single i 1)) 2
      (volume.restrict U) :=
    memLp_two_of_continuous hU hUm ((hηψ.continuous_fderiv (by simp)).clm_apply continuous_const)
  have mdf : MemLp (fun x => fderiv ℝ f x (Pi.single i 1)) 2 (volume.restrict U) :=
    memLp_two_of_continuous hU hUm (contDiff_grad_apply hf i).continuous
  have i1 : Integrable (fun x => u x * fderiv ℝ (fun x => η x * ψ x) x (Pi.single i 1))
      (volume.restrict U) := hu.integrable_mul mdηψ
  have i2 : Integrable (fun x => f x * fderiv ℝ (fun x => η x * ψ x) x (Pi.single i 1))
      (volume.restrict U) := hfm.integrable_mul mdηψ
  have i3 : Integrable (fun x => (u x - f x) * (ψ x * grad η x i)) (volume.restrict U) :=
    hd.integrable_mul (memLp_two_of_continuous hU hUm
      (h1.continuous.mul (contDiff_grad_apply hη i).continuous))
  have i4 : Integrable (fun x => g x i * (η x * ψ x)) (volume.restrict U) :=
    (hg.eval i).integrable_mul mηψ
  have i5 : Integrable (fun x => fderiv ℝ f x (Pi.single i 1) * (η x * ψ x))
      (volume.restrict U) := mdf.integrable_mul mηψ
  have l : ∫ x in U, η x * (u x - f x) * fderiv ℝ ψ x (Pi.single i 1) =
      (∫ x in U, u x * fderiv ℝ (fun x => η x * ψ x) x (Pi.single i 1)) -
        (∫ x in U, f x * fderiv ℝ (fun x => η x * ψ x) x (Pi.single i 1)) -
        ∫ x in U, (u x - f x) * (ψ x * grad η x i) := by
    rw [← integral_sub i1 i2]
    have i12 : Integrable (fun x => u x * fderiv ℝ (fun x => η x * ψ x) x (Pi.single i 1) -
        f x * fderiv ℝ (fun x => η x * ψ x) x (Pi.single i 1)) (volume.restrict U) := i1.sub i2
    rw [← integral_sub i12 i3]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [hdηψ]
    ring
  have r : ∫ x in U, (η x • (g x - grad f x) + (u x - f x) • grad η x) i * ψ x =
      (∫ x in U, g x i * (η x * ψ x)) -
        (∫ x in U, fderiv ℝ f x (Pi.single i 1) * (η x * ψ x)) +
        ∫ x in U, (u x - f x) * (ψ x * grad η x i) := by
    rw [← integral_sub i4 i5]
    have i45 : Integrable (fun x => g x i * (η x * ψ x) -
        fderiv ℝ f x (Pi.single i 1) * (η x * ψ x)) (volume.restrict U) := i4.sub i5
    rw [← integral_add i45 i3]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, grad]
    ring
  rw [l, r, e1, e2]
  ring

/-- `∇η` vanishes where `dist > 3/2`. -/
theorem bdryDist_le_of_grad_η_ne_zero {C : ℝ} {L : ℕ} {t η : Vec 2 → ℝ} (h : IsCutoff C L t η)
    {x : Vec 2} (hx : grad η x ≠ 0) : bdryDist L x ≤ 3 / 2 := by
  by_contra hc
  rw [not_le] at hc
  have hcont : Continuous (bdryDist L) := by
    unfold bdryDist
    fun_prop
  have hev : η =ᶠ[nhds x] fun _ => 1 := by
    filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds hc] with y hy
    exact h.η_eq_one y (le_of_lt hy)
  refine hx (funext fun i => ?_)
  simp [grad, hev.fderiv_eq]

/-- On the support of `∇η` one has `f_1 = φ * g_4`. -/
theorem sub_layerAverage_mul_grad {C : ℝ} {L : ℕ} {t η : Vec 2 → ℝ} (h : IsCutoff C L t η)
    (q : Mat 2) (f : Vec 2 → ℝ) (x : Vec 2) (v : Vec 2) :
    (f x - layerAverage q t f x) * vecDot v (grad η x) =
      (f x - heat q 4 f x) * vecDot v (grad η x) := by
  by_cases hx : grad η x = 0
  · simp [hx, vecDot]
  · have ht := h.t_eq_two x (bdryDist_le_of_grad_η_ne_zero h hx)
    rw [layerAverage, ht]
    norm_num

/-- The closed square on which `η` is supported lies in `Q_L`. -/
theorem closedBall_subset_centeredCube (L : ℕ) :
    Metric.closedBall (0 : Vec 2) (L / 2 - 1 / 2) ⊆ (centeredCube 2 L).toSet := by
  intro x hx i
  rw [mem_closedBall_zero_iff] at hx
  have h1 : |x i| ≤ L / 2 - 1 / 2 := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm x i).trans hx
  have h2 := abs_le.1 h1
  change (0 : ℝ) - L / 2 < x i ∧ x i < 0 + L / 2
  exact ⟨by linarith [h2.1], by linarith [h2.2]⟩

theorem η_eq_zero_of_notMem_closedBall {C : ℝ} {L : ℕ} {t η : Vec 2 → ℝ} (h : IsCutoff C L t η)
    {x : Vec 2} (hx : x ∉ Metric.closedBall (0 : Vec 2) (L / 2 - 1 / 2)) : η x = 0 := by
  rw [mem_closedBall_zero_iff, not_le] at hx
  exact h.η_eq_zero x (max_le (by norm_num) (by linarith))

end P12

open P12 in
/-- S31, `l:split`, from `Growth.Stmt`. -/
theorem Splitting.proof_of (hG : Growth.Stmt) : Splitting.Stmt := by
  intro c hc Λ sbar a φ σ X H h C₀ L t η hL hcut p v hv
  have hsh : IsShape (shape sbar) Λ := h.isHomMatrix.isShape
  obtain ⟨gφ, gσ⟩ := hasGrowth_of hG hc h
  have mφ : P7.Moderate (φ.valAt p) := P7.moderate_valAt hsh gφ p
  have mσ : P7.Moderate (σ.valAt p) := P7.moderate_valAt hsh gσ p
  set q := shape sbar with hq
  let Q : Cube 2 := centeredCube 2 (L : ℝ)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hQs : 0 < Q.side := hL0
  set B := (transposeCoeff a).field with hB
  set g := v.grad with hg
  have hUm : MeasurableSet Q.toSet := Q.measurableSet
  have hUb : Bornology.IsBounded Q.toSet := Q.isBounded
  have hfin := isFiniteMeasure_restrict_of_isBounded hUb
  have gm : MemLp g 2 (volume.restrict Q.toSet) := v.memLp_grad
  have bm : MemLp (fun x => matVecMul (B x) (g x)) 2 (volume.restrict Q.toSet) :=
    (P3.energy_of_subset_cube (transposeCoeff a) Q hQs hUm subset_rfl gm).1
  set b : Vec 2 → Vec 2 := fun x => matVecMul (B x) (g x) with hb
  -- the smooth averages
  have st : ContDiff ℝ ∞ t := hcut.contDiff_t
  have sη : ContDiff ℝ ∞ η := hcut.contDiff_η
  have ht0 : ∀ x, 0 < t x := fun x => two_pos.trans_le (hcut.two_le x)
  set f₁ := layerAverage q t (φ.valAt p) with hf₁
  set f₂ := layerAverage q t (σ.valAt p) with hf₂
  have s1 : ContDiff ℝ ∞ f₁ := contDiff_layerAverage hsh mφ st ht0
  have s2 : ContDiff ℝ ∞ f₂ := contDiff_layerAverage hsh mσ st ht0
  have s3 : ContDiff ℝ ∞ (heat q 4 (φ.valAt p)) := contDiff_heat hsh mφ (by norm_num)
  have s4 : ContDiff ℝ ∞ (heat q 4 (σ.valAt p)) := contDiff_heat hsh mσ (by norm_num)
  have hφ := isH1Loc_valAt h.isH1Loc p
  have hσ := isH1Loc_valAt h.stream_isH1Loc p
  obtain ⟨w1, w1f, w1g⟩ := exists_h1_mul_sub hUb hUm hφ s1 sη
  obtain ⟨w2, w2f, w2g⟩ := exists_h1_mul_sub hUb hUm hσ s2 sη
  -- the two integrals that vanish
  set K : Set (Vec 2) := Metric.closedBall 0 (L / 2 - 1 / 2) with hKdef
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKQ : K ⊆ Q.toSet := closedBall_subset_centeredCube L
  have z1 : ∫ x in Q.toSet, vecDot (b x) (w1.grad x) = 0 :=
    integral_vecDot_grad_eq_zero hQs hK hKQ
      (fun x hx => by rw [w1f]; simp [η_eq_zero_of_notMem_closedBall hcut hx]) bm
      (fun ψ hψ => hv ψ hψ)
  have z2 : ∫ x in Q.toSet, vecDot (g x) (matVecMul rot (w2.grad x)) = 0 :=
    integral_vecDot_rot_grad_eq_zero hQs hK hKQ
      (fun x hx => by rw [w2f]; simp [η_eq_zero_of_notMem_closedBall hcut hx]) v
  -- the integrands
  have cg : ∀ {f : Vec 2 → ℝ}, ContDiff ℝ ∞ f →
      MemLp (grad f) 2 (volume.restrict Q.toSet) := fun hf =>
    memLp_two_of_continuous hUb hUm (continuous_grad hf)
  have rotm : ∀ {F : Vec 2 → Vec 2}, MemLp F 2 (volume.restrict Q.toSet) →
      MemLp (fun x => matVecMul rot (F x)) 2 (volume.restrict Q.toSet) := by
    intro F hF
    refine MemLp.of_eval fun i => ?_
    have : (fun x => matVecMul rot (F x) i) = fun x => rot i 0 * F x 0 + rot i 1 * F x 1 := by
      funext x
      simp [matVecMul, Fin.sum_univ_two]
    rw [this]
    exact ((hF.eval 0).const_mul _).add ((hF.eval 1).const_mul _)
  set Xf : Vec 2 → ℝ := fun x => vecDot (matVecMul sbar p) (g x) - vecDot p (b x) with hXf
  have iX : Integrable Xf (volume.restrict Q.toSet) :=
    (P2.integrable_vecDot_of_memLp (memLp_const _) gm).sub
      (P2.integrable_vecDot_of_memLp (memLp_const _) bm)
  have i1 : Integrable (fun x => (1 - η x) * Xf x) (volume.restrict Q.toSet) :=
    integrable_cont_mul hUb hUm (continuous_const.sub sη.continuous) iX
  have i2 : Integrable (fun x => η x * (vecDot (b x) (grad f₁ x) -
      vecDot (g x) (matVecMul rot (grad f₂ x)))) (volume.restrict Q.toSet) :=
    integrable_cont_mul hUb hUm sη.continuous
      ((P2.integrable_vecDot_of_memLp bm (cg s1)).sub
        (P2.integrable_vecDot_of_memLp gm (rotm (cg s2))))
  have md : ∀ {u : Vec 2 → ℝ} {du : Vec 2 → Vec 2}, IsH1Loc univ u du →
      ∀ {f : Vec 2 → ℝ}, Continuous f → MemLp (fun x => u x - f x) 2 (volume.restrict Q.toSet) :=
    fun hu _ hf => ((hu.memL2 _ hUb.isCompact_closure (subset_univ _)).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)).sub (memLp_two_of_continuous hUb hUm hf)
  have bdη : ∀ {F : Vec 2 → Vec 2}, MemLp F 2 (volume.restrict Q.toSet) →
      MemLp (fun x => vecDot (F x) (grad η x)) 2 (volume.restrict Q.toSet) := by
    intro F hF
    have : (fun x => vecDot (F x) (grad η x)) =
        fun x => grad η x 0 * F x 0 + grad η x 1 * F x 1 := by
      funext x
      simp only [vecDot, Fin.sum_univ_two]
      ring
    rw [this]
    exact (memLp_cont_mul hUb hUm (contDiff_grad_apply sη 0).continuous (hF.eval 0)).add
      (memLp_cont_mul hUb hUm (contDiff_grad_apply sη 1).continuous (hF.eval 1))
  have rotη : MemLp (fun x => vecDot (g x) (matVecMul rot (grad η x))) 2
      (volume.restrict Q.toSet) := by
    have : (fun x => vecDot (g x) (matVecMul rot (grad η x))) =
        fun x => grad η x 0 * g x 1 - grad η x 1 * g x 0 := by
      funext x
      simp [vecDot, matVecMul, rot, Fin.sum_univ_two]
      ring
    rw [this]
    exact (memLp_cont_mul hUb hUm (contDiff_grad_apply sη 0).continuous (gm.eval 1)).sub
      (memLp_cont_mul hUb hUm (contDiff_grad_apply sη 1).continuous (gm.eval 0))
  have i3 : Integrable (fun x => (φ.valAt p x - heat q 4 (φ.valAt p) x) *
      vecDot (b x) (grad η x)) (volume.restrict Q.toSet) :=
    (md hφ s3.continuous).integrable_mul (bdη bm)
  have i4 : Integrable (fun x => (σ.valAt p x - heat q 4 (σ.valAt p) x) *
      vecDot (g x) (matVecMul rot (grad η x))) (volume.restrict Q.toSet) :=
    (md hσ s4.continuous).integrable_mul rotη
  have i5 : Integrable (fun x => vecDot (b x) (w1.grad x)) (volume.restrict Q.toSet) :=
    P2.integrable_vecDot_of_memLp bm w1.memLp_grad
  have i6 : Integrable (fun x => vecDot (g x) (matVecMul rot (w2.grad x)))
      (volume.restrict Q.toSet) := P2.integrable_vecDot_of_memLp gm (rotm w2.memLp_grad)
  -- the pointwise identity
  have key : ∀ᵐ x ∂volume.restrict Q.toSet,
      (1 - η x) * Xf x + η x * (vecDot (b x) (grad f₁ x) -
            vecDot (g x) (matVecMul rot (grad f₂ x))) -
          (φ.valAt p x - heat q 4 (φ.valAt p) x) * vecDot (b x) (grad η x) +
          (σ.valAt p x - heat q 4 (σ.valAt p) x) * vecDot (g x) (matVecMul rot (grad η x)) =
        Xf x - vecDot (b x) (w1.grad x) + vecDot (g x) (matVecMul rot (w2.grad x)) := by
    refine ae_restrict_of_ae ?_
    filter_upwards [transposeCoeff_field a, h.stream p] with x hB' hstream
    have hBx : B x = (a.field x).transpose := hB'
    have split1 : Xf x = vecDot (b x) (φ.gradAt p x) -
        vecDot (g x) (matVecMul rot (σ.gradAt p x)) := by
      rw [← hstream]
      simp only [hXf, hb, hBx, fluxError, vecDot, matVecMul, Fin.sum_univ_two,
        Matrix.transpose_apply, Pi.sub_apply, Pi.add_apply]
      ring
    have c1 := sub_layerAverage_mul_grad hcut q (φ.valAt p) x (b x)
    have c2 : (σ.valAt p x - f₂ x) * vecDot (g x) (matVecMul rot (grad η x)) =
        (σ.valAt p x - heat q 4 (σ.valAt p) x) * vecDot (g x) (matVecMul rot (grad η x)) := by
      have alg : vecDot (g x) (matVecMul rot (grad η x)) =
          vecDot ![g x 1, -g x 0] (grad η x) := by
        simp [vecDot, matVecMul, rot, Fin.sum_univ_two]
        ring
      rw [alg]
      exact sub_layerAverage_mul_grad hcut q (σ.valAt p) x _
    have e1 : vecDot (b x) (w1.grad x) =
        η x * (vecDot (b x) (φ.gradAt p x) - vecDot (b x) (grad f₁ x)) +
          (φ.valAt p x - f₁ x) * vecDot (b x) (grad η x) := by
      rw [w1g]
      simp only [vecDot, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    have e2 : vecDot (g x) (matVecMul rot (w2.grad x)) =
        η x * (vecDot (g x) (matVecMul rot (σ.gradAt p x)) -
            vecDot (g x) (matVecMul rot (grad f₂ x))) +
          (σ.valAt p x - f₂ x) * vecDot (g x) (matVecMul rot (grad η x)) := by
      rw [w2g]
      simp only [vecDot, matVecMul, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul]
      ring
    rw [← hf₁] at c1
    rw [e1, e2, c1, c2, split1]
    ring
  -- integrate
  have main := integral_congr_ae key
  have j12 := i1.add i2
  have j123 := j12.sub i3
  have k1 := iX.sub i5
  simp only [Pi.add_def, Pi.sub_def] at j12 j123 k1
  rw [integral_add j123 i4, integral_sub j12 i3, integral_add i1 i2, integral_add k1 i6,
    integral_sub iX i5, z1, z2, sub_zero, add_zero] at main
  simp only [ellOne, ellTwo, ellThree, volumeAverage]
  linear_combination -(volume Q.toSet).toReal⁻¹ * main

end HDHC.Plane
