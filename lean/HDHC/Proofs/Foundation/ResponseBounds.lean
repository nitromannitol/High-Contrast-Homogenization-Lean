module

public import HDHC.Statements.Foundation.ResponseBounds
public import HDHC.Bridge.Response
public import HDHC.Proofs.Foundation.ResponseBounds.Pointwise

/-!
# Proof of `HDHC.ResponseBounds.Stmt`: bounds of `A(Q)` by ellipticity constants

The numbers are not in the paper. The upper bound tests with the constant pair. The lower bound uses
that the gradient of an `H¹₀` function and a solenoidal field with zero normal trace have mean zero.
-/

public section

open MeasureTheory

namespace HDHC

theorem ResponseBounds.proof : ResponseBounds.Stmt := by
  intro d _ a Q hQ lam Lam hell p q
  have : IsFiniteMeasure (volume.restrict Q.toSet) := ⟨by simpa using Q.volume_ne_top.lt_top⟩
  have hV := Q.volume_toReal_pos hQ
  have hell' : ∀ᵐ x ∂volume.restrict Q.toSet, IsEllipticMatrix lam Lam (a.field x) :=
    (ae_restrict_iff' Q.measurableSet).2 hell
  have : (ae (volume.restrict Q.toSet)).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero]
    intro h
    rw [h, ENNReal.toReal_zero] at hV
    exact lt_irrefl _ hV
  obtain ⟨x₀, hx₀⟩ := hell'.exists
  have hlam : 0 < lam := hx₀.1
  have hLam : 0 < Lam := lt_of_lt_of_le hx₀.1 hx₀.2.1
  have hint : ∀ (u : H10Function Q.toSet) (F : Vec d → Vec d),
      IsSolenoidalZeroNormalTrace Q.toSet F →
      IntegrableOn (fun x => pairEnergy (a.field x) (p + u.grad x, q + F x)) Q.toSet := by
    intro u F hF
    have h := memLp_prodMk (memLp_const_add Q.volume_ne_top u.toH1Function.memLp_grad p)
      (memLp_const_add Q.volume_ne_top hF.memL2 q)
    exact integrableOn_pairBilin a Q hQ h h
  have hconst : ∀ c : ℝ, (volume Q.toSet).toReal⁻¹ * ∫ _ in Q.toSet, c = c := by
    intro c
    rw [setIntegral_const, smul_eq_mul, measureReal_def, inv_mul_cancel_left₀ hV.ne']
  have hlow : ∀ m ∈ competitorEnergies Q.toSet a.field (p, q),
      lam / 2 * vecNormSq p + (2 * Lam)⁻¹ * vecNormSq q ≤ m := by
    rintro m ⟨u, F, hF, rfl⟩
    set c := lam / 2 * vecNormSq p + (2 * Lam)⁻¹ * vecNormSq q with hc
    have hg : ∀ i, Integrable (fun x => u.grad x i) (volume.restrict Q.toSet) := fun i =>
      (u.gradMemL2 i).integrable (by norm_num)
    have hFi : ∀ i, Integrable (fun x => F x i) (volume.restrict Q.toSet) := fun i =>
      (hF.memL2.eval i).integrable (by norm_num)
    have hdu : Integrable (fun x => vecDot p (u.grad x)) (volume.restrict Q.toSet) :=
      integrable_finsetSum _ fun i _ => (hg i).const_mul _
    have hdF : Integrable (fun x => vecDot (F x) q) (volume.restrict Q.toSet) :=
      integrable_finsetSum _ fun i _ => (hFi i).mul_const _
    have hu0 : ∫ x in Q.toSet, vecDot p (u.grad x) = 0 := by
      simp only [vecDot]
      rw [integral_finsetSum _ fun i _ => (hg i).const_mul _]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [integral_const_mul, u.integral_grad Q.volume_ne_top, mul_zero]
    have hF0 := hF.integral_dot q
    have h1 : Integrable (fun x => c + lam * vecDot p (u.grad x)) (volume.restrict Q.toSet) :=
      (integrable_const c).add (hdu.const_mul _)
    have h2 : Integrable (fun x => Lam⁻¹ * vecDot (F x) q) (volume.restrict Q.toSet) :=
      hdF.const_mul _
    have hmono : ∫ x in Q.toSet, (c + lam * vecDot p (u.grad x) + Lam⁻¹ * vecDot (F x) q) ≤
        ∫ x in Q.toSet, pairEnergy (a.field x) (p + u.grad x, q + F x) := by
      refine integral_mono_ae (h1.add h2) (hint u F hF) ?_
      filter_upwards [hell'] with x hx
      refine le_trans ?_ (F1.le_pairEnergy hx _ _)
      have hsq : ∀ v w : Vec d, vecNormSq v + 2 * vecDot v w ≤ vecNormSq (v + w) := by
        intro v w
        have h := vecNormSq_nonneg w
        simp only [vecNormSq, vecDot_eq_dotProduct, add_dotProduct, dotProduct_add,
          dotProduct_comm w v] at h ⊢
        linarith
      have h3 := mul_le_mul_of_nonneg_left (hsq p (u.grad x)) (half_pos hlam).le
      have h4 := mul_le_mul_of_nonneg_left (hsq q (F x))
        (inv_nonneg.2 (mul_pos two_pos hLam).le)
      have h5 : vecDot (F x) q = vecDot q (F x) := dotProduct_comm _ _
      have h6 : (2 * Lam)⁻¹ * (2 * vecDot q (F x)) = Lam⁻¹ * vecDot q (F x) := by
        rw [mul_inv, mul_comm 2⁻¹, mul_assoc, inv_mul_cancel_left₀ two_ne_zero]
      rw [mul_add, h6] at h4
      rw [h5, hc]
      linarith
    rw [integral_add h1 h2, integral_add (integrable_const c) (hdu.const_mul _),
      integral_const_mul, integral_const_mul, hu0, hF0, mul_zero, mul_zero, add_zero,
      add_zero] at hmono
    exact (hconst c).symm.le.trans
      (mul_le_mul_of_nonneg_left hmono (inv_nonneg.2 ENNReal.toReal_nonneg))
  have hzero : IsSolenoidalZeroNormalTrace Q.toSet (0 : Vec d → Vec d) :=
    ⟨MemLp.zero, fun φ => by simp [vecDot]⟩
  let u₀ : H10Function Q.toSet := H10Function.ofSmooth (isLocalTest_zero Q.toSet)
  have hu₀ : ∀ x, u₀.grad x = 0 := fun x => by
    funext i
    change fderiv ℝ (fun _ : Vec d => (0 : ℝ)) x (Pi.single i 1) = 0
    rw [fderiv_fun_const]
    rfl
  have hmem : volumeAverage Q.toSet
      (fun x => pairEnergy (a.field x) (p + u₀.grad x, q + (0 : Vec d → Vec d) x)) ∈
        competitorEnergies Q.toSet a.field (p, q) := ⟨u₀, 0, hzero, rfl⟩
  refine ⟨le_csInf ⟨_, hmem⟩ hlow, (csInf_le ⟨_, hlow⟩ hmem).trans ?_⟩
  set c := 2 * Lam * vecNormSq p + 2 * lam⁻¹ * vecNormSq q with hc
  have hmono : ∫ x in Q.toSet, pairEnergy (a.field x) (p + u₀.grad x, q + (0 : Vec d → Vec d) x)
      ≤ ∫ _ in Q.toSet, c := by
    refine integral_mono_ae (hint u₀ 0 hzero) (integrable_const c) ?_
    filter_upwards [hell'] with x hx
    rw [hu₀, Pi.zero_apply, add_zero, add_zero]
    exact F1.pairEnergy_le hx p q
  exact (mul_le_mul_of_nonneg_left hmono (inv_nonneg.2 ENNReal.toReal_nonneg)).trans
    (hconst c).le

end HDHC
