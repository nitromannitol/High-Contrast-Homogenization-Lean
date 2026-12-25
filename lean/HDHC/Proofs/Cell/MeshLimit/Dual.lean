module

public import HDHC.Proofs.Cell.MeshLimit.DualApprox
public import HDHC.Proofs.Foundation.PairMatrixSwap
public import Homogenization.Sobolev.Foundations.Hodge

/-!
# The dual pair of the minimizer of `A(Q)[b]`

Helpers for `MeshLimit.Stmt`, `c:EL`-`c:dualvalue`: if `X` is the minimizer and `Y = 𝕁 𝓜 X`, then
`Y` is a compatible pair, `∫_Q b · 𝕁 Y = ∫_Q |Y|²_𝓜` and both are `|Q| A(Q)[b]`. No weak limits are
used.
-/

public section

open MeasureTheory Matrix Filter

namespace HDHC.MeshLimit

open MeshDomination

variable {d : ℕ}

/-- A test function as an element of `H¹₀` of a cube. -/
theorem exists_h10_of_isLocalTest (Q : Cube d) (hQ : 0 < Q.side) {ψ : Vec d → ℝ}
    (hψ : IsLocalTest Q.toSet ψ) :
    ∃ v : H10Function Q.toSet, v.grad = smoothGrad ψ := by
  have hQnd : Q.toBox.IsNondegenerate := fun i => by
    change Q.center i - Q.side / 2 < Q.center i + Q.side / 2
    linarith
  have h0 : eLpNorm (fun x => ψ x - ψ x) 2 (volume.restrict Q.toSet) = 0 := by
    simp only [sub_self]
    exact eLpNorm_zero
  have h1 : ∀ i, eLpNorm (fun x => (fderiv ℝ ψ x) (Pi.single i 1) -
      (fderiv ℝ ψ x) (Pi.single i 1)) 2 (volume.restrict Q.toSet) = 0 := fun i => by
    simp only [sub_self]
    exact eLpNorm_zero
  refine ⟨{ toH1Function := H1Function.ofSmooth hQnd hψ.contDiff
            approx := fun _ => ψ
            approx_smooth := fun _ => hψ.contDiff
            approx_hasCompactSupport := fun _ => hψ.hasCompactSupport
            approx_support_subset := fun _ => hψ.tsupport_subset
            tendsto_approx := ?_
            tendsto_approx_grad := fun i => ?_ }, rfl⟩
  · exact tendsto_const_nhds.congr fun _ => h0.symm
  · exact tendsto_const_nhds.congr fun _ => (h1 i).symm

theorem isLocalTest_zero (U : Set (Vec d)) : IsLocalTest U fun _ => 0 :=
  ⟨contDiff_const, HasCompactSupport.zero, by
    rw [show (fun _ : Vec d => (0 : ℝ)) = 0 from rfl, tsupport_zero]
    exact Set.empty_subset _⟩

/-- **The dual pair.** There are a minimizing pair `X = (p + ∇u, q + F)` of `A(Q)[b]` and a
compatible pair `(∇w, α)` with `∫_Q |(∇w, α)|²_𝓜 = ∫_Q (p · α + q · ∇w) = |Q| A(Q)[b]`. -/
theorem exists_dual_pair (a : CoeffSpace d) (Q : Cube d) (hQ : 0 < Q.side) (b : BlockVec d) :
    ∃ (w : H1Function Q.toSet) (α : Vec d → Vec d), MemLp α 2 (volume.restrict Q.toSet) ∧
      (∀ ψ : Vec d → ℝ, IsLocalTest Q.toSet ψ →
        ∫ z in Q.toSet, vecDot (α z) (smoothGrad ψ z) = 0) ∧
      (∫ x in Q.toSet, (vecDot b.1 (α x) + vecDot b.2 (w.grad x))) =
        (volume Q.toSet).toReal * responseForm Q.toSet a.field b ∧
      (∫ x in Q.toSet, pairEnergy (a.field x) (w.grad x, α x)) =
        (volume Q.toSet).toReal * responseForm Q.toSet a.field b := by
  obtain ⟨u, F, hF, hmin, horth, -⟩ := exists_responseMinimizer a Q hQ b
  obtain ⟨lam, Lam, hlam, hle, hell⟩ := a.exists_elliptic Q
  set X : Vec d → BlockVec d := fun x => (b.1 + u.grad x, b.2 + F x) with hX
  set α : Vec d → Vec d := fun x => (pairImage (a.field x) (X x)).1 with hαdef
  set β : Vec d → Vec d := fun x => (pairImage (a.field x) (X x)).2 with hβdef
  have hXm : MemLp X 2 (volume.restrict Q.toSet) :=
    memLp_prodMk (memLp_const_add Q.volume_ne_top u.toH1Function.memLp_grad b.1)
      (memLp_const_add Q.volume_ne_top hF.memL2 b.2)
  have hfin : IsFiniteMeasure (volume.restrict Q.toSet) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact Q.volume_ne_top.lt_top⟩
  have hpos : ∀ x, IsEllipticMatrix lam Lam (a.field x) →
      ∀ ξ : Vec d, ξ ≠ 0 → 0 < vecDot ξ (matVecMul (a.field x) ξ) := fun x hx ξ hξ =>
    (mul_pos hx.1 (lt_of_le_of_ne (vecNormSq_nonneg ξ)
      fun h => hξ (vecNormSq_eq_zero.1 h.symm))).trans_le (hx.2.2.1 ξ)
  have halg : ∀ᵐ x ∂volume.restrict Q.toSet, ∀ Z : BlockVec d,
      vecDot Z.1 (α x) + vecDot Z.2 (β x) = pairBilin (a.field x) Z (X x) ∧
      pairEnergy (a.field x) (β x, α x) = pairEnergy (a.field x) (X x) := by
    filter_upwards [hell] with x hx Z
    have h := PairMatrixSwap.proof d (a.field x) (hpos x hx)
    exact ⟨(h Z (X x)).1, (h (X x) (X x)).2.2.2.2.1⟩
  have hXint : IntegrableOn (fun x => pairEnergy (a.field x) (X x)) Q.toSet :=
    integrableOn_pairBilin a Q hQ hXm hXm
  -- measurability of the components
  have hbil : ∀ Z : BlockVec d, AEStronglyMeasurable
      (fun x => pairBilin (a.field x) Z (X x)) (volume.restrict Q.toSet) := fun Z =>
    (integrableOn_pairBilin a Q hQ (X := fun _ => Z) (memLp_const Z) hXm).aestronglyMeasurable
  have hsingle : ∀ (v : Vec d) i, vecDot (Pi.single i 1) v = v i := fun v i => by
    change Pi.single i 1 ⬝ᵥ v = v i
    rw [single_dotProduct, one_mul]
  have hzero : ∀ v : Vec d, vecDot 0 v = 0 := fun v => zero_dotProduct v
  have hαm : ∀ i, AEStronglyMeasurable (fun x => α x i) (volume.restrict Q.toSet) := by
    intro i
    refine (hbil (Pi.single i 1, 0)).congr ?_
    filter_upwards [halg] with x hx
    rw [← (hx _).1, hsingle, hzero, add_zero]
  have hβm : ∀ i, AEStronglyMeasurable (fun x => β x i) (volume.restrict Q.toSet) := by
    intro i
    refine (hbil (0, Pi.single i 1)).congr ?_
    filter_upwards [halg] with x hx
    rw [← (hx _).1, hsingle, hzero, zero_add]
  set c := lam / (1 + 2 * Lam ^ 2) with hc
  have hc0 : 0 < c := div_pos hlam (by positivity)
  have hsq : ∀ (g : Vec d → ℝ), AEStronglyMeasurable g (volume.restrict Q.toSet) →
      (∀ᵐ x ∂volume.restrict Q.toSet, g x ^ 2 ≤ vecNormSq (β x) + vecNormSq (α x)) →
      MemLp g 2 (volume.restrict Q.toSet) := by
    intro g hg hb
    refine (memLp_two_iff_integrable_sq hg).2 ?_
    refine Integrable.mono' (g := fun x => c⁻¹ * pairEnergy (a.field x) (X x))
      (hXint.const_mul _) (hg.pow 2) ?_
    filter_upwards [hb, hell, halg] with x h1 h2 h3
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine h1.trans ?_
    rw [le_inv_mul_iff₀ hc0]
    exact (le_pairEnergy h2 (β x, α x)).trans (h3 0).2.le
  have hcomp : ∀ (v : Vec d) i, v i ^ 2 ≤ vecNormSq v := fun v i => by
    rw [vecNormSq_eq_sum_sq]
    exact Finset.single_le_sum (f := fun i => v i ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  have hα2 : MemLp α 2 (volume.restrict Q.toSet) := memLp_pi_iff.2 fun i =>
    hsq _ (hαm i) (Eventually.of_forall fun x =>
      (hcomp _ i).trans (le_add_of_nonneg_left (vecNormSq_nonneg _)))
  have hβ2 : MemLp β 2 (volume.restrict Q.toSet) := memLp_pi_iff.2 fun i =>
    hsq _ (hβm i) (Eventually.of_forall fun x =>
      (hcomp _ i).trans (le_add_of_nonneg_right (vecNormSq_nonneg _)))
  -- the equations of the minimizer
  have hF0 : IsSolenoidalZeroNormalTrace Q.toSet fun _ => 0 :=
    ⟨MemLp.zero, fun φ => by simp [vecDot]⟩
  have hdiv : ∀ ψ : Vec d → ℝ, IsLocalTest Q.toSet ψ →
      ∫ z in Q.toSet, vecDot (α z) (smoothGrad ψ z) = 0 := by
    intro ψ hψ
    obtain ⟨v, hv⟩ := exists_h10_of_isLocalTest Q hQ hψ
    refine Eq.trans (integral_congr_ae ?_) (horth v _ hF0).2
    filter_upwards [halg] with x hx
    have h := (hx (v.grad x, 0)).1
    rw [hzero, add_zero, hv] at h
    rw [hv]
    refine Eq.trans ?_ h
    exact dotProduct_comm _ _
  have hpot : Homogenization.IsPotentialOn Q.toSet β := by
    have : IsFiniteMeasure (Homogenization.volumeMeasureOn Q.toSet) := hfin
    have : Homogenization.HasHodgeConverse Q.toSet :=
      Homogenization.hasHodgeConverse_of_isOpenBoundedConvexDomain (Q.domain hQ).isDomain
    refine Homogenization.IsPotentialOn.of_orthogonal_to_solenoidalZeroNormalTrace_of_memVectorL2
      (U := Q.toSet) hβ2 fun {G} hG hsol => ?_
    obtain ⟨v, hv⟩ := exists_h10_of_isLocalTest Q hQ (isLocalTest_zero Q.toSet)
    have hG' : IsSolenoidalZeroNormalTrace Q.toSet G :=
      isSolenoidalZeroNormalTrace_iff.2 ⟨hG, hsol⟩
    refine Eq.trans (integral_congr_ae ?_) (horth v G hG').2
    filter_upwards [halg] with x hx
    have h := (hx (v.grad x, G x)).1
    have hv0 : v.grad x = 0 := by
      rw [hv]
      funext i
      simp [smoothGrad]
    rw [hv0, hzero, zero_add] at h
    rw [hv0]
    exact h
  obtain ⟨w, hw⟩ := hpot
  refine ⟨H1Function.ofLib w, α, hα2, hdiv, ?_⟩
  have hgrad : (H1Function.ofLib w).grad = β := hw
  rw [hgrad]
  have hvol : (volume Q.toSet).toReal ≠ 0 := by
    have h1 : (volume Q.toSet).toReal = Q.side ^ d := by
      rw [Q.volume_toSet, ENNReal.toReal_pow, ENNReal.toReal_ofReal hQ.le]
    rw [h1]
    exact (pow_pos hQ d).ne'
  have hE : ∫ x in Q.toSet, pairEnergy (a.field x) (X x) =
      (volume Q.toSet).toReal * responseForm Q.toSet a.field b := by
    rw [← hmin, volumeAverage, mul_inv_cancel_left₀ hvol]
  constructor
  · rw [← hE]
    have hb : MemLp (fun _ : Vec d => b) 2 (volume.restrict Q.toSet) := memLp_const b
    have h1 := integrableOn_pairBilin a Q hQ hb hXm
    have h2 := horth u F hF
    have h3 : ∫ x in Q.toSet, (vecDot b.1 (α x) + vecDot b.2 (β x)) =
        ∫ x in Q.toSet, pairBilin (a.field x) b (X x) := by
      refine integral_congr_ae ?_
      filter_upwards [halg] with x hx
      exact (hx b).1
    have h4 : (fun x => pairEnergy (a.field x) (X x)) =
        fun x => pairBilin (a.field x) b (X x) +
          pairBilin (a.field x) (u.grad x, F x) (X x) := by
      funext x
      change pairBilin (a.field x) (X x) (X x) = _
      simp only [hX, pairBilin, vecDot_eq_dotProduct, matVecMul_eq_mulVec, Matrix.mulVec_add,
        add_dotProduct, sub_dotProduct, dotProduct_add]
      ring
    rw [h3, h4, integral_add h1 h2.1, h2.2, add_zero]
  · rw [← hE]
    refine integral_congr_ae ?_
    filter_upwards [halg] with x hx
    exact (hx 0).2

end HDHC.MeshLimit
