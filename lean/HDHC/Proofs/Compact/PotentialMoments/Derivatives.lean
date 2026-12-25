module

public import HDHC.Statements.Compact.KernelDerivative
public import HDHC.Proofs.Compact.CoordDeriv
public import HDHC.Proofs.Compact.KernelMean
public import HDHC.Proofs.Compact.MeanPotential.Segment

/-!
# Rules for derivatives of means, for `PotentialMoments`

Last assertion: a derivative in the coordinates of any matrix `Λ` is a combination of derivatives in
the coordinates of an invertible `L`, with coefficients of size `‖L⁻¹Λ‖^k`; the derivatives of a
mean are means with the derived kernels, also for scalar functions; and derivatives pass through the
integrals of the skew potential.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

namespace PotentialMoments

variable {d : ℕ}

/-! ## Norms of matrices -/

theorem opNorm_nonneg (A : Mat d) : 0 ≤ opNorm A := norm_nonneg _

theorem opNorm_mul_le (A B : Mat d) : opNorm (A * B) ≤ opNorm A * opNorm B := by
  rw [opNorm, opNorm, opNorm, map_mul]
  exact norm_mul_le _ _

theorem norm_le_sqrt_vecNormSq (v : Vec d) : ‖v‖ ≤ √(vecNormSq v) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  refine Real.abs_le_sqrt ?_
  have h : v i * v i ≤ vecNormSq v :=
    Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  rwa [sq]

theorem vecNormSq_le_card_mul (v : Vec d) : vecNormSq v ≤ d * ‖v‖ ^ 2 := by
  have h : ∀ i ∈ Finset.univ, v i * v i ≤ ‖v‖ ^ 2 := fun i _ => by
    have h1 := norm_le_pi_norm v i
    rw [Real.norm_eq_abs] at h1
    rw [← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  refine (Finset.sum_le_sum h).trans_eq ?_
  simp

theorem norm_mulVec_le (A : Mat d) (v : Vec d) : ‖A *ᵥ v‖ ≤ opNorm A * √(vecNormSq v) := by
  have e : ∀ u : Vec d, √(vecNormSq u) = ‖WithLp.toLp 2 u‖ := by
    intro u
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp [vecNormSq, vecDot, Real.norm_eq_abs, sq]
  refine (norm_le_sqrt_vecNormSq _).trans ?_
  rw [e, e, opNorm, ← Matrix.toEuclideanCLM_toLp]
  exact ContinuousLinearMap.le_opNorm _ _

theorem abs_entry_le_opNorm (A : Mat d) (i l : Fin d) : |A i l| ≤ opNorm A := by
  have h1 := (norm_le_pi_norm (A *ᵥ Pi.single l 1) i).trans (norm_mulVec_le A _)
  have h2 : vecNormSq (Pi.single l 1 : Vec d) = 1 := by
    simp [vecNormSq, vecDot, Pi.single_apply]
  rwa [h2, Real.sqrt_one, mul_one, mulVec_single_one, Real.norm_eq_abs] at h1

theorem norm_mulVec_le_card (A : Mat d) (v : Vec d) : ‖A *ᵥ v‖ ≤ d * opNorm A * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (opNorm_nonneg A)) (norm_nonneg _))).2 fun i => ?_
  rw [mulVec, dotProduct]
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ l ∈ Finset.univ, ‖A i l * v l‖ ≤ opNorm A * ‖v‖ := fun l _ => by
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul (abs_entry_le_opNorm A i l) (norm_le_pi_norm v l) (norm_nonneg _)
      (opNorm_nonneg A)
  refine (Finset.sum_le_sum h).trans_eq ?_
  simp [mul_assoc]

/-! ## Change of coordinates -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem coordDeriv_mul (L N : Mat d) {k : ℕ} (j : Fin k → Fin d) {f : Vec d → E}
    (hf : ContDiff ℝ ∞ f) (x : Vec d) :
    coordDeriv (L * N) j f x =
      ∑ l : Fin k → Fin d, (∏ i, N (l i) (j i)) • coordDeriv L l f x := by
  have e : (fun i => (L * N) *ᵥ Pi.single (j i) (1 : ℝ)) =
      fun i => ∑ a : Fin d, N a (j i) • (L *ᵥ Pi.single a (1 : ℝ)) := by
    funext i
    have h : N *ᵥ Pi.single (j i) (1 : ℝ) = ∑ a : Fin d, N a (j i) • Pi.single a (1 : ℝ) := by
      rw [mulVec_single_one]
      funext b
      simp [Matrix.col_apply, Finset.sum_apply, Pi.single_apply]
    rw [← mulVec_mulVec, h, mulVec_sum]
    simp only [mulVec_smul]
  rw [coordDeriv_eq_apply (L * N) j hf, e,
    ← ContinuousMultilinearMap.coe_coe, MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [MultilinearMap.map_smul_univ, coordDeriv_eq_apply L l hf]
  rfl

theorem norm_coordDeriv_mul_le (L N : Mat d) {k : ℕ} (j : Fin k → Fin d) {f : Vec d → E}
    (hf : ContDiff ℝ ∞ f) (x : Vec d) {Q : ℝ} (hQ : opNorm N ≤ Q) :
    ‖coordDeriv (L * N) j f x‖ ≤ Q ^ k * ∑ l : Fin k → Fin d, ‖coordDeriv L l f x‖ := by
  rw [coordDeriv_mul L N j hf x, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [norm_smul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_).trans_eq
    (Fin.prod_const k Q)
  exact (abs_entry_le_opNorm N _ _).trans hQ

theorem coordDeriv_sub (L : Mat d) {k : ℕ} (j : Fin k → Fin d) {f g : Vec d → E}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Vec d) :
    coordDeriv L j (fun y => f y - g y) x = coordDeriv L j f x - coordDeriv L j g x := by
  have h : ContDiff ℝ ∞ fun y => f y - g y := hf.sub hg
  rw [coordDeriv_eq_apply L j h, coordDeriv_eq_apply L j hf, coordDeriv_eq_apply L j hg]
  have e : iteratedFDeriv ℝ k (fun y => f y - g y) x =
      iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k g x :=
    iteratedFDeriv_sub_apply (hf.of_le (by exact_mod_cast le_top)).contDiffAt
      (hg.of_le (by exact_mod_cast le_top)).contDiffAt
  rw [e]
  rfl

/-! ## The derived kernels -/

theorem continuous_derived {χ : Vec d → ℝ} (hχ : IsBump χ) {k : ℕ} (l : Fin k → Fin d) :
    Continuous (coordDeriv 1 l χ) :=
  (contDiff_coordDeriv 1 l hχ.contDiff).continuous

theorem derived_support {χ : Vec d → ℝ} (hχ : IsBump χ) {k : ℕ} (l : Fin k → Fin d)
    {w : Vec d} (hw : coordDeriv 1 l χ w ≠ 0) : w ∈ tsupport χ := by
  refine support_iteratedFDeriv_subset (𝕜 := ℝ) k fun h0 => hw ?_
  rw [coordDeriv_eq_apply 1 l hχ.contDiff, h0]
  rfl

theorem derived_ball {χ : Vec d → ℝ} (hχ : IsBump χ) {k : ℕ} (l : Fin k → Fin d) (w : Vec d)
    (hw : coordDeriv 1 l χ w ≠ 0) : vecNormSq w < 1 := by
  obtain ⟨v, hv, e⟩ := hχ.support (derived_support hχ l hw)
  rw [e, zero_add, one_mulVec]
  exact hv

theorem hasCompactSupport_derived {χ : Vec d → ℝ} (hχ : IsBump χ) {k : ℕ} (l : Fin k → Fin d) :
    HasCompactSupport (coordDeriv 1 l χ) :=
  HasCompactSupport.of_support_subset_isCompact
    (MeanPotential.hasCompactSupport_bump hχ) fun _ hw => derived_support hχ l hw

/-- `∂_L^α P_L h = P_L^{∂^α χ} h` for a scalar `h`, from the vector form of D9. -/
theorem coordDeriv_kernelMean_scalar (hKD : KernelDerivative.Stmt) (hd : 1 ≤ d) {χ : Vec d → ℝ}
    (hχ : IsBump χ) {L : Mat d} (hL : L.PosDef) {h : Vec d → ℝ} (hh : LocallyIntegrable h)
    {k : ℕ} (j : Fin k → Fin d) (x : Vec d) :
    coordDeriv L j (kernelMean χ L h) x = kernelMean (coordDeriv 1 j χ) L h x := by
  set v : Vec d := fun _ => 1 with hv
  have hg : LocallyIntegrable fun z => h z • v := by
    refine locallyIntegrable_iff.2 fun s hs => ?_
    exact (hh.integrableOn_isCompact hs).smul_const v
  have e : ∀ ψ : Vec d → ℝ,
      kernelMean ψ L (fun z => h z • v) = fun y => kernelMean ψ L h y • v := by
    intro ψ
    funext y
    simp only [kernelMean, smul_smul, smul_eq_mul]
    exact integral_smul_const _ _
  have h1 := (hKD d χ hd hχ.contDiff (MeanPotential.hasCompactSupport_bump hχ) hχ.support).1
    L _ hL hg k j x
  rw [e, e] at h1
  have h2 := coordDeriv_clm L j (MeanPotential.contDiff_kernelMean hχ hL hh)
    ((ContinuousLinearMap.id ℝ ℝ).smulRight v) x
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply] at h2
  rw [h2] at h1
  simpa [hv] using congrFun h1 ⟨0, hd⟩

/-! ## Derivatives of integrals over segments -/

theorem coordDeriv_segInt (Λ : Mat d) {w : Vec d → ℝ} (hw : Continuous w)
    (hws : HasCompactSupport w) {k : ℕ} (j : Fin k → Fin d) {g : Vec d → ℝ}
    (hg : ContDiff ℝ ∞ g) :
    coordDeriv Λ j (MeanPotential.segInt w g) = MeanPotential.segInt w (coordDeriv Λ j g) := by
  induction k with
  | zero => rw [coordDeriv_zero, coordDeriv_zero]
  | succ k ih =>
    funext x
    have h1 : ContDiff ℝ ∞ (coordDeriv Λ (Fin.tail j) g) := contDiff_coordDeriv Λ _ hg
    rw [coordDeriv_succ Λ j (MeanPotential.contDiff_segInt hw hws hg), ih (Fin.tail j),
      (MeanPotential.hasFDerivAt_segInt hw hws h1 x).fderiv]
    have hint := MeanPotential.integrable_seg hw hws (h1.continuous_fderiv (by simp)) x
    rw [MeanPotential.segInt, ContinuousLinearMap.integral_apply hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    change w p.2 • fderiv ℝ (coordDeriv Λ (Fin.tail j) g) (x - p.1 • p.2)
      (Λ *ᵥ Pi.single (j 0) 1) = w p.2 • coordDeriv Λ j g (x - p.1 • p.2)
    rw [coordDeriv_succ Λ j hg]

end PotentialMoments

end HDHC
