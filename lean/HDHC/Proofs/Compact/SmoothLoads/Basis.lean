module

public import HDHC.Defs.Compact.Level
public import HDHC.Defs.SanityLinear
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# An orthonormal basis of loads for the form of a level

Helper of `SmoothLoads.Stmt` (node C2) and `LowerLevelLoads.Stmt` (node C3a): `GeneralLoads` needs
loads `e_j` with `𝒢_U(Σ r_j e_j) = Σ r_j²`.
-/

public section

open Matrix

namespace HDHC.LoadK6

variable {d n : ℕ} {S : Type*}

private theorem dot_mulVec_of_transpose {R : Mat d} (hR : Rᵀ = R) (a c : Vec d) :
    (R *ᵥ a) ⬝ᵥ c = a ⬝ᵥ (R *ᵥ c) := by
  conv_rhs => rw [dotProduct_mulVec, ← mulVec_transpose, hR]

/-- The form of a level is homogeneous of degree two. -/
theorem level_form_smul (F : Level d n S) (c : ℝ) (b : BlockVec d) :
    F.form (c • b) = c ^ 2 * F.form b := by
  have h : meanForm F.T F.Km (c • b).1 (c • b).2 = c ^ 2 * meanForm F.T F.Km b.1 b.2 := by
    simp only [meanForm, Prod.smul_fst, Prod.smul_snd, mulVec_smul, ← smul_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    ring
  rw [Level.form, Level.form, h, mul_div_assoc]

/-- The form of a level with positive definite `T` has an orthonormal basis. -/
theorem exists_form_basis (F : Level d n S) (hT : F.T.PosDef) (hU : 0 < F.U) :
    ∃ e : Fin (2 * d) → BlockVec d, ∀ r : Fin (2 * d) → ℝ,
      F.form (∑ j, r j • e j) = ∑ j, r j ^ 2 := by
  set R := psdSqrt F.T with hRdef
  have hRR : R * R = F.T := psdSqrt_mul_self hT.posSemidef
  have hRt : Rᵀ = R := psdSqrt_transpose F.T
  have hRd : IsUnit R.det := by
    have h1 : IsUnit (R * R).det := by
      rw [hRR]
      exact isUnit_iff_ne_zero.2 hT.det_pos.ne'
    rw [det_mul] at h1
    exact isUnit_of_mul_isUnit_left h1
  have h1 : R⁻¹ * R = 1 := nonsing_inv_mul _ hRd
  have h2 : R * R⁻¹ = 1 := mul_nonsing_inv _ hRd
  have hRit : (R⁻¹)ᵀ = R⁻¹ := by rw [transpose_nonsing_inv, hRt]
  set t : ℝ := √√F.U with ht
  have ht2 : t ^ 2 = √F.U := Real.sq_sqrt (Real.sqrt_nonneg _)
  set σ : Fin d ⊕ Fin d ≃ Fin (2 * d) := finSumFinEquiv.trans (finCongr (two_mul d).symm) with hσ
  set f : Fin d ⊕ Fin d → BlockVec d := Sum.elim
    (fun i => t • (R⁻¹ *ᵥ Pi.single i 1, F.Km *ᵥ (R⁻¹ *ᵥ Pi.single i 1)))
    (fun i => t • (0, R *ᵥ Pi.single i 1)) with hf
  refine ⟨fun j => f (σ.symm j), fun r => ?_⟩
  set r₁ : Vec d := fun i => r (σ (Sum.inl i)) with hr1
  set r₂ : Vec d := fun i => r (σ (Sum.inr i)) with hr2
  have hsum : ∑ j, r j • f (σ.symm j) =
      t • (R⁻¹ *ᵥ r₁, F.Km *ᵥ (R⁻¹ *ᵥ r₁) + R *ᵥ r₂) := by
    have hexp : ∀ (M : Mat d) (v : Vec d), M *ᵥ v = ∑ i, v i • (M *ᵥ Pi.single i 1) := by
      intro M v
      conv_lhs => rw [pi_eq_sum_univ' v]
      rw [mulVec_sum]
      exact Finset.sum_congr rfl fun i _ => mulVec_smul _ _ _
    rw [← σ.sum_comp fun j => r j • f (σ.symm j)]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_sum_type]
    refine Prod.ext ?_ ?_
    · simp only [hf, Sum.elim_inl, Sum.elim_inr, Prod.fst_add, Prod.fst_sum,
        Prod.smul_mk, smul_zero, Finset.sum_const_zero, add_zero]
      rw [hexp R⁻¹ r₁, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
    · simp only [hf, Sum.elim_inl, Sum.elim_inr, Prod.snd_add, Prod.snd_sum,
        Prod.smul_mk]
      rw [mulVec_mulVec, hexp (F.Km * R⁻¹) r₁, hexp R r₂, smul_add, Finset.smul_sum,
        Finset.smul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [mulVec_mulVec]
        exact smul_comm _ _ _
      · exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  have hTi : F.T⁻¹ = R⁻¹ * R⁻¹ := by rw [← hRR, Matrix.mul_inv_rev]
  have hA : (R⁻¹ *ᵥ r₁) ⬝ᵥ F.T *ᵥ (R⁻¹ *ᵥ r₁) = r₁ ⬝ᵥ r₁ := by
    rw [mulVec_mulVec, ← hRR, Matrix.mul_assoc, h2, Matrix.mul_one,
      dot_mulVec_of_transpose hRit, mulVec_mulVec, h1, one_mulVec]
  have hB : (R *ᵥ r₂) ⬝ᵥ F.T⁻¹ *ᵥ (R *ᵥ r₂) = r₂ ⬝ᵥ r₂ := by
    rw [mulVec_mulVec, hTi, Matrix.mul_assoc, h1, Matrix.mul_one,
      dot_mulVec_of_transpose hRt, mulVec_mulVec, h2, one_mulVec]
  have hr : ∑ j, r j ^ 2 = r₁ ⬝ᵥ r₁ + r₂ ⬝ᵥ r₂ := by
    rw [← σ.sum_comp fun j => r j ^ 2, Fintype.sum_sum_type]
    simp only [dotProduct, sq, hr1, hr2]
  have hform : F.form (R⁻¹ *ᵥ r₁, F.Km *ᵥ (R⁻¹ *ᵥ r₁) + R *ᵥ r₂) =
      (r₁ ⬝ᵥ r₁ + r₂ ⬝ᵥ r₂) / √F.U := by
    unfold Level.form meanForm
    dsimp only
    rw [add_sub_cancel_left, hA, hB]
  rw [hsum, level_form_smul, hform, hr, ht2, mul_div_cancel₀ _ (Real.sqrt_pos.2 hU).ne']

/-- Vectors with `form (Σ r_j e_j) = Σ r_j²` are a basis; `β` gives the coordinates. -/
theorem exists_basis_coords {d : ℕ} (form : BlockVec d → ℝ) (e : Fin (2 * d) → BlockVec d)
    (h : ∀ r : Fin (2 * d) → ℝ, form (∑ j, r j • e j) = ∑ j, r j ^ 2) :
    ∃ β : BlockVec d →L[ℝ] (Fin (2 * d) → ℝ),
      (∀ v, ∑ l, β v l • e l = v) ∧ ∀ v, form v = ∑ l, β v l ^ 2 := by
  set E : (Fin (2 * d) → ℝ) →ₗ[ℝ] BlockVec d := Fintype.linearCombination ℝ e with hE
  have hEr : ∀ r, E r = ∑ j, r j • e j := fun r => Fintype.linearCombination_apply ℝ e r
  have hinj : Function.Injective E := by
    refine LinearMap.ker_eq_bot.1 ((Submodule.eq_bot_iff _).2 fun r hr => ?_)
    have h0 : form 0 = 0 := by
      have := h 0
      simpa using this
    have h1 := h r
    rw [← hEr, LinearMap.mem_ker.1 hr, h0] at h1
    funext j
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (r j)).1 h1.symm j
      (Finset.mem_univ j)
    simpa using pow_eq_zero_iff two_ne_zero |>.1 h2
  have hrank : Module.finrank ℝ (Fin (2 * d) → ℝ) = Module.finrank ℝ (BlockVec d) := by
    rw [Module.finrank_fin_fun, Module.finrank_prod, Module.finrank_fin_fun, two_mul]
  set F := LinearEquiv.ofBijective E
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).1 hinj⟩ with hF
  have hb : ∀ v, ∑ l, F.symm v l • e l = v := fun v => by
    rw [← hEr]
    exact F.apply_symm_apply v
  refine ⟨LinearMap.toContinuousLinearMap F.symm.toLinearMap, hb, fun v => ?_⟩
  conv_lhs => rw [← hb v]
  exact h _

end HDHC.LoadK6
