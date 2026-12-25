module

public import HDHC.Statements.Exterior.RankBound
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Instances.Matrix

/-!
# Sums of norms for maps of finite rank

Target `RankBound.Stmt`, node E38, parts a and b.
-/

public section

open Module

namespace HDHC.X10

/-- E38(a). -/
theorem sum_norm_le {ι : Type} [Fintype ι] [DecidableEq ι] {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (T : (ι → ℝ) →ₗ[ℝ] E) (r : ℕ) (M : ℝ)
    (hr : finrank ℝ (LinearMap.range T) ≤ r)
    (hT : ∀ φ : ι → ℝ, (∀ i, |φ i| ≤ 1) → ‖T φ‖ ≤ M) : ∑ i, ‖T (Pi.single i 1)‖ ≤ r * M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hT 0 (by simp))
  let e := stdOrthonormalBasis ℝ (LinearMap.range T)
  let t : ι → LinearMap.range T := fun i => T.rangeRestrict (Pi.single i 1)
  have h1 : ∀ i, ‖T (Pi.single i 1)‖ ≤ ∑ j, |inner ℝ (e j) (t i)| := by
    intro i
    calc ‖T (Pi.single i 1)‖ = ‖t i‖ := rfl
      _ = ‖∑ j, (inner ℝ (e j) (t i) : ℝ) • e j‖ := by rw [e.sum_repr' (t i)]
      _ ≤ ∑ j, ‖(inner ℝ (e j) (t i) : ℝ) • e j‖ := norm_sum_le _ _
      _ = _ := by simp [norm_smul, e.orthonormal.1]
  have h2 : ∀ j, ∑ i, |(inner ℝ (e j) (t i) : ℝ)| ≤ M := by
    intro j
    let φ : ι → ℝ := fun i => SignType.sign (inner ℝ (e j) (t i) : ℝ)
    have hφ : ∀ i, |φ i| ≤ 1 := fun i => by
      simp only [φ]; rcases SignType.sign (inner ℝ (e j) (t i) : ℝ) <;> simp
    have e1 : T.rangeRestrict φ = ∑ i, φ i • t i := by
      conv_lhs => rw [← Finset.univ_sum_single φ]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← map_smul]; congr 1; ext k; simp [Pi.single_apply]
    calc _ = inner ℝ (e j) (T.rangeRestrict φ) := by
          rw [e1, inner_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [inner_smul_right]; exact (sign_mul_self _).symm
      _ ≤ ‖e j‖ * ‖T.rangeRestrict φ‖ := real_inner_le_norm _ _
      _ ≤ M := by rw [e.orthonormal.1, one_mul]; exact hT φ hφ
  calc _ ≤ ∑ i, ∑ j, |(inner ℝ (e j) (t i) : ℝ)| := Finset.sum_le_sum fun i _ => h1 i
    _ = ∑ j, ∑ i, |(inner ℝ (e j) (t i) : ℝ)| := Finset.sum_comm
    _ ≤ ∑ _j : Fin (finrank ℝ (LinearMap.range T)), M := Finset.sum_le_sum fun j _ => h2 j
    _ ≤ r * M := by simp; gcongr

/-- E38(b), Auerbach's lemma for the quotient. -/
theorem exists_projection {ι : Type} [Fintype ι] (Y : Submodule ℝ (ι → ℝ)) (r : ℕ)
    (hr : finrank ℝ ((ι → ℝ) ⧸ Y) ≤ r) :
    ∃ B : (ι → ℝ) →ₗ[ℝ] (ι → ℝ), finrank ℝ (LinearMap.range B) ≤ r ∧
      (∀ φ, φ - B φ ∈ Y) ∧ ∀ φ : ι → ℝ, (∀ i, |φ i| ≤ 1) → ∀ i, |B φ i| ≤ r := by
  classical
  set m := finrank ℝ ((ι → ℝ) ⧸ Y)
  let b : Basis (Fin m) ℝ ((ι → ℝ) ⧸ Y) := finBasis ℝ _
  let K : Set (Fin m → ι → ℝ) := Set.Icc (-1) 1
  let F : (Fin m → ι → ℝ) → ℝ := fun φ => b.det fun j => Y.mkQ (φ j)
  have hF : Continuous F := by
    simp only [F, Basis.det_apply]
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    exact ((b.coord i ∘ₗ Y.mkQ).continuous_of_finiteDimensional).comp (continuous_apply j)
  obtain ⟨φ, hφK, hmax⟩ := (isCompact_Icc : IsCompact K).exists_isMaxOn
    ⟨0, by constructor <;> intro i j <;> simp⟩ hF.abs.continuousOn
  have hne : F φ ≠ 0 := by
    choose g hg using fun j => Y.mkQ_surjective (b j)
    set c : ℝ := ‖g‖ + 1
    have hc : 0 < c := by positivity
    have hgK : (fun j => c⁻¹ • g j) ∈ K := by
      have : ∀ j i, |c⁻¹ * g j i| ≤ 1 := fun j i => by
        rw [abs_mul, abs_of_pos (inv_pos.2 hc), inv_mul_le_iff₀ hc, mul_one]
        have := (norm_le_pi_norm (g j) i).trans (norm_le_pi_norm g j)
        rw [Real.norm_eq_abs] at this; linarith
      exact ⟨fun j i => (abs_le.1 (this j i)).1, fun j i => (abs_le.1 (this j i)).2⟩
    have h1 := hmax hgK
    have h2 : F (fun j => c⁻¹ • g j) = c⁻¹ ^ m := by
      simp only [F, map_smul, hg]
      rw [AlternatingMap.map_smul_univ (f := b.det) (fun _ => c⁻¹) b, b.det_self]
      simp
    simp only [Set.mem_ofPred_eq, h2] at h1
    intro h0
    rw [h0, abs_zero] at h1
    exact absurd h1 (not_le.2 (abs_pos.2 (pow_ne_zero _ (inv_ne_zero hc.ne'))))
  let v : Fin m → (ι → ℝ) ⧸ Y := fun j => Y.mkQ (φ j)
  have hb : LinearIndependent ℝ v ∧ Submodule.span ℝ (Set.range v) = ⊤ :=
    (b.is_basis_iff_det).2 (isUnit_iff_ne_zero.2 hne)
  let e : Basis (Fin m) ℝ ((ι → ℝ) ⧸ Y) := Basis.mk hb.1 hb.2.ge
  have hcoord : ∀ (j) (ψ : ι → ℝ), (∀ i, |ψ i| ≤ 1) → |e.coord j (Y.mkQ ψ)| ≤ 1 := by
    intro j ψ hψ
    have h := LinearMap.congr_fun (b.det_smul_mk_coord_eq_det_update hb.1 hb.2.ge j) (Y.mkQ ψ)
    have h' : F φ * e.coord j (Y.mkQ ψ) = F (Function.update φ j ψ) := by
      have : (fun k => Y.mkQ (Function.update φ j ψ k)) = Function.update v j (Y.mkQ ψ) := by
        ext k; by_cases hk : k = j
        · subst hk; simp
        · simp [hk, v]
      simp only [F, this]; exact h
    have hK : Function.update φ j ψ ∈ K := by
      constructor <;> intro k i <;> by_cases hk : k = j
      · subst hk; simpa using (abs_le.1 (hψ i)).1
      · simpa [hk] using hφK.1 k i
      · subst hk; simpa using (abs_le.1 (hψ i)).2
      · simpa [hk] using hφK.2 k i
    have h1 : |F (Function.update φ j ψ)| ≤ |F φ| := hmax hK
    rw [← h', abs_mul] at h1
    exact le_of_mul_le_mul_left (by simpa using h1) (abs_pos.2 hne)
  refine ⟨(Fintype.linearCombination ℝ φ) ∘ₗ e.equivFun.toLinearMap ∘ₗ Y.mkQ, ?_, ?_, ?_⟩
  · refine le_trans ?_ hr
    refine (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans ?_
    exact (LinearMap.finrank_range_le _).trans (by simp)
  · intro ψ
    refine (Submodule.Quotient.mk_eq_zero Y).1 ?_
    change Y.mkQ _ = 0
    rw [map_sub, sub_eq_zero]
    have := e.sum_equivFun (Y.mkQ ψ)
    simp only [LinearMap.comp_apply, Fintype.linearCombination_apply, map_sum, map_smul]
    conv_lhs => rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [e, v]
  · intro ψ hψ i
    simp only [LinearMap.comp_apply, Fintype.linearCombination_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _j : Fin m, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]
          exact (mul_le_mul (hcoord j ψ hψ) (abs_le.2 ⟨hφK.1 j i, hφK.2 j i⟩) (abs_nonneg _)
            zero_le_one).trans_eq (one_mul 1)
      _ ≤ r := by simpa using hr

end HDHC.X10

namespace HDHC

open X10

/-- Proof of `RankBound.Stmt`. -/
theorem RankBound.proof : RankBound.Stmt := fun _ _ _ =>
  ⟨fun _ _ _ T r M => sum_norm_le T r M, fun Y r => exists_projection Y r⟩

end HDHC
