module

public import HDHC.Defs.Network.Reduction
import HDHC.Proofs.Network.CyclicPotential
import HDHC.Proofs.Network.PerturbedMinimizer
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The minimizers on a finite-dimensional space of voltages

Helper for `RecoveredVoltages.Stmt`: `CyclicPotential.proof` and `PerturbedMinimizer.proof`,
transported from `Volt m` to a finite-dimensional inner product space by an orthonormal basis.
-/

public section

namespace HDHC

namespace RecoveredVoltages

open Matrix

theorem exists_minimizers {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [Fintype X] [DecidableEq X] (v θ : X → E)
    (hcyc : ∀ σ : Equiv.Perm X, pairing (permNetwork σ) (fun x => v x + θ x) v ≤ 0)
    {Y : Type} (g : Y → E → E) (Ψ : Y → E → ℝ) (hg : ∀ y a, HasGradientAt (Ψ y) (g y a) a)
    (hlip : ∀ y a b, ‖g y a - g y b‖ ≤ 1 / 4 * ‖a - b‖) :
    ∃ (w : Y → E → E) (φ : Y → E → ℝ),
      (∀ y a b, ‖w y a - w y b‖ ≤ 2 * ‖a - b‖) ∧
      (∀ y a, HasGradientAt (φ y) (w y a) a) ∧
      (∀ x y a, ‖w x a - w y a‖ ≤ 2 * ‖g x (w y a) - g y (w y a)‖) ∧
      ∀ y a x, a + g y (v x) = θ x → w y a = v x := by
  obtain ⟨J⟩ : Nonempty (E ≃ₗᵢ[ℝ] Volt (Module.finrank ℝ E)) :=
    ⟨(stdOrthonormalBasis ℝ E).repr⟩
  have hsum : ∀ x, J (v x) + J (θ x) = J (v x + θ x) := fun x => (map_add J _ _).symm
  obtain ⟨H, hH, hsub⟩ := CyclicPotential.proof X (Module.finrank ℝ E) (fun x => J (v x))
    (fun x => J (θ x)) fun σ => by
      refine le_of_eq_of_le ?_ (hcyc σ)
      simp only [pairing, hsum, J.inner_map_map]
  have hgrad : ∀ y a, HasGradientAt (fun a => Ψ y (J.symm a)) (J (g y (J.symm a))) a := by
    intro y a
    have h := (hg y (J.symm a)).hasFDerivAt
    rw [hasGradientAt_iff_hasFDerivAt]
    have h' := h.comp a J.symm.toContinuousLinearEquiv.hasFDerivAt
    refine h'.congr_fderiv (ContinuousLinearMap.ext fun b => ?_)
    change inner ℝ (g y (J.symm a)) (J.symm b) = inner ℝ (J (g y (J.symm a))) b
    rw [← J.inner_map_map, J.apply_symm_apply]
  obtain ⟨u, φ, -, -, h1, h2, h3, h4⟩ := PerturbedMinimizer.proof (Module.finrank ℝ E) H hH Y
    (fun y a => Ψ y (J.symm a)) (fun y a => J (g y (J.symm a))) hgrad fun y a b => by
      rw [← map_sub, J.norm_map]
      refine (hlip y _ _).trans_eq ?_
      rw [← map_sub, J.symm.norm_map]
  refine ⟨fun y a => J.symm (u y (J a)), fun y a => φ y (J a), fun y a b => ?_, fun y a => ?_,
    fun x y a => ?_, fun y a x h => ?_⟩
  · rw [← map_sub, J.symm.norm_map]
    refine (h1 y _ _).trans_eq ?_
    rw [← map_sub, J.norm_map]
  · have h := (h2 y (J a)).hasFDerivAt
    rw [hasGradientAt_iff_hasFDerivAt]
    have h' := h.comp a J.toContinuousLinearEquiv.hasFDerivAt
    refine h'.congr_fderiv (ContinuousLinearMap.ext fun b => ?_)
    change inner ℝ (u y (J a)) (J b) = inner ℝ (J.symm (u y (J a))) b
    rw [← J.inner_map_map (J.symm (u y (J a))), J.apply_symm_apply]
  · rw [← map_sub, J.symm.norm_map]
    refine (h3 x y (J a)).trans_eq ?_
    rw [← map_sub, J.norm_map]
  · change J.symm (u y (J a)) = v x
    have : u y (J a) = J (v x) := by
      refine h4 _ _ _ fun z => ?_
      have e : J a + J (g y (J.symm (J (v x)))) = J (θ x) := by
        rw [J.symm_apply_apply, ← map_add, h]
      rw [e]
      exact hsub x z
    rw [this, J.symm_apply_apply]

end RecoveredVoltages

end HDHC
