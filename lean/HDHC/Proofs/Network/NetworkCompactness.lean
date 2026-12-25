module

public import HDHC.Statements.Network.NetworkCompactness
import HDHC.Proofs.Network.ReductionClosed
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.OrderClosed

/-!
# Proof of `NetworkCompactness.Stmt`

Target: `NetworkCompactness.Stmt`. The networks satisfying the conditions of `S₀` form a compact
set, and the finite intersection property applies. The proof is the architect's.
-/

public section

open Matrix

namespace HDHC

theorem NetworkCompactness.proof : NetworkCompactness.Stmt := by
  intro κ _ X _ ι L b S₀ M hM hfin
  classical
  have hN : IsClosed {T : ∀ k, Matrix (X k) (X k) ℝ | ∀ k, IsNetwork (T k)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_setOf_isNetwork.preimage (continuous_apply k)
  obtain ⟨t, htdef⟩ : ∃ t : ι → Set (∀ k, Matrix (X k) (X k) ℝ),
      ∀ i, t i = {T | 0 ≤ L i T + b i} := ⟨_, fun _ => rfl⟩
  have ht : ∀ i, IsClosed (t i) := fun i => htdef i ▸ isClosed_le continuous_const
    (((L i).continuous_of_finiteDimensional).add continuous_const)
  have hbox : IsCompact (Set.pi Set.univ fun k : κ => Set.pi Set.univ fun _ : X k =>
      Set.pi Set.univ fun _ : X k => Set.Icc (-M) M) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
      isCompact_Icc
  have hK : IsCompact ({T : ∀ k, Matrix (X k) (X k) ℝ | ∀ k, IsNetwork (T k)} ∩
      ⋂ i ∈ S₀, t i) := by
    refine hbox.of_isClosed_subset (hN.inter (isClosed_biInter fun i _ => ht i)) ?_
    rintro T ⟨hT, hS⟩ k - x - y -
    have hx := hM T hT (fun i hi => by
      have := Set.mem_iInter₂.1 hS i hi
      rwa [htdef] at this) k x
    have h := hT k
    have h1 := h.row_sum x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at h1
    have h2 : ∀ z ∈ Finset.univ.erase x, 0 ≤ -T k x z := fun z hz =>
      neg_nonneg.2 (h.offDiag_nonpos x z (Finset.ne_of_mem_erase hz).symm)
    have h3 := Finset.sum_nonneg h2
    rw [Finset.sum_neg_distrib] at h3
    by_cases hxy : x = y
    · subst hxy
      exact ⟨by linarith, hx⟩
    · have h4 := Finset.single_le_sum h2
        (Finset.mem_erase.2 ⟨Ne.symm hxy, Finset.mem_univ y⟩)
      rw [Finset.sum_neg_distrib] at h4
      have h5 := h.offDiag_nonpos x y hxy
      exact ⟨by linarith, by linarith⟩
  obtain ⟨T, hT, h⟩ := hK.inter_iInter_nonempty t ht fun S => by
    obtain ⟨T, hT, h⟩ := hfin (S ∪ S₀)
    refine ⟨T, ⟨hT, Set.mem_iInter₂.2 fun i hi => ?_⟩, Set.mem_iInter₂.2 fun i hi => ?_⟩
    · rw [htdef]
      exact h i (Finset.mem_union_right _ hi)
    · rw [htdef]
      exact h i (Finset.mem_union_left _ hi)
  refine ⟨T, hT.1, fun i => ?_⟩
  have := Set.mem_iInter.1 h i
  rwa [htdef] at this

end HDHC
