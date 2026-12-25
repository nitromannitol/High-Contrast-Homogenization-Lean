module

public import HDHC.Statements.CellFour.NodeSystemClosed
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.FunProp

/-!
# Proof of `NodeSystemClosed.Stmt`

Target: `NodeSystemClosed.Stmt`: each condition (4.5a), (4.5b) is a closed condition on the data
`(P, Mm, T, (T_i))`.
-/

public section

open Matrix

namespace HDHC

private theorem isClosed_network {X : Type*} [Fintype X] :
    IsClosed {T : Matrix X X ℝ | IsNetwork T} := by
  have : {T : Matrix X X ℝ | IsNetwork T} = {T | ∀ x y, x ≠ y → T x y ≤ 0} ∩
      {T | ∀ x, ∑ y, T x y = 0} ∩ {T | ∀ y, ∑ x, T x y = 0} := by
    ext T; exact ⟨fun h => ⟨⟨h.1, h.2⟩, h.3⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  rw [this]
  refine (IsClosed.inter ?_ ?_).inter ?_
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) continuous_const
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq (by fun_prop) continuous_const
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq (by fun_prop) continuous_const

theorem NodeSystemClosed.proof : NodeSystemClosed.Stmt := by
  intro d n b N ι C₀ B ρ l li
  have hs : {q : (CellMap d n × Matrix (InnerNode d b N) (Terminal d n) ℝ) ×
      (RefinedMap d n b N × (ι → RefinedMap d n b N)) | IsNetwork q.2.1 ∧
        (∀ i, IsNetwork (q.2.2 i)) ∧ IsNodeSystem C₀ B ρ l li q.1.1 q.1.2 q.2.1 q.2.2} =
      {q | IsNetwork q.2.1} ∩ ({q | ∀ i, IsNetwork (q.2.2 i)} ∩
      ({q | ∀ (mc mh : ℕ) (D : NodeTest d n b N mc mh) (zh : RefinedVertex d n b N → Volt mc),
        D.IsAdmissible (B * l)⁻¹ N → areaMean (onTerminals zh) = 0 →
          0 ≤ D.load B zh q.2.1 + (parentBias C₀ (l / ρ) q.1.1 q.1.2 D zh + D.defect B)} ∩
       {q | ∀ (i : ι) (mc mh : ℕ) (D : NodeTest d n b N mc mh)
        (y : RefinedVertex d n b N → Volt mc), D.IsAdmissible (B * li i)⁻¹ (nodeDepth (li i)) →
          areaMean (onTerminals y) = 0 →
          0 ≤ D.load B y (q.2.2 i) + D.parentLoad (li i / l) y q.2.1 + D.defect B})) := by
    ext q
    exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩
  rw [hs]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · exact isClosed_network.preimage (by fun_prop)
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_network.preimage (by fun_prop)
  · simp only [Set.ofPred_forall]
    refine isClosed_iInter fun mc => isClosed_iInter fun mh => isClosed_iInter fun D =>
      isClosed_iInter fun zh => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le continuous_const ?_
    simp only [NodeTest.load, parentBias, nodeEnergy, nodeDeviation, nodeMean, energy, pairing]
    fun_prop
  · simp only [Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun mc => isClosed_iInter fun mh =>
      isClosed_iInter fun D => isClosed_iInter fun y => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => isClosed_le continuous_const ?_
    simp only [NodeTest.load, NodeTest.parentLoad, energy, pairing]
    fun_prop

end HDHC
