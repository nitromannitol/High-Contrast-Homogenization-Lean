module

public import HDHC.Statements.Network.ReductionClosed
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.OrderClosed

/-!
# Proof of `ReductionClosed.Stmt`

Target: `ReductionClosed.Stmt`, input of the measurable form of P4.1(iii). All conditions are weak
inequalities and equalities between continuous functions of the maps.
-/

public section

open Matrix

namespace HDHC

private theorem continuous_pairing {d n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (g f : Terminal d n → V) :
    Continuous fun P : CellMap d n => pairing P g f := by
  unfold pairing
  fun_prop

theorem isClosed_setOf_isNetwork {X : Type*} [Fintype X] :
    IsClosed {P : Matrix X X ℝ | IsNetwork P} := by
  have : {P : Matrix X X ℝ | IsNetwork P} = {P | (∀ x y, x ≠ y → P x y ≤ 0) ∧
      (∀ x, ∑ y, P x y = 0) ∧ (∀ y, ∑ x, P x y = 0)} := by
    ext P
    exact ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  rw [this]
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) continuous_const
  · exact isClosed_iInter fun x => isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_iInter fun x => isClosed_eq (by fun_prop) continuous_const

private theorem isClosed_setOf_isTestRegular (d n : ℕ) (l B : ℝ) :
    IsClosed {P : CellMap d n | IsTestRegular l B P} := by
  have : {P : CellMap d n | IsTestRegular l B P} = {P | IsNetwork P} ∩
      {P | (∀ z : Terminal d n → ℝ, areaNormSq (fun x => z x - areaMean z) ≤ B * energy P z) ∧
        ∀ (m : ℕ) (z : Terminal d n → Volt m) (δ : ℝ) (G : Vec d → Volt m → Volt m), 0 ≤ δ →
          IsTestFunction (B * l)⁻¹ 1 δ G →
          |pairing P (fun x => G x.point (z x)) z|
            ≤ 4 * (energy P z + ‖areaMean z‖ ^ 2 + δ ^ 2)} := by
    ext P
    exact ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  rw [this]
  refine isClosed_setOf_isNetwork.inter ?_
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter ?_ ?_
  · exact isClosed_iInter fun z => isClosed_le continuous_const
      (continuous_const.mul (continuous_pairing z z))
  · exact isClosed_iInter fun m => isClosed_iInter fun z => isClosed_iInter fun δ =>
      isClosed_iInter fun G => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (continuous_pairing _ _).abs
        (continuous_const.mul
          (((continuous_pairing z z).add continuous_const).add continuous_const))

theorem ReductionClosed.proof : ReductionClosed.Stmt := by
  intro d n l B t
  refine ⟨isClosed_setOf_isTestRegular d n l B, ?_⟩
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun z => isClosed_iInter fun f => isClosed_le continuous_const
    ((((continuous_const.mul ((continuous_pairing z z).comp continuous_fst)).add
      ((continuous_pairing f f).comp continuous_snd)).add
      ((continuous_pairing z f).comp continuous_snd)).add
      (continuous_const.mul ((continuous_pairing f z).comp continuous_fst)))

end HDHC
