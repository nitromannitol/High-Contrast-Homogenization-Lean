module

public import HDHC.Statements.Cell.TraceExists
public import HDHC.Proofs.Cell.TraceUnique
public import HDHC.Proofs.Cell.TraceExists.Limit

/-!
# `TraceExists`: existence of the trace, and its bound

Target `HDHC.TraceExists.Stmt`.
-/

public section

open MeasureTheory Filter

namespace HDHC

open TraceBasic

theorem TraceExists.proof : TraceExists.Stmt := by
  intro d O hO
  have hex : ∀ u : H1Function O.toSet, ∃ g : Vec d → ℝ, IsTrace O u g ∧
      ∀ s : ℝ, 0 < s → (∀ i, s ≤ O.hi i - O.lo i) →
        ∫ x, g x ^ 2 ∂O.surface ≤
          3 * d / s * (∫ x in O.toSet, u.toFun x ^ 2) +
            s * ∫ x in O.toSet, vecNormSq (u.grad x) := by
    intro u
    obtain ⟨φ, hφ, h0, h1⟩ := exists_smooth_approx hO u
    obtain ⟨g, hg, -, hb⟩ := exists_trace_limit hO u hφ h0 h1
    exact ⟨g, hg, hb⟩
  refine ⟨fun u => (hex u).imp fun _ h => h.1, ?_⟩
  obtain ⟨r, hr, hrl⟩ := exists_le_side hO
  refine ⟨max (3 * d / r) r, fun u g hg δ hδ hδ1 => ?_⟩
  obtain ⟨g', hg', hb⟩ := hex u
  have he : g =ᵐ[O.surface] g' :=
    (TraceUnique.proof d O hO).1 u u g g' hg hg' (EventuallyEq.refl _ _)
  have h1 : ∫ x, g x ^ 2 ∂O.surface = ∫ x, g' x ^ 2 ∂O.surface := by
    refine integral_congr_ae ?_
    filter_upwards [he] with x hx
    rw [hx]
  have h2 : δ * r ≤ r := mul_le_of_le_one_left hr.le hδ1
  rw [h1]
  refine (hb (δ * r) (mul_pos hδ hr) fun i => h2.trans (hrl i)).trans ?_
  have hA : 0 ≤ ∫ x in O.toSet, u.toFun x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ ∫ x in O.toSet, vecNormSq (u.grad x) :=
    integral_nonneg fun x => vecNormSq_nonneg _
  have e : 3 * d / (δ * r) = 3 * d / r * δ⁻¹ := by ring
  rw [e, mul_add, mul_assoc, ← mul_assoc (max _ _) δ]
  refine add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (mul_nonneg (inv_nonneg.2 hδ.le) hA)) (mul_le_mul_of_nonneg_right ?_ hB)
  rw [mul_comm δ r]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le

end HDHC
