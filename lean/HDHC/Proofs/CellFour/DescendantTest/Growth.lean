module

public import HDHC.Proofs.CellFour.DescendantTest.Dilation
public import HDHC.Defs.Cell.SanityTrace
public import HDHC.Defs.Network.Facts

/-!
# Linear growth of a test from its Lipschitz bounds

Helpers for `HDHC.DescendantTest.Stmt` and `HDHC.DescendantFlux.Stmt`. The Lipschitz bounds of a
smooth map in the open cell give the bounds of its derivatives in the closed cell.
-/

@[expose] public section

open Filter Topology

namespace HDHC.CellB.DescendantTest

variable {d m : ℕ}

theorem closure_openCell :
    closure (unitCell (0 : Fin d → ℤ)).toBox.toSet = closedCell d := by
  have h : ∀ i, (unitCell (0 : Fin d → ℤ)).toBox.lo i ≠ (unitCell (0 : Fin d → ℤ)).toBox.hi i := by
    intro i
    rw [unitCell_lo, unitCell_hi]
    norm_num
  rw [← closedSet_unitCell, Box.toSet_eq_pi, closure_pi_set, Box.closedSet_eq_Icc,
    ← Set.pi_univ_Icc]
  exact Set.pi_congr rfl fun i _ => closure_Ioo (h i)

theorem openCell_subset : (unitCell (0 : Fin d → ℤ)).toBox.toSet ⊆ closedCell d := by
  rw [← closure_openCell]; exact subset_closure

theorem contDiff_space {F : Vec d → Volt m → ℝ} (hF : IsSmoothMap F) (b : Volt m) :
    ContDiff ℝ (⊤ : ℕ∞) fun y => F y b :=
  hF.comp (contDiff_id.prodMk contDiff_const)

theorem contDiff_volt {F : Vec d → Volt m → ℝ} (hF : IsSmoothMap F) (x : Vec d) :
    ContDiff ℝ (⊤ : ℕ∞) (F x) :=
  hF.comp (contDiff_const.prodMk contDiff_id)

/-- A map with Lipschitz constant `L` in the voltage, and `K (1 + |b|)` in the space, has linear
growth. -/
theorem hasLinearGrowth {F : Vec d → Volt m → ℝ} (hF : IsSmoothMap F) {L K : ℝ} (hL : 0 ≤ L)
    (hK : 0 ≤ K) (h1 : ∀ x ∈ closedCell d, ∀ b b', |F x b - F x b'| ≤ L * ‖b - b'‖)
    (h2 : ∀ x ∈ closedCell d, ∀ y ∈ closedCell d, ∀ b,
      |F x b - F y b| ≤ K * (1 + ‖b‖) * ‖x - y‖) :
    HasLinearGrowth (closedCell d) L K F := by
  refine ⟨fun x hx b => norm_fderiv_le_of_lip' ℝ hL (Eventually.of_forall fun b' => h1 x hx b' b),
    fun x hx b => ?_⟩
  have hK' : 0 ≤ K * (1 + ‖b‖) := by positivity
  have hcl : IsClosed {y : Vec d | ‖fderiv ℝ (fun y => F y b) y‖ ≤ K * (1 + ‖b‖)} :=
    isClosed_le ((contDiff_space hF b).continuous_fderiv (by simp)).norm continuous_const
  refine hcl.closure_subset_iff.2 (fun y hy => ?_) (closure_openCell (d := d) ▸ hx)
  refine norm_fderiv_le_of_lip' ℝ hK' ?_
  filter_upwards [(Box.isOpen_toSet _).mem_nhds hy] with y' hy'
  exact h2 y' (openCell_subset hy') y (openCell_subset hy) b

theorem eucDist_le (x y : Vec d) : eucDist x y ≤ √d * ‖x - y‖ := by
  have h : vecNormSq (x - y) ≤ d * ‖x - y‖ ^ 2 := by
    have e : (d : ℝ) * ‖x - y‖ ^ 2 = ∑ _i : Fin d, ‖x - y‖ ^ 2 := by simp
    have e0 : vecNormSq (x - y) = ∑ i, (x - y) i ^ 2 := by simp only [vecNormSq, vecDot, sq]
    rw [e, e0]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : |(x - y) i| ≤ ‖x - y‖ := norm_le_pi_norm (x - y) i
    have h2 := pow_le_pow_left₀ (abs_nonneg ((x - y) i)) h1 2
    rw [sq_abs] at h2
    exact h2
  refine (Real.sqrt_le_sqrt h).trans_eq ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (norm_nonneg _)]

end HDHC.CellB.DescendantTest
