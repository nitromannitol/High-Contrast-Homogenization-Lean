module

public import HDHC.Proofs.Walk.EquilibriumFunction
public import HDHC.Proofs.Walk.GlobalNetwork
public import HDHC.Proofs.Walk.PlateVoltage.Positions

/-!
# The signs of a plate voltage

The clauses that need no bound (c4): every plate voltage of a field of irreducible networks has
values in `[0, 1]`, and `h 𝖠h ≥ 0`, `(h - 1) 𝖠h ≥ 0`. `isPlate_bounds` is used for the speed masses,
whose plates are only known to exist.
-/

public section

open scoped ENNReal NNReal

namespace HDHC.W3

variable {d n : ℕ}

theorem isPlate_bounds (hd : 1 ≤ d) {A : (Fin d → ℤ) → CellMap d n} (hA : ∀ z, IsNetwork (A z))
    (hi : ∀ z, IsIrreducible (A z)) {z : Fin d → ℤ} {h : Contact d n → ℝ}
    (hh : IsPlate (globalNet A) z h) (x : Contact d n) :
    0 ≤ h x ∧ h x ≤ 1 ∧ 0 ≤ h x * (globalNet A).op h x ∧
      0 ≤ (h x - 1) * (globalNet A).op h x := by
  have hreg := isRegular_globalNet hA
  have := infinite_contact (n := n) hd
  set D : Set (Contact d n) := {x | ‖x.point - intVec z‖ ≤ 10 * d}
  set D₀ : Set (Contact d n) := {x | ‖x.point - intVec z‖ < 100 * d}
  have h10 : (10 : ℝ) * d < 100 * d := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    linarith only [this]
  have hDD : D ⊆ D₀ := fun x hx => lt_of_le_of_lt hx h10
  have hfin : D₀.Finite :=
    (finite_contacts_dist z (100 * d)).subset fun x (hx : _ < _) => hx.le
  obtain ⟨g, -, hg⟩ := EquilibriumFunction.proof (Fin d → ℤ) (Contact d n) Unit
    (fun _ => globalNet A) (fun _ => hreg) (fun _ => globalNet_const_of_energy hd hA hi)
    (fun _ _ _ => measurable_const) D D₀ hDD hfin
  obtain ⟨⟨h1, h0, hharm⟩, huniq, hbd⟩ := hg ()
  have he : h = g () := huniq h hh.one (fun x hx => hh.zero x (not_lt.1 hx))
    fun x hx => hh.harmonic x (not_le.1 hx.2) hx.1
  rw [← he] at h1 h0 hharm hbd
  refine ⟨(hbd x).1, (hbd x).2.1, (hbd x).2.2, ?_⟩
  by_cases hxD : x ∈ D
  · rw [h1 x hxD, sub_self, zero_mul]
  by_cases hx0 : x ∈ D₀
  · rw [hharm x ⟨hx0, hxD⟩, mul_zero]
  rw [h0 x hx0, zero_sub, neg_one_mul, neg_nonneg, op_eq_sum hreg]
  refine Finset.sum_nonpos fun e _ => mul_nonpos_of_nonneg_of_nonpos (NNReal.coe_nonneg _) ?_
  rw [h0 x hx0, zero_sub, neg_nonpos]
  exact (hbd e.2).1

end HDHC.W3
