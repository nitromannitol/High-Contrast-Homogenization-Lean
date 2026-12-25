module

public import HDHC.Proofs.CellFour.InteriorTestSmooth.Contacts
public import HDHC.Proofs.CellFour.InteriorTestSmooth.Identity

/-!
# Helpers for `InteriorTestSmooth`: the pairing with the Robin map

The pairing of a vector voltage with the Robin map is written with the trace of the extension, for
every component. The contact part of the energy is at most the energy, and the area norm is bounded
with (3.3).
-/

@[expose] public section

open MeasureTheory Matrix

namespace HDHC.CellD.InteriorTestSmooth

variable {d n m : ℕ}

theorem pairing_eq_sum_components {X : Type*} [Fintype X] (Λ : Matrix X X ℝ)
    (w z : X → Volt m) :
    pairing Λ w z = ∑ i, pairing Λ (fun x => w x i) (fun x => z x i) := by
  simp only [pairing, PiLp.inner_apply, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_comm

section Robin

variable [NeZero d] {a : CoeffSpace d} {Λ : CellMap d n}
  {v : Terminal d n → Volt m} {Z : Fin m → H1Function (unitCell (0 : Fin d → ℤ)).toBox.toSet}
  {g : Fin m → Vec d → ℝ}

theorem robin_energy (hΛ : IsCellRobinMap a.field 0 Λ)
    (hZ : ∀ i, IsForwardExtension (unitCell 0).toBox ((unitCell 0).contacts n (mesh n)⁻¹)
      a.field (fun x => v x i) (Z i) (g i)) (i : Fin m) :
    (∀ x, (Λ *ᵥ fun x => v x i) x = (mesh n)⁻¹ *
      ∫ y in (unitCell (0 : Fin d → ℤ)).square x, (v x i - g i y)
        ∂(unitCell (0 : Fin d → ℤ)).toBox.surface) ∧
    ∑ x : Terminal d n, (mesh n)⁻¹ * ∫ y in (unitCell (0 : Fin d → ℤ)).square x,
      (v x i - g i y) ^ 2 ∂(unitCell (0 : Fin d → ℤ)).toBox.surface ≤
        energy Λ fun x => v x i := by
  obtain ⟨h1, h2, -⟩ := RobinEnergy.proof d (unitCell 0).toBox
    (PatchTestsAux.unitCell_nondegenerate 0) a.field (PatchTestsAux.isEllipticOn_cell a 0)
    (Terminal d n) ((unitCell 0).contacts n (mesh n)⁻¹)
    (CellContacts.proof d (unitCell 0) one_pos n (mesh n)⁻¹ (inv_pos.2 (mesh_pos n))).1 Λ hΛ
    (fun x => v x i) (Z i) (g i) (hZ i)
  refine ⟨h1, ?_⟩
  rw [h2]
  exact le_add_of_nonneg_left
    (integral_nonneg_of_ae (PatchTestsAux.integrable_dirichlet a 0 (Z i)).2)

theorem contactPart_le (hΛ : IsCellRobinMap a.field 0 Λ)
    (hZ : ∀ i, IsForwardExtension (unitCell 0).toBox ((unitCell 0).contacts n (mesh n)⁻¹)
      a.field (fun x => v x i) (Z i) (g i)) : contactPart v g ≤ energy Λ v := by
  rw [energy_eq_sum_components]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ => (robin_energy hΛ hZ i).2)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_norm_sub_sq fun i => (hZ i).trace.memL2.restrict _, Finset.mul_sum]

/-- The pairing with a test at the terminals, minus the same expression with the trace. -/
theorem pairing_sub_eq (hΛ : IsCellRobinMap a.field 0 Λ)
    (hZ : ∀ i, IsForwardExtension (unitCell 0).toBox ((unitCell 0).contacts n (mesh n)⁻¹)
      a.field (fun x => v x i) (Z i) (g i)) {G : Vec d → Volt m → Volt m}
    (hG : ∀ i, MemLp (fun y => G y (voltOf g y) i) 2 (unitCell (0 : Fin d → ℤ)).toBox.surface) :
    pairing Λ (fun x => G x.point (v x)) v -
        ∑ i, ∑ x : Terminal d n, (mesh n)⁻¹ * ∫ y in (unitCell (0 : Fin d → ℤ)).square x,
          G y (voltOf g y) i * (v x i - g i y) ∂(unitCell (0 : Fin d → ℤ)).toBox.surface =
      ∑ x : Terminal d n, (mesh n)⁻¹ * ∫ y in (unitCell (0 : Fin d → ℤ)).square x,
        inner ℝ (v x - voltOf g y) (G x.point (v x) - G y (voltOf g y))
          ∂(unitCell (0 : Fin d → ℤ)).toBox.surface := by
  have hd : ∀ i (x : Terminal d n), MemLp (fun y => v x i - g i y) 2
      ((unitCell (0 : Fin d → ℤ)).toBox.surface.restrict ((unitCell 0).square x)) :=
    fun i x => (memLp_const (v x i)).sub ((hZ i).trace.memL2.restrict _)
  rw [pairing_eq_sum_components, ← Finset.sum_sub_distrib]
  simp only [pairing_eq_dotProduct, dotProduct, fun i => (robin_energy hΛ hZ i).1,
    ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e : ∀ y, inner ℝ (v x - voltOf g y) (G x.point (v x) - G y (voltOf g y)) =
      ∑ i, (G x.point (v x) i * (v x i - g i y) - G y (voltOf g y) i * (v x i - g i y)) := by
    intro y
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [PiLp.sub_apply, voltOf, RCLike.inner_apply, conj_trivial]
    ring
  have i1 : ∀ i, Integrable (fun y => G x.point (v x) i * (v x i - g i y))
      ((unitCell (0 : Fin d → ℤ)).toBox.surface.restrict ((unitCell 0).square x)) :=
    fun i => ((hd i x).integrable one_le_two).const_mul _
  have i2 : ∀ i, Integrable (fun y => G y (voltOf g y) i * (v x i - g i y))
      ((unitCell (0 : Fin d → ℤ)).toBox.surface.restrict ((unitCell 0).square x)) :=
    fun i => ((hG i).restrict _).integrable_mul (hd i x)
  simp only [e]
  rw [integral_finsetSum _ fun i _ => (i1 i).sub' (i2 i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_sub (i1 i) (i2 i), integral_const_mul]
  ring

end Robin

/-- (3.3) for a vector voltage with mean zero. -/
theorem areaNormSq_le_of_mean {c H : ℝ} {P : CellMap d n}
    (h : ∀ v : Terminal d n → ℝ, areaNormSq (fun x => v x - areaMean v) ≤ c * H * energy P v)
    {v : Terminal d n → Volt m} (hv : areaMean v = 0) : areaNormSq v ≤ c * H * energy P v := by
  rw [areaNormSq_eq_sum_components, energy_eq_sum_components, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa [areaMean_component, hv] using h fun x => v x i

/-- `2^N ε^{1/2} ≤ 1`, since `4 ≤ 3^b` and `b N ≤ n`. -/
theorem two_pow_mul_sqrt_mesh_le {γ : ℝ} {a₀ b N : ℕ} (hd : 2 ≤ d) (h : IsNodeScales d γ a₀ b)
    (hn : b * N ≤ n) : 2 ^ N * √(mesh n) ≤ 1 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (1 : ℝ) ≤ 3 ^ a₀ := one_le_pow₀ (by norm_num)
  have h2 : (4 : ℝ) ≤ 3 ^ b := by nlinarith [h.separated]
  have h3 : (4 : ℝ) ^ N ≤ 3 ^ n := by
    calc (4 : ℝ) ^ N ≤ (3 ^ b) ^ N := pow_le_pow_left₀ (by norm_num) h2 N
      _ = 3 ^ (b * N) := (pow_mul _ _ _).symm
      _ ≤ 3 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have h4 : (2 : ℝ) ^ N = √(4 ^ N) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul,
      Real.sqrt_sq (by positivity)]
  rw [h4, ← Real.sqrt_mul (by positivity), Real.sqrt_le_one, mesh, ← div_eq_mul_inv]
  exact (div_le_one (by positivity)).2 h3

end HDHC.CellD.InteriorTestSmooth
