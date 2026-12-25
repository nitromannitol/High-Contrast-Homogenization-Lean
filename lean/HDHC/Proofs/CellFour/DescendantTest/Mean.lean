module

public import HDHC.Proofs.Cell.BoxPoincare
public import HDHC.Proofs.Cell.CellContacts
public import HDHC.Proofs.Cell.PatchPairing.Elliptic
public import HDHC.Proofs.Cell.TraceExists
public import HDHC.Defs.Cell.RefinedFields
public import HDHC.Defs.Network.Facts
public import HDHC.Statements.Cell.CheckTools

/-!
# The mean of the trace on the boundary of the unit cell

Helpers for `HDHC.DescendantTest.Stmt` and `HDHC.DescendantFlux.Stmt`. The area mean of the averages
of the trace over the squares does not depend on the mesh. By (3.2) it differs from the mean of the
solution in the cell by at most `c H √(ρ E)`.
-/

@[expose] public section

open MeasureTheory

namespace HDHC.CellB.DescendantTest

variable {d m : ℕ}

/-- The mean of the trace on the boundary of the unit cell, for each component. -/
noncomputable def traceMean (g : Fin m → Vec d → ℝ) : Volt m :=
  WithLp.toLp 2 fun i =>
    (2 * (d : ℝ))⁻¹ * ∫ y, g i y ∂(unitCell (0 : Fin d → ℤ)).toBox.surface

/-- The area mean of the averages over the squares is the mean of the trace. -/
theorem areaMean_averages {k : ℕ} {g : Fin m → Vec d → ℝ}
    (hg : ∀ i, Integrable (g i) (unitCell (0 : Fin d → ℤ)).toBox.surface)
    {z : Terminal d k → Volt m} (hz : ∀ x i, z x i =
      ((unitCell 0).toBox.surface.real ((unitCell 0).square x))⁻¹ *
        ∫ y in (unitCell 0).square x, g i y ∂(unitCell 0).toBox.surface) :
    areaMean z = traceMean g := by
  refine PiLp.ext fun i => ?_
  rw [← areaMean_component]
  obtain ⟨hV, hA⟩ := CellContacts.proof d (unitCell 0) one_pos k 1 one_pos
  change _ = (2 * (d : ℝ))⁻¹ * ∫ y, g i y ∂(unitCell (0 : Fin d → ℤ)).toBox.surface
  rw [hV.integral_eq_sum (hg i), areaMean, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have e : (unitCell (0 : Fin d → ℤ)).toBox.surface.real ((unitCell 0).square x) =
      contactArea d k := by rw [hA x]; simp [unitCell]
  rw [hz, e, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (contactArea_pos d k).ne', one_mul]
  rfl

/-- The area of the boundary of the unit cell. -/
theorem surface_univ :
    (unitCell (0 : Fin d → ℤ)).toBox.surface.real Set.univ = 2 * d := by
  obtain ⟨hV, hA⟩ := CellContacts.proof d (unitCell 0) one_pos 0 1 one_pos
  have h := hV.integral_eq_sum (F := fun _ => (1 : ℝ)) (integrable_const _)
  simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ] at h
  rw [h, ← sum_contactArea d 0]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact (hA x).trans (by simp [unitCell])

theorem nondegenerate_unitCell : (unitCell (0 : Fin d → ℤ)).toBox.IsNondegenerate := fun i => by
  simp [Cube.toBox, unitCell]; linarith

theorem vecDot_nonneg_ae (a : CoeffSpace d) (O : Box d) (G : Vec d → Vec d) :
    ∀ᵐ x ∂volume.restrict O.toSet, 0 ≤ vecDot (G x) (matVecMul (a.field x) (G x)) := by
  obtain ⟨-, lam, Lam, h⟩ := C6.isEllipticOn_coeff a O
  exact h.mono fun x hx => (mul_nonneg hx.1.le (vecNormSq_nonneg _)).trans (hx.2.2.1 _)

theorem integrable_energy (a : CoeffSpace d) {O : Box d} (u : H1Function O.toSet) :
    Integrable (fun x => vecDot (u.grad x) (matVecMul (a.field x) (u.grad x)))
      (volume.restrict O.toSet) :=
  integrable_vecDot u.memLp_grad ((C6.isEllipticOn_coeff a O).memLp_flux u.memLp_grad).1

theorem gradEnergy_eq_sum (a : CoeffSpace d) {O : Box d} (u : Fin m → H1Function O.toSet) :
    gradEnergy O.toSet a.field u =
      ∑ i, ∫ x in O.toSet, vecDot ((u i).grad x) (matVecMul (a.field x) ((u i).grad x)) :=
  integral_finsetSum _ fun i _ => integrable_energy a (u i)

theorem gradEnergy_nonneg (a : CoeffSpace d) {O : Box d} (u : Fin m → H1Function O.toSet) :
    0 ≤ gradEnergy O.toSet a.field u := by
  rw [gradEnergy_eq_sum]
  exact Finset.sum_nonneg fun i _ => integral_nonneg_of_ae (vecDot_nonneg_ae a O _)

/-- The distance of the two means, from (3.2) on the whole cell. -/
theorem norm_traceMean_sub_le (hd : 2 ≤ d) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ (ρ H : ℝ), 1 ≤ ρ → 1 ≤ H → ∀ a : CoeffSpace d,
      HasDescendantBound γ ρ H (unitCell 0) a →
        ∀ (m : ℕ) (u : Fin m → H1Function (unitCell (0 : Fin d → ℤ)).toBox.toSet)
          (g : Fin m → Vec d → ℝ), (∀ i, IsWeakSolution a.field (u i)) →
          (∀ i, IsTrace (unitCell 0).toBox (u i) (g i)) →
            ‖traceMean g - voltAverage (unitCell (0 : Fin d → ℤ)).toBox.toSet u‖ ≤
              c * H * √(ρ * gradEnergy (unitCell (0 : Fin d → ℤ)).toBox.toSet a.field u) := by
  obtain ⟨c, hc, hB⟩ := BoxPoincare.proof_of TraceExists.proof d hd γ h0 h1 1 le_rfl
  refine ⟨2 * c, by linarith, ?_⟩
  intro ρ H hρ hH a ha m
  have hd0 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set O := (unitCell (0 : Fin d → ℤ)).toBox with hO
  intro u g hu hg
  have hell := C6.isEllipticOn_coeff a O
  have hU : IsCellUnion (unitCell (0 : Fin d → ℤ)) (mesh 0) 1 O :=
    ⟨{unitCell 0}, by simp, by simp [IsTriadicDescendant.refl, unitCell, mesh], by simp [hO]⟩
  have key : ∀ i, (traceMean g - voltAverage O.toSet u) i ^ 2 ≤ 2 * c * H * (ρ *
      ∫ x in O.toSet, vecDot ((u i).grad x) (matVecMul (a.field x) ((u i).grad x))) := by
    intro i
    set t := (traceMean g - voltAverage O.toSet u) i with ht
    set p := volumeAverage O.toSet (u i).toFun with hp
    have hpair : IsCompatiblePair O.toSet
        (fun x => ((u i).grad x, matVecMul (a.field x) ((u i).grad x))) := by
      refine ⟨⟨u i, Filter.EventuallyEq.rfl⟩, (hell.memLp_flux (u i).memLp_grad).1, fun v => ?_⟩
      rw [← hu i v]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => dotProduct_comm _ _)
    have hP := hB ρ H hρ hH 0 a ha 0 O nondegenerate_unitCell hU (u i) (g i) _ (hg i) hpair p
      (Or.inl rfl)
    have hEn : ∫ x in O.toSet, pairEnergy (a.field x)
        ((u i).grad x, matVecMul (a.field x) ((u i).grad x)) =
          2 * ∫ x in O.toSet, vecDot ((u i).grad x) (matVecMul (a.field x) ((u i).grad x)) := by
      rw [← integral_const_mul]
      obtain ⟨-, lam, Lam, h⟩ := id hell
      exact integral_congr_ae (h.mono fun x hx =>
        C6.pairEnergy_flux (fun ξ hξ => C6.pos_of_elliptic hx hξ) _)
    rw [hEn] at hP
    simp only [mesh, pow_zero, inv_one, Real.one_rpow, mul_one, one_mul] at hP
    have h2 : 0 ≤ ∫ x in O.toSet, ((u i).toFun x - p) ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have hf : MemLp (fun y => g i y - p) 2 O.surface := (hg i).memL2.sub (memLp_const p)
    have hfi : Integrable (fun y => g i y - p) O.surface := hf.integrable one_le_two
    have hI : ∫ y, (g i y - p) ∂O.surface = 2 * d * t := by
      rw [integral_sub ((hg i).memL2.integrable one_le_two) (integrable_const _), integral_const,
        surface_univ, ht]
      change _ = 2 * d * ((2 * (d : ℝ))⁻¹ * (∫ y, g i y ∂O.surface) - p)
      rw [mul_sub, mul_inv_cancel_left₀ (by positivity), smul_eq_mul]
    have h3 : 0 ≤ ∫ y, ((g i y - p) - t) ^ 2 ∂O.surface := integral_nonneg fun _ => sq_nonneg _
    have e : ∫ y, ((g i y - p) - t) ^ 2 ∂O.surface =
        (∫ y, (g i y - p) ^ 2 ∂O.surface) - 2 * d * t ^ 2 := by
      have e1 : (fun y => ((g i y - p) - t) ^ 2) = fun y =>
          (g i y - p) ^ 2 - 2 * t * (g i y - p) + t ^ 2 := by funext y; ring
      have i2 : Integrable (fun y => (g i y - p) ^ 2 - 2 * t * (g i y - p)) O.surface :=
        hf.integrable_sq.sub (hfi.const_mul _)
      rw [e1, integral_add i2 (integrable_const _),
        integral_sub hf.integrable_sq (hfi.const_mul _), integral_const_mul, hI, integral_const,
        surface_univ, smul_eq_mul]
      ring
    rw [e] at h3
    nlinarith [sq_nonneg t]
  have hS := gradEnergy_nonneg a u
  have hsq : ‖traceMean g - voltAverage O.toSet u‖ ^ 2 ≤
      2 * c * H * (ρ * gradEnergy O.toSet a.field u) := by
    rw [EuclideanSpace.norm_sq_eq, gradEnergy_eq_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by rw [Real.norm_eq_abs, sq_abs]; exact key i
  have hK : 1 ≤ 2 * c * H := one_le_mul_of_one_le_of_one_le (by linarith) hH
  have hρS : 0 ≤ ρ * gradEnergy O.toSet a.field u := mul_nonneg (by linarith) hS
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (hsq.trans ?_)
  rw [mul_pow, Real.sq_sqrt hρS]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ hK two_ne_zero) hρS

end HDHC.CellB.DescendantTest
