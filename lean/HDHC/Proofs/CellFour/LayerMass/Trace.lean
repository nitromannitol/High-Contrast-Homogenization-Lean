module

public import HDHC.Defs.Cell.RefinedFields
public import HDHC.Defs.Network.Facts
public import HDHC.Proofs.Cell.Closing
public import HDHC.Proofs.CellFour.LayerMass.Cubes

/-!
# The trace of a forward extension on the boundary of the cell

Helper file of `HDHC.LayerMass.proof` ((3.15)): the patches cover the boundary, the Robin mean
inequality bounds the voltage and the energy identity bounds the mismatch.
-/

@[expose] public section

open MeasureTheory Set Matrix

namespace HDHC

namespace CellC.LayerMass

theorem trace_bound {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) :
    ∃ c : ℝ, 1 ≤ c ∧
      ∀ (ρ H : ℝ), 1 ≤ ρ → 1 ≤ H → ∀ a : CoeffSpace d,
        HasDescendantBound γ ρ H (unitCell 0) a → ∀ n : ℕ, 1 ≤ n → ∀ Λ : CellMap d n,
          IsCellRobinMap a.field 0 Λ → ∀ f : Terminal d n → ℝ, areaMean f = 0 →
            ∀ (u : H1Function (unitCell (0 : Fin d → ℤ)).toBox.toSet) (g : Vec d → ℝ),
              IsForwardExtension (unitCell 0).toBox ((unitCell 0).contacts n (mesh n)⁻¹)
                  a.field f u g →
                (∫ x, g x ^ 2 ∂(unitCell (0 : Fin d → ℤ)).toBox.surface) ≤
                    c * H * energy (ρ • Λ) f ∧
                  ρ * (∫ x in (unitCell (0 : Fin d → ℤ)).toBox.toSet,
                      vecDot (u.grad x) (matVecMul (a.field x) (u.grad x))) ≤
                    energy (ρ • Λ) f := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨c, hc, hM⟩ := RobinMean.proof d hd γ h0 h1
  refine ⟨2 * c + 2, by linarith, ?_⟩
  intro ρ H hρ hH a hBd n hn Λ hΛ f hf
  set O := (unitCell (0 : Fin d → ℤ)).toBox with hOdef
  intro u g hu
  have hO : O.IsNondegenerate := cell_nondegenerate
  have ha := RobinMean.ellipticOn_unitCell a (0 : Fin d → ℤ)
  have hεpos := mesh_pos n
  obtain ⟨hV, hA⟩ := CellContacts.proof d (unitCell 0) (by norm_num [unitCell]) n (mesh n)⁻¹
    (inv_pos.2 hεpos)
  obtain ⟨-, hen, -⟩ := RobinEnergy.proof d O hO a.field ha _ _ hV Λ hΛ f u g hu
  set D := ∫ y in O.toSet, vecDot (u.grad y) (matVecMul (a.field y) (u.grad y)) with hD
  have hD0 : 0 ≤ D := by
    obtain ⟨-, lam, Lam, hell⟩ := id ha
    refine integral_nonneg_of_ae (hell.mono fun x hx => ?_)
    refine le_trans ?_ (hx.2.2.1 (u.grad x))
    exact mul_nonneg hx.1.le (vecNormSq_nonneg _)
  set T := ∑ x, ∫ y in (unitCell (0 : Fin d → ℤ)).square x, (f x - g y) ^ 2 ∂O.surface with hT
  have hen' : energy Λ f = D + (mesh n)⁻¹ * T := by
    rw [hen, hT, Finset.mul_sum]; rfl
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun x _ => integral_nonneg fun _ => sq_nonneg _
  have hmesh : mesh n ≤ 1 := by
    unfold mesh; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hTle : T ≤ energy Λ f := by
    have : T ≤ (mesh n)⁻¹ * T := le_mul_of_one_le_left hT0 ((one_le_inv₀ hεpos).2 hmesh)
    linarith
  have hS0 : 0 ≤ energy Λ f := hT0.trans hTle
  have hDle : D ≤ energy Λ f := by
    have : 0 ≤ (mesh n)⁻¹ * T := by positivity
    linarith
  have hgm : MemLp g 2 O.surface := hu.trace.memL2
  have hsplit : ∫ y, g y ^ 2 ∂O.surface =
      ∑ x, ∫ y in (unitCell (0 : Fin d → ℤ)).square x, g y ^ 2 ∂O.surface :=
    hV.integral_eq_sum (F := fun y => g y ^ 2) hgm.integrable_sq
  have hv : areaNormSq f ≤ c * H * energy (ρ • Λ) f := by
    have h := hM ρ H hρ hH 0 a hBd n hn Λ hΛ f
    simpa only [hf, sub_zero] using h
  have hsum : ∫ y, g y ^ 2 ∂O.surface ≤ 2 * T + 2 * areaNormSq f := by
    rw [hsplit, hT]
    unfold areaNormSq
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have hfx : MemLp (fun y => f x - g y) 2 O.surface := (memLp_const (f x)).sub hgm
    have i1 := (hfx.integrable_sq).integrableOn (s := (unitCell (0 : Fin d → ℤ)).square x)
    have i2 := (hgm.integrable_sq).integrableOn (s := (unitCell (0 : Fin d → ℤ)).square x)
    have e1 : contactArea d n * ‖f x‖ ^ 2 =
        ∫ _ in (unitCell (0 : Fin d → ℤ)).square x, f x ^ 2 ∂O.surface := by
      rw [setIntegral_const, smul_eq_mul, hA x, Real.norm_eq_abs, sq_abs]; simp [unitCell]
    rw [e1, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (i1.const_mul 2) (integrable_const _)]
    refine integral_mono i2 ((i1.const_mul 2).add (integrable_const _)) fun y => ?_
    dsimp only
    nlinarith [sq_nonneg (2 * f x - g y)]
  have hE : energy (ρ • Λ) f = ρ * energy Λ f := energy_smul ρ Λ f
  have hle : energy Λ f ≤ energy (ρ • Λ) f := hE ▸ le_mul_of_one_le_left hS0 hρ
  have hρS : 0 ≤ energy (ρ • Λ) f := hS0.trans hle
  refine ⟨?_, hE ▸ mul_le_mul_of_nonneg_left hDle (by linarith)⟩
  have h2 : T ≤ H * energy (ρ • Λ) f :=
    (hTle.trans hle).trans (le_mul_of_one_le_left hρS hH)
  calc ∫ y, g y ^ 2 ∂O.surface ≤ 2 * T + 2 * areaNormSq f := hsum
    _ ≤ 2 * (H * energy (ρ • Λ) f) + 2 * (c * H * energy (ρ • Λ) f) := by gcongr
    _ = (2 * c + 2) * H * energy (ρ • Λ) f := by ring

end CellC.LayerMass

end HDHC
