module

public import HDHC.Statements.CellFour.InnerMeanBound
public import HDHC.Statements.CellFour.LayerMass
public import HDHC.Proofs.CellFour.LayerMass
import HDHC.Defs.Network.Facts
import HDHC.Proofs.Cell.Closing
import HDHC.Proofs.CellFour.NodeCubes
import HDHC.Proofs.Cell.ForwardMeanMeasurable

/-!
# Proof of `InnerMeanBound.Stmt`

The area bound is (3.3), component by component. A mean over a cube of side `h_1` is at most
`h_1^{-d/2}` times the `L²` norm over the cell, and that norm is (3.15) in the layer of width `1`,
which is `LayerMass.Stmt`.
-/

@[expose] public section

open MeasureTheory Matrix

namespace HDHC

/-- The square of the mean over a cube is at most the mean of the square. -/
theorem CellC.InnerMeanBound.average_sq {d : ℕ} (D : Cube d) (hD : 0 < D.side) {u : Vec d → ℝ}
    (hu : MemLp u 2 (volume.restrict D.toSet)) :
    D.side ^ d * volumeAverage D.toSet u ^ 2 ≤ ∫ x in D.toSet, u x ^ 2 := by
  have : IsFiniteMeasure (volume.restrict D.toSet) :=
    ⟨by
      rw [Measure.restrict_apply_univ, ← D.toBox_toSet]
      exact lt_top_iff_ne_top.2 D.toBox.volume_ne_top⟩
  have hv : (volume.restrict D.toSet).real Set.univ = D.side ^ d := by
    rw [measureReal_restrict_apply_univ, measureReal_def, D.volume_toSet, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hD.le]
  have hvol : (volume D.toSet).toReal = D.side ^ d := by
    rw [← hv, measureReal_restrict_apply_univ, measureReal_def]
  have hV : 0 < D.side ^ d := pow_pos hD d
  set m := volumeAverage D.toSet u with hm
  have hint : ∫ x in D.toSet, u x = D.side ^ d * m := by
    rw [hm, volumeAverage, hvol, ← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul]
  have h0 : 0 ≤ ∫ x in D.toSet, (u x - m) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have i1 : Integrable u (volume.restrict D.toSet) := hu.integrable one_le_two
  have i2 := hu.integrable_sq
  have e : ∫ x in D.toSet, (u x - m) ^ 2 =
      (∫ x in D.toSet, u x ^ 2) - D.side ^ d * m ^ 2 := by
    have e1 : (fun x => (u x - m) ^ 2) = fun x => u x ^ 2 - 2 * m * u x + m ^ 2 := by
      funext x; ring
    have i3 : Integrable (fun x => u x ^ 2 - 2 * m * u x) (volume.restrict D.toSet) :=
      i2.sub (i1.const_mul _)
    rw [e1, integral_add i3 (integrable_const _), integral_sub i2 (i1.const_mul _),
      integral_const_mul, hint, integral_const, hv, smul_eq_mul]
    ring
  linarith

/-- (3.3) for a voltage with several components and mean zero. -/
theorem CellC.InnerMeanBound.areaNorm {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ (ρ H : ℝ), 1 ≤ ρ → 1 ≤ H → ∀ a : CoeffSpace d,
      HasDescendantBound γ ρ H (unitCell 0) a → ∀ n : ℕ, 1 ≤ n → ∀ Λ : CellMap d n,
        IsCellRobinMap a.field 0 Λ → ∀ (m : ℕ) (v : Terminal d n → Volt m), areaMean v = 0 →
          areaNormSq v ≤ c * H * energy (ρ • Λ) v := by
  obtain ⟨c, hc, h⟩ := RobinMean.proof d hd γ h0 h1
  refine ⟨c, hc, fun ρ H hρ hH a ha n hn Λ hΛ m v hv => ?_⟩
  have hmean : ∀ i, areaMean (fun x => v x i) = 0 := by
    intro i
    have := congrArg (fun w : Volt m => w i) hv
    simpa [areaMean] using this
  have hsum : areaNormSq v = ∑ i, areaNormSq (fun x => v x i) := by
    simp only [areaNormSq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
  rw [hsum, energy_eq_sum_components, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have := h ρ H hρ hH 0 a ha n hn Λ hΛ (fun x => v x i)
  simpa [hmean i] using this

theorem InnerMeanBound.proof_of (hL : LayerMass.Stmt) : InnerMeanBound.Stmt := by
  intro d hd γ h0 h1 b
  have : NeZero d := ⟨by omega⟩
  obtain ⟨c₁, hc₁, hA⟩ := CellC.InnerMeanBound.areaNorm hd h0 h1
  obtain ⟨c₂, hc₂, hM⟩ := hL d hd γ h0 h1
  set S : ℝ := ((3 : ℝ) ^ b) ^ d with hS
  have hS1 : 1 ≤ S := one_le_pow₀ (one_le_pow₀ (by norm_num))
  set c := c₁ + S * c₂ with hc
  have hc1 : 1 ≤ c := le_add_of_le_of_nonneg hc₁ (by positivity)
  refine ⟨c, hc1, fun ρ H hρ hH a ha n N hn Λ hΛ Mm hMm m v hv => ⟨?_, fun p hp => ?_⟩⟩
  all_goals
    have hE : 0 ≤ energy (ρ • Λ) v := by
      have h := (areaNormSq_nonneg v).trans (hA ρ H hρ hH a ha n hn Λ hΛ m v hv)
      exact nonneg_of_mul_nonneg_right h (by positivity)
  · refine (hA ρ H hρ hH a ha n hn Λ hΛ m v hv).trans (mul_le_mul_of_nonneg_right ?_ hE)
    have hcH : 1 ≤ c * H := one_le_mul_of_one_le_of_one_le hc1 hH
    calc c₁ * H ≤ c * H := by
          refine mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by linarith)
      _ ≤ (c * H) ^ 2 := le_self_pow₀ hcH two_ne_zero
  · choose u g hu hmean using fun i : Fin m => hMm fun x => v x i
    set D := p.cube with hDdef
    have hside : D.side = mesh b := by
      change mesh (b * p.depth) = mesh b
      rw [hp, mul_one]
    have hDpos : 0 < D.side := by rw [hside]; exact C6.mesh_pos b
    have hsub : D.toSet ⊆ (unitCell (0 : Fin d → ℤ)).toSet :=
      C3.toSet_subset_of_isTriadicDescendant ((NodeCubes.proof d b).1 N p) one_pos
    obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = √(energy (ρ • Λ) v) := ⟨_, rfl⟩
    have hMM : M ^ 2 = energy (ρ • Λ) v := by rw [hMdef]; exact Real.sq_sqrt hE
    have hM0 : 0 ≤ M := hMdef ▸ Real.sqrt_nonneg _
    have hmass := hM ρ H hρ hH a ha n hn Λ hΛ m v M hv hMdef.ge u g hu 0
    have hcell : boundaryLayer d (mesh 0) = (unitCell (0 : Fin d → ℤ)).toSet := by
      ext x
      refine ⟨fun h => h.1, fun h => ⟨h, ⟨0, by omega⟩, ?_⟩⟩
      have h0 : mesh 0 = 1 := by simp [mesh]
      rw [h0]
      have := abs_nonneg (x ⟨0, by omega⟩)
      linarith
    rw [hcell, hMM, show mesh 0 = 1 by simp [mesh], mul_one] at hmass
    have hmemD : ∀ i, MemLp (u i).toFun 2 (volume.restrict D.toSet) := fun i => by
      exact (u i).memL2.mono_measure (Measure.restrict_mono
        (hsub.trans (Cube.toBox_toSet _).symm.subset) le_rfl)
    have hmemQ : ∀ i, MemLp (u i).toFun 2
        (volume.restrict (unitCell (0 : Fin d → ℤ)).toSet) := fun i =>
      (u i).memL2.mono_measure (Measure.restrict_mono (Cube.toBox_toSet _).symm.subset le_rfl)
    have : IsFiniteMeasure (volume.restrict (unitCell (0 : Fin d → ℤ)).toSet) :=
      ⟨by
        rw [Measure.restrict_apply_univ, ← Cube.toBox_toSet]
        exact lt_top_iff_ne_top.2 (unitCell (0 : Fin d → ℤ)).toBox.volume_ne_top⟩
    have hZ : MemLp (valueOf u) 2 (volume.restrict (unitCell (0 : Fin d → ℤ)).toSet) := by
      refine MemLp.of_eval_piLp fun i => ?_
      exact hmemQ i
    have hsq : ∫ x in (unitCell (0 : Fin d → ℤ)).toSet, ∑ i, (u i).toFun x ^ 2 ≤
        c₂ * H ^ 2 * energy (ρ • Λ) v := by
      refine le_trans ?_ hmass
      refine integral_mono (integrable_finsetSum _ fun i _ => (hmemQ i).integrable_sq)
        (((memLp_const M).add hZ.norm).integrable_sq) fun x => ?_
      have e : ∑ i, (u i).toFun x ^ 2 = ‖valueOf u x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ => by
          rw [Real.norm_eq_abs, sq_abs]; rfl
      rw [e]
      exact pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left hM0) 2
    have hnode : ‖nodeMean Mm v p‖ ^ 2 ≤ S * (c₂ * H ^ 2 * energy (ρ • Λ) v) := by
      have hval : ∀ i, nodeMean Mm v p i = volumeAverage D.toSet (u i).toFun := by
        intro i
        rw [hmean i p]
        simp [nodeMean, mulVec, dotProduct]
      have h1 : D.side ^ d * ‖nodeMean Mm v p‖ ^ 2 ≤ c₂ * H ^ 2 * energy (ρ • Λ) v := by
        rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine le_trans (Finset.sum_le_sum (g := fun i => ∫ x in D.toSet, (u i).toFun x ^ 2)
          fun i _ => ?_) (le_trans ?_ hsq)
        · rw [Real.norm_eq_abs, sq_abs, hval i]
          exact CellC.InnerMeanBound.average_sq D hDpos (hmemD i)
        · rw [integral_finsetSum _ fun i _ => (hmemQ i).integrable_sq]
          exact Finset.sum_le_sum fun i _ => setIntegral_mono_set (hmemQ i).integrable_sq
            (Filter.Eventually.of_forall fun _ => sq_nonneg _) hsub.eventuallyLE
      have h2 : S * D.side ^ d = 1 := by
        rw [hS, hside, ← mul_pow, C6.three_pow_mul_mesh, one_pow]
      calc ‖nodeMean Mm v p‖ ^ 2 = S * (D.side ^ d * ‖nodeMean Mm v p‖ ^ 2) := by
            rw [← mul_assoc, h2, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (hnode.trans ?_)
    rw [mul_pow, mul_pow, Real.sq_sqrt hE, ← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) hE
    have h3 : S * c₂ ≤ c := le_add_of_nonneg_left (by linarith)
    exact h3.trans (le_self_pow₀ hc1 two_ne_zero)

theorem InnerMeanBound.proof : InnerMeanBound.Stmt := InnerMeanBound.proof_of LayerMass.proof

end HDHC
