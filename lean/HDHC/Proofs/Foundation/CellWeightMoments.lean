module

public import HDHC.Bridge.ScaleMoments
public import HDHC.Proofs.Foundation.CellWeightLocal
public import HDHC.Proofs.Foundation.CellWeightOrigin
public import HDHC.Statements.Foundation.CellWeightMoments

/-!
# `HDHC.CellWeightMoments.Stmt`: the moments of the weights `H_C`

Almost surely `H_{C_0} ≤ (3 max(1, 𝓢))^γ`, so the moment of order `n` of `H_{C_0}` is bounded by
that of order `γ n` of `3 max(1, 𝓢)`, `HDHC.ScaleMoments`. Stationarity gives the other cells.
-/

public section

open MeasureTheory

namespace HDHC

namespace F2

/-- The moment of the cell at the origin, with the constant chosen before the law. -/
private theorem exists_lintegral_cellWeight_origin_le {γ : ℝ} (hγ : 0 ≤ γ) {n : ℝ}
    (hn : 0 < n) :
    ∃ C₀ : ℝ, ∀ K : ℝ, 1 < K → ∀ (d : ℕ) [NeZero d] (P : Measure (CoeffSpace d))
      (E₀ : BlockMat d) (Ψ : ℝ → ℝ) (S : CoeffSpace d → ℝ), IsProbabilityMeasure P →
      CoarseEllipticity P E₀ γ K Ψ S →
        ∫⁻ a, cellWeight E₀ γ (unitCell 0) a ^ n ∂P ≤ ENNReal.ofReal ((2 * K) ^ C₀) := by
  have hbound : ∀ (d : ℕ) [NeZero d] (P : Measure (CoeffSpace d)) (E₀ : BlockMat d) (K : ℝ)
      (Ψ : ℝ → ℝ) (S : CoeffSpace d → ℝ), CoarseEllipticity P E₀ γ K Ψ S →
      ∀ᵐ a ∂P, cellWeight E₀ γ (unitCell 0) a ^ n ≤
        ENNReal.ofReal ((3 * max 1 (S a)) ^ (γ * n)) := by
    intro d _ P E₀ K Ψ S h
    filter_upwards [CellWeightOrigin.proof d P E₀ γ K Ψ S h] with a ha
    refine (ENNReal.rpow_le_rpow ha hn.le).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hn.le, ← Real.rpow_mul (by positivity)]
  rcases hγ.eq_or_lt with h0 | h0
  · refine ⟨0, fun K _ d _ P E₀ Ψ S _ h => ?_⟩
    rw [Real.rpow_zero, ENNReal.ofReal_one]
    refine (lintegral_mono_ae (g := fun _ => 1) ?_).trans_eq (by simp)
    filter_upwards [hbound d P E₀ K Ψ S h] with a ha
    simpa [← h0] using ha
  · obtain ⟨C₀, hC₀⟩ := ScaleMoments (γ * n) (mul_pos h0 hn)
    refine ⟨C₀, fun K hK d _ P E₀ Ψ S hP h => ?_⟩
    obtain ⟨⟨hi, hle⟩, -⟩ := hC₀ K hK d P E₀ γ Ψ S hP h
    refine (lintegral_mono_ae (hbound d P E₀ K Ψ S h)).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun a => by positivity)]
    exact ENNReal.ofReal_le_ofReal hle

end F2

theorem CellWeightMoments.proof : CellWeightMoments.Stmt := by
  intro γ hγ _ n hn
  obtain ⟨C₀, hC₀⟩ := F2.exists_lintegral_cellWeight_origin_le hγ hn
  refine ⟨C₀, fun K hK d _ P E₀ Ψ S h => ?_⟩
  have hm : ∀ z : Fin d → ℤ, Measurable fun a => cellWeight E₀ γ (unitCell z) a ^ n :=
    fun z => ((F2.measurable_cellWeight_local E₀ γ (unitCell z) one_pos).mono
      (F2.coeffSigma_le_of_subset (Set.subset_univ _)) le_rfl).pow_const n
  have hle : ∀ z : Fin d → ℤ,
      ∫⁻ a, cellWeight E₀ γ (unitCell z) a ^ n ∂P ≤ ENNReal.ofReal ((2 * K) ^ C₀) := by
    intro z
    have hz : MeasurePreserving (translateCoeff z) P P :=
      ⟨measurable_translateCoeff z, h.stationary z⟩
    simp_rw [F2.cellWeight_unitCell E₀ γ z]
    rw [hz.lintegral_comp (hm 0)]
    exact hC₀ K hK d P E₀ Ψ S h.isProbabilityMeasure h.coarse
  refine ⟨hle, ae_all_iff.2 fun z => ?_⟩
  filter_upwards [ae_lt_top (hm z) ((hle z).trans_lt ENNReal.ofReal_lt_top).ne] with a ha
  exact (ENNReal.rpow_lt_top_iff_of_pos hn).1 ha

end HDHC
