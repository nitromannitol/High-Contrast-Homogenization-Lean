module

public import HDHC.Proofs.Compact.GeneralLoads.Cost
public import HDHC.Proofs.Compact.SmoothLoads.Basis

/-!
# Smooth loads for a general cost

Target `GeneralLoads.Stmt`, node C2g.

The proof is in the folder `GeneralLoads`: the partition of unity (`Partition`), Fourier series of
period two (`Fourier`, `Decay`), the family of corrections as a series of the given corrections of
the modes (`Series`), Parseval against the integrals of the load (`Bound`) and the variables `Z_k`
(`Quadratic`, `Cost`). The bounds hold for every sample.
-/

public section

open Matrix MeasureTheory
open scoped ENNReal ContDiff

namespace HDHC

open LoadK6 in
theorem GeneralLoads.proof : GeneralLoads.Stmt := by
  intro d m₀ hd
  obtain ⟨c₀, hc₀⟩ := exists_series_bounds d m₀ hd
  refine ⟨loadPlateau, contDiff_loadPlateau, ?_, fun ξ => ⟨loadPlateau_nonneg _,
    loadPlateau_le_one _⟩, fun G prof hG => ⟨fun q δ => max (prof q δ) 0 + G * d + c₀, ?_⟩⟩
  · refine tsupport_loadPlateau_subset.trans fun ξ hξ => ⟨(2 : ℝ) • ξ, ?_, ?_⟩
    · have e : vecNormSq ((2 : ℝ) • ξ) = 4 * vecNormSq ξ := by
        rw [← norm_toLp_sq, ← norm_toLp_sq, WithLp.toLp_smul, norm_smul, mul_pow, Real.norm_two]
        norm_num
      have h1 : vecNormSq ξ ≤ 13 / 64 := hξ
      rw [e]
      linarith
    · rw [zero_add, smul_mulVec, one_mulVec, smul_smul]
      norm_num
  intro n S _ _ Q _ net K T L form e hK hT hL hR hform Γ h y j hym hjm hc hbd hloc
  obtain ⟨β, hβ, hβf⟩ := exists_basis_coords form e hform
  have hΓ : 1 ≤ Γ := Real.one_le_rpow (by linarith) hG
  refine ⟨seriesFamily L β y j,
    isLoadFamily_series hbd hd hL (by omega) Q net hym hjm hc hloc, ?_⟩
  intro 𝒬 h𝒬 h0 cost hmom
  exact hc₀ G prof n S Q K T L form e β hG hK hT hL hR hβ hβf y j hym hjm hc hbd 𝒬 h𝒬
    (fun x z X hX => h0 x z X hX.1 hX.2) hmom

end HDHC
