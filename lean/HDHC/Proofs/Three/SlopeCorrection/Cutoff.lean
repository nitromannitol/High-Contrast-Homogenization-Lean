module

public import HDHC.Defs.Three.Change
public import HDHC.Proofs.Three.SlopeCorrection.Jets
public import HDHC.Proofs.Compact.RadiusCovering.Geometry
import HDHC.Proofs.Compact.SmoothedGradient.Kernel
import HDHC.Proofs.Compact.KernelDerivative
import HDHC.Proofs.Compact.KernelMean
import HDHC.Proofs.Compact.MeanPotential.Means

/-!
# The cutoff `χ = P_L 1_𝒰` of a set of cells

Helpers for `SlopeCorrection.Stmt`: `χ = ellipsoidCut χ₀ L D` is smooth, its derivatives in the
coordinates of `L` are bounded by numbers that depend on the bump and the order only, and its
support is in the ellipsoids of radius four about the cells of `D`.
-/

public section

open MeasureTheory Matrix HDHC.CompactK2
open scoped ContDiff

namespace HDHC.H11

variable {d : ℕ}

theorem eLen_neg' (v : Vec d) : eLen (-v) = eLen v := by
  simp only [eLen, WithLp.toLp_neg, norm_neg]

theorem eLen_smul' (c : ℝ) (v : Vec d) : eLen (c • v) = |c| * eLen v := by
  simp only [eLen, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

theorem abs_kernelMean_le {χ₀ ψ : Vec d → ℝ} (hψ : Integrable ψ) {L : Mat d} (hL : 0 < L.det)
    {g : Vec d → ℝ} (hg : ∀ y, ‖g y‖ ≤ 1) (hψχ : ψ = χ₀) (x : Vec d) :
    ‖kernelMean ψ L g x‖ ≤ ∫ w, ‖χ₀ w‖ := by
  subst hψχ
  rw [kernelMean_eq_integral_comp ψ hL g x]
  refine norm_integral_le_of_norm_le hψ.norm (Filter.Eventually.of_forall fun w => ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hg _)

theorem exists_cut_bounds (d : ℕ) (hd : 1 ≤ d) (χ₀ : Vec d → ℝ) (hχ : IsBump χ₀) (h : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ L : Mat d, L.PosDef → ∀ D : Set (Fin d → ℤ),
      ContDiff ℝ ∞ (ellipsoidCut χ₀ L D) ∧
      (∀ k ≤ h, ∀ x, jet L (ellipsoidCut χ₀ L D) k x ≤ C) ∧
      ∀ x ∈ tsupport (ellipsoidCut χ₀ L D), ∃ z ∈ D, x ∈ ellipsoid (intVec z) ((4 : ℝ) • L) := by
  have hχs : HasCompactSupport χ₀ := MeanPotential.hasCompactSupport_bump hχ
  set B : ∀ k : ℕ, (Fin k → Fin d) → ℝ := fun k j => ∫ w, ‖coordDeriv 1 j χ₀ w‖ with hB
  have hB0 : ∀ k j, 0 ≤ B k j := fun k j => integral_nonneg fun _ => norm_nonneg _
  have hBs : ∀ k, 0 ≤ ∑ j : Fin k → Fin d, B k j := fun k =>
    Finset.sum_nonneg fun j _ => hB0 k j
  refine ⟨1 + ∑ k ∈ Finset.range (h + 1), ∑ j : Fin k → Fin d, B k j,
    le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => hBs k), fun L hL D => ?_⟩
  set 𝒱 : Set (Vec d) := ⋃ z ∈ D, ellipsoid (intVec z) ((2 : ℝ) • L) with h𝒱
  set g : Vec d → ℝ := Set.indicator 𝒱 1 with hg
  have hdet : L.det ≠ 0 := hL.det_pos.ne'
  have h𝒱m : MeasurableSet 𝒱 :=
    MeasurableSet.biUnion D.to_countable fun z _ =>
      CompactK10.measurableSet_ellipsoid_smul hdet two_pos _
  have hgi : LocallyIntegrable g := (locallyIntegrable_const (1 : ℝ)).indicator h𝒱m
  have hg1 : ∀ y, ‖g y‖ ≤ 1 := fun y => by
    refine (norm_indicator_le_norm_self (s := 𝒱) (1 : Vec d → ℝ) y).trans ?_
    simp
  have hcut : ellipsoidCut χ₀ L D = kernelMean χ₀ L g := rfl
  have hsm : ContDiff ℝ ∞ (ellipsoidCut χ₀ L D) :=
    CompactK10.contDiff_kernelMean hχ.contDiff hχs hdet hgi
  refine ⟨hsm, fun k hk x => ?_, fun x hx => ?_⟩
  · refine (jet_le_sum _ _ _ _).trans ?_
    have h1 : ∀ j : Fin k → Fin d, ‖coordDeriv L j (ellipsoidCut χ₀ L D) x‖ ≤ B k j := by
      intro j
      rw [hcut, CompactK10.coordDeriv_kernelMean_scalar KernelDerivative.proof hd hχ hχs hL hgi]
      refine abs_kernelMean_le ?_ hL.det_pos hg1 rfl x
      have hcont := (CompactK10.contDiff_coordDeriv_one' hχ.contDiff j).continuous
      exact hcont.integrable_of_hasCompactSupport (hχs.of_isClosed_subset (isClosed_tsupport _)
        (CompactK10.tsupport_coordDeriv_one_subset j))
    refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    exact Finset.single_le_sum (f := fun k => ∑ j : Fin k → Fin d, B k j) (fun k _ => hBs k)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  -- the support
  have hsupp : ∀ y, ellipsoidCut χ₀ L D y ≠ 0 → ∃ z ∈ D, eLen (L⁻¹ *ᵥ (y - intVec z)) < 3 := by
    intro y hy
    rw [hcut, kernelMean_eq_integral_comp χ₀ hL.det_pos] at hy
    obtain ⟨w, hw⟩ : ∃ w, χ₀ w • g (y - L *ᵥ w) ≠ 0 := by
      by_contra hn
      push Not at hn
      exact hy (by simp only [hn, integral_zero])
    have hw1 : χ₀ w ≠ 0 := left_ne_zero_of_smul hw
    have hw2 : y - L *ᵥ w ∈ 𝒱 := Set.mem_of_indicator_ne_zero (right_ne_zero_of_smul hw)
    obtain ⟨u, hu, hwu⟩ := hχ.support (subset_tsupport χ₀ hw1)
    rw [zero_add, one_mulVec] at hwu
    subst hwu
    have hw3 : eLen w < 1 := by rwa [eLen_lt_iff zero_le_one, one_pow]
    obtain ⟨z, hz, hm⟩ := Set.mem_iUnion₂.1 hw2
    rw [mem_ellipsoid_smul_iff hdet two_pos] at hm
    refine ⟨z, hz, ?_⟩
    have e : L⁻¹ *ᵥ (y - intVec z) = L⁻¹ *ᵥ (y - L *ᵥ w - intVec z) + w := by
      conv_rhs => arg 2; rw [← inv_mulVec_mulVec hdet w]
      rw [← mulVec_add]
      congr 1
      abel
    rw [e]
    refine (eLen_add_le _ _).trans_lt ?_
    linarith
  set O : Set (Vec d) := {y | eLen (L⁻¹ *ᵥ (y - x)) < 1} with hO
  have hOo : IsOpen O := by
    refine isOpen_lt ?_ continuous_const
    have h1 : Continuous fun y : Vec d => mclm L⁻¹ (y - x) :=
      (mclm L⁻¹).continuous.comp (continuous_id.sub continuous_const)
    exact continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp h1)
  have hxO : x ∈ O := by
    change eLen (L⁻¹ *ᵥ (x - x)) < 1
    rw [sub_self, mulVec_zero, eLen, WithLp.toLp_zero, norm_zero]
    exact one_pos
  obtain ⟨y, hyO, hy⟩ := mem_closure_iff.1 hx O hOo hxO
  obtain ⟨z, hz, h3⟩ := hsupp y hy
  refine ⟨z, hz, ?_⟩
  rw [mem_ellipsoid_smul_iff hdet (by norm_num)]
  have e : L⁻¹ *ᵥ (x - intVec z) = -(L⁻¹ *ᵥ (y - x)) + L⁻¹ *ᵥ (y - intVec z) := by
    rw [← mulVec_neg, ← mulVec_add]
    congr 1
    abel
  rw [e]
  refine (eLen_add_le _ _).trans_lt ?_
  rw [eLen_neg']
  have h4 : eLen (L⁻¹ *ᵥ (y - x)) < 1 := hyO
  linarith

end HDHC.H11
