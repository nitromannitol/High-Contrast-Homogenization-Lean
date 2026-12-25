module

public import HDHC.Defs.Three.Change
public import HDHC.Proofs.Compact.KernelDerivative
public import HDHC.Proofs.Compact.MeanPotential.Means
public import HDHC.Proofs.Compact.CoordDeriv
public import HDHC.Proofs.Compact.SmoothedGradient.Kernel
public import HDHC.Proofs.Compact.SmoothedGradient.Geometry

/-!
# The cutoff on a union of ellipsoids

`SmoothedVoltage.Stmt` and `SlopeCorrection.Stmt`: `χ = P_L 1_𝒰`, `𝒰 = ⋃_{z ∈ D} (z + 2 L B(0,1))`,
is smooth, between zero and one, equal to one on the closed cells of `D`, zero off `⋃_{z ∈ D} (z + 3
L B(0,1))`, and its derivatives in `L` coordinates are bounded by constants that depend on the bump
and the order only.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.H10

open CompactK2 CompactK10

variable {d : ℕ} {χ₀ : Vec d → ℝ} {L : Mat d} {D : Set (Fin d → ℤ)}

/-- `𝒰 = ⋃_{z ∈ D} (z + 2 L B(0,1))`. -/
def cutSet (L : Mat d) (D : Set (Fin d → ℤ)) : Set (Vec d) :=
  ⋃ z ∈ D, ellipsoid (intVec z) ((2 : ℝ) • L)

theorem ellipsoidCut_eq (χ₀ : Vec d → ℝ) (L : Mat d) (D : Set (Fin d → ℤ)) :
    ellipsoidCut χ₀ L D = kernelMean χ₀ L (Set.indicator (cutSet L D) 1) := rfl

theorem measurableSet_cutSet (hL : L.det ≠ 0) (D : Set (Fin d → ℤ)) :
    MeasurableSet (cutSet L D) :=
  MeasurableSet.biUnion (Set.to_countable D) fun _ _ =>
    measurableSet_ellipsoid_smul hL two_pos _

theorem locallyIntegrable_cutSet (hL : L.det ≠ 0) (D : Set (Fin d → ℤ)) :
    LocallyIntegrable (Set.indicator (cutSet L D) (1 : Vec d → ℝ)) :=
  (locallyIntegrable_const (1 : ℝ)).indicator (measurableSet_cutSet hL D)

theorem indicator_cutSet_nonneg (y : Vec d) : 0 ≤ Set.indicator (cutSet L D) (1 : Vec d → ℝ) y :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) y

theorem indicator_cutSet_le (y : Vec d) : Set.indicator (cutSet L D) (1 : Vec d → ℝ) y ≤ 1 :=
  Set.indicator_le_self' (fun _ _ => zero_le_one) y

theorem vecNormSq_lt_one_of_bump (hχ : IsBump χ₀) {w : Vec d} (h : χ₀ w ≠ 0) : eLen w < 1 := by
  obtain ⟨v, hv, e⟩ := hχ.support (subset_tsupport _ h)
  rw [e, zero_add, one_mulVec, eLen_lt_iff zero_le_one, one_pow]
  exact hv

theorem contDiff_ellipsoidCut (hχ : IsBump χ₀) (hL : L.PosDef) (D : Set (Fin d → ℤ)) :
    ContDiff ℝ ∞ (ellipsoidCut χ₀ L D) :=
  MeanPotential.contDiff_kernelMean hχ hL (locallyIntegrable_cutSet hL.det_pos.ne' D)

theorem integrable_bump (hχ : IsBump χ₀) : Integrable χ₀ :=
  hχ.contDiff.continuous.integrable_of_hasCompactSupport (MeanPotential.hasCompactSupport_bump hχ)

theorem ellipsoidCut_nonneg (hχ : IsBump χ₀) (hL : L.PosDef) (y : Vec d) :
    0 ≤ ellipsoidCut χ₀ L D y := by
  rw [ellipsoidCut_eq, kernelMean_eq_integral_comp χ₀ hL.det_pos]
  exact integral_nonneg fun w => mul_nonneg (hχ.nonneg w) (indicator_cutSet_nonneg _)

theorem ellipsoidCut_le_one (hχ : IsBump χ₀) (hL : L.PosDef) (y : Vec d) :
    ellipsoidCut χ₀ L D y ≤ 1 := by
  rw [ellipsoidCut_eq, kernelMean_eq_integral_comp χ₀ hL.det_pos, ← hχ.integral]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun w =>
    mul_nonneg (hχ.nonneg w) (indicator_cutSet_nonneg _)) (integrable_bump hχ)
    (Filter.Eventually.of_forall fun w => ?_)
  exact mul_le_of_le_one_right (hχ.nonneg w) (indicator_cutSet_le _)

/-- `χ` is one on the closed cells with index in `D`. -/
theorem ellipsoidCut_eq_one (hd : 1 ≤ d) (hχ : IsBump χ₀) (hL : L.PosDef)
    (hr : HasRadiusGE L (10 * d)) {z : Fin d → ℤ} (hz : z ∈ D) {y : Vec d}
    (hy : y - intVec z ∈ closedCell d) : ellipsoidCut χ₀ L D y = 1 := by
  rw [ellipsoidCut_eq, kernelMean_eq_integral_comp χ₀ hL.det_pos, ← hχ.integral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  change χ₀ w * _ = χ₀ w
  by_cases h0 : χ₀ w = 0
  · rw [h0, zero_mul]
  have hmem : y - L *ᵥ w ∈ cutSet L D := by
    refine Set.mem_biUnion hz ?_
    rw [mem_ellipsoid_smul_iff hL.det_pos.ne' two_pos]
    have e : L⁻¹ *ᵥ (y - L *ᵥ w - intVec z) = L⁻¹ *ᵥ (y - intVec z) - w := by
      rw [sub_right_comm, mulVec_sub, inv_mulVec_mulVec hL.det_pos.ne']
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hρ : (0 : ℝ) < 10 * d := by positivity
    have h1 := eLen_inv_mulVec_le_div hρ hr hL.det_pos.ne' (y - intVec z)
    have h2 : eLen (y - intVec z) / (10 * d) ≤ 1 := by
      rw [div_le_one hρ]
      refine (eLen_le_of_mem_closedCell hy).trans ?_
      have h3 : √(d : ℝ) ≤ d := by
        refine Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg d, ?_⟩
        nlinarith
      linarith
    have h4 := vecNormSq_lt_one_of_bump hχ h0
    have h5 := eLen_add_le (L⁻¹ *ᵥ (y - intVec z)) (-w)
    rw [eLen_neg, ← sub_eq_add_neg] at h5
    rw [e]
    linarith
  rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]

/-- Where `χ` does not vanish, the point is in `z + 3 L B(0,1)` for some `z ∈ D`. -/
theorem exists_of_ellipsoidCut_ne_zero (hχ : IsBump χ₀) (hL : L.PosDef) {y : Vec d}
    (h : ellipsoidCut χ₀ L D y ≠ 0) : ∃ z ∈ D, y ∈ ellipsoid (intVec z) ((3 : ℝ) • L) := by
  rw [ellipsoidCut_eq, kernelMean_eq_integral_comp χ₀ hL.det_pos] at h
  obtain ⟨w, hw⟩ : ∃ w, χ₀ w • Set.indicator (cutSet L D) (1 : Vec d → ℝ) (y - L *ᵥ w) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h (by simp only [hc, integral_zero])
  have h0 : χ₀ w ≠ 0 := fun e => hw (by rw [e, zero_smul])
  have h1 : y - L *ᵥ w ∈ cutSet L D :=
    Set.mem_of_indicator_ne_zero fun e => hw (by rw [e, smul_zero])
  obtain ⟨z, hz, hm⟩ := Set.mem_iUnion₂.1 h1
  refine ⟨z, hz, ?_⟩
  rw [mem_ellipsoid_smul_iff hL.det_pos.ne' two_pos] at hm
  rw [mem_ellipsoid_smul_iff hL.det_pos.ne' three_pos]
  have e : L⁻¹ *ᵥ (y - intVec z) = L⁻¹ *ᵥ (y - L *ᵥ w - intVec z) + w := by
    conv_lhs => rw [show y - intVec z = (y - L *ᵥ w - intVec z) + L *ᵥ w by abel]
    rw [mulVec_add, inv_mulVec_mulVec hL.det_pos.ne']
  rw [e]
  have h2 := vecNormSq_lt_one_of_bump hχ h0
  exact (eLen_add_le _ _).trans_lt (by linarith)

/-! ## The derivatives -/

theorem integrable_abs_coordDeriv_bump (hχ : IsBump χ₀) {k : ℕ} (j : Fin k → Fin d) :
    Integrable fun w => |coordDeriv 1 j χ₀ w| := by
  have hc : Continuous (coordDeriv 1 j χ₀) :=
    (CompactK10.contDiff_coordDeriv_one' hχ.contDiff j).continuous
  have hs : HasCompactSupport (coordDeriv 1 j χ₀) :=
    (MeanPotential.hasCompactSupport_bump hχ).of_isClosed_subset (isClosed_tsupport _)
      (KernelDerivative.tsupport_coordDeriv_one_subset χ₀ j)
  exact (hc.integrable_of_hasCompactSupport hs).abs

/-- The derivatives of a mean in `L` coordinates of a function bounded by one. -/
theorem abs_coordDeriv_kernelMean_le (hd : 1 ≤ d) (hχ : IsBump χ₀) (hL : L.PosDef)
    {g : Vec d → ℝ} (hg : LocallyIntegrable g) (hg1 : ∀ y, |g y| ≤ 1) {k : ℕ}
    (j : Fin k → Fin d) (y : Vec d) :
    |coordDeriv L j (kernelMean χ₀ L g) y| ≤ ∫ w, |coordDeriv 1 j χ₀ w| := by
  set g' : Vec d → Vec d := fun y _ => g y with hg'
  have hg'l : LocallyIntegrable g' := by
    have h := fun K (hK : IsCompact K) => hg.integrableOn_isCompact hK
    rw [locallyIntegrable_iff]
    exact fun K hK => (ContinuousLinearMap.pi fun _ : Fin d =>
      ContinuousLinearMap.id ℝ ℝ).integrable_comp (h K hK)
  have hi : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨i⟩ := hi
  have h1 : kernelMean χ₀ L g = fun y =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) (kernelMean χ₀ L g' y) := by
    funext x
    exact (MeanPotential.kernelMean_apply hχ hL hg'l x i).symm
  have h2 := (KernelDerivative.proof d χ₀ hd hχ.contDiff (MeanPotential.hasCompactSupport_bump hχ)
    hχ.support).1 L g' hL hg'l k j y
  rw [h1, coordDeriv_clm L j (MeanPotential.contDiff_kernelMean hχ hL hg'l), h2]
  change |kernelMean (coordDeriv 1 j χ₀) L g' y i| ≤ _
  rw [← Real.norm_eq_abs]
  refine (norm_le_pi_norm _ i).trans ?_
  rw [kernelMean_eq_integral_comp _ hL.det_pos]
  refine norm_integral_le_of_norm_le (integrable_abs_coordDeriv_bump hχ j)
    (Filter.Eventually.of_forall fun w => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by
    rw [Real.norm_eq_abs]; exact hg1 _

/-- `|∂_L^α χ| ≤ C(α)`. -/
theorem exists_cut_deriv_bound (hd : 1 ≤ d) (hχ : IsBump χ₀) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (L : Mat d) (D : Set (Fin d → ℤ)), L.PosDef → ∀ (j : Fin k → Fin d) (y : Vec d),
      |coordDeriv L j (ellipsoidCut χ₀ L D) y| ≤ C := by
  refine ⟨∑ j : Fin k → Fin d, ∫ w, |coordDeriv 1 j χ₀ w|,
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _, fun L D hL j y => ?_⟩
  have h := abs_coordDeriv_kernelMean_le hd hχ hL (locallyIntegrable_cutSet hL.det_pos.ne' D)
    (fun y => by
      rw [abs_of_nonneg (indicator_cutSet_nonneg y)]
      exact indicator_cutSet_le y) j y
  exact h.trans (Finset.single_le_sum
    (f := fun j : Fin k → Fin d => ∫ w, |coordDeriv 1 j χ₀ w|)
    (fun _ _ => integral_nonneg fun _ => abs_nonneg _) (Finset.mem_univ j))

end HDHC.H10
