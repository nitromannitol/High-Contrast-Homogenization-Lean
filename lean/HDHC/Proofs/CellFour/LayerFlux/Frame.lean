module

public import HDHC.Proofs.CellFour.LayerFlux.Cells
import HDHC.Proofs.Cell.PatchPairing.Elliptic

/-!
# A test frozen at the centers of the cubes of one generation

For `LayerFlux.Stmt`. A test `W(x, a)` is frozen at the centers of the cubes; the currents of the
frozen tests converge to the current of `W`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ContDiff

namespace HDHC.CellC.LayerFlux

variable {d m : ℕ}

/-- The current of a field of bounded growth along the solution is integrable. -/
theorem integrable_fluxDensity {a : CoeffField d}
    (ha : IsEllipticOn (unitCell (0 : Fin d → ℤ)).toBox.toSet a)
    (Z : Fin m → H1Function (unitCell (0 : Fin d → ℤ)).toBox.toSet)
    {W : Vec d → Volt m → Volt m} {χ : Vec d → ℝ} (hχ : ContDiff ℝ ∞ χ) {K α β : ℝ}
    (hK : ∀ x, ‖fderiv ℝ χ x‖ ≤ K)
    (hmeas : AEStronglyMeasurable (fun x => W x (valueOf Z x))
      (volume.restrict (unitCell (0 : Fin d → ℤ)).toSet))
    (hgrow : ∀ x ∈ (unitCell (0 : Fin d → ℤ)).toSet, ‖W x (valueOf Z x)‖ ≤
      α + β * ‖valueOf Z x‖)
    (hZ : MemLp (valueOf Z) 2 (volume.restrict (unitCell (0 : Fin d → ℤ)).toSet)) :
    IntegrableOn (fluxDensity a W χ Z) (unitCell (0 : Fin d → ℤ)).toSet := by
  have : IsFiniteMeasure (volume.restrict (unitCell (0 : Fin d → ℤ)).toSet) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_top_iff_ne_top.2 (unitCell (0 : Fin d → ℤ)).toBox.volume_ne_top⟩
  have hW : MemLp (fun x => W x (valueOf Z x)) 2
      (volume.restrict (unitCell (0 : Fin d → ℤ)).toSet) := by
    refine ((memLp_const α).add (hZ.norm.const_mul β)).mono' hmeas ?_
    exact (ae_restrict_iff' (unitCell (0 : Fin d → ℤ)).toBox.measurableSet_toSet).2
      (ae_of_all _ hgrow)
  refine integrable_finsetSum _ fun i _ => ?_
  have h1 : MemLp (fun x => W x (valueOf Z x) i) 2
      (volume.restrict (unitCell (0 : Fin d → ℤ)).toSet) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hW
  have h2 : MemLp (fun x => vecDot (matVecMul (a x) ((Z i).grad x))
      fun k => (fderiv ℝ χ x) (Pi.single k 1)) 2
      (volume.restrict (unitCell (0 : Fin d → ℤ)).toSet) := by
    refine memLp_finsetSum _ fun k _ => ?_
    have hf : MemLp (fun x => matVecMul (a x) ((Z i).grad x) k) 2
        (volume.restrict (unitCell (0 : Fin d → ℤ)).toSet) :=
      C6.memLp_flux ha (Z i).gradMemL2 k
    have htop : MemLp (fun x => (fderiv ℝ χ x) (Pi.single k 1)) ⊤
        (volume.restrict (unitCell (0 : Fin d → ℤ)).toSet) := by
      refine memLp_top_of_bound ((hχ.continuous_fderiv (by simp)).clm_apply
        continuous_const).aestronglyMeasurable K (ae_of_all _ fun x => ?_)
      refine ((fderiv ℝ χ x).le_opNorm _).trans ?_
      rw [Pi.norm_single, norm_one, mul_one]
      exact hK x
    exact hf.fun_mul htop
  exact h1.integrable_mul h2

/-- The current is linear in the test. -/
theorem fluxDensity_sub (a : CoeffField d) (W W' : Vec d → Volt m → Volt m) (χ : Vec d → ℝ)
    {U : Set (Vec d)} (u : Fin m → H1Function U) (x : Vec d) :
    fluxDensity a (fun y b => W y b - W' y b) χ u x =
      fluxDensity a W χ u x - fluxDensity a W' χ u x := by
  simp only [fluxDensity, PiLp.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- The properties of the test `W`, which plays the part of `u_j - u_{j-1}`, and of the cutoff.
`k = b j` is the generation of the nodes and `q = β 2^j`. -/
structure Frame (Z : Fin m → H1Function (unitCell (0 : Fin d → ℤ)).toBox.toSet)
    (W : Vec d → Volt m → Volt m) (χ : Vec d → ℝ) (K M L q : ℝ) (k : ℕ) : Prop where
  smooth : IsSmoothMap W
  grad : ∀ x ∈ closedCell d, ∃ Φ : Volt m → ℝ, ∀ b, HasGradientAt Φ (W x b) b
  lip : ∀ x ∈ closedCell d, ∀ b b', ‖W x b - W x b'‖ ≤ 2 * L * ‖b - b'‖
  spatial : ∀ x ∈ closedCell d, ∀ y ∈ closedCell d, ∀ b,
    ‖W x b - W y b‖ ≤ 2 * q * eucDist x y * (M + ‖b‖)
  node : ∀ (l : Fin d → Fin (3 ^ k)) (b : Volt m), ‖W (C6.sub 0 k l).center b‖ ≤
    q * (‖b - voltAverage (C6.sub 0 k l).toSet Z‖ + mesh k * M)
  cut : ContDiff ℝ ∞ χ
  bound : ∀ x, ‖iteratedFDeriv ℝ 1 χ x‖ + mesh k * ‖iteratedFDeriv ℝ 2 χ x‖ ≤ K
  M_nonneg : 0 ≤ M
  L_nonneg : 0 ≤ L
  q_nonneg : 0 ≤ q

/-- The sum over one generation of the currents of the frozen tests. -/
noncomputable def frozen (a : CoeffField d) (χ : Vec d → ℝ)
    (Z : Fin m → H1Function (unitCell (0 : Fin d → ℤ)).toBox.toSet)
    (W : Vec d → Volt m → Volt m) (l : ℕ) : ℝ :=
  ∑ c : Fin d → Fin (3 ^ l), ∫ x in (C6.sub 0 l c).toSet,
    fluxDensity a (fun _ => W (C6.sub 0 l c).center) χ Z x

theorem center_cell (l : ℕ) (c : Fin d → Fin (3 ^ l)) :
    (C6.sub 0 l c).center ∈ closedCell d :=
  mem_closedCell (sub_subset l c (center_mem l c))

theorem memLp_valueOf (Z : Fin m → H1Function (unitCell (0 : Fin d → ℤ)).toBox.toSet) :
    MemLp (valueOf Z) 2 (volume.restrict (unitCell (0 : Fin d → ℤ)).toSet) :=
  memLp_piLp_iff.2 fun i => (Z i).memL2

namespace Frame

variable {Z : Fin m → H1Function (unitCell (0 : Fin d → ℤ)).toBox.toSet}
  {W : Vec d → Volt m → Volt m} {χ : Vec d → ℝ} {K M L q : ℝ} {k : ℕ} {a : CoeffField d}

theorem K_nonneg (h : Frame Z W χ K M L q k) : 0 ≤ K :=
  le_trans (add_nonneg (norm_nonneg _) (mul_nonneg (C6.mesh_pos k).le (norm_nonneg _)))
    (h.bound 0)

theorem fderiv_le (h : Frame Z W χ K M L q k) (x : Vec d) : ‖fderiv ℝ χ x‖ ≤ K := by
  rw [← norm_iteratedFDeriv_one]
  exact le_trans (le_add_of_nonneg_right
    (mul_nonneg (C6.mesh_pos k).le (norm_nonneg _))) (h.bound x)

theorem smooth_at (h : Frame Z W χ K M L q k) (y : Vec d) : ContDiff ℝ ∞ (W y) :=
  h.smooth.comp (contDiff_const.prodMk contDiff_id)

theorem growth (h : Frame Z W χ K M L q k) {y : Vec d} (hy : y ∈ closedCell d) (b : Volt m) :
    ‖W y b‖ ≤ ‖W y 0‖ + 2 * L * ‖b‖ := by
  refine (norm_le_norm_add_norm_sub' _ (W y 0)).trans (add_le_add_right ?_ _)
  simpa using h.lip y hy b 0

theorem integrable_fixed (h : Frame Z W χ K M L q k)
    (ha : IsEllipticOn (unitCell (0 : Fin d → ℤ)).toBox.toSet a) {y : Vec d}
    (hy : y ∈ closedCell d) :
    IntegrableOn (fluxDensity a (fun _ => W y) χ Z) (unitCell (0 : Fin d → ℤ)).toSet :=
  integrable_fluxDensity ha Z h.cut (α := ‖W y 0‖) (β := 2 * L) h.fderiv_le
    ((h.smooth_at y).continuous.comp_aestronglyMeasurable
      (memLp_valueOf Z).aestronglyMeasurable)
    (fun _ _ => h.growth hy _) (memLp_valueOf Z)

theorem integrable_full (h : Frame Z W χ K M L q k)
    (ha : IsEllipticOn (unitCell (0 : Fin d → ℤ)).toBox.toSet a) :
    IntegrableOn (fluxDensity a W χ Z) (unitCell (0 : Fin d → ℤ)).toSet := by
  have h0mem : (0 : Vec d) ∈ closedCell d := fun i => by simp
  have hcontW : Continuous fun p : Vec d × Volt m => W p.1 p.2 := h.smooth.continuous
  refine integrable_fluxDensity ha Z h.cut (α := ‖W 0 0‖ + 2 * q * √d * M) (β := 2 * L)
    h.fderiv_le (hcontW.comp_aestronglyMeasurable
      (measurable_id.aestronglyMeasurable.prodMk (memLp_valueOf Z).aestronglyMeasurable))
    (fun x hx => ?_) (memLp_valueOf Z)
  have hx' := mem_closedCell hx
  refine (h.growth hx' _).trans (add_le_add_left ?_ _)
  refine (norm_le_norm_add_norm_sub' _ (W 0 0)).trans (add_le_add_right ?_ _)
  refine (h.spatial x hx' 0 h0mem 0).trans ?_
  rw [norm_zero, add_zero]
  have hq := h.q_nonneg
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) h.M_nonneg
  have := eucDist_le (x := x) (y := 0) (s := 1) zero_le_one fun i => by
    rw [Pi.zero_apply, sub_zero]; linarith [hx' i]
  simpa using this

/-- The frozen currents converge to the current of the test. -/
theorem close [NeZero d] (h : Frame Z W χ K M L q k)
    (ha : IsEllipticOn (unitCell (0 : Fin d → ℤ)).toBox.toSet a) :
    ∃ B : ℝ, ∀ l : ℕ, |(∫ x in (unitCell (0 : Fin d → ℤ)).toSet, fluxDensity a W χ Z x) -
      frozen a χ Z W l| ≤ mesh l * B := by
  have hM := h.M_nonneg
  have hq := h.q_nonneg
  obtain ⟨G, hG⟩ : ∃ G : Vec d → ℝ, G = fun x => ∑ i, (M + ‖valueOf Z x‖) *
      |vecDot (matVecMul (a x) ((Z i).grad x)) fun k => (fderiv ℝ χ x) (Pi.single k 1)| :=
    ⟨_, rfl⟩
  have hGint : IntegrableOn G (unitCell (0 : Fin d → ℤ)).toSet := by
    rw [hG]
    refine integrable_finsetSum _ fun i _ => ?_
    have : IsFiniteMeasure (volume.restrict (unitCell (0 : Fin d → ℤ)).toSet) :=
      ⟨by rw [Measure.restrict_apply_univ]
          exact lt_top_iff_ne_top.2 (unitCell (0 : Fin d → ℤ)).toBox.volume_ne_top⟩
    refine ((memLp_const M).add (memLp_valueOf Z).norm).integrable_mul (q := 2) (MemLp.abs ?_)
    refine memLp_finsetSum _ fun j _ => ?_
    have hf : MemLp (fun x => matVecMul (a x) ((Z i).grad x) j) 2
        (volume.restrict (unitCell (0 : Fin d → ℤ)).toSet) :=
      C6.memLp_flux ha (Z i).gradMemL2 j
    have htop : MemLp (fun x => (fderiv ℝ χ x) (Pi.single j 1)) ⊤
        (volume.restrict (unitCell (0 : Fin d → ℤ)).toSet) := by
      refine memLp_top_of_bound ((h.cut.continuous_fderiv (by simp)).clm_apply
        continuous_const).aestronglyMeasurable K (ae_of_all _ fun x => ?_)
      refine ((fderiv ℝ χ x).le_opNorm _).trans ?_
      rw [Pi.norm_single, norm_one, mul_one]
      exact h.fderiv_le x
    exact hf.fun_mul htop
  refine ⟨2 * q * √d * ∫ x in (unitCell (0 : Fin d → ℤ)).toSet, G x, fun l => ?_⟩
  have e : mesh l * (2 * q * √d * ∫ x in (unitCell (0 : Fin d → ℤ)).toSet, G x) =
      ∑ c : Fin d → Fin (3 ^ l), ∫ x in (C6.sub 0 l c).toSet, 2 * q * (√d * mesh l) * G x := by
    rw [sum_gen l hGint]
    simp only [integral_const_mul]
    rw [← Finset.mul_sum]; ring
  have hfull := h.integrable_full ha
  rw [sum_gen l hfull, frozen, ← Finset.sum_sub_distrib, e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  have hi1 := hfull.mono_set (sub_subset l c)
  have hi2 := (h.integrable_fixed ha (center_cell l c)).mono_set (sub_subset l c)
  rw [← integral_sub hi1 hi2, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hGint.mono_set (sub_subset l c)).const_mul _) ?_
  refine (ae_restrict_iff' (C6.sub_measurableSet 0 l c)).2 (ae_of_all _ fun x hx => ?_)
  have hx' := mem_closedCell (sub_subset l c hx)
  have hdist : eucDist x (C6.sub (0 : Fin d → ℤ) l c).center ≤ √d * mesh l :=
    eucDist_center_le (C6.mesh_pos l).le hx
  have hdiff : ‖W x (valueOf Z x) - W (C6.sub 0 l c).center (valueOf Z x)‖ ≤
      2 * q * (√d * mesh l) * (M + ‖valueOf Z x‖) :=
    (h.spatial x hx' _ (center_cell l c) _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdist (by positivity)) (by positivity))
  rw [← fluxDensity_sub a W (fun _ => W (C6.sub 0 l c).center), hG, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le _ i).trans hdiff) (norm_nonneg _)

end Frame

end HDHC.CellC.LayerFlux
