module

public import HDHC.Proofs.Cell.Closing
public import HDHC.Statements.CellFour.Composition

/-!
# Helpers for `InteriorTestSmooth`: the weak equation with a nonlinear test

The equation of the forward extension `Z` is tested with `ψ W(x, Z)`, for a smooth map `W` and a
bounded Lipschitz function `ψ`.
-/

@[expose] public section

open MeasureTheory Matrix

namespace HDHC.CellD.InteriorTestSmooth

variable {d m : ℕ} {O : Box d} {a : CoeffField d}

/-- The components of a map with values in `ℝ^m` are smooth, with linear growth on the closed box.
-/
structure IsRegularMap (O : Box d) (W : Vec d → Volt m → Volt m) : Prop where
  smooth : ∀ i, IsSmoothMap fun y b => W y b i
  growth : ∀ i, ∃ l₀ l₁ : ℝ, HasLinearGrowth O.closedSet l₀ l₁ fun y b => W y b i

/-- A bounded Lipschitz function. -/
structure IsWeight (ψ : Vec d → ℝ) : Prop where
  lipschitz : ∃ K : NNReal, LipschitzWith K ψ
  bounded : ∃ C : ℝ, ∀ x, |ψ x| ≤ C

theorem memLp_weight_mul {μ : Measure (Vec d)} {ψ f : Vec d → ℝ} {C : ℝ}
    (hψ : AEStronglyMeasurable ψ μ) (hb : ∀ x, |ψ x| ≤ C) (hf : MemLp f 2 μ) :
    MemLp (fun x => ψ x * f x) 2 μ := by
  refine hf.of_le_mul (c := C) (hψ.mul hf.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

theorem fluxDensity_eq (W : Vec d → Volt m → Volt m) (ψ : Vec d → ℝ)
    (Z : Fin m → H1Function O.toSet) (x : Vec d) :
    fluxDensity a W ψ Z x = ∑ i, vecDot (fun k => (fderiv ℝ ψ x) (Pi.single k 1) *
      W x (valueOf Z x) i) (matVecMul (a x) ((Z i).grad x)) := by
  simp only [fluxDensity, vecDot, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-- The two densities are integrable. -/
theorem integrable_densities (hC : Composition.Stmt) (hO : O.IsNondegenerate)
    (ha : IsEllipticOn O.toSet a) {W : Vec d → Volt m → Volt m} (hW : IsRegularMap O W)
    {ψ : Vec d → ℝ} (hψ : IsWeight ψ) {Z : Fin m → H1Function O.toSet}
    {g : Fin m → Vec d → ℝ} (hZ : ∀ i, IsTrace O (Z i) (g i)) :
    Integrable (fun x => ψ x * testDensity a W Z x) (volume.restrict O.toSet) ∧
      Integrable (fluxDensity a W ψ Z) (volume.restrict O.toSet) := by
  obtain ⟨⟨K, hK⟩, C, hb⟩ := hψ
  choose l₀ l₁ hl using hW.growth
  choose w hw1 hw2 hw3 using fun i => (hC d m O hO _ (l₀ i) (l₁ i) (hW.smooth i) (hl i)).1 Z g hZ
  constructor
  · have e : (fun x => ψ x * testDensity a W Z x) = fun x => ∑ i,
        vecDot (fun k => ψ x * (w i).grad x k) (matVecMul (a x) ((Z i).grad x)) := by
      funext x
      simp only [testDensity, vecDot, Finset.mul_sum, hw2, mul_assoc]
    rw [e]
    exact integrable_finsetSum _ fun i _ => C3.integrable_flux ha
      (fun k => memLp_weight_mul hK.continuous.aestronglyMeasurable hb ((w i).gradMemL2 k))
      (Z i).gradMemL2
  · have e : fluxDensity a W ψ Z = fun x => ∑ i,
        vecDot (fun k => (fderiv ℝ ψ x) (Pi.single k 1) * (w i).toFun x)
          (matVecMul (a x) ((Z i).grad x)) := by
      funext x
      rw [fluxDensity_eq]
      simp only [hw1]
    rw [e]
    refine integrable_finsetSum _ fun i _ => C3.integrable_flux ha (fun k => ?_) (Z i).gradMemL2
    refine memLp_weight_mul (C := K * ‖(Pi.single k 1 : Vec d)‖)
      (measurable_fderiv_apply_const ℝ ψ _).aestronglyMeasurable (fun x => ?_) (w i).memL2
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hK) (norm_nonneg _))

/-- The trace of `W(x, Z)` is square integrable. -/
theorem memLp_trace (hC : Composition.Stmt) (hO : O.IsNondegenerate)
    {W : Vec d → Volt m → Volt m} (hW : IsRegularMap O W) {Z : Fin m → H1Function O.toSet}
    {g : Fin m → Vec d → ℝ} (hZ : ∀ i, IsTrace O (Z i) (g i)) (i : Fin m) :
    MemLp (fun y => W y (voltOf g y) i) 2 O.surface := by
  obtain ⟨l₀, l₁, hl⟩ := hW.growth i
  obtain ⟨w, -, -, hw⟩ := (hC d m O hO _ l₀ l₁ (hW.smooth i) hl).1 Z g hZ
  exact hw.memL2

/-- The weak equation of `Z`, tested with `ψ W(x, Z)`. -/
theorem weak_identity (hC : Composition.Stmt) (hO : O.IsNondegenerate)
    (ha : IsEllipticOn O.toSet a) {X : Type*} [Fintype X] {𝒦 : ContactSystem d X}
    {v : X → Volt m} {W : Vec d → Volt m → Volt m} (hW : IsRegularMap O W) {ψ : Vec d → ℝ}
    (hψ : IsWeight ψ) {Z : Fin m → H1Function O.toSet} {g : Fin m → Vec d → ℝ}
    (hZ : ∀ i, IsForwardExtension O 𝒦 a (fun x => v x i) (Z i) (g i)) :
    (∫ x in O.toSet, ψ x * testDensity a W Z x) + ∫ x in O.toSet, fluxDensity a W ψ Z x =
      ∑ i, ∑ x, 𝒦.cond x *
        ∫ y in 𝒦.patch x, ψ y * W y (voltOf g y) i * (v x i - g i y) ∂O.surface := by
  have hT := fun i => (hZ i).trace
  obtain ⟨hI1, hI2⟩ := integrable_densities hC hO ha hW hψ hT
  obtain ⟨K, hK⟩ := hψ.lipschitz
  choose l₀ l₁ hl using hW.growth
  choose w hw1 hw2 hw3 using fun i => (hC d m O hO _ (l₀ i) (l₁ i) (hW.smooth i) (hl i)).1 Z g hT
  choose q hq1 hq2 hq3 using fun i =>
    (TraceOperations.proof d O hO (w i) _ (hw3 i)).1 ψ K hK
  rw [← integral_add hI1 hI2]
  have e : ∀ i, ∑ x, 𝒦.cond x *
      ∫ y in 𝒦.patch x, ψ y * W y (voltOf g y) i * (v x i - g i y) ∂O.surface =
        ∫ x in O.toSet, vecDot ((q i).grad x) (matVecMul (a x) ((Z i).grad x)) :=
    fun i => ((hZ i).weak (q i) _ (hq3 i)).symm
  simp only [e]
  rw [← integral_finsetSum _ fun i _ => C3.integrable_flux ha (q i).gradMemL2 (Z i).gradMemL2]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [fluxDensity_eq, testDensity, vecDot, Finset.mul_sum, ← Finset.sum_add_distrib, hq2,
    hw1, hw2]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

end HDHC.CellD.InteriorTestSmooth
