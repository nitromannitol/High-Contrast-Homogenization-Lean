module

public import HDHC.Proofs.CellFour.InteriorTestSmooth.Contacts
public import HDHC.Proofs.CellFour.InteriorTestSmooth.Identity
public import HDHC.Proofs.CellFour.InteriorTestSmooth.Layers

/-!
# Helpers for `InteriorTestSmooth`: the identity (3.14)

The equations tested with `θ_j u_j(x, Z)` are added over `j ≤ N`, and the current terms are summed
by parts.
-/

@[expose] public section

open MeasureTheory Matrix

namespace HDHC.CellD.InteriorTestSmooth

variable {d n m N : ℕ}

/-- Summation by parts. -/
theorem sum_by_parts (Φ : ℕ → ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range N, (Φ j j - Φ j (j + 1)) + Φ N N =
      Φ 0 0 + ∑ j ∈ Finset.Icc 1 N, (Φ j j - Φ (j - 1) j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega), Nat.add_sub_cancel]
    linarith

theorem IsWeight.sub {ψ χ : Vec d → ℝ} (h : IsWeight ψ) (h' : IsWeight χ) :
    IsWeight fun x => ψ x - χ x := by
  obtain ⟨⟨K, hK⟩, C, hC⟩ := h
  obtain ⟨⟨K', hK'⟩, C', hC'⟩ := h'
  exact ⟨⟨K + K', hK.sub hK'⟩, C + C', fun x =>
    (abs_sub _ _).trans (add_le_add (hC x) (hC' x))⟩

section Flux

variable {U : Set (Vec d)} {a : CoeffField d} {Z : Fin m → H1Function U}

theorem fluxDensity_sub_weight (W : Vec d → Volt m → Volt m) {ψ χ : Vec d → ℝ}
    (hψ : Differentiable ℝ ψ) (hχ : Differentiable ℝ χ) (x : Vec d) :
    fluxDensity a W (fun x => ψ x - χ x) Z x =
      fluxDensity a W ψ Z x - fluxDensity a W χ Z x := by
  have e : fderiv ℝ (fun x => ψ x - χ x) x = fderiv ℝ ψ x - fderiv ℝ χ x :=
    fderiv_fun_sub (hψ x) (hχ x)
  simp only [fluxDensity, vecDot, e, _root_.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem fluxDensity_sub_map (W W' : Vec d → Volt m → Volt m) (ψ : Vec d → ℝ) (x : Vec d) :
    fluxDensity a (fun y b => W y b - W' y b) ψ Z x =
      fluxDensity a W ψ Z x - fluxDensity a W' ψ Z x := by
  simp only [fluxDensity, PiLp.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem fluxDensity_one (W : Vec d → Volt m → Volt m) (x : Vec d) :
    fluxDensity a W (fun _ => 1) Z x = 0 := by
  simp [fluxDensity, vecDot]

end Flux

theorem layerCutoff_zero (a₀ : ℕ) : layerCutoff (d := d) a₀ 0 = fun _ => 1 := by
  funext x; simp [layerCutoff]

/-- (3.14), with the boundary term on the right side. The cutoffs are bounded, Lipschitz,
differentiable, and equal to one on the squares of the terminals. -/
theorem layers_identity_of (hC : Composition.Stmt) {a : CoeffSpace d} {a₀ : ℕ}
    (hχ : ∀ j, IsWeight (layerCutoff (d := d) a₀ j))
    (hχd : ∀ j, Differentiable ℝ (layerCutoff (d := d) a₀ j))
    (hχ1 : ∀ j (x : Terminal d n), ∀ y ∈ (unitCell (0 : Fin d → ℤ)).square x,
      layerCutoff a₀ j y = 1)
    {u : ℕ → Vec d → Volt m → Volt m}
    (hu : ∀ j ≤ N, IsRegularMap (unitCell (0 : Fin d → ℤ)).toBox (u j))
    {v : Terminal d n → Volt m} {Z : Fin m → H1Function (unitCell (0 : Fin d → ℤ)).toBox.toSet}
    {g : Fin m → Vec d → ℝ}
    (hZ : ∀ i, IsForwardExtension (unitCell 0).toBox ((unitCell 0).contacts n (mesh n)⁻¹)
      a.field (fun x => v x i) (Z i) (g i)) :
    (∑ j ∈ Finset.range (N + 1), ∫ x in (unitCell (0 : Fin d → ℤ)).toSet,
        layerWeight a₀ N j x * testDensity a.field (u j) Z x) +
      ∑ j ∈ Finset.Icc 1 N, ∫ x in (unitCell (0 : Fin d → ℤ)).toSet,
        fluxDensity a.field (fun y b => u j y b - u (j - 1) y b) (layerCutoff a₀ j) Z x =
      ∑ i, ∑ x : Terminal d n, (mesh n)⁻¹ * ∫ y in (unitCell (0 : Fin d → ℤ)).square x,
        u N y (voltOf g y) i * (v x i - g i y) ∂(unitCell (0 : Fin d → ℤ)).toBox.surface := by
  have hO := PatchTestsAux.unitCell_nondegenerate (0 : Fin d → ℤ)
  have ha := PatchTestsAux.isEllipticOn_cell a 0
  have hT := fun i => (hZ i).trace
  set Φ : ℕ → ℕ → ℝ := fun j k => ∫ x in (unitCell (0 : Fin d → ℤ)).toSet,
    fluxDensity a.field (u j) (layerCutoff a₀ k) Z x with hΦ
  have hI : ∀ j ≤ N, ∀ k, Integrable (fluxDensity a.field (u j) (layerCutoff a₀ k) Z)
      (volume.restrict (unitCell (0 : Fin d → ℤ)).toSet) := fun j hj k =>
    (integrable_densities hC hO ha (hu j hj) (hχ k) hT).2
  have hθlt : ∀ j < N, layerWeight (d := d) a₀ N j =
      fun x => layerCutoff a₀ j x - layerCutoff a₀ (j + 1) x := fun j hj => by
    funext x; simp [layerWeight, hj]
  have hθN : layerWeight (d := d) a₀ N N = layerCutoff a₀ N := by
    funext x; simp [layerWeight]
  -- the terms with `j < N` have no boundary part
  have h1 : ∀ j < N, (∫ x in (unitCell (0 : Fin d → ℤ)).toSet,
      layerWeight a₀ N j x * testDensity a.field (u j) Z x) + (Φ j j - Φ j (j + 1)) = 0 := by
    intro j hj
    have h := weak_identity hC hO ha (hu j hj.le) ((hχ j).sub (hχ (j + 1))) hZ
    have e : ∫ x in (unitCell (0 : Fin d → ℤ)).toBox.toSet, fluxDensity a.field (u j)
        (fun x => layerCutoff a₀ j x - layerCutoff a₀ (j + 1) x) Z x = Φ j j - Φ j (j + 1) := by
      simp only [fluxDensity_sub_weight (u j) (hχd j) (hχd (j + 1))]
      exact integral_sub (hI j hj.le j) (hI j hj.le (j + 1))
    rw [e] at h
    rw [hθlt j hj]
    refine h.trans (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun x _ => ?_)
    refine mul_eq_zero_of_right _ ?_
    refine (setIntegral_congr_fun (measurableSet_square x) fun y hy => ?_).trans
      (integral_zero _ _)
    simp only [hχ1 _ x y hy, sub_self, zero_mul]
  -- the term with `j = N`
  have h2 : (∫ x in (unitCell (0 : Fin d → ℤ)).toSet,
      layerWeight a₀ N N x * testDensity a.field (u N) Z x) + Φ N N =
      ∑ i, ∑ x : Terminal d n, (mesh n)⁻¹ * ∫ y in (unitCell (0 : Fin d → ℤ)).square x,
        u N y (voltOf g y) i * (v x i - g i y)
          ∂(unitCell (0 : Fin d → ℤ)).toBox.surface := by
    rw [hθN]
    refine (weak_identity hC hO ha (hu N le_rfl) (hχ N) hZ).trans ?_
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
    refine congrArg _ (setIntegral_congr_fun (measurableSet_square x) fun y hy => ?_)
    simp only [hχ1 _ x y hy, one_mul]
  -- the current terms
  have h3 : ∀ j ∈ Finset.Icc 1 N, ∫ x in (unitCell (0 : Fin d → ℤ)).toSet,
      fluxDensity a.field (fun y b => u j y b - u (j - 1) y b) (layerCutoff a₀ j) Z x =
        Φ j j - Φ (j - 1) j := by
    intro j hj
    have hj' := (Finset.mem_Icc.1 hj).2
    simp only [fluxDensity_sub_map]
    exact integral_sub (hI j hj' j) (hI (j - 1) (by omega) j)
  have h0 : Φ 0 0 = 0 := by simp only [hΦ, layerCutoff_zero, fluxDensity_one, integral_zero]
  have h4 := sum_by_parts Φ N
  have h5 := Finset.sum_eq_zero fun j hj => h1 j (Finset.mem_range.1 hj)
  rw [Finset.sum_add_distrib] at h5
  rw [Finset.sum_congr rfl h3, Finset.sum_range_succ, ← h2]
  linarith

/-! ## The cutoffs and the tests of the layers -/

theorem isWeight_layerCutoff (a₀ j : ℕ) : IsWeight (layerCutoff (d := d) a₀ j) :=
  ⟨exists_lipschitz_layerCutoff a₀ j, 1, fun x =>
    abs_le.2 ⟨by linarith [(layerCutoff_mem a₀ j x).1], (layerCutoff_mem a₀ j x).2⟩⟩

theorem layerCutoff_square (a₀ j : ℕ) (x : Terminal d n) (y : Vec d)
    (hy : y ∈ (unitCell (0 : Fin d → ℤ)).square x) : layerCutoff a₀ j y = 1 := by
  refine layerCutoff_eq_one a₀ j (i := x.dir) ?_
  rw [hy.1, PatchTestsAux.position_apply]
  cases h : x.positive <;> simp [Terminal.point, Terminal.sign, h, abs_div]

theorem isRegularMap {W : Vec d → Volt m → Volt m} {κ L M : ℝ} (hs : IsSmoothMap W)
    (h : IsTestFunction κ L M W) (hκ : 0 ≤ κ) (hL : 0 ≤ L) (hM : 0 ≤ M) :
    IsRegularMap (unitCell (0 : Fin d → ℤ)).toBox W where
  smooth i := (EuclideanSpace.proj i : Volt m →L[ℝ] ℝ).contDiff.comp hs
  growth i := ⟨_, _, closedSet_eq (d := d) ▸ hasLinearGrowth h hs hκ hL hM i⟩

/-- (3.14), with the boundary term on the right side. -/
theorem layers_identity (hC : Composition.Stmt) {a : CoeffSpace d} (a₀ : ℕ)
    {u : ℕ → Vec d → Volt m → Volt m}
    (hu : ∀ j ≤ N, IsRegularMap (unitCell (0 : Fin d → ℤ)).toBox (u j))
    {v : Terminal d n → Volt m} {Z : Fin m → H1Function (unitCell (0 : Fin d → ℤ)).toBox.toSet}
    {g : Fin m → Vec d → ℝ}
    (hZ : ∀ i, IsForwardExtension (unitCell 0).toBox ((unitCell 0).contacts n (mesh n)⁻¹)
      a.field (fun x => v x i) (Z i) (g i)) :
    (∑ j ∈ Finset.range (N + 1), ∫ x in (unitCell (0 : Fin d → ℤ)).toSet,
        layerWeight a₀ N j x * testDensity a.field (u j) Z x) +
      ∑ j ∈ Finset.Icc 1 N, ∫ x in (unitCell (0 : Fin d → ℤ)).toSet,
        fluxDensity a.field (fun y b => u j y b - u (j - 1) y b) (layerCutoff a₀ j) Z x =
      ∑ i, ∑ x : Terminal d n, (mesh n)⁻¹ * ∫ y in (unitCell (0 : Fin d → ℤ)).square x,
        u N y (voltOf g y) i * (v x i - g i y) ∂(unitCell (0 : Fin d → ℤ)).toBox.surface :=
  layers_identity_of hC (isWeight_layerCutoff a₀)
    (fun j => (contDiff_layerCutoff a₀ j).differentiable (by simp)) (layerCutoff_square a₀) hu hZ

end HDHC.CellD.InteriorTestSmooth
