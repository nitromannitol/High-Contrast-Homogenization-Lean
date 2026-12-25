module

public import HDHC.Proofs.Cell.MeshDomination.Competitor
public import HDHC.Proofs.Cell.MeshDomination.Tiling

/-!
# The upper bound of `M_{ε,L}` by a smooth pair

Helpers for `MeshLimit.Stmt`, the upper bound of Proposition `c:l2.2`. A smooth pair `(p · x + φ, q
+ m)`, with `φ` and `m` vanishing outside the cube and `div m = 0`, gives an admissible pair of
terminal data at every mesh: the values at the terminals and the fluxes through the squares.
-/

public section

open MeasureTheory Matrix

namespace HDHC.MeshLimit

open MeshDomination

variable {d : ℕ}

/-- **The upper bound.** -/
theorem exists_upper_bound (hP : CellPrice.Stmt) (hc : CellContacts.Stmt) [NeZero d]
    (a : CoeffSpace d) (o : Fin d → ℤ) (L : ℕ) (b : BlockVec d) {φ : Vec d → ℝ}
    {m : Vec d → Vec d} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hm : ContDiff ℝ (⊤ : ℕ∞) m)
    (hφ0 : ∀ x, x ∉ (cubeOfCells o L).toSet → φ x = 0)
    (hm0 : ∀ x, x ∉ (cubeOfCells o L).toSet → m x = 0) (hdiv : ∀ x, divergence m x = 0)
    (hQ : (0 : ℝ) < L) :
    ∃ C : ℝ, ∀ (n : ℕ) (Λ : (Fin d → ℤ) → CellMap d n),
      (∀ z, IsCellRobinMap a.field z (Λ z)) →
      ∃ f h : (Fin d → ℤ) → Terminal d n → ℝ, IsAdmissiblePair (cubeCells o L) b f h ∧
        ∑ z ∈ cubeCells o L, price (Λ z) (f z) (h z) ≤
          (∫ y in (cubeOfCells o L).toSet,
            pairEnergy (a.field y) (b.1 + smoothGrad φ y, b.2 + m y)) + C * mesh n := by
  set Q := cubeOfCells o L with hQdef
  set u : Vec d → ℝ := fun y => vecDot b.1 y + φ y with hu
  set j : Vec d → Vec d := fun y => b.2 + m y with hj
  have huc : ContDiff ℝ (⊤ : ℕ∞) u := by
    refine ContDiff.add ?_ hφ
    exact ContDiff.sum fun i _ => contDiff_const.mul (contDiff_apply ℝ ℝ i)
  have hjc : ContDiff ℝ (⊤ : ℕ∞) j := contDiff_const.add hm
  have hjdiv : ∀ x, divergence j x = 0 := by
    intro x
    rw [← hdiv x]
    unfold divergence
    rw [hj, fderiv_const_add]
  have hgrad : ∀ y, smoothGrad u y = b.1 + smoothGrad φ y := by
    intro y
    have h1 : HasFDerivAt (fun w : Vec d => vecDot b.1 w)
        (∑ i, b.1 i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) y :=
      HasFDerivAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
        ((hasFDerivAt_apply (𝕜 := ℝ) i y).const_mul (b.1 i))
    have h2 := h1.fun_add ((hφ.differentiable (by simp) y).hasFDerivAt)
    funext i
    simp only [smoothGrad, Pi.add_apply, hu]
    rw [h2.fderiv]
    simp [Pi.single_apply]
  have hQnd : Q.toBox.IsNondegenerate := fun i => by
    change Q.center i - (L : ℝ) / 2 < Q.center i + (L : ℝ) / 2
    linarith
  have hcpt := Q.toBox.isCompact_closedSet
  have hconv : Convex ℝ Q.toBox.closedSet := by
    rw [Box.closedSet_eq_Icc]
    exact convex_Icc _ _
  obtain ⟨K, hK⟩ := hcpt.exists_bound_of_continuousOn
    (huc.continuous_fderiv (by simp)).continuousOn
  obtain ⟨B, hB⟩ := hcpt.exists_bound_of_continuousOn hjc.continuous.continuousOn
  set K' := max K 0 with hK'
  have hLip : ∀ x ∈ Q.toBox.closedSet, ∀ y ∈ Q.toBox.closedSet, |u y - u x| ≤ K' * ‖y - x‖ :=
    fun x hx y hy => hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => huc.differentiable (by simp) z)
      (fun z hz => (hK z hz).trans (le_max_left _ _)) hx hy
  refine ⟨((cubeCells o L).card : ℝ) * (2 * d * (K' ^ 2 + B ^ 2)), fun n Λ hΛ => ?_⟩
  have hε := mesh_pos n
  set f : (Fin d → ℤ) → Terminal d n → ℝ := fun z x => u (intVec z + x.point) with hf
  set h : (Fin d → ℤ) → Terminal d n → ℝ := fun z x =>
    ∫ y in (unitCell z).square x, vecDot (j y) ((unitCell z).toBox.outerNormal y)
      ∂(unitCell z).toBox.surface with hh
  have hpos : ∀ (z : Fin d → ℤ) (x : Terminal d n),
      intVec z + x.point ∈ (unitCell z).square x := by
    intro z x
    rw [mem_square_iff]
    refine ⟨rfl, fun i _ => ?_⟩
    rw [sub_self, abs_zero]
    exact half_pos hε
  have hcell : ∀ z ∈ cubeCells o L, IsZeroTotal (h z) ∧ price (Λ z) (f z) (h z) ≤
      (∫ y in (unitCell z).toSet,
        pairEnergy (a.field y) (b.1 + smoothGrad φ y, b.2 + m y)) +
        2 * d * (K' ^ 2 + B ^ 2) * mesh n := by
    intro z hz
    have hsq := square_subset_closed (n := n) hz
    have h1 := price_le_of_smooth hP hc a z (hΛ z) huc hjc (fun x _ => hjdiv x)
      (f := f z) (h := h z) (fun x => rfl) (α := K' * mesh n) (β := B)
      (fun x y hy => by
        rw [abs_sub_comm]
        refine (hLip _ (hsq x (hpos z x)) y (hsq x hy)).trans
          (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _))
        refine (pi_norm_le_iff_of_nonneg hε.le).2 fun i => ?_
        have h2 := (mem_square_iff z x y).1 hy
        rw [Pi.sub_apply, Real.norm_eq_abs]
        by_cases hi : i = x.dir
        · subst hi
          rw [h2.1, sub_self, abs_zero]
          exact hε.le
        · exact (h2.2 i hi).le.trans (by linarith))
      (fun x y hy => by
        have h3 : vecDot (j y) x.normal = j y x.dir * x.sign := by
          change j y ⬝ᵥ Pi.single x.dir x.sign = _
          rw [dotProduct_single]
        have h4 : |x.sign| = 1 := by
          unfold Terminal.sign
          split_ifs <;> simp
        rw [h3, abs_mul, h4, mul_one, ← Real.norm_eq_abs]
        exact (norm_le_pi_norm (j y) x.dir).trans (hB y (hsq x hy)))
    refine ⟨h1.1, h1.2.trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))⟩
    · refine setIntegral_congr_fun (unitCell z).measurableSet fun y _ => ?_
      simp only [hgrad, hj]
    · field_simp
  refine ⟨f, h, ?_, ?_⟩
  · refine
      { zeroTotal := fun z hz => (hcell z hz).1
        voltage_shared := fun z _ x _ => ?_
        current_shared := fun z _ x _ => ?_
        voltage_exterior := fun z hz x hx => ?_
        current_exterior := fun z hz x hx => ?_ }
    · simp only [hf, position_step]
    · simp only [hh]
      rw [← integral_neg]
      have h1 : ∫ y in (unitCell (z + x.step)).square x.opposite,
          vecDot (j y) ((unitCell (z + x.step)).toBox.outerNormal y)
            ∂(unitCell (z + x.step)).toBox.surface =
          ∫ y in (unitCell (z + x.step)).square x.opposite, -vecDot (j y) x.normal
            ∂(unitCell (z + x.step)).toBox.surface := by
        refine setIntegral_congr_fun (measurableSet_square _ _) fun y hy => ?_
        simp only [outerNormal_square _ _ hy, Terminal.normal_opposite, vecDot_eq_dotProduct,
          dotProduct_neg]
      rw [h1, surface_restrict_step]
      refine setIntegral_congr_fun (measurableSet_square _ _) fun y hy => ?_
      simp only [outerNormal_square _ _ hy]
    · have h1 := hφ0 _ (notMem_cube_of_exterior hz hx (hpos z x))
      simp only [hf, hu, h1, add_zero]
      rfl
    · have h1 : h z x = ∫ _ in (unitCell z).square x, vecDot b.2 x.normal
          ∂(unitCell z).toBox.surface := by
        refine setIntegral_congr_fun (measurableSet_square z x) fun y hy => ?_
        have h2 := hm0 y (notMem_cube_of_exterior hz hx hy)
        simp only [hj, h2, add_zero, outerNormal_square z x hy]
      rw [h1, setIntegral_const, surface_real_square hc, smul_eq_mul]
      rfl
  · have hfin : IsFiniteMeasure (volume.restrict Q.toBox.toSet) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact Q.volume_ne_top.lt_top⟩
    have ha : IsEllipticOn Q.toBox.toSet a.field := by
      refine ⟨fun i k => ?_, ?_⟩
      · have h1 : Continuous fun A : Mat d => A i k := continuous_id.matrix_elem i k
        exact (h1.comp_aestronglyMeasurable a.1.aestronglyMeasurable).restrict
      · obtain ⟨lam, Lam, -, -, h1⟩ := a.exists_elliptic Q
        exact ⟨lam, Lam, h1⟩
    have hX : MemLp (fun y => (b.1 + smoothGrad φ y, b.2 + m y)) 2
        (volume.restrict Q.toBox.toSet) :=
      memLp_prodMk ((memLp_const b.1).add (H1Function.ofSmooth hQnd hφ).memLp_grad)
        ((memLp_const b.2).add (memLp_pi_iff.2 fun i =>
          Q.toBox.memLp_of_continuous ((continuous_apply i).comp hm.continuous)))
    have iE : IntegrableOn
        (fun y => pairEnergy (a.field y) (b.1 + smoothGrad φ y, b.2 + m y)) Q.toSet :=
      integrableOn_pairEnergy hQnd ha hX
    refine (Finset.sum_le_sum fun z hz => (hcell z hz).2).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, sum_setIntegral_unitCell o L iE, Finset.sum_const, nsmul_eq_mul,
      ← hQdef]
    ring

end HDHC.MeshLimit
