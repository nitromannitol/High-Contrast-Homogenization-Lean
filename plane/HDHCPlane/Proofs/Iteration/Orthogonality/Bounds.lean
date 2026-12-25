import HDHCPlane.Proofs.Iteration.Orthogonality.Algebra
import HDHCPlane.Proofs.Iteration.Orthogonality.Divergence
import HDHCPlane.Proofs.Kernel.PeriodicKernel

/-!
# The two bounds of the lemma on orthogonality

The second half of the proof of Lemma `l:orth`: the bound of `∫_{C_0} 𝔼 (|V_r|² + |W_r|²)` by
`∫_{C_0} 𝔼 |D_r|²`, and `V_{r'} = g_1 * V_r` with the periodized kernel at time `1`.
-/

open MeasureTheory
open scoped ENNReal

namespace HDHC.Plane.P11

variable {P : Measure (CoeffSpace 2)} {D : HomData} {Λ α M' r : ℝ}

/-- `|V_r|² + |W_r|²`, in entries. -/
noncomputable def sqVW (D : HomData) (r : ℝ) (y : Vec 2) (a : CoeffSpace 2) : ℝ :=
  ∑ j, ∑ i, (Vm D r y j i a ^ 2 + Wm D r y j i a ^ 2)

/-- `|D_r|²`, in entries. -/
noncomputable def sqD (D : HomData) (r : ℝ) (y : Vec 2) (a : CoeffSpace 2) : ℝ :=
  ∑ j, ∑ i, Dm D r y j i a ^ 2

theorem sqVW_nonneg (D : HomData) (r : ℝ) (y : Vec 2) (a : CoeffSpace 2) : 0 ≤ sqVW D r y a :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

theorem sqD_nonneg (D : HomData) (r : ℝ) (y : Vec 2) (a : CoeffSpace 2) : 0 ≤ sqD D r y a :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

/-- `|V_r|² + |W_r|² ≤ Λ² |D_r|² + 2 Λ ∑ᵢ v · w`, in entries. -/
theorem sum_sq_le (F : Facts P D Λ) (r : ℝ) (y : Vec 2) (a : CoeffSpace 2) :
    ∑ j, ∑ i, (Vm D r y j i a ^ 2 + Wm D r y j i a ^ 2) ≤
      Λ ^ 2 * (∑ j, ∑ i, Dm D r y j i a ^ 2) +
        2 * Λ * (cross D r 0 y a + cross D r 1 y a) := by
  have h (i : Fin 2) := normSq_add_le_of_isHomMatrix F.matrix
    ![Vm D r y 0 i a, Vm D r y 1 i a] ![Wm D r y 0 i a, Wm D r y 1 i a]
  have e (i : Fin 2) : ![Wm D r y 0 i a, Wm D r y 1 i a] -
      matVecMul D.sbar ![Vm D r y 0 i a, Vm D r y 1 i a] =
        ![Dm D r y 0 i a, Dm D r y 1 i a] := by
    funext j
    fin_cases j <;> simp [matVecMul, Fin.sum_univ_two, Dm_eq]
  simp only [e] at h
  have h0 := h 0
  have h1 := h 1
  simp [vecNormSq, vecDot, Fin.sum_univ_two] at h0 h1
  simp only [Fin.sum_univ_two, cross, sq]
  nlinarith

/-! ## Periodic expectations -/

/-- A bounded periodic expectation: `y ↦ 𝔼 G_y` with `G_{y+n} = G_y ∘ τ_n`. -/
theorem periodic_integral (F : Facts P D Λ) {G : Vec 2 → CoeffSpace 2 → ℝ}
    (hG : ∀ y, Measurable (G y))
    (ht : ∀ (y : Vec 2) (n : Fin 2 → ℤ) a, G (y + intVec n) a = G y (translateCoeff n a)) :
    IsPeriodic fun y => ∫ a, G y a ∂P := by
  intro n y
  dsimp only
  rw [← integral_translate F n (hG y)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun a => ht y n a)

/-! ## Integrability and bounds of the expectations -/

section

variable (F : Facts P D Λ) (hM0 : 0 ≤ M') (hR : HasRate D P 2 α M') (hr : 1 ≤ r)
include F hr

theorem measurable_sqVW : Measurable (Function.uncurry (sqVW D r)) := by
  have hr0 : 0 < r := one_pos.trans_le hr
  change Measurable fun p : Vec 2 × CoeffSpace 2 =>
    ∑ j, ∑ i, (Vm D r p.1 j i p.2 ^ 2 + Wm D r p.1 j i p.2 ^ 2)
  refine Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun i _ => ?_
  exact ((measurable_Vm F hr0 j i).pow_const 2).add ((measurable_Wm F hr0 j i).pow_const 2)

theorem measurable_sqD : Measurable (Function.uncurry (sqD D r)) := by
  have hr0 : 0 < r := one_pos.trans_le hr
  change Measurable fun p : Vec 2 × CoeffSpace 2 => ∑ j, ∑ i, Dm D r p.1 j i p.2 ^ 2
  refine Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun i _ => ?_
  exact (measurable_Dm F hr0 j i).pow_const 2

theorem measurable_integral_sqVW : Measurable fun y => ∫ a, sqVW D r y a ∂P := by
  have := F.prob
  exact ((measurable_sqVW F hr).stronglyMeasurable.integral_prod_right' (ν := P)).measurable

theorem measurable_integral_sqD : Measurable fun y => ∫ a, sqD D r y a ∂P := by
  have := F.prob
  exact ((measurable_sqD F hr).stronglyMeasurable.integral_prod_right' (ν := P)).measurable

include hM0 hR

theorem integrable_sq_add (y : Vec 2) (j i : Fin 2) :
    Integrable (fun a => Vm D r y j i a ^ 2 + Wm D r y j i a ^ 2) P :=
  (memLp_VW F hM0 hR hr y j i).1.1.integrable_sq.add
    (memLp_VW F hM0 hR hr y j i).2.1.integrable_sq

theorem integrable_sqVW (y : Vec 2) : Integrable (sqVW D r y) P :=
  integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ =>
    integrable_sq_add F hM0 hR hr y j i

theorem integrable_sqD (y : Vec 2) : Integrable (sqD D r y) P :=
  integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ =>
    (memLp_Dm F hM0 hR hr y j i).1.integrable_sq

theorem integral_sqVW (y : Vec 2) : ∫ a, sqVW D r y a ∂P =
    ∑ j, ∑ i, ∫ a, (Vm D r y j i a ^ 2 + Wm D r y j i a ^ 2) ∂P := by
  unfold sqVW
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ =>
    integrable_sq_add F hM0 hR hr y j i]
  exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun i _ =>
    integrable_sq_add F hM0 hR hr y j i

theorem integrableOn_integral_sqVW : IntegrableOn (fun y => ∫ a, sqVW D r y a ∂P) cell := by
  refine Integrable.of_bound (measurable_integral_sqVW F hr).aestronglyMeasurable
    (8 * (M' * r ^ (-α)) ^ 2) (Filter.Eventually.of_forall fun y => ?_)
  have h1 (j i : Fin 2) : ∫ a, (Vm D r y j i a ^ 2 + Wm D r y j i a ^ 2) ∂P ≤
      2 * (M' * r ^ (-α)) ^ 2 := by
    have h := memLp_VW F hM0 hR hr y j i
    rw [integral_add h.1.1.integrable_sq h.2.1.integrable_sq]
    linarith [h.1.2, h.2.2]
  rw [Real.norm_of_nonneg (integral_nonneg fun a => sqVW_nonneg _ _ _ a),
    integral_sqVW F hM0 hR hr]
  simp only [Fin.sum_univ_two]
  linarith [h1 0 0, h1 0 1, h1 1 0, h1 1 1]

theorem integrableOn_integral_sqD : IntegrableOn (fun y => ∫ a, sqD D r y a ∂P) cell := by
  refine Integrable.of_bound (measurable_integral_sqD F hr).aestronglyMeasurable
    (4 * (3 * Λ * M' * r ^ (-α)) ^ 2) (Filter.Eventually.of_forall fun y => ?_)
  have h (j i : Fin 2) := (memLp_Dm F hM0 hR hr y j i)
  rw [Real.norm_of_nonneg (integral_nonneg fun a => sqD_nonneg _ _ _ a)]
  unfold sqD
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => (h j i).1.integrable_sq]
  simp only [Fin.sum_univ_two]
  rw [integral_add (h 0 0).1.integrable_sq (h 0 1).1.integrable_sq,
    integral_add (h 1 0).1.integrable_sq (h 1 1).1.integrable_sq]
  linarith [(h 0 0).2, (h 0 1).2, (h 1 0).2, (h 1 1).2]

theorem integrable_cross (i : Fin 2) (y : Vec 2) : Integrable (cross D r i y) P :=
  ((memLp_VW F hM0 hR hr y 0 i).1.1.integrable_mul (memLp_VW F hM0 hR hr y 0 i).2.1).add
    ((memLp_VW F hM0 hR hr y 1 i).1.1.integrable_mul (memLp_VW F hM0 hR hr y 1 i).2.1)

theorem integrableOn_integral_cross (i : Fin 2) :
    IntegrableOn (fun y => ∫ a, cross D r i y a ∂P) cell := by
  have := F.prob
  have hr0 : 0 < r := one_pos.trans_le hr
  have hcm : Measurable (Function.uncurry (cross D r i)) :=
    ((measurable_Vm F hr0 0 i).mul (measurable_Wm F hr0 0 i)).add
      ((measurable_Vm F hr0 1 i).mul (measurable_Wm F hr0 1 i))
  refine Integrable.of_bound
    (hcm.stronglyMeasurable.integral_prod_right' (ν := P)).aestronglyMeasurable
    (8 * (M' * r ^ (-α)) ^ 2) (Filter.Eventually.of_forall fun y => ?_)
  have hb (a : CoeffSpace 2) : ‖cross D r i y a‖ ≤ sqVW D r y a := by
    have h (u v : ℝ) : |u * v| ≤ u ^ 2 + v ^ 2 := abs_le.2
      ⟨by nlinarith [sq_nonneg (u + v), sq_nonneg u, sq_nonneg v],
        by nlinarith [sq_nonneg (u - v), sq_nonneg u, sq_nonneg v]⟩
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ((add_le_add (h _ _) (h _ _)).trans ?_)
    have h2 (j k : Fin 2) : 0 ≤ Vm D r y j k a ^ 2 + Wm D r y j k a ^ 2 := by positivity
    simp only [sqVW, Fin.sum_univ_two]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
      linarith [h2 0 0, h2 0 1, h2 1 0, h2 1 1]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    (integrable_cross F hM0 hR hr i y).norm (integrable_sqVW F hM0 hR hr y) hb).trans ?_)
  have h1 (j i : Fin 2) : ∫ a, (Vm D r y j i a ^ 2 + Wm D r y j i a ^ 2) ∂P ≤
      2 * (M' * r ^ (-α)) ^ 2 := by
    have h := memLp_VW F hM0 hR hr y j i
    rw [integral_add h.1.1.integrable_sq h.2.1.integrable_sq]
    linarith [h.1.2, h.2.2]
  rw [integral_sqVW F hM0 hR hr]
  simp only [Fin.sum_univ_two]
  linarith [h1 0 0, h1 0 1, h1 1 0, h1 1 1]

/-- The first bound of the lemma. -/
theorem setIntegral_sqVW_le (hcross : ∀ i : Fin 2, ∫ y in cell, ∫ a, cross D r i y a ∂P = 0) :
    ∫ y in cell, ∫ a, sqVW D r y a ∂P ≤ Λ ^ 2 * ∫ y in cell, ∫ a, sqD D r y a ∂P := by
  have hf0 := integrableOn_integral_cross F hM0 hR hr 0
  have hf1 := integrableOn_integral_cross F hM0 hR hr 1
  have hd := integrableOn_integral_sqD F hM0 hR hr
  have he := integrableOn_integral_sqVW F hM0 hR hr
  set f₀ : Vec 2 → ℝ := fun y => ∫ a, cross D r 0 y a ∂P with h0
  set f₁ : Vec 2 → ℝ := fun y => ∫ a, cross D r 1 y a ∂P with h1
  set d : Vec 2 → ℝ := fun y => ∫ a, sqD D r y a ∂P with hdd
  have hpt (y : Vec 2) : ∫ a, sqVW D r y a ∂P ≤ Λ ^ 2 * d y + 2 * Λ * (f₀ y + f₁ y) := by
    have c0 := integrable_cross F hM0 hR hr 0 y
    have c1 := integrable_cross F hM0 hR hr 1 y
    have i1 : Integrable (fun a => Λ ^ 2 * sqD D r y a) P :=
      (integrable_sqD F hM0 hR hr y).const_mul _
    have i01 : Integrable (fun a => cross D r 0 y a + cross D r 1 y a) P := c0.add c1
    have i2 : Integrable (fun a => 2 * Λ * (cross D r 0 y a + cross D r 1 y a)) P :=
      i01.const_mul _
    have i3 : Integrable (fun a => Λ ^ 2 * sqD D r y a +
        2 * Λ * (cross D r 0 y a + cross D r 1 y a)) P := i1.add i2
    refine (integral_mono (integrable_sqVW F hM0 hR hr y) i3
      fun a => sum_sq_le F r y a).trans (le_of_eq ?_)
    rw [integral_add i1 i2, integral_const_mul, integral_const_mul, integral_add c0 c1]
  have j1 : IntegrableOn (fun y => Λ ^ 2 * d y) cell := hd.const_mul _
  have j01 : IntegrableOn (fun y => f₀ y + f₁ y) cell := hf0.add hf1
  have j2 : IntegrableOn (fun y => 2 * Λ * (f₀ y + f₁ y)) cell := j01.const_mul _
  have j3 : IntegrableOn (fun y => Λ ^ 2 * d y + 2 * Λ * (f₀ y + f₁ y)) cell := j1.add j2
  refine (integral_mono he j3 hpt).trans (le_of_eq ?_)
  have z0 : ∫ y in cell, f₀ y = 0 := hcross 0
  have z1 : ∫ y in cell, f₁ y = 0 := hcross 1
  rw [integral_add j1 j2, integral_const_mul, integral_const_mul, integral_add hf0 hf1, z0, z1]
  ring

end

/-! ## The kernel at time one -/

/-- `‖g_1 * X(y)‖_2² ≤ C ∫_{C_0} ‖X‖_2²` for a stationary `X`. -/
theorem jensen_periodic (F : Facts P D Λ) {CG : ℝ}
    (hper : ∀ x, ∑' n : Fin 2 → ℤ, gauss D.q 1 (x + intVec n) ≤ CG) (y : Vec 2)
    {X : Vec 2 → CoeffSpace 2 → ℝ} (hXm : Measurable (Function.uncurry X))
    (hXL : ∀ z, MemLp (X z) 2 P) {B : ℝ} (hXB : ∀ z, ∫ a, X z a ^ 2 ∂P ≤ B)
    (hXt : ∀ (z : Vec 2) (k : Fin 2 → ℤ) a, X (z + intVec k) a = X z (translateCoeff k a)) :
    MemLp (fun a => ∫ z, gauss D.q 1 (y - z) * X z a) 2 P ∧
      ∫ a, (∫ z, gauss D.q 1 (y - z) * X z a) ^ 2 ∂P ≤
        CG * ∫ z in cell, ∫ a, X z a ^ 2 ∂P := by
  have := F.prob
  have hq : IsShape D.q Λ := F.matrix.isShape
  have hg : Integrable fun z => gauss D.q 1 (y - z) :=
    (P7.integrable_gauss hq one_pos).comp_sub_left y
  have hg0 (z : Vec 2) : 0 ≤ gauss D.q 1 (y - z) := P7.gauss_nonneg hq one_pos _
  have hgm : Measurable fun z => gauss D.q 1 (y - z) :=
    (P7.continuous_gauss D.q 1).measurable.comp (measurable_const.sub measurable_id)
  have h := integral_sq_weight_le (ν := volume) (P := P) hg0 hgm hg hXm hXL hXB
  refine ⟨h.1, h.2.trans ?_⟩
  rw [integral_sub_left_eq_self (gauss D.q 1) volume y, P7.integral_gauss hq one_pos, one_mul]
  set k : Vec 2 → ℝ := fun z => ∫ a, X z a ^ 2 ∂P with hk
  have hkm : Measurable k :=
    ((hXm.pow_const 2).stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  have hk0 (z : Vec 2) : 0 ≤ k z := integral_nonneg fun _ => sq_nonneg _
  have hkB (z : Vec 2) : ‖k z‖ ≤ B := by
    rw [Real.norm_of_nonneg (hk0 z)]
    exact hXB z
  have hkp : IsPeriodic k := by
    refine periodic_integral F (G := fun z a => X z a ^ 2)
      (fun z => (hXm.comp measurable_prodMk_left).pow_const 2) fun z n a => ?_
    rw [hXt]
  rw [integral_fold (P7.integrable_gauss hq one_pos) (P7.gauss_nonneg hq one_pos) hkm hkB hkp,
    ← integral_const_mul]
  have hki : IntegrableOn k cell :=
    Integrable.of_bound hkm.aestronglyMeasurable _ (Filter.Eventually.of_forall hkB)
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => ?_) (hki.const_mul _)
    (Filter.Eventually.of_forall fun z => ?_)
  · exact mul_nonneg (tsum_nonneg fun _ => P7.gauss_nonneg hq one_pos _) (hk0 z)
  · exact mul_le_mul_of_nonneg_right (hper _) (hk0 z)

/-- `‖|Y(y)|‖_2² ≤ C ∫_{C_0} e` for `Y = g_1 * X`, matrix-valued. -/
theorem eLpNorm_opNorm_conv_le (F : Facts P D Λ) {CG : ℝ} (hCG : 0 ≤ CG)
    (hper : ∀ x, ∑' n : Fin 2 → ℤ, gauss D.q 1 (x + intVec n) ≤ CG) (y : Vec 2)
    {X : Vec 2 → Fin 2 → Fin 2 → CoeffSpace 2 → ℝ} {Z : Fin 2 → Fin 2 → CoeffSpace 2 → ℝ}
    {Y : CoeffSpace 2 → Mat 2}
    (hXm : ∀ j i, Measurable (Function.uncurry fun z a => X z j i a))
    (hXL : ∀ z j i, MemLp (X z j i) 2 P) {B : ℝ} (hXB : ∀ z j i, ∫ a, X z j i a ^ 2 ∂P ≤ B)
    (hXt : ∀ (z : Vec 2) (k : Fin 2 → ℤ) j i a,
      X (z + intVec k) j i a = X z j i (translateCoeff k a))
    (hsg : ∀ j i a, Z j i a = ∫ z, gauss D.q 1 (y - z) * X z j i a)
    (hae : ∀ j i, (fun a => Y a j i) =ᵐ[P] Z j i) {e : Vec 2 → ℝ} (hei : IntegrableOn e cell)
    (hle : ∀ z, ∑ j, ∑ i, ∫ a, X z j i a ^ 2 ∂P ≤ e z) {E : ℝ} (hE : ∫ z in cell, e z ≤ E)
    {N : ℝ} (hN : 0 ≤ N) (hNE : CG * E ≤ N ^ 2) :
    eLpNorm (fun a => opNorm (Y a)) 2 P ≤ ENNReal.ofReal N := by
  have := F.prob
  have hj (j i : Fin 2) := jensen_periodic F hper y (X := fun z a => X z j i a) (hXm j i)
    (fun z => hXL z j i) (fun z => hXB z j i) (fun z k a => hXt z k j i a)
  have hZ (j i : Fin 2) : Z j i = fun a => ∫ z, gauss D.q 1 (y - z) * X z j i a :=
    funext (hsg j i)
  have hL2 (j i : Fin 2) : MemLp (Z j i) 2 P := by
    rw [hZ]
    exact (hj j i).1
  refine eLpNorm_opNorm_le (X := Z) hL2 hae hN ?_
  have h1 (j i : Fin 2) : ∫ a, Z j i a ^ 2 ∂P ≤ CG * ∫ z in cell, ∫ a, X z j i a ^ 2 ∂P := by
    rw [hZ]
    exact (hj j i).2
  have hki (j i : Fin 2) : IntegrableOn (fun z => ∫ a, X z j i a ^ 2 ∂P) cell := by
    refine Integrable.of_bound
      ((hXm j i).pow_const 2).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      B (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact hXB z j i
  have h2 : ∑ j, ∑ i, ∫ z in cell, ∫ a, X z j i a ^ 2 ∂P ≤ ∫ z in cell, e z := by
    have hsumi : IntegrableOn (fun z => ∑ j, ∑ i, ∫ a, X z j i a ^ 2 ∂P) cell :=
      integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => hki j i
    refine le_of_eq_of_le ?_ (integral_mono hsumi hei hle)
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => hki j i]
    exact Finset.sum_congr rfl fun j _ => (integral_finsetSum _ fun i _ => hki j i).symm
  have h3 : ∑ j, ∑ i, ∫ a, Z j i a ^ 2 ∂P ≤
      CG * ∑ j, ∑ i, ∫ z in cell, ∫ a, X z j i a ^ 2 ∂P := by
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => h1 j i
  exact h3.trans ((mul_le_mul_of_nonneg_left (h2.trans hE) hCG).trans hNE)

end HDHC.Plane.P11
