module

public import HDHC.Bridge.Descendants
public import HDHC.Defs.Cell.RefinedFields
public import HDHC.Proofs.Foundation.ResponseDilation

/-!
# A descendant as the image of the unit cell

Helpers for `HDHC.DescendantTest.Stmt` and `HDHC.DescendantFlux.Stmt`. A descendant `D` with center
`c` and side `s` is the image of the unit cell under `y ↦ c + s y`. The function `u` on `D` is
replaced by `y ↦ s⁻¹ u(c + s y)`, which has the gradient `∇u(c + s y)`.
-/

@[expose] public section

open MeasureTheory

namespace HDHC.CellB.DescendantTest

variable {d m : ℕ} {U V : Set (Vec d)} {c : Vec d} {r : ℝ}

/-! ## Change of variables -/

theorem map_affine (c : Vec d) (hr : 0 < r) :
    (volume : Measure (Vec d)).map (fun x => c + r • x) = ENNReal.ofReal (r ^ d)⁻¹ • volume := by
  have h1 : (fun x : Vec d => c + r • x) = (fun y => c + y) ∘ fun x => r • x := rfl
  rw [h1, ← Measure.map_map (measurable_const_add c) (measurable_const_smul r),
    Measure.map_addHaar_smul volume hr.ne', Measure.map_smul, map_add_left_eq_self,
    Module.finrank_fin_fun, abs_of_pos (inv_pos.2 (pow_pos hr d))]
  exact (measurable_const_add c).aemeasurable

theorem embedding_affine (c : Vec d) (hr : 0 < r) :
    MeasurableEmbedding fun x : Vec d => c + r • x :=
  ((Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft c)).measurableEmbedding

theorem map_restrict_affine (hr : 0 < r) (hV : V = (fun x => c + r • x) ⁻¹' U) :
    (volume.restrict V).map (fun x => c + r • x) =
      ENNReal.ofReal (r ^ d)⁻¹ • volume.restrict U := by
  rw [hV, ← (embedding_affine c hr).restrict_map, map_affine c hr, Measure.restrict_smul]

theorem memLp_affine {f : Vec d → ℝ} (hr : 0 < r) (hV : V = (fun x => c + r • x) ⁻¹' U)
    (hf : MemLp f 2 (volume.restrict U)) :
    MemLp (fun x => f (c + r • x)) 2 (volume.restrict V) := by
  have h : MemLp f 2 ((volume.restrict V).map fun x => c + r • x) := by
    rw [map_restrict_affine hr hV]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact h.comp_of_map (embedding_affine c hr).measurable.aemeasurable

theorem setIntegral_affine (hr : 0 < r) (hV : V = (fun x => c + r • x) ⁻¹' U) (g : Vec d → ℝ) :
    ∫ x in V, g (c + r • x) = (r ^ d)⁻¹ * ∫ x in U, g x := by
  rw [← (embedding_affine c hr).integral_map, map_restrict_affine hr hV,
    integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.2 (pow_nonneg hr.le d)),
    smul_eq_mul]

theorem fderiv_affine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (c : E) (r : ℝ) (x : E) :
    fderiv ℝ (fun y => f (c + r • y)) x = r • fderiv ℝ f (c + r • x) := by
  rw [fderiv_comp_smul (f := fun y => f (c + y)), fderiv_comp_add_left]

theorem affine_inverse (hr : r ≠ 0) (x : Vec d) : c + r • (-(r⁻¹ • c) + r⁻¹ • x) = x := by
  rw [smul_add, smul_neg, smul_inv_smul₀ hr, smul_inv_smul₀ hr, add_neg_cancel_left]

theorem inverse_affine (hr : r ≠ 0) (x : Vec d) : -(r⁻¹ • c) + r⁻¹ • (c + r • x) = x := by
  rw [smul_add, inv_smul_smul₀ hr, neg_add_cancel_left]

/-! ## The function `y ↦ r⁻¹ u(c + r y)` -/

/-- The pullback `y ↦ r⁻¹ u(c + r y)` of `u ∈ H¹(U)`. -/
noncomputable def pull (hr : 0 < r) (hV : V = (fun x => c + r • x) ⁻¹' U) (u : H1Function U) :
    H1Function V where
  toFun x := r⁻¹ * u.toFun (c + r • x)
  grad x := u.grad (c + r • x)
  memL2 := (memLp_affine hr hV u.memL2).const_mul r⁻¹
  gradMemL2 i := memLp_affine hr hV (u.gradMemL2 i)
  hasWeakGradient i φ h1 h2 h3 := by
    have hr' : r⁻¹ ≠ 0 := inv_ne_zero hr.ne'
    set T : Vec d ≃ₜ Vec d :=
      (Homeomorph.smulOfNeZero r⁻¹ hr').trans (Homeomorph.addLeft (-(r⁻¹ • c)))
    have hψU : tsupport (fun y => φ (-(r⁻¹ • c) + r⁻¹ • y)) ⊆ U := by
      have e : tsupport (fun y => φ (-(r⁻¹ • c) + r⁻¹ • y)) = T ⁻¹' tsupport φ :=
        tsupport_comp_eq_preimage φ T
      rw [e]
      intro y hy
      have h : -(r⁻¹ • c) + r⁻¹ • y ∈ V := h3 hy
      rw [hV, Set.mem_preimage, affine_inverse hr.ne'] at h
      exact h
    have h := u.hasWeakGradient i (fun y => φ (-(r⁻¹ • c) + r⁻¹ • y))
      (h1.comp (contDiff_const.add (contDiff_id.const_smul r⁻¹)))
      (h2.comp_homeomorph T) hψU
    rw [← mul_right_inj' (inv_ne_zero (pow_pos hr d).ne'), mul_neg, ← setIntegral_affine hr hV,
      ← setIntegral_affine hr hV] at h
    simp only [fderiv_affine, inverse_affine hr.ne'] at h
    simpa only [smul_apply, smul_eq_mul, mul_left_comm, mul_assoc] using h

@[simp] theorem pull_grad (hr : 0 < r) (hV : V = (fun x => c + r • x) ⁻¹' U) (u : H1Function U)
    (x : Vec d) : (pull hr hV u).grad x = u.grad (c + r • x) := rfl

theorem valueOf_pull (hr : 0 < r) (hV : V = (fun x => c + r • x) ⁻¹' U)
    (u : Fin m → H1Function U) (x : Vec d) :
    r • valueOf (fun i => pull hr hV (u i)) x = valueOf u (c + r • x) := by
  refine PiLp.ext fun i => ?_
  exact mul_inv_cancel_left₀ hr.ne' _

theorem voltAverage_pull (hr : 0 < r) (hV : V = (fun x => c + r • x) ⁻¹' U)
    (u : Fin m → H1Function U) :
    r • voltAverage V (fun i => pull hr hV (u i)) = voltAverage U u := by
  refine PiLp.ext fun i => ?_
  change r * volumeAverage V (fun x => r⁻¹ * (u i).toFun (c + r • x)) = volumeAverage U (u i).toFun
  rw [← F1.volumeAverage_comp_affine hr hV, volumeAverage, integral_const_mul, volumeAverage]
  field_simp

/-- The derivatives of `W(c + r y, r b)` along the pullback. -/
theorem compGrad_pull (hr : 0 < r) (hV : V = (fun x => c + r • x) ⁻¹' U)
    (u : Fin m → H1Function U) (W : Vec d → Volt m → ℝ) (x : Vec d) (k : Fin d) :
    compGrad (fun y b => W (c + r • y) (r • b)) (fun i => pull hr hV (u i)) x k =
      r * compGrad W u (c + r • x) k := by
  have h1 := fderiv_affine (fun y => W y (valueOf u (c + r • x))) c r x
  have h2 : ∀ b, fderiv ℝ (fun b => W (c + r • x) (r • b)) b =
      r • fderiv ℝ (W (c + r • x)) (r • b) := fun b => fderiv_comp_smul (f := W (c + r • x)) r
  simp only [compGrad, valueOf_pull, h1, h2, pull_grad, smul_apply, smul_eq_mul,
    mul_add, Finset.mul_sum, mul_assoc]

section Field

variable (hr : 0 < r) (hV : V = (fun x => c + r • x) ⁻¹' U) (a : CoeffSpace d)
include hr hV

theorem isWeakSolution_pull {u : H1Function U} (hu : IsWeakSolution a.field u) :
    IsWeakSolution (dilateCoeff c r hr a).field (pull hr hV u) := by
  intro φ
  have h := hu (F1.pullH10 (inv_pos.2 hr) (F1.preimage_inverse hr.ne' hV) φ)
  simp only [F1.pullH10_grad] at h
  have e := setIntegral_affine hr hV fun x =>
    vecDot (φ.grad (-(r⁻¹ • c) + r⁻¹ • x)) (matVecMul (a.field x) (u.grad x))
  rw [h, mul_zero] at e
  rw [← e]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (dilateCoeff_field c r hr a)] with x hx
  rw [hx, inverse_affine hr.ne', pull_grad]

theorem gradEnergy_pull (u : Fin m → H1Function U) :
    gradEnergy V (dilateCoeff c r hr a).field (fun i => pull hr hV (u i)) =
      (r ^ d)⁻¹ * gradEnergy U a.field u := by
  rw [gradEnergy, gradEnergy, ← setIntegral_affine hr hV]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (dilateCoeff_field c r hr a)] with x hx
  simp only [hx, pull_grad]

theorem testDensity_pull (u : Fin m → H1Function U) (W : Vec d → Volt m → Volt m) :
    ∫ x in V, testDensity (dilateCoeff c r hr a).field (fun y b => W (c + r • y) (r • b))
        (fun i => pull hr hV (u i)) x =
      r * ((r ^ d)⁻¹ * ∫ x in U, testDensity a.field W u x) := by
  rw [← setIntegral_affine hr hV, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (dilateCoeff_field c r hr a)] with x hx
  simp only [testDensity, hx, pull_grad, Finset.mul_sum, vecDot]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [compGrad_pull hr hV u (fun y b => W y b i), mul_assoc]

end Field

/-! ## The descendant -/

theorem side_le_one {D : Cube d} (h : IsTriadicDescendant (unitCell (0 : Fin d → ℤ)) D) :
    D.side ≤ 1 := by
  induction h with
  | refl => exact le_rfl
  | third h' e ih =>
    have := h'.side_pos one_pos
    simp only [Cube.third]; linarith

theorem descendant_trans {Q R T : Cube d} (h : IsTriadicDescendant Q R)
    (h' : IsTriadicDescendant R T) : IsTriadicDescendant Q T := by
  induction h' with
  | refl => exact h
  | third _ e ih => exact ih.third e

theorem unitCell_lo (i : Fin d) :
    (unitCell (0 : Fin d → ℤ)).toBox.lo i = -(1 / 2) := by
  simp [Cube.toBox, unitCell, intVec]

theorem unitCell_hi (i : Fin d) :
    (unitCell (0 : Fin d → ℤ)).toBox.hi i = 1 / 2 := by
  simp [Cube.toBox, unitCell, intVec]

theorem closedSet_unitCell :
    (unitCell (0 : Fin d → ℤ)).toBox.closedSet = closedCell d := by
  ext x
  refine forall_congr' fun i => ?_
  rw [unitCell_lo, unitCell_hi, abs_le]

/-- The open unit cell is the preimage of `D`. -/
theorem toSet_eq_preimage {D : Cube d} (hD : 0 < D.side) :
    (unitCell (0 : Fin d → ℤ)).toBox.toSet =
      (fun x => D.center + D.side • x) ⁻¹' D.toBox.toSet := by
  ext x
  refine forall_congr' fun i => ?_
  rw [unitCell_lo, unitCell_hi]
  simp only [Cube.toBox, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> nlinarith
  · rintro ⟨h1, h2⟩; constructor <;> by_contra h <;> nlinarith

theorem affine_mem_closedSet {D : Cube d} (hD : 0 < D.side) {x : Vec d} (hx : x ∈ closedCell d) :
    D.center + D.side • x ∈ D.toBox.closedSet := by
  intro i
  have h := abs_le.1 (hx i)
  simp only [Cube.toBox, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor <;> nlinarith [h.1, h.2]

theorem eucDist_affine (hr : 0 < r) (x y : Vec d) :
    eucDist (c + r • x) (c + r • y) = r * eucDist x y := by
  have e : vecNormSq (c + r • x - (c + r • y)) = r ^ 2 * vecNormSq (x - y) := by
    simp only [vecNormSq, vecDot, Finset.mul_sum, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [eucDist, e, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le, eucDist]

/-- The bound (2.1) on the unit cell for the field `y ↦ 𝐚(c + s y)`, with the constant
`ρ s^{-γ} ≥ 1`. -/
theorem descendantBound {γ ρ H : ℝ} (hγ : 0 ≤ γ) (hρ : 1 ≤ ρ) {a : CoeffSpace d}
    (ha : HasDescendantBound γ ρ H (unitCell 0) a) {D : Cube d}
    (hD : IsTriadicDescendant (unitCell 0) D) (hs : 0 < D.side) :
    1 ≤ ρ * D.side ^ (-γ) ∧ HasDescendantBound γ (ρ * D.side ^ (-γ)) H (unitCell 0)
      (dilateCoeff D.center D.side hs a) := by
  refine ⟨one_le_mul_of_one_le_of_one_le hρ
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs (side_le_one hD) (by linarith)), ?_⟩
  refine DescendantDilation_of ResponseDilation.proof d γ ρ H (unitCell 0) D.center D.side hs a
    one_pos ?_
  have e : (unitCell (0 : Fin d → ℤ)).affineImage D.center D.side = D := by
    ext i <;> simp [unitCell, Cube.affineImage, intVec]
  rw [e]
  exact fun Q' hQ' => ha Q' (descendant_trans hD hQ')

/-- `m_D` is the side times the number `√(ρ' E')` of the unit cell. -/
theorem cubeSize_eq {γ ρ : ℝ} {D : Cube d} (hs : 0 < D.side) (a : CoeffSpace d)
    (u : Fin m → H1Function D.toBox.toSet) :
    cubeSize γ ρ D a.field u = D.side * √(ρ * D.side ^ (-γ) *
      gradEnergy (unitCell (0 : Fin d → ℤ)).toBox.toSet (dilateCoeff D.center D.side hs a).field
        fun i => pull hs (toSet_eq_preimage hs) (u i)) := by
  rw [gradEnergy_pull, cubeSize]
  change _ = D.side * √(ρ * D.side ^ (-γ) * ((D.side ^ d)⁻¹ * gradEnergy D.toSet a.field u))
  have e : ρ * D.side ^ (-γ) * ((D.side ^ d)⁻¹ * gradEnergy D.toSet a.field u) =
      (D.side ^ (-((d + γ) / 2))) ^ 2 * (ρ * gradEnergy D.toSet a.field u) := by
    have h1 : (D.side ^ (-((d + γ) / 2))) ^ 2 = D.side ^ (-γ) * (D.side ^ d)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le, ← Real.rpow_natCast D.side d,
        ← Real.rpow_neg hs.le, ← Real.rpow_add hs]
      congr 1; push_cast; ring
    rw [h1]; ring
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.rpow_nonneg hs.le _), ← mul_assoc]
  congr 1
  rw [sub_eq_add_neg, Real.rpow_add hs, Real.rpow_one]

end HDHC.CellB.DescendantTest
