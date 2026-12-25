import HDHCPlane.Proofs.Boundary.BoundaryTerms.Cells
import HDHCPlane.Proofs.Boundary.Splitting
import HDHCPlane.Proofs.Cube.DualCube
import HDHCPlane.Proofs.Cube.ProductCube
import HDHCPlane.Proofs.Cube.GoodSymmetry

/-!
# Duality and products on one unit cell

`DualCube.Stmt` and `ProductCube.Stmt` on the cell `n + Q_1`, for smooth test functions with bounded
derivatives.
-/

open MeasureTheory Set
open scoped ContDiff

namespace HDHC.Plane.P12

/-! ## Elementary facts -/

theorem norm_le_vecLen (g : Vec 2) : ‖g‖ ≤ vecLen g := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  refine Real.abs_le_sqrt ?_
  rw [vecNormSq, vecDot, sq]
  exact Finset.single_le_sum (f := fun j => g j * g j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

theorem abs_apply_le_vecLen (g : Vec 2) (i : Fin 2) : |g i| ≤ vecLen g := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm g i).trans (norm_le_vecLen g)

theorem abs_apply_le_opNorm (M : Mat 2) (i j : Fin 2) : |M i j| ≤ opNorm M := by
  have h := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M).le_opNorm
    (EuclideanSpace.single j (1 : ℝ))
  rw [PiLp.norm_single, norm_one, mul_one] at h
  refine le_trans ?_ h
  have h2 := PiLp.norm_apply_le
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M (EuclideanSpace.single j (1 : ℝ))) i
  rw [Real.norm_eq_abs] at h2
  refine le_trans (le_of_eq (congrArg abs ?_)) h2
  simp [Matrix.mulVec, dotProduct]

theorem abs_sub_le_of_abs_grad_le {U : Set (Vec 2)} (hU : Convex ℝ U) {f : Vec 2 → ℝ}
    (hf : ContDiff ℝ ∞ f) {C : ℝ} (hC : 0 ≤ C) (h : ∀ x ∈ U, ∀ i, |grad f x i| ≤ C)
    {x y : Vec 2} (hx : x ∈ U) (hy : y ∈ U) : |f x - f y| ≤ 2 * C * vecLen (x - y) := by
  have hd : ∀ z ∈ U, DifferentiableAt ℝ f z := fun z _ => (hf.differentiable (by simp)) z
  have hb : ∀ z ∈ U, ‖fderiv ℝ f z‖ ≤ 2 * C := by
    intro z hz
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have e : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by
      funext i
      fin_cases i <;> simp
    have e2 : fderiv ℝ f z v = v 0 * grad f z 0 + v 1 * grad f z 1 := by
      conv_lhs => rw [e]
      rw [map_add, map_smul, map_smul]
      rfl
    have b : ∀ i, |v i * grad f z i| ≤ ‖v‖ * C := fun i => by
      rw [abs_mul, ← Real.norm_eq_abs (v i)]
      exact mul_le_mul (norm_le_pi_norm v i) (h z hz i) (abs_nonneg _) (norm_nonneg _)
    rw [Real.norm_eq_abs, e2]
    refine (abs_add_le _ _).trans ((add_le_add (b 0) (b 1)).trans (le_of_eq ?_))
    ring
  have := hU.norm_image_sub_le_of_norm_fderiv_le hd hb hy hx
  rw [Real.norm_eq_abs] at this
  exact this.trans (mul_le_mul_of_nonneg_left (norm_le_vecLen _) (by positivity))

theorem grad_vecDot (b : Vec 2) : grad (fun x => vecDot b x) = fun _ => b := by
  funext x i
  set ℓ : Vec 2 →L[ℝ] ℝ := ∑ j, b j • ContinuousLinearMap.proj j with hℓ
  have e : (fun x => vecDot b x) = ⇑ℓ := by
    funext y
    simp [hℓ, vecDot]
  rw [grad, e, ℓ.fderiv]
  fin_cases i <;> simp [hℓ]

theorem contDiff_vecDot (b : Vec 2) : ContDiff ℝ ∞ fun x : Vec 2 => vecDot b x := by
  unfold vecDot
  fun_prop

/-- `u + b · x` in `H¹(U)`, for `u ∈ H¹_loc(ℝ²)` and a bounded set `U`. -/
theorem exists_h1_add_linear {U : Set (Vec 2)} (hU : Bornology.IsBounded U) (hUm : MeasurableSet U)
    {u : Vec 2 → ℝ} {g : Vec 2 → Vec 2} (h : IsH1Loc univ u g) (b : Vec 2) :
    ∃ w : H1Function U, (w.toFun = fun x => u x + vecDot b x) ∧ w.grad = fun x => g x + b := by
  obtain ⟨w, h1, h2⟩ := exists_h1_mul_sub hU hUm h (f := fun x => vecDot (-b) x)
    (η := fun _ => 1) (contDiff_vecDot _) contDiff_const
  refine ⟨w, h1.trans (funext fun x => ?_), h2.trans (funext fun x => ?_)⟩
  · simp only [vecDot, Fin.sum_univ_two, Pi.neg_apply]
    ring
  · have z : grad (fun _ : Vec 2 => (1 : ℝ)) x = 0 := by
      funext i
      simp [grad]
    rw [grad_vecDot, z]
    simp

/-- A smooth function as an element of `H¹(U)`. -/
theorem exists_h1_smooth {U : Set (Vec 2)} (hU : Bornology.IsBounded U) (hUm : MeasurableSet U)
    {ψ : Vec 2 → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ∃ w : H1Function U, w.toFun = ψ ∧ w.grad = grad ψ :=
  ⟨{ toFun := ψ
     grad := grad ψ
     memL2 := memLp_two_of_continuous hU hUm hψ.continuous
     gradMemL2 := fun i => memLp_two_of_continuous hU hUm (contDiff_grad_apply hψ i).continuous
     hasWeakGradient := fun i _ h1 h2 h3 => setIntegral_mul_fderiv hψ h1 h2 h3 i }, rfl, rfl⟩

/-! ## The cells -/

theorem gaugeSq_le_one_of_mem_cell {q : Mat 2} {Λ : ℝ} (hq : IsShape q Λ) {n : Fin 2 → ℤ}
    {x : Vec 2} (hx : x ∈ (unitCell n).toSet) : gaugeSq q (x - intVec n) < 1 := by
  refine (P7.gaugeSq_le hq _).trans_lt ?_
  have h : ∀ i, (x - intVec n) i * (x - intVec n) i ≤ 1 / 4 := by
    intro i
    have h1 := abs_lt.1 (abs_sub_lt_of_mem_cell hx i)
    change (x i - n i) * (x i - n i) ≤ 1 / 4
    nlinarith [h1.1, h1.2]
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i
  rw [vecNormSq, vecDot]
  refine this.trans_lt ?_
  norm_num

theorem cell_subset_ellipse {q : Mat 2} {Λ : ℝ} (hq : IsShape q Λ) (n : Fin 2 → ℤ) {r : ℝ}
    (hr : 1 ≤ r) : (unitCell n).toSet ⊆ ellipse q (intVec n) r := fun _ hx =>
  (gaugeSq_le_one_of_mem_cell hq hx).trans_le (one_le_pow₀ hr)

theorem nearest_intVec (n : Fin 2 → ℤ) : nearest 1 (intVec n) = n := by
  funext i
  simp only [nearest, intVec, div_one]
  rw [Int.floor_eq_iff]
  constructor <;> norm_num

/-! ## Duality on a cell -/

/-- `DualCube.Stmt` on the cell, for a smooth test function. -/
theorem abs_integral_dual_le {γ Cd : ℝ}
    (hCd : ∀ (Λ : ℝ) (Q : Cube 2) (a : CoeffSpace 2), IsGood γ Λ Q a →
      ∀ w : H1Function Q.toSet, IsWeakSol a.field Q.toSet w.grad →
        ∀ (ψ : H1Function Q.toSet) (b : BlockVec 2),
          |volumeAverage Q.toSet
              fun x => ψ.toFun x * blockVecDot b (solPair a.field w.grad x)| ≤
            Cd * √Λ * pairLen b *
              (|volumeAverage Q.toSet ψ.toFun| + Q.side * l2NormVec Q.toSet ψ.grad) *
              pairNorm a.field Q.toSet (solPair a.field w.grad))
    (hCd0 : 0 ≤ Cd) {Λ : ℝ} {n : Fin 2 → ℤ} {a : CoeffSpace 2}
    (hg : IsGood γ Λ (unitCell n) a) {w : H1Function (unitCell n).toSet}
    (hw : IsWeakSol a.field (unitCell n).toSet w.grad) {ψ : Vec 2 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {N₀ N₁ : ℝ} (hN₁ : 0 ≤ N₁) (h0 : ∀ x ∈ (unitCell n).toSet, |ψ x| ≤ N₀)
    (h1 : ∀ x ∈ (unitCell n).toSet, ∀ i, |grad ψ x i| ≤ N₁) (b : BlockVec 2) :
    |∫ x in (unitCell n).toSet, ψ x * blockVecDot b (solPair a.field w.grad x)| ≤
      Cd * √Λ * pairLen b * (N₀ + 2 * N₁) *
        pairNorm a.field (unitCell n).toSet (solPair a.field w.grad) := by
  let C : Set (Vec 2) := (unitCell n).toSet
  have hC : C = (unitCell n).toSet := rfl
  have hUb : Bornology.IsBounded C := (unitCell n).isBounded
  have hUm : MeasurableSet C := (unitCell n).measurableSet
  have hfin := isFiniteMeasure_restrict_of_isBounded hUb
  obtain ⟨v, v1, v2⟩ := exists_h1_smooth hUb hUm hψ
  have h := hCd Λ (unitCell n) a hg w hw v b
  rw [v1, v2, volumeAverage_cell] at h
  refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (mul_nonneg hCd0 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)))
    (Real.sqrt_nonneg _))
  have hvol : volume.real C = 1 := by rw [measureReal_def, hC, volume_cell, ENNReal.toReal_one]
  have a0 : |volumeAverage C ψ| ≤ N₀ := by
    rw [volumeAverage_cell, ← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (C := N₀) ?_ fun x hx => ?_).trans
      (le_of_eq ?_)
    · rw [volume_cell]
      exact ENNReal.one_lt_top
    · rw [Real.norm_eq_abs]
      exact h0 x hx
    · rw [hvol, mul_one]
  have a1 : l2NormVec C (grad ψ) ≤ 2 * N₁ := by
    rw [l2NormVec, volumeAverage_cell]
    refine (Real.sqrt_le_left (by positivity)).2 ?_
    have hb : ∀ x ∈ C, ‖vecNormSq (grad ψ x)‖ ≤ (2 * N₁) ^ 2 := by
      intro x hx
      rw [Real.norm_of_nonneg (vecNormSq_nonneg _), vecNormSq, vecDot, Fin.sum_univ_two]
      have e : ∀ i, grad ψ x i * grad ψ x i ≤ N₁ ^ 2 := fun i => by
        have := abs_le.1 (h1 x hx i)
        nlinarith [this.1, this.2]
      nlinarith [e 0, e 1, sq_nonneg N₁]
    have hlt : volume C < ⊤ := by
      change volume (unitCell n).toSet < ⊤
      rw [volume_cell]
      exact ENNReal.one_lt_top
    have := norm_setIntegral_le_of_norm_le_const hlt hb
    rw [hvol, mul_one] at this
    exact (le_abs_self _).trans this
  change |volumeAverage C ψ| + 1 * l2NormVec C (grad ψ) ≤ N₀ + 2 * N₁
  linarith

/-- The pair of a solution tested with `b` is square integrable on the cell. -/
theorem memLp_blockVecDot_cell {n : Fin 2 → ℤ} (a : CoeffSpace 2)
    (w : H1Function (unitCell n).toSet) (b : BlockVec 2) :
    MemLp (fun x => blockVecDot b (solPair a.field w.grad x)) 2
      (volume.restrict (unitCell n).toSet) := by
  have hF := (P3.energy_of_subset_cube a (unitCell n) one_pos (unitCell n).measurableSet
    subset_rfl w.memLp_grad).1
  have e : (fun x => blockVecDot b (solPair a.field w.grad x)) = fun x =>
      (b.1 0 * w.grad x 0 + b.1 1 * w.grad x 1) +
        (b.2 0 * matVecMul (a.field x) (w.grad x) 0 +
          b.2 1 * matVecMul (a.field x) (w.grad x) 1) := by
    funext x
    simp only [blockVecDot, solPair, vecDot, Fin.sum_univ_two]
  rw [e]
  exact (((w.gradMemL2 0).const_mul _).add ((w.gradMemL2 1).const_mul _)).add
    (((hF.eval 0).const_mul _).add ((hF.eval 1).const_mul _))

/-! ## The term `(u - u * g_4) κ b · Z_v` -/

/-- One term of `ℓ_3` on a cell: `u - U = (u - c) + (c - U)`, the second part by duality and the
first by the product estimate, where `u - c = f + p' · x + c₀`. -/
theorem abs_integral_term_le {γ Cd Cp : ℝ}
    (hCd : ∀ (Λ : ℝ) (Q : Cube 2) (a : CoeffSpace 2), IsGood γ Λ Q a →
      ∀ w : H1Function Q.toSet, IsWeakSol a.field Q.toSet w.grad →
        ∀ (ψ : H1Function Q.toSet) (b : BlockVec 2),
          |volumeAverage Q.toSet
              fun x => ψ.toFun x * blockVecDot b (solPair a.field w.grad x)| ≤
            Cd * √Λ * pairLen b *
              (|volumeAverage Q.toSet ψ.toFun| + Q.side * l2NormVec Q.toSet ψ.grad) *
              pairNorm a.field Q.toSet (solPair a.field w.grad))
    (hCd0 : 0 ≤ Cd)
    (hCp : ∀ (Λ : ℝ) (Q : Cube 2) (a a' : CoeffSpace 2), IsGood γ Λ Q a →
      a' = a ∨ a' = transposeCoeff a →
      ∀ w w' f : H1Function Q.toSet, IsWeakSol a.field Q.toSet w.grad →
        IsWeakSol a'.field Q.toSet w'.grad →
        (f.grad =ᵐ[volume.restrict Q.toSet] w'.grad ∨
          (fun x => matVecMul rot (f.grad x)) =ᵐ[volume.restrict Q.toSet]
            fun x => matVecMul (a'.field x) (w'.grad x)) →
        ∀ (p : Vec 2) (c₀ N L : ℝ) (η : Vec 2 → ℝ), (∀ x ∈ Q.toSet, |η x| ≤ N) →
          (∀ x ∈ Q.toSet, ∀ y ∈ Q.toSet, |η x - η y| ≤ L * vecLen (x - y)) →
          ∀ b : BlockVec 2,
            let v : Vec 2 → ℝ := fun x => f.toFun x + vecDot p x + c₀
            let A : ℝ := N * l2Norm Q.toSet v
            let B : ℝ := √Λ * Q.side *
              (N * (pairNorm a'.field Q.toSet (solPair a'.field w'.grad) + vecLen p) +
                L * l2Norm Q.toSet v)
            |volumeAverage Q.toSet
                fun x => η x * v x * blockVecDot b (solPair a.field w.grad x)| ≤
              Cp * √Λ * pairLen b * pairNorm a.field Q.toSet (solPair a.field w.grad) *
                (A + A ^ (1 - 1 / (2 - γ)) * B ^ (1 / (2 - γ))))
    (hCp0 : 0 ≤ Cp) (hγ : γ < 1) {Λ : ℝ} {n : Fin 2 → ℤ} {a a' : CoeffSpace 2}
    (hg : IsGood γ Λ (unitCell n) a) (ha' : a' = a ∨ a' = transposeCoeff a)
    {w w' f : H1Function (unitCell n).toSet} (hw : IsWeakSol a.field (unitCell n).toSet w.grad)
    (hw' : IsWeakSol a'.field (unitCell n).toSet w'.grad)
    (hf : f.grad =ᵐ[volume.restrict (unitCell n).toSet] w'.grad ∨
      (fun x => matVecMul rot (f.grad x)) =ᵐ[volume.restrict (unitCell n).toSet]
        fun x => matVecMul (a'.field x) (w'.grad x))
    {p : Vec 2} {c₀ c C₀ S T P₁ P₂ : ℝ} (hC₀ : 0 ≤ C₀) (hS : 0 ≤ S) {κ U u : Vec 2 → ℝ}
    (hκ : ContDiff ℝ ∞ κ) (hU : ContDiff ℝ ∞ U)
    (hκ0 : ∀ x ∈ (unitCell n).toSet, |κ x| ≤ C₀)
    (hκ1 : ∀ x ∈ (unitCell n).toSet, ∀ i, |grad κ x i| ≤ C₀)
    (hU0 : ∀ x ∈ (unitCell n).toSet, |U x - c| ≤ S)
    (hU1 : ∀ x ∈ (unitCell n).toSet, ∀ i, |grad U x i| ≤ S)
    (hu : MemLp u 2 (volume.restrict (unitCell n).toSet))
    (hv : ∀ x, f.toFun x + vecDot p x + c₀ = u x - c)
    (hT : l2Norm (unitCell n).toSet (fun x => u x - c) ≤ T)
    (hP₁ : pairNorm a'.field (unitCell n).toSet (solPair a'.field w'.grad) ≤ P₁)
    (hP₂ : vecLen p ≤ P₂) {b : BlockVec 2} (hb : pairLen b = 1) :
    |∫ x in (unitCell n).toSet, κ x * (u x - U x) * blockVecDot b (solPair a.field w.grad x)| ≤
      √Λ * (5 * Cd * C₀ * S + Cp * (2 * (C₀ * T) + √Λ * (C₀ * (P₁ + P₂) + 2 * C₀ * T))) *
        pairNorm a.field (unitCell n).toSet (solPair a.field w.grad) := by
  let C : Set (Vec 2) := (unitCell n).toSet
  have hC : C = (unitCell n).toSet := rfl
  have hUb : Bornology.IsBounded C := (unitCell n).isBounded
  have hUm : MeasurableSet C := (unitCell n).measurableSet
  have hfin := isFiniteMeasure_restrict_of_isBounded hUb
  set z := pairNorm a.field C (solPair a.field w.grad) with hz
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hZ := memLp_blockVecDot_cell a w b
  -- the part `c - U`
  set ψ : Vec 2 → ℝ := fun x => κ x * (c - U x) with hψ
  have sψ : ContDiff ℝ ∞ ψ := hκ.mul (contDiff_const.sub hU)
  have ψ0 : ∀ x ∈ C, |ψ x| ≤ C₀ * S := by
    intro x hx
    rw [hψ]
    simp only [abs_mul]
    rw [abs_sub_comm c]
    exact mul_le_mul (hκ0 x hx) (hU0 x hx) (abs_nonneg _) hC₀
  have ψ1 : ∀ x ∈ C, ∀ i, |grad ψ x i| ≤ 2 * C₀ * S := by
    intro x hx i
    have e : grad ψ x i = κ x * -grad U x i + (c - U x) * grad κ x i := by
      have d1 : DifferentiableAt ℝ (fun y => c - U y) x :=
        ((contDiff_const.sub hU).differentiable (n := ∞) (by simp)) x
      rw [grad, hψ, fderiv_fun_mul ((hκ.differentiable (by simp)) x) d1, fderiv_const_sub]
      rfl
    have b1 : |κ x * -grad U x i| ≤ C₀ * S := by
      rw [abs_mul, abs_neg]
      exact mul_le_mul (hκ0 x hx) (hU1 x hx i) (abs_nonneg _) hC₀
    have b2 : |(c - U x) * grad κ x i| ≤ S * C₀ := by
      rw [abs_mul, abs_sub_comm c]
      exact mul_le_mul (hU0 x hx) (hκ1 x hx i) (abs_nonneg _) hS
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add b1 b2).trans (le_of_eq ?_))
    ring
  have d1 := abs_integral_dual_le hCd hCd0 hg hw sψ (by positivity) ψ0 ψ1 b
  rw [hb, ← hz, mul_one] at d1
  -- the part `u - c`
  have hv' : (fun x => f.toFun x + vecDot p x + c₀) = fun x => u x - c := funext hv
  have hlip : ∀ x ∈ C, ∀ y ∈ C, |κ x - κ y| ≤ 2 * C₀ * vecLen (x - y) := fun x hx y hy =>
    abs_sub_le_of_abs_grad_le (unitCell n).convex hκ hC₀ hκ1 hx hy
  have d2 := hCp Λ (unitCell n) a a' hg ha' w w' f hw hw' hf p c₀ C₀ (2 * C₀) κ hκ0 hlip b
  dsimp only at d2
  rw [hv', hb, mul_one, volumeAverage_cell] at d2
  have hside : (unitCell n).side = 1 := rfl
  rw [hside, mul_one] at d2
  set l := l2Norm C (fun x => u x - c) with hl
  have hl0 : 0 ≤ l := Real.sqrt_nonneg _
  set A := C₀ * l with hA
  set B := √Λ * (C₀ * (pairNorm a'.field C (solPair a'.field w'.grad) + vecLen p) +
    2 * C₀ * l) with hB
  have hA0 : 0 ≤ A := mul_nonneg hC₀ hl0
  have hB0 : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (mul_nonneg hC₀
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (mul_nonneg (by positivity) hl0))
  have hAB : A ^ (1 - 1 / (2 - γ)) * B ^ (1 / (2 - γ)) ≤ A + B := by
    have h2 : (0 : ℝ) < 2 - γ := by linarith
    have t0 : 0 ≤ 1 / (2 - γ) := by positivity
    have t1 : 1 / (2 - γ) ≤ 1 := by
      rw [div_le_one h2]
      linarith
    refine (Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 t1) t0 hA0 hB0
      (by ring)).trans (add_le_add ?_ ?_)
    · exact mul_le_of_le_one_left hA0 (by linarith)
    · exact mul_le_of_le_one_left hB0 t1
  have hAT : A ≤ C₀ * T := mul_le_mul_of_nonneg_left hT hC₀
  have hBT : B ≤ √Λ * (C₀ * (P₁ + P₂) + 2 * C₀ * T) :=
    mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hP₁ hP₂) hC₀)
      (mul_le_mul_of_nonneg_left hT (by positivity))) (Real.sqrt_nonneg _)
  have d3 : |∫ x in C, κ x * (u x - c) * blockVecDot b (solPair a.field w.grad x)| ≤
      Cp * √Λ * z * (2 * (C₀ * T) + √Λ * (C₀ * (P₁ + P₂) + 2 * C₀ * T)) := by
    have e2 : ∫ x in C, κ x * (u x - c) * blockVecDot b (solPair a.field w.grad x) =
        ∫ x in (unitCell n).toSet, κ x * (f.toFun x + vecDot p x + c₀) *
          blockVecDot b (solPair a.field w.grad x) :=
      integral_congr_ae (ae_of_all _ fun x => by simp only [hv x])
    rw [e2]
    refine d2.trans (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (mul_nonneg hCp0 (Real.sqrt_nonneg _)) hz0))
    linarith
  -- sum
  have i1 : Integrable (fun x => ψ x * blockVecDot b (solPair a.field w.grad x))
      (volume.restrict C) :=
    (memLp_two_of_continuous hUb hUm sψ.continuous).integrable_mul hZ
  have i2 : Integrable (fun x => κ x * (u x - c) * blockVecDot b (solPair a.field w.grad x))
      (volume.restrict C) :=
    (memLp_cont_mul hUb hUm hκ.continuous (hu.sub (memLp_const c))).integrable_mul hZ
  have e : ∫ x in C, κ x * (u x - U x) * blockVecDot b (solPair a.field w.grad x) =
      (∫ x in C, ψ x * blockVecDot b (solPair a.field w.grad x)) +
        ∫ x in C, κ x * (u x - c) * blockVecDot b (solPair a.field w.grad x) := by
    rw [← integral_add i1 i2]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hψ]
    ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add d1 d3).trans (le_of_eq ?_))
  ring

end HDHC.Plane.P12
