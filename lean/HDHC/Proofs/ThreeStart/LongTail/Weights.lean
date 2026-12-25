module

public import HDHC.Proofs.ThreeStart.FieldMeans.Split
public import HDHC.Proofs.Compact.PreliminaryMoments.Coordinates

/-!
# The kernel over a long ellipsoid is a regular weight

Used for `LongTail.Stmt`. If `‖A‖ + ‖A⁻¹‖ ≤ P` then the sum over the cells of a kernel over `l A
B(0,1)`, divided by `P⁸`, is a regular weight at side `P l`, with a number as constant.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.T5

/-- A kernel of order one is Lipschitz for the maximum norm, with the constant `d`. -/
theorem abs_kernel_sub_le {d : ℕ} {χ : Vec d → ℝ} (hχ : IsKernel 2 χ) {m : ℝ}
    (v w : Vec d) (h : ∀ j, |v j - w j| ≤ m) : |χ v - χ w| ≤ d * m := by
  have hdiff : Differentiable ℝ χ := hχ.contDiff.differentiable (by simp)
  have hpart : ∀ (x : Vec d) (j : Fin d), |fderiv ℝ χ x (Pi.single j 1)| ≤ 1 := by
    intro x j
    have h1 := hχ.deriv_le 1 one_le_two (fun _ => j) x
    have e : (fun u : Vec d => χ (x + (1 : Mat d) *ᵥ u)) = fun u => χ (x + u) := by
      funext u
      rw [one_mulVec]
    rwa [coordDeriv, e, iteratedFDeriv_one_apply, fderiv_comp_add_left, add_zero] at h1
  have hbound : ∀ x ∈ (Set.univ : Set (Vec d)), ‖fderiv ℝ χ x‖ ≤ d := by
    intro x _
    refine ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg d) fun u => ?_
    have hu : u = ∑ j, u j • (Pi.single j 1 : Vec d) := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hu]
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    have : ∀ j ∈ Finset.univ, ‖fderiv ℝ χ x (u j • Pi.single j 1)‖ ≤ ‖u‖ := by
      intro j _
      rw [map_smul, norm_smul, Real.norm_eq_abs (fderiv ℝ χ x _)]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hpart x j)).trans (norm_le_pi_norm u j)
    refine (Finset.sum_le_sum this).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun x _ => hdiff x) hbound (Set.mem_univ w) (Set.mem_univ v)
  rw [Real.norm_eq_abs] at h1
  refine h1.trans ?_
  rcases Nat.eq_zero_or_pos d with hd | hd
  · simp [hd]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
  have hm : 0 ≤ m := (abs_nonneg _).trans (h ⟨0, hd⟩)
  refine (pi_norm_le_iff_of_nonneg hm).2 fun j => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact h j

/-- A weight that vanishes outside the box of the side `2 r` above `lo`, with size and differences
bounded as below, is regular. -/
theorem isRegularWeight_of_box {θ : (Fin 3 → ℤ) → ℝ} {r C₀ D : ℝ} (hr : 1 ≤ r) (hC₀ : 2 ≤ C₀)
    (lo : Fin 3 → ℤ) (hsupp : ∀ z, θ z ≠ 0 → ∀ i, lo i ≤ z i ∧ (z i : ℝ) ≤ lo i + 2 * r)
    (hsize : ∀ z, |θ z| ≤ r ^ (-((3 : ℕ) : ℝ)))
    (hdiff : ∀ z i, |θ (z + Pi.single i 1) - θ z| ≤ D)
    (hD : 3 * (64 * r ^ 3 * D) ≤ C₀ / r) : IsRegularWeight C₀ r θ := by
  have hr0 : 0 < r := by linarith
  refine ⟨⟨⟨lo, fun z hz i => ⟨(hsupp z hz i).1, (hsupp z hz i).2.trans ?_⟩⟩, fun z => ?_⟩, ?_⟩
  · have := mul_le_mul_of_nonneg_right hC₀ hr0.le
    linarith
  · exact (hsize z).trans (le_mul_of_one_le_left (Real.rpow_nonneg hr0.le _) (by linarith))
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hdiff 0 0)
  set B : Finset (Fin 3 → ℤ) :=
    Fintype.piFinset fun i => Finset.Icc (lo i - 1) (lo i + ⌊2 * r⌋) with hB
  have h2r : 0 ≤ ⌊2 * r⌋ := Int.floor_nonneg.2 (by linarith)
  have hcard : (B.card : ℝ) ≤ 64 * r ^ 3 := by
    have h1 : B.card = (⌊2 * r⌋ + 2).toNat ^ 3 := by
      rw [hB, Fintype.card_piFinset]
      have : ∀ i, (Finset.Icc (lo i - 1) (lo i + ⌊2 * r⌋)).card = (⌊2 * r⌋ + 2).toNat := by
        intro i
        rw [Int.card_Icc]
        congr 1
        omega
      simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h2 : (((⌊2 * r⌋ + 2).toNat : ℕ) : ℝ) ≤ 4 * r := by
      have h3 : (((⌊2 * r⌋ + 2).toNat : ℕ) : ℤ) = ⌊2 * r⌋ + 2 := Int.toNat_of_nonneg (by omega)
      have h4 : (((⌊2 * r⌋ + 2).toNat : ℕ) : ℝ) = (⌊2 * r⌋ : ℝ) + 2 := by exact_mod_cast h3
      rw [h4]
      linarith [Int.floor_le (2 * r)]
    rw [h1, Nat.cast_pow]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 3).trans_eq ?_
    ring
  have hfloor : ∀ (z : Fin 3 → ℤ) (j : Fin 3), (z j : ℝ) ≤ lo j + 2 * r →
      z j ≤ lo j + ⌊2 * r⌋ := by
    intro z j h
    have h1 : z j - lo j ≤ ⌊2 * r⌋ := Int.le_floor.2 (by push_cast; linarith)
    omega
  have hzero : ∀ (i : Fin 3) (z : Fin 3 → ℤ), z ∉ B → |θ (z + Pi.single i 1) - θ z| = 0 := by
    intro i z hz
    have h0 : θ z = 0 := by
      by_contra h
      refine hz (Fintype.mem_piFinset.2 fun j => Finset.mem_Icc.2 ?_)
      have h1 := hsupp z h j
      exact ⟨by omega, hfloor z j h1.2⟩
    have h1 : θ (z + Pi.single i 1) = 0 := by
      by_contra h
      refine hz (Fintype.mem_piFinset.2 fun j => Finset.mem_Icc.2 ?_)
      have h2 := hsupp _ h j
      have h3 : (Pi.single i 1 : Fin 3 → ℤ) j = 0 ∨ (Pi.single i 1 : Fin 3 → ℤ) j = 1 := by
        rw [Pi.single_apply]
        split_ifs <;> simp
      have h4 := hfloor _ j h2.2
      have h5 := h2.1
      simp only [Pi.add_apply] at h4 h5
      omega
    rw [h0, h1, sub_zero, abs_zero]
  have hone : ∀ i : Fin 3, ∑' z, |θ (z + Pi.single i 1) - θ z| ≤ 64 * r ^ 3 * D := by
    intro i
    rw [tsum_eq_sum (s := B) (hzero i)]
    refine (Finset.sum_le_sum fun z _ => hdiff z i).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard hD0
  refine (Finset.sum_le_sum fun i _ => hone i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact_mod_cast hD

/-- The kernel over `y + l A B(0,1)`, shifted by the cell `z₀` and divided by `P⁸`. -/
theorem isRegularWeight_long {χ : Vec 3 → ℝ} (hχ : IsKernel 2 χ) {A : Mat 3} (hA : A.PosDef)
    {P l : ℝ} (hP : 1 ≤ P) (hl : 1 ≤ l) (hAn : opNorm A ≤ P) (hAi : opNorm A⁻¹ ≤ P)
    (hrad : HasRadiusGE (l • A) 1) (y : Vec 3) (z₀ : Fin 3 → ℤ) :
    IsRegularWeight 576 (P * l) (fun w => (P ^ 8)⁻¹ * cellKernel χ (l • A) y (w + z₀)) := by
  have hP0 : 0 < P := by linarith
  have hl0 : 0 < l := by linarith
  have hr : 1 ≤ P * l := one_le_mul_of_one_le_of_one_le hP hl
  have hL : (l • A).PosDef := hA.smul hl0
  set ψ := cellKernel χ (l • A) y with hψ
  have hdet : 0 ≤ (l • A).det⁻¹ := inv_nonneg.2 hL.det_pos.le
  have hdetle : (l • A).det⁻¹ ≤ P ^ 3 / l ^ 3 := K7.inv_det_smul_le (by norm_num) hA hl0 hAi
  have hsupp := (K7.ellipsoidWeight_bounds hχ hL hrad y ∅ ψ fun _ => rfl).1
  have habs := (K7.ellipsoidWeight_bounds hχ hL hrad y ∅ ψ fun _ => rfl).2.1
  have hP8 : 0 ≤ (P ^ 8)⁻¹ := inv_nonneg.2 (pow_nonneg hP0.le _)
  refine isRegularWeight_of_box (D := 3 * (P ^ 4)⁻¹ * (l ^ 4)⁻¹) hr (by norm_num)
    (fun i => ⌈y i - (z₀ i : ℝ) - P * l⌉) ?_ ?_ ?_ ?_
  · intro w hw i
    obtain ⟨v, hv, h⟩ := hsupp (w + z₀) (right_ne_zero_of_mul hw)
    have h1 := congrFun h i
    simp only [intVec, Pi.add_apply, Int.cast_add] at h1
    have h2 : |((l • A) *ᵥ v) i| ≤ P * l := by
      have h3 : vecNormSq (A *ᵥ v) ≤ P ^ 2 := by
        refine (K7.vecNormSq_mulVec_le A v).trans ?_
        refine (mul_le_of_le_one_right (sq_nonneg _) hv.le).trans ?_
        exact pow_le_pow_left₀ (LocalMin.opNorm_nonneg' A) hAn 2
      have h4 : (A *ᵥ v) i * (A *ᵥ v) i ≤ vecNormSq (A *ᵥ v) :=
        Finset.single_le_sum (f := fun k => (A *ᵥ v) k * (A *ᵥ v) k)
          (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
      have h5 : |(A *ᵥ v) i| ≤ P := by
        refine abs_le_of_sq_le_sq ?_ hP0.le
        rw [sq]
        exact h4.trans h3
      rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hl0, mul_comm P]
      exact mul_le_mul_of_nonneg_left h5 hl0.le
    have h6 := abs_le.1 h2
    have h7 : ⌈y i - (z₀ i : ℝ) - P * l⌉ ≤ w i := Int.ceil_le.2 (by linarith [h6.1])
    refine ⟨h7, ?_⟩
    have h8 := Int.le_ceil (y i - (z₀ i : ℝ) - P * l)
    linarith [h6.2]
  · intro w
    have h : (P * l) ^ (-((3 : ℕ) : ℝ)) = (P ^ 3 * l ^ 3)⁻¹ := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, mul_pow]
    rw [h, abs_mul, abs_of_nonneg hP8]
    refine (mul_le_mul_of_nonneg_left ((habs (w + z₀)).trans hdetle) hP8).trans ?_
    have e : (P ^ 8)⁻¹ * (P ^ 3 / l ^ 3) = (P ^ 3 * l ^ 3)⁻¹ * (P ^ 2)⁻¹ := by
      field_simp
    rw [e]
    exact mul_le_of_le_one_right (inv_nonneg.2 (by positivity))
      (inv_le_one_of_one_le₀ (one_le_pow₀ hP))
  · intro w i
    have hLinv : (l • A)⁻¹ = l⁻¹ • A⁻¹ := by
      refine inv_eq_right_inv ?_
      rw [smul_mul_smul_comm, mul_inv_cancel₀ hl0.ne', one_smul,
        mul_nonsing_inv _ hA.det_pos.ne'.isUnit]
    have hstep : |χ ((l • A)⁻¹ *ᵥ (y - intVec (w + Pi.single i 1 + z₀))) -
        χ ((l • A)⁻¹ *ᵥ (y - intVec (w + z₀)))| ≤ 3 * (P / l) := by
      refine abs_kernel_sub_le hχ _ _ fun j => ?_
      have e : y - intVec (w + Pi.single i 1 + z₀) =
          (y - intVec (w + z₀)) - Pi.single i 1 := by
        funext k
        have h : ((Pi.single i 1 : Fin 3 → ℤ) k : ℝ) = (Pi.single i 1 : Vec 3) k := by
          rw [Pi.single_apply, Pi.single_apply]
          split_ifs <;> simp
        simp only [intVec, Pi.sub_apply, Pi.add_apply, Int.cast_add]
        rw [h]
        ring
      rw [e, mulVec_sub, Pi.sub_apply, sub_sub_cancel_left, abs_neg, hLinv,
        mulVec_single_one, div_eq_inv_mul]
      change |l⁻¹ * A⁻¹ j i| ≤ l⁻¹ * P
      rw [abs_mul, abs_of_pos (inv_pos.2 hl0)]
      exact mul_le_mul_of_nonneg_left ((LocalMin.abs_entry_le_opNorm _ _ _).trans hAi)
        (inv_nonneg.2 hl0.le)
    simp only [hψ, cellKernel]
    rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hP8, abs_of_nonneg hdet]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hdetle hstep (abs_nonneg _)
      (by positivity)) hP8).trans_eq ?_
    field_simp
  · have e : 3 * (64 * (P * l) ^ 3 * (3 * (P ^ 4)⁻¹ * (l ^ 4)⁻¹)) = 576 / (P * l) := by
      field_simp
      ring
    exact e.le

/-- The averages are linear in the weights. -/
theorem momentError_const_mul {d n : ℕ} {S : Type*} [MeasurableSpace S] (E : WalkEnv d n S)
    (U : ℝ) (D₀ : Mat d) (p : Vec d) (u : Sample d S → Contact d n → ℝ) (c : ℝ)
    (θ : (Fin d → ℤ) → ℝ) (x : Sample d S) :
    E.momentError U D₀ p u (fun w => c * θ w) x = c ^ 2 * E.momentError U D₀ p u θ x := by
  have h : ∀ f : (Fin d → ℤ) → Vec d, ∑' z, (c * θ z) • f z = c • ∑' z, θ z • f z := by
    intro f
    simp only [mul_smul]
    exact tsum_const_smul'' c
  have hn : ∀ v : Vec d, vecNormSq (c • v) = c ^ 2 * vecNormSq v := by
    intro v
    simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  unfold WalkEnv.momentError
  rw [h, h, hn, hn, mul_add]

end HDHC.T5
