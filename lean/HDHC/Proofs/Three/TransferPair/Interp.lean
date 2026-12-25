module

public import HDHC.Proofs.Walk.InterpolationBounds.Facts
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The interpolation on one cell: derivatives and their integrals

Helpers for `TransferPair.Stmt`: The integral of a partial derivative of `𝓟w` over a cell is the
difference of the means of the corner values over two opposite faces; so no surface integrals are
needed.
-/

@[expose] public section

open Matrix MeasureTheory
open scoped NNReal Topology

namespace HDHC.H12

open HDHC.Interp

variable {d n : ℕ}

/-! ## The closed and the open cell -/

/-- The closed cell of `z` as a subset of `ℝ^d`. -/
def cellBox (z : Fin d → ℤ) : Set (Vec d) :=
  Set.univ.pi fun j => Set.Icc ((z j : ℝ) - 1 / 2) ((z j : ℝ) + 1 / 2)

/-- The interior of the cell of `z`. -/
def openBox (z : Fin d → ℤ) : Set (Vec d) :=
  Set.univ.pi fun j => Set.Ioo ((z j : ℝ) - 1 / 2) ((z j : ℝ) + 1 / 2)

theorem mem_cellBox {z : Fin d → ℤ} {y : Vec d} : y ∈ cellBox z ↔ y - intVec z ∈ closedCell d := by
  simp only [cellBox, Set.mem_univ_pi, Set.mem_Icc, closedCell, Set.mem_ofPred_eq, Pi.sub_apply,
    intVec, abs_le]
  exact forall_congr' fun j => by constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem openBox_subset (z : Fin d → ℤ) : openBox z ⊆ cellBox z :=
  Set.pi_mono fun _ _ => Set.Ioo_subset_Icc_self

theorem isOpen_openBox (z : Fin d → ℤ) : IsOpen (openBox z) :=
  isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo

theorem measurableSet_cellBox (z : Fin d → ℤ) : MeasurableSet (cellBox z) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

theorem isCompact_cellBox (z : Fin d → ℤ) : IsCompact (cellBox z) :=
  isCompact_univ_pi fun _ => isCompact_Icc

theorem openBox_ae_eq (z : Fin d → ℤ) : openBox z =ᵐ[volume] cellBox z := by
  have h := Measure.univ_pi_Ioo_ae_eq_Icc (μ := fun _ : Fin d => (volume : Measure ℝ))
    (f := fun j => (z j : ℝ) - 1 / 2) (g := fun j => (z j : ℝ) + 1 / 2)
  rw [← Set.pi_univ_Icc] at h
  exact h

theorem ae_mem_openBox (z : Fin d → ℤ) :
    ∀ᵐ y ∂(volume.restrict (cellBox z)), y ∈ openBox z := by
  rw [← Measure.restrict_congr_set (openBox_ae_eq z)]
  exact ae_restrict_mem (isOpen_openBox z).measurableSet

theorem volume_real_cellBox (z : Fin d → ℤ) : volume.real (cellBox z) = 1 := by
  rw [measureReal_def, cellBox, volume_pi_pi]
  simp only [Real.volume_Icc]
  rw [Finset.prod_eq_one fun j _ => by
    rw [show (z j : ℝ) + 1 / 2 - ((z j : ℝ) - 1 / 2) = 1 by ring, ENNReal.ofReal_one]]
  simp

theorem aedisjoint_cellBox {z z' : Fin d → ℤ} (h : z ≠ z') :
    AEDisjoint volume (cellBox z) (cellBox z') := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  have key : Disjoint (openBox z) (openBox z') := by
    refine Set.disjoint_left.2 fun y hy hy' => hj ?_
    have h1 := hy j (Set.mem_univ j)
    have h2 := hy' j (Set.mem_univ j)
    have a : (z j : ℝ) < z' j + 1 := by linarith [h1.1, h2.2]
    have b : (z' j : ℝ) < z j + 1 := by linarith [h2.1, h1.2]
    have a' : z j < z' j + 1 := by exact_mod_cast a
    have b' : z' j < z j + 1 := by exact_mod_cast b
    omega
  exact (key.aedisjoint (μ := volume)).congr (openBox_ae_eq z).symm (openBox_ae_eq z').symm

/-! ## The multilinear form on a cell -/

/-- The sign of the corner `q` of the cell `z` in the direction `j`. -/
noncomputable def cornerSign (z q : Fin d → ℤ) (j : Fin d) : ℝ := 2 * ((q j : ℝ) - z j) - 1

/-- The factor of the weight of the corner `q` in the direction `j`. -/
noncomputable def fac (z q : Fin d → ℤ) (j : Fin d) (t : ℝ) : ℝ :=
  1 / 2 + cornerSign z q j * (t - z j)

theorem cornerSign_of_eq {z q : Fin d → ℤ} {j : Fin d} (h : q j = z j) :
    cornerSign z q j = -1 := by rw [cornerSign, h]; ring

theorem cornerSign_of_eq_add {z q : Fin d → ℤ} {j : Fin d} (h : q j = z j + 1) :
    cornerSign z q j = 1 := by rw [cornerSign, h]; push_cast; ring

theorem weight_eq_prod_fac {z q : Fin d → ℤ} {y : Vec d} (hq : q ∈ Finset.Icc z (z + 1))
    (hy : y ∈ cellBox z) : weight y q = ∏ j, fac z q j (y j) := by
  refine Finset.prod_congr rfl fun j _ => ?_
  have h1 := mem_corners.1 hq j
  have h2 := hy j (Set.mem_univ j)
  obtain h | h : q j = z j ∨ q j = z j + 1 := by omega
  · rw [fac, cornerSign_of_eq h, h, abs_of_nonneg (by linarith [h2.1]),
      max_eq_right (by linarith [h2.2])]
    ring
  · rw [fac, cornerSign_of_eq_add h, h]
    push_cast
    rw [abs_of_nonpos (by linarith [h2.2]), max_eq_right (by linarith [h2.1])]
    ring

/-- The derivative in the direction `i` of the weight of the corner `q`. -/
noncomputable def dweight (z q : Fin d → ℤ) (i : Fin d) (y : Vec d) : ℝ :=
  ∏ j, if j = i then cornerSign z q i else fac z q j (y j)

theorem hasDerivAt_line_prod (z q : Fin d → ℤ) (i : Fin d) (y : Vec d) :
    HasDerivAt (fun s : ℝ => ∏ j, fac z q j ((y + s • (Pi.single i 1 : Vec d)) j))
      (dweight z q i y) 0 := by
  set R := ∏ j ∈ Finset.univ.erase i, fac z q j (y j) with hR
  have e : (fun s : ℝ => ∏ j, fac z q j ((y + s • (Pi.single i 1 : Vec d)) j)) =
      fun s => (fac z q i (y i) + cornerSign z q i * s) * R := by
    funext s
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, fac]
      ring
    · exact Finset.prod_congr rfl fun j hj => by
        rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj),
          smul_zero, add_zero]
  have e2 : dweight z q i y = cornerSign z q i * R := by
    rw [dweight, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ite_eq_left rfl]
    congr 1
    exact Finset.prod_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj)
  rw [e, e2]
  have h : HasDerivAt (fun s : ℝ => fac z q i (y i) + cornerSign z q i * s)
      (cornerSign z q i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (cornerSign z q i)).const_add (fac z q i (y i))
  exact h.mul_const R

/-- On the interior of a cell the partial derivative of the interpolation is explicit. -/
theorem lineDeriv_cornerInterp (f : (Fin d → ℤ) → ℝ) {z : Fin d → ℤ} {y : Vec d}
    (hy : y ∈ openBox z) (i : Fin d) :
    lineDeriv ℝ (cornerInterp f) y (Pi.single i 1) =
      ∑ q ∈ Finset.Icc z (z + 1), dweight z q i y * f q := by
  have hev : cornerInterp f =ᶠ[𝓝 y]
      fun x => ∑ q ∈ Finset.Icc z (z + 1), (∏ j, fac z q j (x j)) * f q := by
    filter_upwards [(isOpen_openBox z).mem_nhds hy] with x hx
    have hx' := openBox_subset z hx
    rw [cornerInterp_eq_sum f (mem_cellBox.1 hx')]
    exact Finset.sum_congr rfl fun q hq => by rw [weight_eq_prod_fac hq hx']
  rw [hev.lineDeriv_eq]
  refine HasDerivAt.deriv ?_
  exact HasDerivAt.fun_sum fun q _ => (hasDerivAt_line_prod z q i y).mul_const (f q)

/-! ## The means over faces -/

/-- The mean of the corner values over the face of the cell `z` on the positive side of the
direction `i`. -/
noncomputable def faceVal (f : (Fin d → ℤ) → ℝ) (z : Fin d → ℤ) (i : Fin d) : ℝ :=
  (2 ^ (d - 1) : ℝ)⁻¹ * ∑ q ∈ (Finset.Icc z (z + 1)).filter (fun q => q i = z i + 1), f q

theorem filter_face_sub (z : Fin d → ℤ) (i : Fin d) :
    (Finset.Icc (z - Pi.single i 1) (z - Pi.single i 1 + 1)).filter
        (fun q => q i = (z - Pi.single i 1 : Fin d → ℤ) i + 1) =
      (Finset.Icc z (z + 1)).filter (fun q => q i = z i) := by
  have hi : (z - Pi.single i 1 : Fin d → ℤ) i + 1 = z i := by simp
  ext q
  simp only [Finset.mem_filter, mem_corners, hi]
  refine and_congr_left fun hq => forall_congr' fun j => ?_
  by_cases h : j = i
  · subst h
    rw [Pi.sub_apply, Pi.single_eq_same]
    omega
  · rw [Pi.sub_apply, Pi.single_eq_of_ne h, sub_zero]

theorem card_filter_face (z : Fin d → ℤ) (i : Fin d) :
    ((Finset.Icc z (z + 1)).filter fun q => q i = z i + 1).card = 2 ^ (d - 1) := by
  have e : ((Finset.Icc z (z + 1)).filter fun q => q i = z i + 1) =
      Fintype.piFinset fun j => if j = i then {z i + 1} else Finset.Icc (z j) (z j + 1) := by
    ext q
    simp only [Finset.mem_filter, mem_corners, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2⟩ j
      split_ifs with h
      · subst h; simpa using h2
      · exact Finset.mem_Icc.2 (h1 j)
    · intro h
      have hi : q i = z i + 1 := by simpa using h i
      refine ⟨fun j => ?_, hi⟩
      by_cases hj : j = i
      · subst hj; omega
      · have := h j
        rw [ite_eq_right hj] at this
        exact Finset.mem_Icc.1 this
  rw [e, Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ite_eq_left rfl,
    Finset.card_singleton, one_mul]
  have h2 : ∀ j ∈ Finset.univ.erase i,
      (if j = i then ({z i + 1} : Finset ℤ) else Finset.Icc (z j) (z j + 1)).card = 2 := by
    intro j hj
    rw [ite_eq_right (Finset.ne_of_mem_erase hj), Int.card_Icc]
    omega
  rw [Finset.prod_congr rfl h2, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]

theorem abs_faceVal_sub_le {f : (Fin d → ℤ) → ℝ} {z : Fin d → ℤ} {b e : ℝ}
    (h : ∀ q ∈ Finset.Icc z (z + 1), |f q - b| ≤ e) (i : Fin d) : |faceVal f z i - b| ≤ e := by
  set F := (Finset.Icc z (z + 1)).filter fun q => q i = z i + 1 with hF
  have hc : (F.card : ℝ) = 2 ^ (d - 1) := by rw [hF, card_filter_face]; norm_num
  have h2 : (0 : ℝ) < 2 ^ (d - 1) := by positivity
  have e1 : faceVal f z i - b = (2 ^ (d - 1) : ℝ)⁻¹ * ∑ q ∈ F, (f q - b) := by
    rw [faceVal, ← hF, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hc, mul_sub,
      inv_mul_cancel_left₀ h2.ne']
  rw [e1, abs_mul, abs_inv, abs_of_pos h2, inv_mul_le_iff₀ h2, ← hc, ← nsmul_eq_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_card_nsmul _ _ _ fun q hq => h q (Finset.mem_filter.1 hq).1)

/-! ## The integral of a partial derivative over a cell -/

theorem continuous_dweight (z q : Fin d → ℤ) (i : Fin d) : Continuous (dweight z q i) := by
  refine continuous_finsetProd _ fun j _ => ?_
  split_ifs
  · exact continuous_const
  · unfold fac; fun_prop

theorem integral_dweight (z : Fin d → ℤ) {q : Fin d → ℤ} (i : Fin d) :
    ∫ y in cellBox z, dweight z q i y = cornerSign z q i * (1 / 2) ^ (d - 1) := by
  have hm : (volume : Measure (Vec d)).restrict (cellBox z) =
      Measure.pi fun j => volume.restrict (Set.Icc ((z j : ℝ) - 1 / 2) ((z j : ℝ) + 1 / 2)) := by
    rw [cellBox, volume_pi, Measure.restrict_pi_pi]
  unfold dweight
  rw [hm, integral_fintype_prod_eq_prod
    (fun j t => if j = i then cornerSign z q i else fac z q j t),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp only [↓reduceIte, integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
    rw [Real.volume_real_Icc_of_le (by linarith)]
    ring
  · have h : ∀ j ∈ Finset.univ.erase i,
        (∫ t in Set.Icc ((z j : ℝ) - 1 / 2) ((z j : ℝ) + 1 / 2),
          if j = i then cornerSign z q i else fac z q j t) = 1 / 2 := by
      intro j hj
      simp only [ite_eq_right (Finset.ne_of_mem_erase hj), fac]
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_add intervalIntegrable_const
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right (fun t => t), integral_id]
      simp only [smul_eq_mul]
      ring
    rw [Finset.prod_congr rfl h, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]

/-- `∫_C ∂_i 𝓟 = ` the difference of the means over the two faces normal to `e_i`. -/
theorem integral_lineDeriv_cornerInterp (f : (Fin d → ℤ) → ℝ) (z : Fin d → ℤ) (i : Fin d) :
    ∫ y in cellBox z, lineDeriv ℝ (cornerInterp f) y (Pi.single i 1) =
      faceVal f z i - faceVal f (z - Pi.single i 1) i := by
  have h1 : ∫ y in cellBox z, lineDeriv ℝ (cornerInterp f) y (Pi.single i 1) =
      ∫ y in cellBox z, ∑ q ∈ Finset.Icc z (z + 1), dweight z q i y * f q := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_openBox z] with y hy
    exact lineDeriv_cornerInterp f hy i
  have h2 : ∀ q ∈ Finset.Icc z (z + 1),
      IntegrableOn (fun y => dweight z q i y * f q) (cellBox z) volume := fun q _ =>
    ((continuous_dweight z q i).mul continuous_const).continuousOn.integrableOn_compact
      (isCompact_cellBox z)
  rw [h1, integral_finsetSum _ h2]
  simp only [integral_mul_const, integral_dweight z]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc z (z + 1)) (fun q => q i = z i + 1)]
  have e2 : (Finset.Icc z (z + 1)).filter (fun q => ¬q i = z i + 1) =
      (Finset.Icc z (z + 1)).filter (fun q => q i = z i) := by
    refine Finset.filter_congr fun q hq => ?_
    have := mem_corners.1 hq i
    omega
  have e3 : ∑ q ∈ (Finset.Icc z (z + 1)).filter (fun q => q i = z i + 1),
      cornerSign z q i * (1 / 2) ^ (d - 1) * f q = faceVal f z i := by
    rw [faceVal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [cornerSign_of_eq_add (Finset.mem_filter.1 hq).2, _root_.one_div_pow]
    ring
  have e4 : ∑ q ∈ (Finset.Icc z (z + 1)).filter (fun q => q i = z i),
      cornerSign z q i * (1 / 2) ^ (d - 1) * f q = -faceVal f (z - Pi.single i 1) i := by
    rw [faceVal, filter_face_sub, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [cornerSign_of_eq (Finset.mem_filter.1 hq).2, _root_.one_div_pow]
    ring
  rw [e2, e3, e4]
  ring

/-! ## The value at a corner and the size of the derivative -/

theorem cornerInterp_corner (f : (Fin d → ℤ) → ℝ) (q : Fin d → ℤ) :
    cornerInterp f (fun j => (q j : ℝ) - 1 / 2) = f q := by
  rw [cornerInterp_eq_tsum, tsum_eq_single q]
  · have h : weight (fun j => (q j : ℝ) - 1 / 2) q = 1 :=
      Finset.prod_eq_one fun j _ => by simp
    rw [h, one_mul]
  · intro q' hq'
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hq'
    have h : weight (fun j => (q j : ℝ) - 1 / 2) q' = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ j) (max_eq_left ?_)
      have h1 : (1 : ℤ) ≤ |q j - q' j| := Int.one_le_abs (sub_ne_zero.2 (Ne.symm hj))
      have h2 : (1 : ℝ) ≤ |(q j : ℝ) - q' j| := by exact_mod_cast h1
      rw [show (q j : ℝ) - 1 / 2 - ((q' j : ℝ) - 1 / 2) = (q j : ℝ) - q' j by ring]
      linarith
    rw [h, zero_mul]

theorem corner_mem_cellBox {z q : Fin d → ℤ} (hq : q ∈ Finset.Icc z (z + 1)) :
    (fun j => (q j : ℝ) - 1 / 2) ∈ cellBox z := by
  intro j _
  have h := mem_corners.1 hq j
  have h1 : (z j : ℝ) ≤ q j := by exact_mod_cast h.1
  have h2 : (q j : ℝ) ≤ z j + 1 := by exact_mod_cast h.2
  exact ⟨by linarith, by linarith⟩

theorem eucDist_line (y : Vec d) (i : Fin d) (s : ℝ) :
    eucDist (y + s • (Pi.single i 1 : Vec d)) y = |s| := by
  rw [eucDist, add_sub_cancel_left, ← Real.sqrt_sq_eq_abs]
  congr 1
  rw [vecNormSq, vecDot, Finset.sum_eq_single i]
  · simp [sq]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

/-- A Lipschitz bound on the closed cell bounds the partial derivatives in its interior. -/
theorem abs_lineDeriv_le_of_cell {g : Vec d → ℝ} {z : Fin d → ℤ} {y : Vec d} {e : ℝ}
    (he : 0 ≤ e) (hy : y ∈ openBox z)
    (h : ∀ y ∈ cellBox z, ∀ y' ∈ cellBox z, |g y - g y'| ≤ e * eucDist y y') (i : Fin d) :
    |lineDeriv ℝ g y (Pi.single i 1)| ≤ e := by
  rw [lineDeriv, ← Real.norm_eq_abs]
  refine norm_deriv_le_of_lip' he ?_
  have hc : Continuous fun s : ℝ => y + s • (Pi.single i 1 : Vec d) := by fun_prop
  have h0 : y + (0 : ℝ) • (Pi.single i 1 : Vec d) = y := by simp
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), y + s • (Pi.single i 1 : Vec d) ∈ openBox z :=
    hc.continuousAt.preimage_mem_nhds (by rw [h0]; exact (isOpen_openBox z).mem_nhds hy)
  filter_upwards [hev] with s hs
  rw [h0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, ← eucDist_line y i s]
  exact h _ (openBox_subset z hs) _ (openBox_subset z hy)

/-! ## Finitely many corner values -/

theorem eucDist_le_dist (y y' : Vec d) : eucDist y y' ≤ √d * dist y y' := by
  have h : vecNormSq (y - y') ≤ d * dist y y' ^ 2 := by
    have h1 : ∀ j, (y - y') j * (y - y') j ≤ dist y y' ^ 2 := by
      intro j
      have h2 : |y j - y' j| ≤ dist y y' := by
        rw [← Real.dist_eq]; exact dist_le_pi_dist y y' j
      rw [← sq, Pi.sub_apply, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    simp only [vecNormSq, vecDot]
    refine (Finset.sum_le_sum fun j _ => h1 j).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (Real.sqrt_le_sqrt h).trans_eq ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq dist_nonneg]

theorem lipschitz_cornerInterp {f : (Fin d → ℤ) → ℝ} {Q : Finset (Fin d → ℤ)}
    (hf : ∀ q ∉ Q, f q = 0) : ∃ C : ℝ≥0, LipschitzWith C (cornerInterp f) := by
  set M := ∑ q ∈ Q, |f q| with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hfM : ∀ q, |f q - 0| ≤ M := by
    intro q
    rw [sub_zero]
    by_cases hq : q ∈ Q
    · exact Finset.single_le_sum (f := fun q => |f q|) (fun _ _ => abs_nonneg _) hq
    · rw [hf q hq, abs_zero]; exact hM0
  refine ⟨Real.toNNReal (2 ^ (d + 1) * d * M * √d), LipschitzWith.of_dist_le' fun y y' => ?_⟩
  obtain ⟨z, hz⟩ := exists_mem_closedCell y
  obtain ⟨z', hz'⟩ := exists_mem_closedCell y'
  rw [Real.dist_eq]
  refine (abs_cornerInterp_diff_le f hz hz' (b := 0) hM0 fun q _ => hfM q).trans ?_
  rw [mul_assoc (2 ^ (d + 1) * (d : ℝ) * M)]
  exact mul_le_mul_of_nonneg_left (eucDist_le_dist y y')
    (mul_nonneg (by positivity) hM0)

theorem hasCompactSupport_cornerInterp {f : (Fin d → ℤ) → ℝ} {Q : Finset (Fin d → ℤ)}
    (hf : ∀ q ∉ Q, f q = 0) : HasCompactSupport (cornerInterp f) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (K := ⋃ q ∈ Q, Metric.closedBall (fun j => (q j : ℝ) - 1 / 2) 1)
    (Q.isCompact_biUnion fun q _ => isCompact_closedBall _ _) fun y hy => ?_
  rw [Function.mem_support, cornerInterp_eq_tsum] at hy
  obtain ⟨q, hq⟩ : ∃ q, weight y q * f q ≠ 0 := by
    by_contra h
    push Not at h
    exact hy (by rw [tsum_congr h, tsum_zero])
  have hqQ : q ∈ Q := by
    by_contra h
    exact hq (by rw [hf q h, mul_zero])
  refine Set.mem_iUnion₂.2 ⟨q, hqQ, (dist_pi_le_iff zero_le_one).2 fun j => ?_⟩
  have h1 : weight y q ≠ 0 := left_ne_zero_of_mul hq
  have h2 := Finset.prod_ne_zero_iff.1 h1 j (Finset.mem_univ j)
  rw [Real.dist_eq]
  by_contra h
  exact h2 (max_eq_left (by linarith))

/-! ## The interpolation of a truncated voltage -/

/-- The voltage cut off outside the contacts of the cells of `B`. -/
def trunc (B : Finset (Fin d → ℤ)) (v : Contact d n → ℝ) : Contact d n → ℝ :=
  fun x => if x.1 ∈ B then v x else 0

theorem interp_eq_of_eqOn {v v' : Contact d n → ℝ} {z : Fin d → ℤ}
    (h : ∀ x : Contact d n, x.1 ∈ latticeBox 2 z → v x = v' x) {y : Vec d} (hy : y ∈ cellBox z) :
    interp v y = interp v' y := by
  have hy' := mem_cellBox.1 hy
  rw [interp_eq, interp_eq, cornerInterp_eq_sum _ hy', cornerInterp_eq_sum _ hy']
  refine Finset.sum_congr rfl fun q hq => ?_
  have e : cornerVal v q = cornerVal v' q := by
    unfold cornerVal
    congr 1
    refine Finset.sum_congr rfl fun w hw => congrArg areaMean (funext fun a => ?_)
    exact h _ (glue_fst_mem (mem_box_of_corner hq hw) a)
  rw [e]

theorem cornerVal_trunc_eq_zero (B : Finset (Fin d → ℤ)) (v : Contact d n → ℝ) :
    ∃ Q : Finset (Fin d → ℤ), ∀ q ∉ Q, cornerVal (trunc B v) q = 0 := by
  refine ⟨(B.biUnion (latticeBox 1)).biUnion fun z => Finset.Icc z (z + 1), fun q hq => ?_⟩
  have h : ∀ w ∈ cornerCells q, areaMean (cellVolt (trunc B v) w) = 0 := by
    intro w hw
    have h0 : cellVolt (trunc B v) w = 0 := by
      funext a
      refine ite_eq_right fun ha => hq ?_
      refine Finset.mem_biUnion.2 ⟨w, Finset.mem_biUnion.2 ⟨(glue w a).1, ha, ?_⟩, ?_⟩
      · refine mem_latticeBox.2 fun i => ?_
        have h1 : (glue w a).1 i = w i ∨ (glue w a).1 i = w i - 1 := by
          simp only [glue]
          split_ifs
          · exact Or.inl rfl
          · simp only [Pi.sub_apply, Pi.single_apply]
            split_ifs <;> omega
        push_cast
        omega
      · refine mem_corners.2 fun i => ?_
        have := mem_cornerCells.1 hw i
        omega
    rw [h0]
    simp [areaMean]
  rw [cornerVal, Finset.sum_eq_zero h, mul_zero]

/-- `𝓟` of a truncated voltage is Lipschitz with compact support. -/
theorem lipschitz_interp_trunc (B : Finset (Fin d → ℤ)) (v : Contact d n → ℝ) :
    (∃ C : ℝ≥0, LipschitzWith C (interp (trunc B v))) ∧
      HasCompactSupport (interp (trunc B v)) := by
  obtain ⟨Q, hQ⟩ := cornerVal_trunc_eq_zero B v
  exact ⟨lipschitz_cornerInterp hQ, hasCompactSupport_cornerInterp hQ⟩

end HDHC.H12
