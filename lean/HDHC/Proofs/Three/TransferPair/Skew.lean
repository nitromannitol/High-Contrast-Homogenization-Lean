module

public import HDHC.Proofs.Three.TransferPair.Interp
public import HDHC.Proofs.Three.TransferPair.Cancel
public import HDHC.Proofs.Walk.AreaOscillation
public import HDHC.Proofs.Walk.InterpolationBounds
public import HDHC.Defs.Three.Change

/-!
# The cancellation of the skew terms

Helpers for `TransferPair.Stmt`: The face sums `g_C(w)` are replaced by the integrals of `∇𝓟w`, by a
summation by parts over the common faces; the integrals of the two terms cancel.
-/

@[expose] public section

open Matrix MeasureTheory
open scoped NNReal ContDiff

namespace HDHC.H12

open HDHC.Interp

variable {d n : ℕ}

/-! ## The face sums -/

/-- `Σ ω v` over the positive face of the cell `z` normal to `e_i`. -/
noncomputable def faceMom (v : Contact d n → ℝ) (z : Fin d → ℤ) (i : Fin d) : ℝ :=
  ∑ s : {j : Fin d // j ≠ i} → Fin (3 ^ n), contactArea d n * v (z, ⟨i, s⟩)

/-- `g_C(v) = Σ_{∂C} ω n_C v`. -/
noncomputable def gmom (v : Contact d n → ℝ) (z : Fin d → ℤ) : Vec d :=
  fun i => faceMom v z i - faceMom v (z - Pi.single i 1) i

theorem sum_terminal (f : Terminal d n → ℝ) :
    ∑ a, f a = ∑ i : Fin d, ∑ s : {j : Fin d // j ≠ i} → Fin (3 ^ n),
      (f ⟨i, true, s⟩ + f ⟨i, false, s⟩) := by
  let e : (Σ i : Fin d, Bool × ({j : Fin d // j ≠ i} → Fin (3 ^ n))) ≃ Terminal d n :=
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
      invFun := fun a => ⟨a.dir, a.positive, a.idx⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]
  rfl

theorem flatCurrent_dot_cellVolt (q : Vec d) (v : Contact d n → ℝ) (z : Fin d → ℤ) :
    flatCurrent q ⬝ᵥ cellVolt v z = q ⬝ᵥ gmom v z := by
  rw [dotProduct, sum_terminal, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gmom, faceMom, faceMom, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : glue z (⟨i, true, s⟩ : Terminal d n) = (z, ⟨i, s⟩) := by simp [glue]
  have h2 : glue z (⟨i, false, s⟩ : Terminal d n) = (z - Pi.single i 1, ⟨i, s⟩) := by simp [glue]
  simp only [flatCurrent, cellVolt, h1, h2, Terminal.normal, Terminal.sign, vecDot,
    Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Bool.false_eq_true]
  ring

theorem sum_area_face (i : Fin d) :
    ∑ _s : {j : Fin d // j ≠ i} → Fin (3 ^ n), contactArea d n = 1 := by
  have hcard : Fintype.card ({k : Fin d // k ≠ i} → Fin (3 ^ n)) = (3 ^ n) ^ (d - 1) := by
    simp [Fintype.card_subtype_compl]
  rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, contactArea, mesh]
  push_cast
  rw [← mul_pow, mul_inv_cancel₀ (by positivity), one_pow]

theorem abs_faceMom_sub_le (v : Contact d n → ℝ) (z : Fin d → ℤ) (i : Fin d) {b e : ℝ}
    (h : √(areaNormSq fun a => cellVolt v z a - b) ≤ e) : |faceMom v z i - b| ≤ e := by
  have hω : 0 ≤ contactArea d n := (contactArea_pos d n).le
  have e1 : faceMom v z i - b = ∑ s : {j : Fin d // j ≠ i} → Fin (3 ^ n),
      contactArea d n * (v (z, ⟨i, s⟩) - b) := by
    simp only [faceMom, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_area_face,
      one_mul]
  have h1 : ∑ s : {j : Fin d // j ≠ i} → Fin (3 ^ n),
      contactArea d n * (v (z, ⟨i, s⟩) - b) ^ 2 ≤ areaNormSq fun a => cellVolt v z a - b := by
    let ι : ({j : Fin d // j ≠ i} → Fin (3 ^ n)) → Terminal d n := fun s => ⟨i, true, s⟩
    have hι : Function.Injective ι := fun s t h => by
      simp only [ι, Terminal.mk.injEq, heq_eq_eq, true_and] at h
      exact h
    have e2 : ∀ s, contactArea d n * (v (z, ⟨i, s⟩) - b) ^ 2 =
        contactArea d n * ‖cellVolt v z (ι s) - b‖ ^ 2 := fun s => by
      have h1 : glue z (ι s) = (z, ⟨i, s⟩) := by simp [ι, glue]
      rw [Real.norm_eq_abs, sq_abs, cellVolt, h1]
    rw [Finset.sum_congr rfl fun s _ => e2 s,
      ← Finset.sum_image (f := fun a => contactArea d n * ‖cellVolt v z a - b‖ ^ 2) hι.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun a _ _ => mul_nonneg hω (sq_nonneg _)
  refine le_trans ?_ h
  refine Real.abs_le_sqrt (le_trans ?_ h1)
  rw [e1]
  have h2 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (Finset.univ : Finset ({j : Fin d // j ≠ i} → Fin (3 ^ n)))
    (r := fun s => contactArea d n * (v (z, ⟨i, s⟩) - b))
    (f := fun _ => contactArea d n) (g := fun s => contactArea d n * (v (z, ⟨i, s⟩) - b) ^ 2)
    (fun _ _ => hω) (fun _ _ => mul_nonneg hω (sq_nonneg _)) (fun _ _ => le_of_eq (by ring))
  rwa [sum_area_face, one_mul] at h2

/-! ## Counting -/

theorem sum_sum_latticeBox_le (S B : Finset (Fin d → ℤ)) (k : ℕ)
    (hS : ∀ z ∈ S, latticeBox k z ⊆ B) {f : (Fin d → ℤ) → ℝ} (hf : ∀ z, 0 ≤ f z) :
    ∑ z ∈ S, ∑ z' ∈ latticeBox k z, f z' ≤ (2 * k + 1) ^ d * ∑ z' ∈ B, f z' := by
  classical
  rw [Finset.sum_comm' (t' := B) (s' := fun z' => S.filter fun z => z' ∈ latticeBox k z),
    Finset.mul_sum]
  swap
  · intro z z'
    rw [Finset.mem_filter]
    exact ⟨fun h => ⟨⟨h.1, h.2⟩, hS z h.1 h.2⟩, fun h => ⟨h.1.1, h.1.2⟩⟩
  refine Finset.sum_le_sum fun z' _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hf z')
  have hsub : (S.filter fun z => z' ∈ latticeBox k z) ⊆ latticeBox k z' := by
    intro z hz
    have h := mem_latticeBox.1 (Finset.mem_filter.1 hz).2
    exact mem_latticeBox.2 fun i => by have := h i; omega
  have hc : (latticeBox k z').card = (2 * k + 1) ^ d := by
    rw [latticeBox, Pi.card_Icc]
    have h : ∀ i, (Finset.Icc (z' i - (k : ℤ)) (z' i + k)).card = 2 * k + 1 := fun i => by
      rw [Int.card_Icc]; omega
    rw [Finset.prod_congr rfl fun i _ => h i]
    simp
  exact_mod_cast (Finset.card_le_card hsub).trans_eq hc

/-! ## Summation by parts -/

theorem sum_shift_eq (N M : Finset (Fin d → ℤ)) (i : Fin d) (q F : (Fin d → ℤ) → ℝ)
    (hq : ∀ z ∉ N, q z = 0) (hNM : N ⊆ M) (hM : ∀ z ∈ N, z - Pi.single i 1 ∈ M) :
    ∑ z ∈ N, q z * (F z - F (z - Pi.single i 1)) =
      ∑ z ∈ M, (q z - q (z + Pi.single i 1)) * F z := by
  have h1 : ∑ z ∈ N, q z * F z = ∑ z ∈ M, q z * F z :=
    Finset.sum_subset hNM fun z _ hz => by rw [hq z hz, zero_mul]
  have h2 : ∑ z ∈ N, q z * F (z - Pi.single i 1) = ∑ z ∈ M, q (z + Pi.single i 1) * F z := by
    refine Finset.sum_bij_ne_zero (fun z _ _ => z - Pi.single i 1) (fun z hz _ => hM z hz)
      (fun a _ _ b _ _ h => sub_left_injective h) (fun w _ hw => ?_) fun z _ _ => ?_
    · have hw' : w + Pi.single i 1 ∈ N := by
        by_contra h
        exact hw (by rw [hq _ h, zero_mul])
      exact ⟨w + Pi.single i 1, hw', by rwa [add_sub_cancel_right], add_sub_cancel_right _ _⟩
    · rw [sub_add_cancel]
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, h1, h2]

/-! ## The integral over the cells of `N` -/

theorem integral_eq_sum_cellBox (N : Finset (Fin d → ℤ)) {F : Vec d → ℝ} (hF : Integrable F)
    (h0 : ∀ y, (∀ z ∈ N, y ∉ cellBox z) → F y = 0) :
    ∫ y, F y = ∑ z ∈ N, ∫ y in cellBox z, F y := by
  have h1 : ∫ y in ⋃ z : N, cellBox (z : Fin d → ℤ), F y = ∫ y, F y := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => h0 y fun z hz h => ?_
    exact hy (Set.mem_iUnion.2 ⟨⟨z, hz⟩, h⟩)
  rw [← h1, integral_iUnion_ae (fun z => (measurableSet_cellBox _).nullMeasurableSet)
    (fun z z' h => aedisjoint_cellBox fun e => h (Subtype.ext e)) hF.integrableOn, tsum_fintype]
  exact Finset.sum_coe_sort N fun z => ∫ y in cellBox z, F y

/-! ## One side: face sums against the integral -/

/-- The sum `Σ q(C) · g_C(w)` differs from `∫ κ · ∇𝓟w` by a sum over the cells near `N`, if `κ` is
close to `q` on the cells and `q` changes little between neighbors. -/
theorem abs_sum_gmom_sub_integral_le (N : Finset (Fin d → ℤ)) (w : Contact d n → ℝ)
    (q : (Fin d → ℤ) → Vec d) (κ : Vec d → Vec d) (ρ e : (Fin d → ℤ) → ℝ)
    (hq : ∀ z ∉ N, q z = 0) (hκi : ∀ i, Integrable fun y => κ y i)
    (hκ0 : ∀ y, (∀ z ∈ N, y ∉ cellBox z) → κ y = 0) (hρ : ∀ z, 0 ≤ ρ z) (he : ∀ z, 0 ≤ e z)
    (hnear : ∀ z ∈ N, ∀ y ∈ cellBox z, ∀ i, |q z i - κ y i| ≤ ρ z)
    (hnb : ∀ z i, |q z i - q (z + Pi.single i 1) i| ≤ ρ z)
    (hosc : ∀ z ∈ N.biUnion (latticeBox 1), ∃ b : ℝ,
      (∀ y ∈ cellBox z, |interp w y - b| ≤ e z) ∧
      (∀ y ∈ cellBox z, ∀ y' ∈ cellBox z, |interp w y - interp w y'| ≤ e z * eucDist y y') ∧
      √(areaNormSq fun a => cellVolt w z a - b) ≤ e z) :
    |∑ z ∈ N, q z ⬝ᵥ gmom w z -
        ∫ y, dotGrad (κ y) (interp (trunc (N.biUnion (latticeBox 3)) w)) y| ≤
      3 * d * ∑ z ∈ N.biUnion (latticeBox 1), ρ z * e z := by
  set M := N.biUnion (latticeBox 1) with hM
  set B := N.biUnion (latticeBox 3) with hB
  set pw := interp (trunc B w) with hpw
  obtain ⟨⟨C, hC⟩, -⟩ := lipschitz_interp_trunc B w
  rw [← hpw] at hC
  have hNM : N ⊆ M := fun z hz => Finset.mem_biUnion.2 ⟨z, hz, self_mem_latticeBox 1 z⟩
  have hshift : ∀ z ∈ N, ∀ i : Fin d, z - Pi.single i 1 ∈ M := fun z hz i =>
    Finset.mem_biUnion.2 ⟨z, hz, mem_latticeBox.2 fun j => by
      rw [Pi.sub_apply, Pi.single_apply]; split_ifs <;> omega⟩
  -- on a cell of `N` the truncation does not matter
  have hsame : ∀ z ∈ N, ∀ i : Fin d, ∀ᵐ y ∂(volume.restrict (cellBox z)),
      lineDeriv ℝ pw y (Pi.single i 1) = lineDeriv ℝ (interp w) y (Pi.single i 1) := by
    intro z hz i
    filter_upwards [ae_mem_openBox z] with y hy
    refine Filter.EventuallyEq.lineDeriv_eq ?_
    filter_upwards [(isOpen_openBox z).mem_nhds hy] with x hx
    refine interp_eq_of_eqOn (z := z) (fun c hc => ?_) (openBox_subset z hx)
    exact ite_eq_left (Finset.mem_biUnion.2 ⟨z, hz, latticeBox_mono (by omega) z hc⟩)
  set F : (Fin d → ℤ) → Fin d → ℝ := fun z i => faceMom w z i - faceVal (cornerVal w) z i with hF
  have hFb : ∀ z ∈ M, ∀ i, |F z i| ≤ 2 * e z := by
    intro z hz i
    obtain ⟨b, h1, -, h3⟩ := hosc z hz
    have a1 := abs_faceMom_sub_le w z i h3
    have a2 : |faceVal (cornerVal w) z i - b| ≤ e z := by
      refine abs_faceVal_sub_le (fun c hc => ?_) i
      have h := h1 _ (corner_mem_cellBox hc)
      rwa [interp_eq, cornerInterp_corner] at h
    have e1 : F z i = (faceMom w z i - b) - (faceVal (cornerVal w) z i - b) := by
      simp only [hF]; ring
    rw [e1, two_mul]
    exact (abs_sub _ _).trans (add_le_add a1 a2)
  have hder : ∀ z ∈ N, ∀ i, ∀ᵐ y ∂(volume.restrict (cellBox z)),
      |lineDeriv ℝ pw y (Pi.single i 1)| ≤ e z := by
    intro z hz i
    obtain ⟨b, -, h2, -⟩ := hosc z (hNM hz)
    filter_upwards [hsame z hz i, ae_mem_openBox z] with y h hy
    rw [h]
    exact abs_lineDeriv_le_of_cell (he z) hy h2 i
  have hint : ∀ z ∈ N, ∀ i, ∫ y in cellBox z, lineDeriv ℝ pw y (Pi.single i 1) =
      faceVal (cornerVal w) z i - faceVal (cornerVal w) (z - Pi.single i 1) i := by
    intro z hz i
    rw [integral_congr_ae (hsame z hz i), interp_eq]
    exact integral_lineDeriv_cornerInterp _ _ _
  have hlin : ∀ z i, IntegrableOn (fun y => lineDeriv ℝ pw y (Pi.single i 1)) (cellBox z) := by
    intro z i
    have : IsFiniteMeasure (volume.restrict (cellBox z)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_cellBox z).measure_lt_top⟩
    refine Integrable.of_bound (aestronglyMeasurable_lineDeriv hC.continuous _).restrict
      (C * ‖(Pi.single i 1 : Vec d)‖) ?_
    exact Filter.Eventually.of_forall fun y => norm_lineDeriv_le_of_lipschitz ℝ hC
  have hκd : ∀ z i, IntegrableOn (fun y => κ y i * lineDeriv ℝ pw y (Pi.single i 1))
      (cellBox z) := fun z i => (integrable_mul_lineDeriv (hκi i) hC _).integrableOn
  -- the integral as a sum over the cells
  have htot : ∫ y, dotGrad (κ y) pw y = ∑ z ∈ N, ∫ y in cellBox z, dotGrad (κ y) pw y := by
    refine integral_eq_sum_cellBox N (integrable_dotGrad hκi hC) fun y hy => ?_
    simp [dotGrad, hκ0 y hy]
  -- the remainder in one cell
  have hR : ∀ z ∈ N, |(∑ i, q z i * ∫ y in cellBox z, lineDeriv ℝ pw y (Pi.single i 1)) -
      ∫ y in cellBox z, dotGrad (κ y) pw y| ≤ d * (ρ z * e z) := by
    intro z hz
    have e1 : ∫ y in cellBox z, dotGrad (κ y) pw y =
        ∑ i, ∫ y in cellBox z, κ y i * lineDeriv ℝ pw y (Pi.single i 1) :=
      integral_finsetSum _ fun i _ => hκd z i
    rw [e1, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (ρ z * e z) fun i _ => ?_).trans_eq (by simp)
    rw [← integral_const_mul, ← integral_sub ((hlin z i).const_mul _) (hκd z i),
      ← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const_ae' (C := ρ z * e z)
      (isCompact_cellBox z).measure_lt_top ?_).trans_eq ?_
    · have h := (ae_restrict_iff' (measurableSet_cellBox z)).1 (hder z hz i)
      filter_upwards [h] with y h hy
      rw [← sub_mul, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hnear z hz y hy i) (h hy) (abs_nonneg _) (hρ z)
    · rw [volume_real_cellBox, mul_one]
  -- the sum of the face sums
  have hG : ∑ z ∈ N, q z ⬝ᵥ gmom w z =
      (∑ z ∈ N, ∑ i, q z i * ∫ y in cellBox z, lineDeriv ℝ pw y (Pi.single i 1)) +
        ∑ i, ∑ z ∈ N, q z i * (F z i - F (z - Pi.single i 1) i) := by
    rw [Finset.sum_comm (s := Finset.univ), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hint z hz i]
    simp only [gmom, hF]
    ring
  have hFsum : |∑ i, ∑ z ∈ N, q z i * (F z i - F (z - Pi.single i 1) i)| ≤
      2 * d * ∑ z ∈ M, ρ z * e z := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (2 * ∑ z ∈ M, ρ z * e z) fun i _ => ?_).trans_eq
      (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
    rw [sum_shift_eq N M i (fun z => q z i) (fun z => F z i)
      (fun z hz => by rw [hq z hz]; rfl) hNM (fun z hz => hshift z hz i), Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z hz => ?_)
    rw [abs_mul]
    refine (mul_le_mul (hnb z i) (hFb z hz i) (abs_nonneg _) (hρ z)).trans_eq (by ring)
  have hRsum : |(∑ z ∈ N, ∑ i, q z i * ∫ y in cellBox z, lineDeriv ℝ pw y (Pi.single i 1)) -
      ∑ z ∈ N, ∫ y in cellBox z, dotGrad (κ y) pw y| ≤ d * ∑ z ∈ M, ρ z * e z := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hR).trans ?_)
    exact Finset.sum_le_sum_of_subset_of_nonneg hNM fun z _ _ =>
      mul_nonneg d.cast_nonneg (mul_nonneg (hρ z) (he z))
  rw [hG, htot, add_sub_right_comm]
  refine (abs_add_le _ _).trans ((add_le_add hRsum hFsum).trans_eq ?_)
  ring

end HDHC.H12
