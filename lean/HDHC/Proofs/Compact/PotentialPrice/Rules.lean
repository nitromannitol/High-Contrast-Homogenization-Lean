module

public import HDHC.Defs.SanityLinear
public import HDHC.Proofs.Compact.RadiusCovering.Norms
public import HDHC.Proofs.Compact.DifferenceCost.Calculus
public import HDHC.Proofs.Compact.Leibniz

/-!
# Calculus and norm rules for the potential terms

Helpers of `PotentialPrice.Stmt`: derivatives in scaled coordinates, derivatives of sums, the first
derivative in the coordinates of `r A`, and the `L^q` norm of a combination.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.PriceRules

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem coordDeriv_smul_matrix (t : ℝ) (M : Mat d) {k : ℕ} (j : Fin k → Fin d) {f : Vec d → E}
    (hf : ContDiff ℝ ∞ f) (x : Vec d) :
    coordDeriv (t • M) j f x = t ^ k • coordDeriv M j f x := by
  rw [coordDeriv_eq_apply _ j hf, coordDeriv_eq_apply _ j hf]
  simp only [smul_mulVec]
  rw [ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

theorem coordDeriv_sum (M : Mat d) {k : ℕ} (j : Fin k → Fin d) {ι : Type*} (s : Finset ι)
    {f : ι → Vec d → E} (hf : ∀ i, ContDiff ℝ ∞ (f i)) (x : Vec d) :
    coordDeriv M j (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, coordDeriv M j (f i) x := by
  have h : ContDiff ℝ ∞ fun y => ∑ i ∈ s, f i y := ContDiff.sum fun i _ => hf i
  rw [coordDeriv_eq_apply M j h,
    iteratedFDeriv_fun_sum_apply fun i _ => (hf i).contDiffAt.of_le (by exact_mod_cast le_top),
    _root_.sum_apply]
  exact Finset.sum_congr rfl fun i _ => (coordDeriv_eq_apply M j (hf i) x).symm

theorem coordDeriv_mulVec (A M : Mat d) {k : ℕ} (j : Fin k → Fin d) {f : Vec d → Vec d}
    (hf : ContDiff ℝ ∞ f) (x : Vec d) :
    coordDeriv M j (fun y => A *ᵥ f y) x = A *ᵥ coordDeriv M j f x :=
  coordDeriv_clm M j hf (LinearMap.toContinuousLinearMap (mulVecLin A)) x

theorem coordDeriv_coord (M : Mat d) {k : ℕ} (j : Fin k → Fin d) {f : Vec d → Vec d}
    (hf : ContDiff ℝ ∞ f) (m : Fin d) (x : Vec d) :
    coordDeriv M j (fun y => f y m) x = coordDeriv M j f x m :=
  coordDeriv_clm M j hf (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) m) x

theorem sq_apply_le (v : Vec d) (m : Fin d) : v m ^ 2 ≤ vecNormSq v := by
  rw [sq]
  exact Finset.single_le_sum (f := fun i => v i * v i) (fun i _ => mul_self_nonneg _)
    (Finset.mem_univ m)

/-- The derivative in the direction `e_i` through those in the directions `r A e_l`. -/
theorem fderiv_single_eq_sum {A : Mat d} (hA : IsUnit A.det) {r : ℝ} (hr : r ≠ 0)
    {f : Vec d → E} (hf : ContDiff ℝ ∞ f) (y : Vec d) (i : Fin d) :
    fderiv ℝ f y (Pi.single i 1) =
      ∑ l, (A⁻¹ l i / r) • coordDeriv (r • A) (fun _ : Fin 1 => l) f y := by
  have h1 : ∀ l, coordDeriv (r • A) (fun _ : Fin 1 => l) f y =
      r • fderiv ℝ f y (A *ᵥ Pi.single l 1) := fun l => by
    have h2 : coordDeriv (r • A) (Fin.tail fun _ : Fin 1 => l) f = f :=
      coordDeriv_zero _ _ _
    rw [coordDeriv_succ _ _ hf, h2, smul_mulVec, map_smul]
  have h3 : (Pi.single i 1 : Vec d) = ∑ l, A⁻¹ l i • (A *ᵥ Pi.single l 1) := by
    have h4 : A *ᵥ (A⁻¹ *ᵥ Pi.single i 1) = (Pi.single i 1 : Vec d) := by
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hA, one_mulVec]
    conv_lhs => rw [← h4]
    have h5 : A⁻¹ *ᵥ Pi.single i 1 = ∑ l, A⁻¹ l i • (Pi.single l 1 : Vec d) := by
      funext m
      rw [mulVec_single_one, Finset.sum_apply]
      simp [Pi.single_apply, Matrix.col_apply]
    rw [h5, mulVec_sum]
    exact Finset.sum_congr rfl fun l _ => mulVec_smul _ _ _
  conv_lhs => rw [h3]
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h1, smul_smul, map_smul, div_mul_cancel₀ _ hr]

/-- `|∂_i f|² ≤ d κ²/r² Σ_l |∂^l_{rA} f|²` for vector fields. -/
theorem vecNormSq_fderiv_le {A : Mat d} (hA : IsUnit A.det) {r κ : ℝ} (hr : 0 < r)
    (hκ : ∀ a b, |A⁻¹ a b| ≤ κ) {f : Vec d → Vec d} (hf : ContDiff ℝ ∞ f) (y : Vec d)
    (i : Fin d) :
    vecNormSq (fderiv ℝ f y (Pi.single i 1)) ≤
      d * κ ^ 2 / r ^ 2 * ∑ l, vecNormSq (coordDeriv (r • A) (fun _ : Fin 1 => l) f y) := by
  rw [fderiv_single_eq_sum hA hr.ne' hf]
  refine (TrialLoad.vecNormSq_sum_smul_le _ _).trans ?_
  have e : d * κ ^ 2 / r ^ 2 * ∑ l, vecNormSq (coordDeriv (r • A) (fun _ : Fin 1 => l) f y) =
      d * ∑ l, κ ^ 2 / r ^ 2 * vecNormSq (coordDeriv (r • A) (fun _ : Fin 1 => l) f y) := by
    rw [← Finset.mul_sum]; ring
  rw [e, Fintype.card_fin]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => ?_) (Nat.cast_nonneg _)
  refine mul_le_mul_of_nonneg_right ?_ (vecNormSq_nonneg _)
  rw [div_pow]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hκ l i) 2

/-- `(∂_i f)² ≤ d κ²/r² Σ_l (∂^l_{rA} f)²` for scalar fields. -/
theorem sq_fderiv_le {A : Mat d} (hA : IsUnit A.det) {r κ : ℝ} (hr : 0 < r)
    (hκ : ∀ a b, |A⁻¹ a b| ≤ κ) {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f) (y : Vec d)
    (i : Fin d) :
    fderiv ℝ f y (Pi.single i 1) ^ 2 ≤
      d * κ ^ 2 / r ^ 2 * ∑ l, coordDeriv (r • A) (fun _ : Fin 1 => l) f y ^ 2 := by
  rw [fderiv_single_eq_sum hA hr.ne' hf]
  simp only [smul_eq_mul]
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  have e : d * κ ^ 2 / r ^ 2 * ∑ l, coordDeriv (r • A) (fun _ : Fin 1 => l) f y ^ 2 =
      d * ∑ l, κ ^ 2 / r ^ 2 * coordDeriv (r • A) (fun _ : Fin 1 => l) f y ^ 2 := by
    rw [← Finset.mul_sum]; ring
  rw [e, Finset.card_univ, Fintype.card_fin]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => ?_) (Nat.cast_nonneg _)
  rw [mul_pow, div_pow]
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (sq_nonneg _)) (sq_nonneg _)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hκ l i) 2

/-- `‖c₁ Σ X_i + c₂ Σ Y_j‖_q` from the norms of the `X_i` and the `Y_j`. -/
theorem lqNorm_le_two_sums {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {q : ℝ} (hq : 1 ≤ q)
    {ι κ : Type*} [Fintype ι] [Fintype κ] {X : ι → Ω → ℝ} {Y : κ → Ω → ℝ}
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ j, Measurable (Y j))
    (hX0 : ∀ i x, 0 ≤ X i x) (hY0 : ∀ j x, 0 ≤ Y j x) {c₁ c₂ N₁ N₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hN₁ : 0 ≤ N₁) (hN₂ : 0 ≤ N₂)
    (hX : ∀ i, lqNorm q (fun x => ENNReal.ofReal (X i x)) Q ≤ ENNReal.ofReal N₁)
    (hY : ∀ j, lqNorm q (fun x => ENNReal.ofReal (Y j x)) Q ≤ ENNReal.ofReal N₂)
    {f : Ω → ℝ} (hf : ∀ x, f x ≤ c₁ * ∑ i, X i x + c₂ * ∑ j, Y j x) :
    lqNorm q (fun x => ENNReal.ofReal (f x)) Q ≤
      ENNReal.ofReal (c₁ * (Fintype.card ι * N₁) + c₂ * (Fintype.card κ * N₂)) := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  obtain ⟨Z, hZ⟩ : ∃ Z : ι ⊕ κ → Ω → ℝ≥0∞, Z = Sum.elim
      (fun i x => ENNReal.ofReal c₁ * ENNReal.ofReal (X i x))
      (fun j x => ENNReal.ofReal c₂ * ENNReal.ofReal (Y j x)) := ⟨_, rfl⟩
  have hZm : ∀ s, AEMeasurable (Z s) Q := by
    rw [hZ]
    rintro (i | j)
    · exact ((hXm i).ennreal_ofReal.const_mul _).aemeasurable
    · exact ((hYm j).ennreal_ofReal.const_mul _).aemeasurable
  have hpt : ∀ x, ENNReal.ofReal (f x) ≤ ∑ s, Z s x := by
    intro x
    refine (ENNReal.ofReal_le_ofReal (hf x)).trans_eq ?_
    rw [hZ, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [ENNReal.ofReal_add (mul_nonneg hc₁ (Finset.sum_nonneg fun i _ => hX0 i x))
      (mul_nonneg hc₂ (Finset.sum_nonneg fun j _ => hY0 j x)), ENNReal.ofReal_mul hc₁,
      ENNReal.ofReal_mul hc₂, ENNReal.ofReal_sum_of_nonneg fun i _ => hX0 i x,
      ENNReal.ofReal_sum_of_nonneg fun j _ => hY0 j x, Finset.mul_sum, Finset.mul_sum]
  refine (CompactK2.lqNorm_mono_ae hq0.le (Filter.Eventually.of_forall hpt)).trans ?_
  refine (CompactK2.lqNorm_sum_le hq _ fun s _ => hZm s).trans ?_
  rw [Fintype.sum_sum_type]
  have h1 : ∑ i, lqNorm q (Z (Sum.inl i)) Q ≤
      ENNReal.ofReal (c₁ * (Fintype.card ι * N₁)) := by
    refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (c₁ * N₁)) fun i _ => ?_).trans_eq ?_
    · rw [hZ]
      simp only [Sum.elim_inl]
      rw [CompactK2.lqNorm_const_mul hq0 ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hc₁]
      exact mul_le_mul_right (hX i) _
    · rw [nsmul_eq_mul, Finset.card_univ, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1; ring
  have h2 : ∑ j, lqNorm q (Z (Sum.inr j)) Q ≤
      ENNReal.ofReal (c₂ * (Fintype.card κ * N₂)) := by
    refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (c₂ * N₂)) fun j _ => ?_).trans_eq ?_
    · rw [hZ]
      simp only [Sum.elim_inr]
      rw [CompactK2.lqNorm_const_mul hq0 ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hc₂]
      exact mul_le_mul_right (hY j) _
    · rw [nsmul_eq_mul, Finset.card_univ, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1; ring
  refine (add_le_add h1 h2).trans_eq (ENNReal.ofReal_add ?_ ?_).symm
  · exact mul_nonneg hc₁ (mul_nonneg (Nat.cast_nonneg _) hN₁)
  · exact mul_nonneg hc₂ (mul_nonneg (Nat.cast_nonneg _) hN₂)

end HDHC.PriceRules
