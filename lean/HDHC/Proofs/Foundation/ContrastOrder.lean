module

public import HDHC.Statements.Foundation.ContrastOrder
public import HDHC.Proofs.Foundation.ContrastMinimizers.Quotient

/-!
# The contrast is monotone, homogeneous and continuous

Proof of `ContrastOrder.Stmt`. The monotone part follows
`HighContrastHomogenization`, `HCPoly/Entry/Analysis/ContrastOrder.lean:132-145`: the minimizing
skew matrix of the larger form is admissible for the smaller one. Continuity follows from
monotonicity and homogeneity.
-/

public section

namespace HDHC

open Matrix Filter Topology

variable {d : ℕ}

/-- The inverse reverses the order of the quadratic forms of positive definite matrices. -/
theorem F4.inv_form_antitone {M N : Mat d} (hM : M.PosDef) (hN : N.PosDef)
    (h : ∀ x : Vec d, vecDot x (matVecMul M x) ≤ vecDot x (matVecMul N x)) (x : Vec d) :
    vecDot x (matVecMul N⁻¹ x) ≤ vecDot x (matVecMul M⁻¹ x) := by
  have hMd : IsUnit M.det := hM.det_pos.ne'.isUnit
  have hNd : IsUnit N.det := hN.det_pos.ne'.isUnit
  set y := N⁻¹ *ᵥ x with hy
  set z := M⁻¹ *ᵥ x with hz
  have hsymm : Mᵀ = M := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hM.isHermitian
  have hNy : N *ᵥ y = x := by rw [hy, mulVec_mulVec, mul_nonsing_inv _ hNd, one_mulVec]
  have hMz : M *ᵥ z = x := by rw [hz, mulVec_mulVec, mul_nonsing_inv _ hMd, one_mulVec]
  have hcross : z ⬝ᵥ (M *ᵥ y) = x ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsymm, hMz]
  have h1 := hM.posSemidef.dotProduct_mulVec_nonneg (y - z)
  have h2 := h y
  simp only [vecDot_eq_dotProduct, matVecMul_eq_mulVec, ← hy, ← hz] at h2 ⊢
  rw [hNy] at h2
  simp only [star_trivial, mulVec_sub, sub_dotProduct, dotProduct_sub, hMz, hcross] at h1
  rw [dotProduct_comm y x, dotProduct_comm z x] at h1
  rw [dotProduct_comm y x] at h2
  linarith

theorem F4.blockPosDef_of_le {E F : BlockMat d} (hpos : BlockPosDef E)
    (h : BlockMatLoewnerLE E F) : BlockPosDef F := fun b hb => (hpos b hb).trans_le (h b)

/-- The contrast is increasing in the order of forms. -/
theorem F4.blockContrast_mono {E F : BlockMat d} (hE : IsSymmetricBlockMat E)
    (hpos : BlockPosDef E) (hF : IsSymmetricBlockMat F) (h : BlockMatLoewnerLE E F) :
    blockContrast E ≤ blockContrast F := by
  have hFpos := F4.blockPosDef_of_le hpos h
  obtain ⟨H, hH, heq⟩ := F4.exists_skewQuot_eq hF hFpos
  have h0 := blockContrast_nonneg F
  have hF' := (F4.skewQuot_le_iff hF hFpos H h0).1 heq.le
  refine (F4.blockContrast_le_skewQuot E hH).trans ((F4.skewQuot_le_iff hE hpos H h0).2 ?_)
  intro x
  refine (h _).trans ((hF' x).trans (mul_le_mul_of_nonneg_left ?_ h0))
  refine F4.inv_form_antitone (posDef_lowerRight hE hpos) (posDef_lowerRight hF hFpos)
    (fun y => ?_) x
  simpa only [F4.blockForm_zero_left] using h (0, y)

theorem F4.blockForm_blockScale (c : ℝ) (E : BlockMat d) (b : BlockVec d) :
    blockForm (blockScale c E) b = c * blockForm E b := by
  simp only [blockForm, blockScale, blockVecDot, blockMatVecMul, vecDot_eq_dotProduct,
    matVecMul_eq_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

theorem F4.isSymmetricBlockMat_blockScale (c : ℝ) {E : BlockMat d} (hE : IsSymmetricBlockMat E) :
    IsSymmetricBlockMat (blockScale c E) := by
  have h : ∀ α β, blockMatEntry (blockScale c E) α β = c * blockMatEntry E α β := by
    rintro (i | i) (j | j) <;> simp [blockMatEntry, blockScale]
  intro α β
  rw [h, h, hE α β]

theorem F4.blockPosDef_blockScale {c : ℝ} (hc : 0 < c) {E : BlockMat d} (hpos : BlockPosDef E) :
    BlockPosDef (blockScale c E) := fun b hb => by
  rw [F4.blockForm_blockScale]
  exact mul_pos hc (hpos b hb)

/-- One half of the homogeneity of degree two. -/
theorem F4.blockContrast_blockScale_le {E : BlockMat d} (hE : IsSymmetricBlockMat E)
    (hpos : BlockPosDef E) {t : ℝ} (ht : 0 < t) :
    blockContrast (blockScale t E) ≤ t ^ 2 * blockContrast E := by
  have hE' := F4.isSymmetricBlockMat_blockScale t hE
  have hpos' := F4.blockPosDef_blockScale ht hpos
  obtain ⟨H, hH, heq⟩ := F4.exists_skewQuot_eq hE hpos
  have h0 := blockContrast_nonneg E
  have h1 := (F4.skewQuot_le_iff hE hpos H h0).1 heq.le
  refine (F4.blockContrast_le_skewQuot _ hH).trans
    ((F4.skewQuot_le_iff hE' hpos' H (mul_nonneg (sq_nonneg t) h0)).2 fun x => ?_)
  have hN := posDef_lowerRight hE hpos
  have hinv : (blockScale t E).lowerRight⁻¹ = t⁻¹ • E.lowerRight⁻¹ := by
    refine inv_eq_right_inv ?_
    change (t • E.lowerRight) * (t⁻¹ • E.lowerRight⁻¹) = 1
    rw [smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ht.ne', one_smul,
      mul_nonsing_inv _ hN.det_pos.ne'.isUnit]
  have e : vecDot x (matVecMul (blockScale t E).lowerRight⁻¹ x) =
      t⁻¹ * vecDot x (matVecMul E.lowerRight⁻¹ x) := by
    rw [hinv]
    simp only [vecDot_eq_dotProduct, matVecMul_eq_mulVec, smul_mulVec, dotProduct_smul,
      smul_eq_mul]
  rw [F4.blockForm_blockScale, e]
  refine (mul_le_mul_of_nonneg_left (h1 x) ht.le).trans (le_of_eq ?_)
  field_simp

/-- The contrast is homogeneous of degree two. -/
theorem F4.blockContrast_blockScale {E : BlockMat d} (hE : IsSymmetricBlockMat E)
    (hpos : BlockPosDef E) {t : ℝ} (ht : 0 < t) :
    blockContrast (blockScale t E) = t ^ 2 * blockContrast E := by
  refine le_antisymm (F4.blockContrast_blockScale_le hE hpos ht) ?_
  have h := F4.blockContrast_blockScale_le (F4.isSymmetricBlockMat_blockScale t hE)
    (F4.blockPosDef_blockScale ht hpos) (inv_pos.2 ht)
  have e : blockScale t⁻¹ (blockScale t E) = E := by
    ext1 <;> simp [blockScale, smul_smul, inv_mul_cancel₀ ht.ne']
  rw [e, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h
  linarith

/-- A positive definite form dominates a positive multiple of the square of the norm. -/
theorem F4.exists_coercive {E : BlockMat d} [NeZero d] (hpos : BlockPosDef E) :
    ∃ c : ℝ, 0 < c ∧ ∀ b : BlockVec d, c * ‖b‖ ^ 2 ≤ blockForm E b := by
  have hcont : Continuous (blockForm E) := by
    unfold blockForm blockVecDot blockMatVecMul vecDot matVecMul
    dsimp only [Pi.add_apply]
    fun_prop
  have hne : (Metric.sphere (0 : BlockVec d) 1).Nonempty := by
    refine ⟨(Pi.single 0 1, 0), ?_⟩
    simp [Prod.norm_def, Pi.norm_single]
  obtain ⟨b₀, hb₀, hmin⟩ := (isCompact_sphere (0 : BlockVec d) 1).exists_isMinOn hne
    hcont.continuousOn
  rw [mem_sphere_zero_iff_norm] at hb₀
  have hb0 : b₀ ≠ 0 := fun h => by simp [h] at hb₀
  refine ⟨_, hpos b₀ hb0, fun b => ?_⟩
  by_cases hb : b = 0
  · subst hb
    simp [blockForm, blockVecDot, blockMatVecMul, vecDot, matVecMul]
  have hn : 0 < ‖b‖ := norm_pos_iff.2 hb
  have h1 := hmin (show ‖b‖⁻¹ • b ∈ Metric.sphere (0 : BlockVec d) 1 by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
  have h2 : blockForm E (‖b‖⁻¹ • b) = ‖b‖⁻¹ ^ 2 * blockForm E b := by
    simp only [blockForm, blockVecDot, blockMatVecMul, vecDot_eq_dotProduct,
      matVecMul_eq_mulVec, Prod.smul_fst, Prod.smul_snd, mulVec_smul, smul_dotProduct,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  rw [Set.mem_ofPred_eq, h2, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h1
  exact h1

/-- The difference of two forms is controlled by the differences of the entries. -/
theorem F4.abs_blockForm_sub_le (A B : BlockMat d) (b : BlockVec d) :
    |blockForm A b - blockForm B b| ≤
      (∑ α, ∑ β, |blockMatEntry A α β - blockMatEntry B α β|) * ‖b‖ ^ 2 := by
  have hsum : ∀ C : BlockMat d, blockForm C b = ∑ α, ∑ β,
      Sum.elim b.1 b.2 α * blockMatEntry C α β * Sum.elim b.1 b.2 β := by
    intro C
    simp only [blockForm, blockVecDot, blockMatVecMul, vecDot, matVecMul, Pi.add_apply,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, blockMatEntry, mul_add, Finset.mul_sum,
      Finset.sum_add_distrib, mul_assoc]
    abel
  have hv : ∀ α, |Sum.elim b.1 b.2 α| ≤ ‖b‖ := by
    rintro (i | i)
    · exact (norm_le_pi_norm b.1 i).trans (norm_fst_le b)
    · exact (norm_le_pi_norm b.2 i).trans (norm_snd_le b)
  rw [hsum A, hsum B, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ => ?_)
  rw [← sub_mul, ← mul_sub, abs_mul, abs_mul]
  calc |Sum.elim b.1 b.2 α| * |blockMatEntry A α β - blockMatEntry B α β| *
        |Sum.elim b.1 b.2 β|
      ≤ ‖b‖ * |blockMatEntry A α β - blockMatEntry B α β| * ‖b‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hv α) (abs_nonneg _)) (hv β) (abs_nonneg _)
          (mul_nonneg (norm_nonneg _) (abs_nonneg _))
    _ = _ := by ring

/-- The contrast is continuous at a symmetric positive definite matrix, along symmetric ones. -/
theorem F4.tendsto_blockContrast [NeZero d] {E : BlockMat d} (hE : IsSymmetricBlockMat E)
    (hpos : BlockPosDef E) {F : ℕ → BlockMat d} (hF : ∀ n, IsSymmetricBlockMat (F n))
    (h : ∀ α β : BlockCoord d, Tendsto (fun n => blockMatEntry (F n) α β) atTop
      (𝓝 (blockMatEntry E α β))) :
    Tendsto (fun n => blockContrast (F n)) atTop (𝓝 (blockContrast E)) := by
  obtain ⟨c, hc, hcoer⟩ := F4.exists_coercive hpos
  have hsum : Tendsto (fun n => ∑ α, ∑ β, |blockMatEntry (F n) α β - blockMatEntry E α β|)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _α : BlockCoord d, ∑ _β : BlockCoord d, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun α _ => tendsto_finsetSum _ fun β _ => ?_
    have h1 := ((h α β).sub_const (blockMatEntry E α β)).abs
    rwa [sub_self, abs_zero] at h1
  have key : ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ᶠ n in atTop,
      (1 - δ) ^ 2 * blockContrast E ≤ blockContrast (F n) ∧
        blockContrast (F n) ≤ (1 + δ) ^ 2 * blockContrast E := by
    intro δ hδ hδ1
    filter_upwards [hsum.eventually_le_const (mul_pos hδ hc)] with n hn
    have hb : ∀ b, |blockForm (F n) b - blockForm E b| ≤ δ * blockForm E b := by
      intro b
      calc _ ≤ _ := F4.abs_blockForm_sub_le (F n) E b
        _ ≤ δ * c * ‖b‖ ^ 2 := mul_le_mul_of_nonneg_right hn (sq_nonneg _)
        _ ≤ δ * blockForm E b := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hcoer b) hδ.le
    have h1δ : 0 < 1 - δ := by linarith
    have h2δ : 0 < 1 + δ := by linarith
    have hlo : BlockMatLoewnerLE (blockScale (1 - δ) E) (F n) := fun b => by
      rw [F4.blockForm_blockScale]
      linarith [(abs_le.1 (hb b)).1]
    have hhi : BlockMatLoewnerLE (F n) (blockScale (1 + δ) E) := fun b => by
      rw [F4.blockForm_blockScale]
      linarith [(abs_le.1 (hb b)).2]
    have hlos := F4.isSymmetricBlockMat_blockScale (1 - δ) hE
    have hlop := F4.blockPosDef_blockScale h1δ hpos
    constructor
    · rw [← F4.blockContrast_blockScale hE hpos h1δ]
      exact F4.blockContrast_mono hlos hlop (hF n) hlo
    · rw [← F4.blockContrast_blockScale hE hpos h2δ]
      exact F4.blockContrast_mono (hF n) (F4.blockPosDef_of_le hlop hlo)
        (F4.isSymmetricBlockMat_blockScale _ hE) hhi
  have hδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)]
      with δ h1 h2 using ⟨h1, h2⟩
  have hlim : ∀ s : ℝ, Tendsto (fun δ : ℝ => (1 + s * δ) ^ 2 * blockContrast E) (𝓝[>] 0)
      (𝓝 (blockContrast E)) := by
    intro s
    have h1 : Continuous fun δ : ℝ => (1 + s * δ) ^ 2 * blockContrast E := by fun_prop
    have h2 := h1.tendsto 0
    simp only [mul_zero, add_zero, one_pow, one_mul] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨δ, ⟨h1, h2⟩, h3⟩ := (hδ.and ((hlim (-1)).eventually_const_lt ha)).exists
    rw [neg_one_mul, ← sub_eq_add_neg] at h3
    filter_upwards [key δ h1 h2] with n hn using h3.trans_le hn.1
  · obtain ⟨δ, ⟨h1, h2⟩, h3⟩ := (hδ.and ((hlim 1).eventually_lt_const ha)).exists
    rw [one_mul] at h3
    filter_upwards [key δ h1 h2] with n hn using hn.2.trans_lt h3

theorem ContrastOrder.proof : ContrastOrder.Stmt := by
  intro d _ E hE hpos
  exact ⟨fun F hF h => F4.blockContrast_mono hE hpos hF h,
    fun t ht => F4.blockContrast_blockScale hE hpos ht,
    fun F hF h => F4.tendsto_blockContrast hE hpos hF h⟩

end HDHC
