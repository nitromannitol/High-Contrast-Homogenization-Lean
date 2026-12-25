module

public import HDHC.Proofs.Cell.MeshDomination.Competitor
public import HDHC.Proofs.Cell.MeshDomination.Tiling
public import HDHC.Statements.Cell.MeshDomination

/-!
# Proof of `MeshDomination.Stmt` from Lemma 2.1

The flat pair is admissible, and in each cell the minimizer of `A(C)[b]`, approximated by smooth
pairs, is a competitor in Lemma 2.1. Hypotheses: `CellPrice.Stmt` and `CellContacts.Stmt`.
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace HDHC

namespace MeshDomination

variable {d n : ℕ}

/-- The squared length of the difference of the terminal and a point of its square. -/
theorem abs_flatVolt_sub_le (p : Vec d) (z : Fin d → ℤ) (x : Terminal d n) {y : Vec d}
    (hy : y ∈ (unitCell z).square x) :
    |flatVolt p z x - vecDot p y| ≤ √(d * vecNormSq p * mesh n ^ 2 / 4) := by
  rw [mem_square_iff] at hy
  set w : Vec d := intVec z + x.point - y with hw
  have h1 : flatVolt p z x - vecDot p y = ∑ i, p i * w i := by
    simp only [flatVolt, vecDot, hw, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have h2 : ∀ i, w i ^ 2 ≤ mesh n ^ 2 / 4 := by
    intro i
    have h3 : |w i| ≤ mesh n / 2 := by
      rw [hw, Pi.sub_apply, abs_sub_comm]
      by_cases hi : i = x.dir
      · subst hi
        rw [hy.1, sub_self, abs_zero]
        exact (half_pos (mesh_pos n)).le
      · exact (hy.2 i hi).le
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) h3 2).trans (le_of_eq (by ring))
  have h4 : ∑ i, w i ^ 2 ≤ d * (mesh n ^ 2 / 4) := by
    refine (Finset.sum_le_sum fun i _ => h2 i).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine Real.abs_le_sqrt ?_
  rw [h1]
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p w).trans ?_
  rw [← vecNormSq_eq_sum_sq]
  refine (mul_le_mul_of_nonneg_left h4 (vecNormSq_nonneg p)).trans (le_of_eq ?_)
  ring

theorem abs_vecDot_normal_le (q : Vec d) (x : Terminal d n) :
    |vecDot q x.normal| ≤ √(vecNormSq q) := by
  have h : vecDot q x.normal = q x.dir * x.sign := by
    change q ⬝ᵥ Pi.single x.dir x.sign = _
    rw [dotProduct_single]
  have hs : |x.sign| = 1 := by
    unfold Terminal.sign
    split_ifs <;> simp
  refine Real.abs_le_sqrt ?_ |>.trans le_rfl
  rw [h, mul_pow, ← sq_abs x.sign, hs, one_pow, mul_one, vecNormSq_eq_sum_sq]
  exact Finset.single_le_sum (f := fun i => q i ^ 2) (fun i _ => sq_nonneg _)
    (Finset.mem_univ x.dir)

theorem smoothGrad_vecDot_add (p : Vec d) {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (y : Vec d) : smoothGrad (fun w => vecDot p w + φ w) y = p + smoothGrad φ y := by
  have h1 : HasFDerivAt (fun w : Vec d => vecDot p w)
      (∑ i, p i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) y := by
    have h2 := HasFDerivAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
      ((hasFDerivAt_apply (𝕜 := ℝ) i y).const_mul (p i))
    exact h2
  have h3 := h1.fun_add ((hφ.differentiable (by simp) y).hasFDerivAt)
  funext i
  simp only [smoothGrad, Pi.add_apply]
  rw [h3.fderiv]
  simp [Pi.single_apply]

theorem contDiff_vecDot (p : Vec d) : ContDiff ℝ (⊤ : ℕ∞) fun w : Vec d => vecDot p w :=
  ContDiff.sum fun i _ => contDiff_const.mul (contDiff_apply ℝ ℝ i)

/-- The price of the flat pair in one cell is at most `A(C)[b] + 2 d² ε |b|²`. -/
theorem price_flat_le (hP : CellPrice.Stmt) (hc : CellContacts.Stmt) [NeZero d]
    (a : CoeffSpace d) (z : Fin d → ℤ) {Λ : CellMap d n} (hΛ : IsCellRobinMap a.field z Λ)
    (b : BlockVec d) :
    price Λ (flatVolt b.1 z) (flatCurrent b.2) ≤
      responseForm (unitCell z).toSet a.field b +
        2 * d ^ 2 * mesh n * (vecNormSq b.1 + vecNormSq b.2) := by
  obtain ⟨φ, m, hφ, hm, hφ0, hm0, hmdiv, hlim⟩ :=
    exists_competitor_approx a (unitCell z) one_pos b
  have hvol : (volume (unitCell z).toSet).toReal = 1 := by
    rw [(unitCell z).volume_toSet]
    simp [unitCell]
  rw [hvol, one_mul] at hlim
  have hε := mesh_pos n
  have hp := vecNormSq_nonneg b.1
  have hq := vecNormSq_nonneg b.2
  set α := √(d * vecNormSq b.1 * mesh n ^ 2 / 4) with hα
  set β := √(vecNormSq b.2) with hβ
  have herr : 2 * d * ((mesh n)⁻¹ * α ^ 2 + mesh n * β ^ 2) ≤
      2 * d ^ 2 * mesh n * (vecNormSq b.1 + vecNormSq b.2) := by
    rw [hα, hβ, Real.sq_sqrt (by positivity), Real.sq_sqrt hq]
    have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
    have h1 : 2 * d * ((mesh n)⁻¹ * (d * vecNormSq b.1 * mesh n ^ 2 / 4) +
        mesh n * vecNormSq b.2) =
        d ^ 2 * mesh n * vecNormSq b.1 / 2 + 2 * d * mesh n * vecNormSq b.2 := by
      field_simp
      ring
    rw [h1]
    have h2 : (d : ℝ) ≤ d ^ 2 := by
      rw [sq]
      exact le_mul_of_one_le_left (by positivity) hd
    have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hε.le hq)
    have h4 : 0 ≤ (d : ℝ) ^ 2 * mesh n * vecNormSq b.1 := by positivity
    nlinarith
  have hk : ∀ k, price Λ (flatVolt b.1 z) (flatCurrent b.2) ≤
      (∫ y in (unitCell z).toSet,
        pairEnergy (a.field y) (b.1 + smoothGrad (φ k) y, b.2 + m k y)) +
        2 * d ^ 2 * mesh n * (vecNormSq b.1 + vecNormSq b.2) := by
    intro k
    have hdiv : ∀ x ∈ (unitCell z).toSet, divergence (fun y => b.2 + m k y) x = 0 := by
      intro x _
      rw [← hmdiv k x]
      unfold divergence
      rw [fderiv_const_add]
    have h0 : ∀ x : Terminal d n, ∀ y ∈ (unitCell z).square x, m k y = 0 ∧ φ k y = 0 :=
      fun x y hy => ⟨hm0 k y (notMem_of_mem_square hy), hφ0 k y (notMem_of_mem_square hy)⟩
    have h := (price_le_of_smooth hP hc a z hΛ
      (u := fun y => vecDot b.1 y + φ k y) (j := fun y => b.2 + m k y)
      ((contDiff_vecDot b.1).add (hφ k)) (contDiff_const.add (hm k)) hdiv
      (f := flatVolt b.1 z) (h := flatCurrent b.2) (α := α) (β := β)
      (fun x => by
        have h1 : ∫ y in (unitCell z).square x,
            vecDot (b.2 + m k y) ((unitCell z).toBox.outerNormal y) ∂(unitCell z).toBox.surface =
            ∫ _ in (unitCell z).square x, vecDot b.2 x.normal ∂(unitCell z).toBox.surface := by
          refine setIntegral_congr_fun (measurableSet_square z x) fun y hy => ?_
          simp only [(h0 x y hy).1, add_zero, outerNormal_square z x hy]
        rw [h1, setIntegral_const, surface_real_square hc, smul_eq_mul]
        rfl)
      (fun x y hy => by
        rw [(h0 x y hy).2, add_zero]
        exact abs_flatVolt_sub_le b.1 z x hy)
      (fun x y hy => by
        rw [(h0 x y hy).1, add_zero]
        exact abs_vecDot_normal_le b.2 x)).2
    refine h.trans (add_le_add (le_of_eq ?_) herr)
    refine setIntegral_congr_fun (unitCell z).measurableSet fun y _ => ?_
    simp only [smoothGrad_vecDot_add b.1 (hφ k)]
  exact ge_of_tendsto' (hlim.add_const _) hk

end MeshDomination

open MeshDomination

/-- **Lemma 2.2, domination**, from Lemma 2.1 and the contact system of a cell. -/
theorem MeshDomination.proof_of (hP : CellPrice.Stmt) (hc : CellContacts.Stmt) :
    MeshDomination.Stmt := by
  intro d _ a o L hL n Λ hΛ b
  set F := cubeCells o L with hF
  have hcard : (F.card : ℝ) = (L : ℝ) ^ d := by
    rw [hF, card_cubeCells, Nat.cast_pow]
  have hcard0 : (0 : ℝ) < (L : ℝ) ^ d := pow_pos (Nat.cast_pos.2 hL) d
  have hnonneg : ∀ r ∈ admissiblePrices Λ F b, 0 ≤ r := by
    rintro r ⟨f, h, H, rfl⟩
    exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun z hz =>
      price_nonneg hP hc a z (hΛ z) _ _ (H.zeroTotal z hz))
  have hflat : ((F.card : ℝ)⁻¹ * ∑ z ∈ F, price (Λ z) (flatVolt b.1 z) (flatCurrent b.2)) ∈
      admissiblePrices Λ F b := ⟨_, _, isAdmissiblePair_flat F b, rfl⟩
  have h0 : 0 ≤ cubePrice Λ F b := le_csInf ⟨_, hflat⟩ hnonneg
  have h1 : cubePrice Λ F b ≤
      ((L : ℝ) ^ d)⁻¹ * ∑ z ∈ F, responseForm (unitCell z).toSet a.field b +
        2 * d ^ 2 * mesh n * (vecNormSq b.1 + vecNormSq b.2) := by
    refine (csInf_le ⟨0, hnonneg⟩ hflat).trans ?_
    rw [hcard]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ =>
      price_flat_le hP hc a z (hΛ z) b) (inv_nonneg.2 hcard0.le)).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, mul_add, Finset.sum_const, nsmul_eq_mul, hcard,
      inv_mul_cancel_left₀ hcard0.ne']
  refine ⟨h0, h1, fun γ ρ H hρ hH hdesc => h1.trans ?_⟩
  set B := vecNormSq b.1 + vecNormSq b.2 with hB
  have hB0 : 0 ≤ B := add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _)
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ hd
  have hcell : ∀ z ∈ F, responseForm (unitCell z).toSet a.field b +
      2 * d ^ 2 * mesh n * B ≤ 3 * d ^ 2 * ρ * B * H z := by
    intro z hz
    have h2 := hdesc z hz (unitCell z) .refl b
    rw [blockForm_responseMatrix a (unitCell z) one_pos,
      show (unitCell z).side = 1 from rfl, Real.one_rpow, mul_one] at h2
    have h3 : 1 ≤ ρ * H z := one_le_mul_of_one_le_of_one_le hρ (hH z)
    have h4 : 2 * (d : ℝ) ^ 2 * mesh n * B ≤ 2 * d ^ 2 * (ρ * H z) * B :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((mesh_le_one n).trans h3)
        (by positivity)) hB0
    have h5 : ρ * H z * B ≤ d ^ 2 * (ρ * H z * B) :=
      le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans h3) hB0) hd2
    rw [← hB] at h2
    nlinarith
  have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcell) (inv_nonneg.2 hcard0.le)
  rw [Finset.sum_add_distrib, mul_add, Finset.sum_const, nsmul_eq_mul, hcard,
    inv_mul_cancel_left₀ hcard0.ne', ← Finset.mul_sum] at hsum
  refine hsum.trans (le_of_eq ?_)
  ring

end HDHC
