import HDHC.Defs.SanityLinear
import HDHC.Proofs.Foundation.Closing
import HDHCPlane.Statements.Cube.GoodSymmetry

/-!
# Lemma `l:sym` for good cubes, proof
-/

open MeasureTheory

namespace HDHC.Plane

theorem IsGood.side_pos {d : ℕ} {γ Λ : ℝ} {Q : Cube d} {a : CoeffSpace d} (h : IsGood γ Λ Q a) :
    0 < Q.side := by
  obtain ⟨i, hi⟩ := h.side_eq
  rw [hi]
  positivity

/-- A descendant of a cube of side `3^i` has a side `3^j`, `j ≤ i`. -/
theorem IsTriadicDescendant.side_zpow {d : ℕ} {Q Q' : Cube d} (h : IsTriadicDescendant Q Q')
    {i : ℤ} (hQ : Q.side = (3 : ℝ) ^ i) : ∃ j : ℤ, j ≤ i ∧ Q'.side = (3 : ℝ) ^ j := by
  induction h with
  | refl => exact ⟨i, le_rfl, hQ⟩
  | third _ e ih =>
    obtain ⟨j, hj, h⟩ := ih
    refine ⟨j - 1, by omega, ?_⟩
    simp only [Cube.third]
    rw [h, zpow_sub_one₀ three_ne_zero]
    rfl

theorem IsGood.transpose {d : ℕ} {γ Λ : ℝ} {Q : Cube d} {a : CoeffSpace d} (h : IsGood γ Λ Q a) :
    IsGood γ Λ Q (transposeCoeff a) where
  side_eq := h.side_eq
  one_le := h.one_le
  bound := by
    rintro Q' hd ⟨p, q⟩
    have hs := hd.side_pos h.side_pos
    rw [blockForm_responseMatrix _ Q' hs,
      responseForm_congr_ae (ae_restrict_of_ae (transposeCoeff_field a)),
      responseForm_transpose, ← blockForm_responseMatrix a Q' hs]
    refine (h.bound Q' hd (p, -q)).trans (le_of_eq ?_)
    simp [vecNormSq, vecDot]

theorem IsGood.descendant {d : ℕ} {γ Λ : ℝ} {Q Q' : Cube d} {a : CoeffSpace d} (hγ : 0 ≤ γ)
    (h : IsGood γ Λ Q a) (hd : IsTriadicDescendant Q Q') :
    IsGood γ (Λ * (Q.side / Q'.side) ^ γ) Q' a := by
  obtain ⟨i, hi⟩ := h.side_eq
  obtain ⟨j, hj, hj'⟩ := IsTriadicDescendant.side_zpow hd hi
  have hQ := h.side_pos
  have hQ' := hd.side_pos hQ
  have h1 : 1 ≤ Q.side / Q'.side := by
    rw [one_le_div hQ', hi, hj']
    exact zpow_le_zpow_right₀ (by norm_num) hj
  refine ⟨⟨j, hj'⟩, one_le_mul_of_one_le_of_one_le h.one_le (Real.one_le_rpow h1 hγ), ?_⟩
  intro R hR b
  have hRs := hR.side_pos hQ'
  refine (h.bound R (hd.trans hR) b).trans (le_of_eq ?_)
  rw [mul_assoc Λ ((Q.side / Q'.side) ^ γ), ← Real.mul_rpow (by positivity) (by positivity),
    div_mul_div_cancel₀ hQ'.ne']

theorem vecNormSq_matVecMul_le_opNorm {d : ℕ} (H : Mat d) (p : Vec d) :
    vecNormSq (matVecMul H p) ≤ opNorm H ^ 2 * vecNormSq p := by
  have h := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) H).le_opNorm (WithLp.toLp 2 p)
  have e : Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) H (WithLp.toLp 2 p) =
      WithLp.toLp 2 (matVecMul H p) := rfl
  rw [e] at h
  rw [← norm_toLp_sq, ← norm_toLp_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

theorem GoodSymmetry.proof : GoodSymmetry.Stmt := by
  intro γ Λ Q a hγ
  refine ⟨⟨fun h => ?_, IsGood.transpose⟩, ?_, fun Q' hd h => h.descendant hγ hd⟩
  · have h1 := h.transpose
    rwa [transposeCoeff_transposeCoeff] at h1
  · intro H hH h
    have hL : (0 : ℝ) < Λ := one_pos.trans_le h.one_le
    refine ⟨h.side_eq, ?_, ?_⟩
    · nlinarith [h.one_le, sq_nonneg (opNorm H), mul_nonneg (sq_nonneg (opNorm H)) hL.le]
    · rintro Q' hd ⟨p, q⟩
      have hs := hd.side_pos h.side_pos
      have hr : 0 ≤ (Q.side / Q'.side) ^ γ :=
        Real.rpow_nonneg (div_nonneg h.side_pos.le hs.le) _
      rw [blockForm_responseMatrix _ Q' hs, ResponseRescaling.proof, one_mul, inv_one, one_smul,
        ← blockForm_responseMatrix a Q' hs]
      refine (h.bound Q' hd _).trans ?_
      have h1 : vecNormSq (q + matVecMul H p) ≤
          2 * vecNormSq q + 2 * (opNorm H ^ 2 * vecNormSq p) := by
        have h2 := vecNormSq_matVecMul_le_opNorm H p
        have h3 : vecNormSq (q + matVecMul H p) ≤
            2 * vecNormSq q + 2 * vecNormSq (matVecMul H p) := by
          simp only [vecNormSq, vecDot, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply]
          exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (q i - matVecMul H p i)]
        linarith
      have hp : 0 ≤ vecNormSq p := vecNormSq_nonneg p
      have hq : 0 ≤ vecNormSq q := vecNormSq_nonneg q
      have h4 : vecNormSq p + vecNormSq (q + matVecMul H p) ≤
          2 * (1 + opNorm H ^ 2) * (vecNormSq p + vecNormSq q) := by
        nlinarith [mul_nonneg (sq_nonneg (opNorm H)) hq]
      calc Λ * (Q.side / Q'.side) ^ γ * (vecNormSq p + vecNormSq (q + matVecMul H p))
          ≤ Λ * (Q.side / Q'.side) ^ γ *
              (2 * (1 + opNorm H ^ 2) * (vecNormSq p + vecNormSq q)) :=
            mul_le_mul_of_nonneg_left h4 (mul_nonneg hL.le hr)
        _ = 2 * (1 + opNorm H ^ 2) * Λ * (Q.side / Q'.side) ^ γ *
              (vecNormSq p + vecNormSq q) := by ring

end HDHC.Plane
