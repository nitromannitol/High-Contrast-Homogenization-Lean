module

public import HDHC.Statements.Main
public import HDHC.Proofs.LowerBound.Assumptions
public import HDHC.Proofs.LowerBound.Current

/-!
# The example with an insulating layer: theorem `r:1.2`

Target: `HDHC.LowerBound.Stmt`. The two lower bounds `A(Q_L)[(p, q)] ≥ m p_2²` and `A(Q_L)[(0, m
e_2)] ≥ m + 3 (m-h)² / (64 h L)` give the contrast bound for every skew matrix, so the decoupling of
voltages and currents, which the paper uses to get `M_L = 0`, is not needed.
-/

@[expose] public section

open MeasureTheory Matrix

namespace HDHC

namespace LowerBound

variable {d : ℕ}

/-- The contrast of a positive definite block form from two inequalities: one in the direction
of the currents and one for the Schur complement. -/
theorem le_blockContrast {E : BlockMat d} (hE : IsSymmetricBlockMat E) (hpos : BlockPosDef E)
    (k : Fin d) {m c : ℝ} (hm : 0 < m) (hc : 0 ≤ c)
    (hV : ∀ p q : Vec d, m * p k ^ 2 ≤ blockForm E (p, q))
    (hC : m + c ≤ blockForm E (0, Pi.single k m)) : 1 + c / m ≤ blockContrast E := by
  have hD := posDef_lowerRight hE hpos
  refine le_csInf ⟨_, 0, by simp [IsSkewMat], rfl⟩ ?_
  rintro t ⟨H, -, rfl⟩
  set D := E.lowerRight with hDdef
  set S := skewShift E H with hSdef
  set R := psdSqrt D with hRdef
  set e : Vec d := Pi.single k 1 with he
  set δ : ℝ := D k k with hδdef
  have hRR : R * R = D := psdSqrt_mul_self hD.posSemidef
  have hRT : Rᵀ = R := psdSqrt_transpose _
  have hps : (R * S * R).PosSemidef := by
    have h := (posSemidef_skewShift hE hpos H).conjTranspose_mul_mul_same R
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hRT] at h
  set t := opNorm (R * S * R) with ht
  have hδ : 0 < δ := hD.diag_pos
  -- `e · D e = δ`
  have heD : e ⬝ᵥ (D *ᵥ e) = δ := by
    simp [he, hδdef]
  -- the current direction
  have h1 : m + c ≤ m ^ 2 * δ := by
    refine hC.trans_eq ?_
    have h2 : (Pi.single k m : Vec d) = m • e := by
      rw [he, ← Pi.single_smul, smul_eq_mul, mul_one]
    have h3 : blockForm E (0, Pi.single k m) =
        (Pi.single k m : Vec d) ⬝ᵥ (D *ᵥ Pi.single k m) := by
      simp [blockForm, blockVecDot, blockMatVecMul, vecDot_eq_dotProduct, matVecMul_eq_mulVec,
        hDdef]
    rw [h3, h2, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, heD, smul_eq_mul,
      smul_eq_mul]
    ring
  -- the voltage direction, at `x = D e`
  set x : Vec d := D *ᵥ e with hx
  have hxk : x k = δ := by
    simp [hx, he, hδdef]
  have h4 : m * δ ^ 2 ≤ vecDot x (matVecMul (schurB E) x) := by
    have h := hV x (matVecMul (schurM E) x)
    rw [blockForm_eq_schur hE hD.det_pos.ne'.isUnit, sub_self, hxk] at h
    refine h.trans_eq ?_
    simp [vecDot_eq_dotProduct, matVecMul_eq_mulVec]
  have h5 : vecDot x (matVecMul (schurB E) x) ≤ vecDot x (matVecMul S x) := by
    have h := (hD.posSemidef.conjTranspose_mul_mul_same (schurM E - H)).dotProduct_mulVec_nonneg x
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, star_trivial] at h
    rw [hSdef, skewShift, vecDot_eq_dotProduct, vecDot_eq_dotProduct, matVecMul_eq_mulVec,
      matVecMul_eq_mulVec, Matrix.add_mulVec, dotProduct_add, ← hDdef]
    exact le_add_of_nonneg_right h
  have h6 : vecDot x (matVecMul S x) ≤ t * δ := by
    have h := (opNorm_le_iff hps (opNorm_nonneg _)).1 le_rfl (R *ᵥ e)
    have hRe : R *ᵥ (R *ᵥ e) = x := by rw [Matrix.mulVec_mulVec, hRR]
    have hl : vecDot (R *ᵥ e) (matVecMul (R * S * R) (R *ᵥ e)) = vecDot x (matVecMul S x) := by
      simp only [vecDot_eq_dotProduct, matVecMul_eq_mulVec]
      rw [vecDot_mulVec_left, hRT, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        show R * (R * S * R) * R = D * S * D by simp only [← hRR, Matrix.mul_assoc], hx,
        vecDot_mulVec_left, show Dᵀ = D by rw [← hRR, Matrix.transpose_mul, hRT],
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hr : vecNormSq (R *ᵥ e) = δ := by
      rw [vecNormSq, vecDot_eq_dotProduct, vecDot_mulVec_left, hRT, hRe, hx, heD]
    rwa [hl, hr] at h
  have h7 : m * δ ≤ t :=
    le_of_mul_le_mul_right (by rw [mul_assoc, ← sq]; exact h4.trans (h5.trans h6)) hδ
  refine le_trans ?_ h7
  have h8 : 1 + c / m = (m + c) / m := by
    have := hm.ne'
    field_simp
  rw [h8, div_le_iff₀ hm]
  linarith

/-- Theorem `r:1.2`: the statement `LowerBound.Stmt`. -/
theorem proof : LowerBound.Stmt := by
  intro d hd γ hγ hγ' K hK Pi₀ hPi
  have : NeZero d := ⟨by omega⟩
  have hPi0 : (0 : ℝ) < Pi₀ := by linarith
  set h : ℝ := Pi₀⁻¹ with hh
  have h0 : 0 < h := inv_pos.2 hPi0
  have h3 : h ≤ 1 / 3 := by
    rw [hh, one_div]
    exact inv_anti₀ (by norm_num) hPi
  have h1 : h ≤ 1 := by linarith
  set i : Fin d := ⟨0, by omega⟩ with hi
  set k : Fin d := ⟨1, by omega⟩ with hk
  have hik : i ≠ k := by simp [hi, hk, Fin.ext_iff]
  refine ⟨layerCoeff h0 h1 i k, translateCoeff_layerCoeff h0 h1 i k, layerE d Pi₀,
    fun t => Real.exp (t / (K - 1)), fun _ => 0, satisfiesP123_layer hγ hγ' hK h0 h1 i k,
    referenceContrast_layerE hPi0, fun L hL => ?_⟩
  have hL0 : 0 < L := hL.pos
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL0
  set Q : Cube d := centeredCube d L with hQdef
  have hQ : 0 < Q.side := hLr
  set a := layerCoeff h0 h1 i k with ha
  have hmean : meanResponse (Measure.dirac a) Q.toSet = responseMatrix Q.toSet a.field :=
    meanResponse_dirac a _
  have hsymm := isSymmetricBlockMat_responseMatrix a Q hQ
  have hpos := blockPosDef_responseMatrix a Q hQ
  refine ⟨⟨fun α β => integrable_dirac (by simp), hmean ▸ hsymm, hmean ▸ hpos⟩, ?_⟩
  rw [sampleContrast, ← hQdef, hmean]
  set m : ℝ := (1 + h) / 2 with hm_def
  have hm : 0 < m := by rw [hm_def]; linarith
  set c : ℝ := 3 * (m - h) ^ 2 / (64 * h * L) with hc_def
  have hc : 0 ≤ c := by positivity
  have hcontrast : 1 + c / m ≤ blockContrast (responseMatrix Q.toSet a.field) := by
    refine le_blockContrast hsymm hpos k hm hc (fun p q => ?_) ?_
    · rw [blockForm_responseMatrix a Q hQ]
      exact le_responseForm_voltage h0 h1 hik hL0 p q
    · rw [blockForm_responseMatrix a Q hQ]
      exact le_responseForm_current h0 h1 hik hL0
  have hnum : Pi₀ / (128 * L) ≤ c / m := by
    have e : Pi₀ / (128 * L) = 1 / (128 * h * L) := by
      rw [hh]
      field_simp
    have h4 : m ≤ 128 * (3 * (m - h) ^ 2 / 64) := by
      have h5 : 1 / 3 ≤ m - h := by rw [hm_def]; linarith
      have h6 : (1 / 3) ^ 2 ≤ (m - h) ^ 2 := by gcongr
      have h7 : m ≤ 2 / 3 := by rw [hm_def]; linarith
      linarith
    rw [e, le_div_iff₀ hm, hc_def, div_mul_eq_mul_div, one_mul,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h8 := mul_le_mul_of_nonneg_right h4 (show (0 : ℝ) ≤ 64 * h * L by positivity)
    linarith
  linarith

end LowerBound

end HDHC
