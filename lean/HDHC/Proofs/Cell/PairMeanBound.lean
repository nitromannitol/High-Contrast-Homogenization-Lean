module

public import HDHC.Statements.Cell.PairMeanBound
import HDHC.Statements.Cell.CheckTools
import HDHC.Proofs.Foundation.PairingIdentity
import HDHC.Proofs.Foundation.PairMatrixSwap
import HDHC.Bridge.Response
import HDHC.Bridge.Descendants

/-!
# (3.1): the mean of a compatible pair

Target: `HDHC.PairMeanBound.Stmt`. The proof pairs the compatible pair with the minimizer of
(1.1) at the load `𝕁 ∫ X` (pairing identity and `𝓜𝕁𝓜 = 𝕁`).
-/

public section

open MeasureTheory Matrix

namespace HDHC

theorem PairMeanBound.proof : PairMeanBound.Stmt := by
  have hI : PairingIdentity.Stmt := PairingIdentity.proof
  have hS : PairMatrixSwap.Stmt := PairMatrixSwap.proof
  intro d _ γ ρ H Q a hQ hB Q' hQ' X hX
  have hs : 0 < Q'.side := hQ'.side_pos hQ
  have hvol : (volume Q'.toSet).toReal = Q'.side ^ d := by
    rw [Q'.volume_toSet, ENNReal.toReal_pow, ENNReal.toReal_ofReal hs.le]
  have hsd : 0 < Q'.side ^ d := pow_pos hs d
  obtain ⟨u0, hu0⟩ := hX.gradient
  have hX1 : MemLp (fun x => (X x).1) 2 (volume.restrict Q'.toSet) :=
    (memLp_congr_ae hu0).2 (memLp_pi_iff.2 u0.gradMemL2)
  have hXm : MemLp X 2 (volume.restrict Q'.toSet) := memLp_prodMk hX1 hX.flux_memL2
  have hEX : IntegrableOn (fun x => pairEnergy (a.field x) (X x)) Q'.toSet :=
    integrableOn_pairBilin a Q' hs hXm hXm
  set K := ρ * H * Q'.side ^ (-γ) * Q'.side ^ d with hK
  have hell := a.exists_elliptic Q'
  -- `K` bounds the energy of the minimizer of a load
  have hload : ∀ b : BlockVec d, responseForm Q'.toSet a.field b * Q'.side ^ d ≤
      K * (vecNormSq b.1 + vecNormSq b.2) := fun b => by
    have := hB Q' hQ' b
    rw [blockForm_responseMatrix a Q' hs] at this
    calc _ ≤ ρ * H * Q'.side ^ (-γ) * (vecNormSq b.1 + vecNormSq b.2) * Q'.side ^ d :=
          mul_le_mul_of_nonneg_right this hsd.le
      _ = _ := by rw [hK]; ring
  set J := ∫ x in Q'.toSet, X x with hJ
  obtain ⟨u, F, hF, hmin, -, -⟩ := exists_responseMinimizer a Q' hs (swapPair J)
  obtain ⟨-, i1, i2, e1⟩ := hI d Q' hs (swapPair J) u F hF X hX
  refine ⟨i2, hEX, ?_⟩
  set Y : Vec d → BlockVec d := fun x => ((swapPair J).1 + u.grad x, (swapPair J).2 + F x) with hY
  have hYm : MemLp Y 2 (volume.restrict Q'.toSet) :=
    memLp_prodMk (memLp_const_add Q'.volume_ne_top (memLp_pi_iff.2 u.gradMemL2) _)
      (memLp_const_add Q'.volume_ne_top hF.memL2 _)
  have hEY : IntegrableOn (fun x => pairEnergy (a.field x) (Y x)) Q'.toSet :=
    integrableOn_pairBilin a Q' hs hYm hYm
  set n := vecNormSq J.1 + vecNormSq J.2 with hn
  have hYE : ∫ x in Q'.toSet, pairEnergy (a.field x) (Y x) ≤ K * n := by
    have h1 := hload (swapPair J)
    rw [← hmin, volumeAverage, hvol] at h1
    have h2 : (Q'.side ^ d)⁻¹ * (∫ x in Q'.toSet, pairEnergy (a.field x) (Y x)) * Q'.side ^ d =
        ∫ x in Q'.toSet, pairEnergy (a.field x) (Y x) := by field_simp
    rw [h2] at h1
    refine h1.trans (le_of_eq ?_)
    simp only [hn, swapPair]; ring
  have hpair : ∫ x in Q'.toSet, blockVecDot (Y x) (swapPair (X x)) = n := by
    rw [e1]; simp only [hn, blockVecDot, swapPair, vecNormSq]; ring
  obtain ⟨lam, Lam, hell⟩ := hell
  have hpos : ∀ᵐ x ∂volume.restrict Q'.toSet, ∀ ξ : Vec d, ξ ≠ 0 →
      0 < vecDot ξ (matVecMul (a.field x) ξ) := by
    have := hell
    filter_upwards [this.2.2] with x hx ξ hξ
    have h1 : 0 < vecNormSq ξ := lt_of_le_of_ne (vecNormSq_nonneg _)
      (fun h => hξ (vecNormSq_eq_zero.1 h.symm))
    exact lt_of_lt_of_le (mul_pos hx.1 h1) (hx.2.2.1 ξ)
  have hnn : ∀ᵐ x ∂volume.restrict Q'.toSet, 0 ≤ pairEnergy (a.field x) (X x) ∧
      0 ≤ pairEnergy (a.field x) (Y x) := by
    filter_upwards [hell.2.2] with x hx
    exact ⟨pairEnergy_nonneg hx _, pairEnergy_nonneg hx _⟩
  have hEX0 : 0 ≤ ∫ x in Q'.toSet, pairEnergy (a.field x) (X x) :=
    integral_nonneg_of_ae (hnn.mono fun _ h => h.1)
  -- `K > 0`
  have hKpos : 0 < K := by
    set e : BlockVec d := (Pi.single 0 1, 0) with he
    have h1 := blockPosDef_responseMatrix a Q' hs e (by
      intro h; have := congrFun (congrArg Prod.fst h) 0; simp [he] at this)
    rw [blockForm_responseMatrix a Q' hs] at h1
    have h2 := (mul_pos h1 hsd).trans_le (hload e)
    have h3 : vecNormSq e.1 + vecNormSq e.2 = 1 := by
      simp [he, vecNormSq, vecDot, Pi.single_apply]
    rwa [h3, mul_one] at h2
  have hAM : ∀ᵐ x ∂volume.restrict Q'.toSet, 2 * blockVecDot (Y x) (swapPair (X x)) ≤
      K⁻¹ * pairEnergy (a.field x) (Y x) + K * pairEnergy (a.field x) (X x) := by
    filter_upwards [hpos, hnn] with x hx hx2
    obtain ⟨-, -, -, -, -, h6⟩ := hS d (a.field x) hx (Y x) (X x)
    set p := pairEnergy (a.field x) (Y x)
    set q := pairEnergy (a.field x) (X x)
    have h7 : (2 * blockVecDot (Y x) (swapPair (X x))) ^ 2 ≤ (K⁻¹ * p + K * q) ^ 2 := by
      have : (K⁻¹ * p + K * q) ^ 2 = (K⁻¹ * p - K * q) ^ 2 + 4 * (p * q) := by
        field_simp; ring
      nlinarith [sq_nonneg (K⁻¹ * p - K * q)]
    exact abs_le_of_sq_le_sq' h7 (add_nonneg (mul_nonneg (inv_nonneg.2 hKpos.le) hx2.2)
      (mul_nonneg hKpos.le hx2.1)) |>.2
  have hint := integral_mono_ae (i1.const_mul 2) ((hEY.const_mul K⁻¹).add (hEX.const_mul K)) hAM
  rw [integral_const_mul] at hint
  have e2 : ∫ x in Q'.toSet, ((fun x => K⁻¹ * pairEnergy (a.field x) (Y x)) +
      fun x => K * pairEnergy (a.field x) (X x)) x =
      K⁻¹ * (∫ x in Q'.toSet, pairEnergy (a.field x) (Y x)) +
        K * ∫ x in Q'.toSet, pairEnergy (a.field x) (X x) := by
    rw [← integral_const_mul, ← integral_const_mul]
    exact integral_add (hEY.const_mul K⁻¹) (hEX.const_mul K)
  have hint' : 2 * n ≤ K⁻¹ * (∫ x in Q'.toSet, pairEnergy (a.field x) (Y x)) +
        K * ∫ x in Q'.toSet, pairEnergy (a.field x) (X x) := by
    rw [← e2, ← hpair]; exact hint
  have h8 : K⁻¹ * (∫ x in Q'.toSet, pairEnergy (a.field x) (Y x)) ≤ n := by
    rw [inv_mul_le_iff₀ hKpos]; exact hYE
  linarith

end HDHC
