module

public import HDHC.Statements.Compact.PotentialMoments
public import HDHC.Statements.Compact.FieldBounds
public import HDHC.Proofs.Compact.PotentialMoments.Fields
public import HDHC.Proofs.Compact.PotentialMoments.Majorant

/-!
# `PotentialMoments.Stmt`: higher moments of the potential terms

Last assertion. Inputs: `FieldBounds`, `FieldRegularity` and `KernelDerivative`.

The order `p₁` is that of `FieldBounds`. All matrices are at most powers of `2KU`, so the four
quantities at a point `y` are bounded, in every sample, by a polynomial in these powers times one
random variable: the sum, over polynomially many cells around `y`, of the essential suprema of
`|F|²` and of the suprema of the derivatives of the `J_z`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

/-- The polynomial moment bound of C21, from the bounds, the regularity and the derivatives of
means of the two fields. -/
theorem PotentialMoments.proof_of (hFB : FieldBounds.Stmt) (hFR : FieldRegularity.Stmt)
    (hKD : KernelDerivative.Stmt) : PotentialMoments.Stmt := by
  intro d 𝔟 s c a C₀ δ₁ M cw hd hc ha hδ
  obtain ⟨p₁, hp₁, hMv⟩ := PotentialMoments.exists_majorant hFB hFR d 𝔟 s c a C₀ δ₁ M cw hd hc
    ha hδ
  refine ⟨p₁, hp₁, fun ρ χ hρ hχ k M₁ hM₁ => ?_⟩
  obtain ⟨B, CF, hB, hCF, hmaj⟩ := hMv ρ hρ k
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  set A : ℝ := PotentialMoments.boundConst χ k with hA
  have hA0 : 0 < A := by
    have h1 : (0 : ℝ) < d := by exact_mod_cast hd1
    have h2 := PotentialMoments.kernelSum_nonneg χ k
    have h3 : (0 : ℝ) < PotentialMoments.kernelSum χ k + (d : ℝ) ^ k + 1 := by positivity
    rw [hA, PotentialMoments.boundConst]
    positivity
  set e : ℕ := 4 * k + 4 with he
  refine ⟨(⌈A * B⌉₊ : ℝ) + M₁ * (e + d) + CF, by positivity, ?_⟩
  intro n S _ _ V K hn hK F m κ₀ T₀ hmass hT₀ hTM hdec b u₁ u₂ hb hmin o L' K' Λ hL _ hK0
    hKΛ j y ν hν
  -- the size of the matrices
  have hU : 1 ≤ F.U := hmass.level.one_le
  have h2KU : (2 : ℝ) ≤ 2 * K * F.U := by
    have h1 : (1 : ℝ) ≤ K * F.U := one_le_mul_of_one_le_of_one_le hK.le hU
    linarith
  have h1KU : (1 : ℝ) ≤ 2 * K * F.U := le_trans (by norm_num) h2KU
  have h0KU : (0 : ℝ) < 2 * K * F.U := zero_lt_one.trans_le h1KU
  set P : ℝ := (2 * K * F.U) ^ M₁ with hPdef
  have hP : 1 ≤ P := Real.one_le_rpow h1KU hM₁
  have hPpos : 0 < P := zero_lt_one.trans_le hP
  have hL'mem := hL L' (Finset.mem_insert_self _ _)
  have hL'P : opNorm L' ≤ P :=
    (le_add_of_nonneg_right (PotentialMoments.opNorm_nonneg _)).trans hL'mem.2
  have hL'i : opNorm L'⁻¹ ≤ P :=
    (le_add_of_nonneg_left (PotentialMoments.opNorm_nonneg _)).trans hL'mem.2
  have ho : ∀ L, o = some L → L.PosDef ∧ opNorm L ≤ P ∧ opNorm L⁻¹ ≤ P := by
    intro L hLo
    have h := hL L (Finset.mem_insert_of_mem (by simp [hLo]))
    exact ⟨h.1, (le_add_of_nonneg_right (PotentialMoments.opNorm_nonneg _)).trans h.2,
      (le_add_of_nonneg_left (PotentialMoments.opNorm_nonneg _)).trans h.2⟩
  have hK'P : opNorm K' ≤ P :=
    (le_add_of_nonneg_right (PotentialMoments.opNorm_nonneg _)).trans hKΛ
  have hΛ : opNorm Λ ≤ P :=
    (le_add_of_nonneg_left (PotentialMoments.opNorm_nonneg _)).trans hKΛ
  obtain ⟨Mv, hMq, hFM, hJM⟩ :=
    hmaj n S V K hn hK F m κ₀ T₀ hmass hT₀ hTM hdec b u₁ u₂ hb hmin y P hP
  have hreg := hFR d n ρ hd1 hρ
  have hq0 : 0 ≤ p₁ / 2 := by linarith
  have hAP : 0 < A * P ^ e := mul_pos hA0 (pow_pos hPpos _)
  -- it is enough to bound a quantity by `A P ^ e` times the random variable
  have close : ∀ X : Sample d S → ℝ,
      (∀ x (β : ℝ), 0 ≤ β →
        (∀ᵐ z : Vec d, PotentialMoments.Near (2 * P) y z → ‖minGrad b u₁ u₂ x z‖ ≤ β) →
        (∀ (m' : ℕ), m' = 0 ∨ m' = k → ∀ (l : Fin m' → Fin d) (z : Vec d),
          PotentialMoments.Near (2 * P) y z →
          ‖coordDeriv 1 l (minFlux F ρ b u₁ u₂ x) z‖ ≤ β) →
        X x ≤ A * P ^ e * β ^ 2) →
      lqNorm (p₁ / 2) (fun x => ENNReal.ofReal (X x)) V.law ≤
        ENNReal.ofReal ((2 * K * F.U) ^ ((⌈A * B⌉₊ : ℝ) + M₁ * (e + d) + CF)) := by
    intro X hX
    have hpt : ∀ x, ENNReal.ofReal (X x) ≤ ENNReal.ofReal (A * P ^ e) * Mv x := by
      intro x
      by_cases htop : Mv x = ⊤
      · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hAP).ne']
        exact le_top
      set β : ℝ := √(Mv x).toReal with hβ
      have hβ2 : β ^ 2 = (Mv x).toReal := Real.sq_sqrt ENNReal.toReal_nonneg
      have hle : ∀ v : Vec d, ENNReal.ofReal (vecNormSq v) ≤ Mv x → ‖v‖ ≤ β := by
        intro v hv
        exact (PotentialMoments.norm_le_sqrt_vecNormSq v).trans
          (Real.sqrt_le_sqrt ((ENNReal.ofReal_le_iff_le_toReal htop).1 hv))
      have h := hX x β (Real.sqrt_nonneg _)
        ((hFM x).mono fun z hz hn => hle _ (hz hn))
        fun m' hm' l z hn => hle _ (hJM x m' hm' l z hn)
      refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
      rw [hβ2, ENNReal.ofReal_mul hAP.le, ENNReal.ofReal_toReal htop]
    refine (lqNorm_mono hq0 hpt).trans ?_
    rw [lqNorm_const_mul (by linarith) ENNReal.ofReal_ne_top]
    refine (mul_le_mul' le_rfl hMq).trans ?_
    rw [← ENNReal.ofReal_mul hAP.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hAB : A * B ≤ (2 * K * F.U) ^ (⌈A * B⌉₊ : ℝ) := by
      rw [Real.rpow_natCast]
      refine (Nat.le_ceil (A * B)).trans (le_trans ?_ (pow_le_pow_left₀ (by norm_num) h2KU _))
      exact_mod_cast (Nat.lt_two_pow_self (n := ⌈A * B⌉₊)).le
    have hPpow : P ^ e * P ^ d = (2 * K * F.U) ^ (M₁ * (e + d)) := by
      rw [← pow_add, hPdef, ← Real.rpow_natCast, ← Real.rpow_mul h0KU.le, Nat.cast_add]
    have e1 : A * P ^ e * (B * P ^ d * (2 * K * F.U) ^ CF) =
        A * B * (P ^ e * P ^ d) * (2 * K * F.U) ^ CF := by ring
    rw [e1, hPpow, Real.rpow_add h0KU, Real.rpow_add h0KU]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAB
      (Real.rpow_nonneg h0KU.le _)) (Real.rpow_nonneg h0KU.le _)
  -- the four quantities
  have four := fun x β (hβ : (0 : ℝ) ≤ β) hF hJb =>
    PotentialMoments.four_bounds hKD hd1 hχ o hL'mem.1 hP hL'P hL'i hK'P hΛ ho hK0 j hν
      (Fs := minGrad b u₁ u₂ x) (J := minFlux F ρ b u₁ u₂ x) (y := y)
      (hreg.1 b.1 (u₁ x + u₂ x)).1 rfl (hreg.1 b.1 (u₁ x + u₂ x)).2
      (hreg.2 b.2 (pairCurrent F (u₁ x) (u₂ x) x)).1 hβ hF hJb
  intro bound
  exact ⟨close _ fun x β hβ hF hJb => (four x β hβ hF hJb).1,
    close _ fun x β hβ hF hJb => (four x β hβ hF hJb).2.1,
    fun hok => close _ fun x β hβ hF hJb => (four x β hβ hF hJb).2.2.1 hok,
    close _ fun x β hβ hF hJb => (four x β hβ hF hJb).2.2.2⟩

end HDHC
