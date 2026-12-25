module

public import HDHC.Statements.Three.ComparisonRatios
public import HDHC.Statements.Walk.LimitVoltage
import HDHC.Defs.SanityLinear
import HDHC.Proofs.Three.Compact
import HDHC.Proofs.Three.DeterminantRatio
import HDHC.Proofs.Three.DeterminantRatio.LevelComparison
import HDHC.Proofs.Three.ComparisonRatios.Core

/-!
# The two ratios in the bound of the variance

Target `ComparisonRatios.Stmt`. It uses AC20b (`DeterminantRatio.proof_of`), whose solutions come
from `LimitVoltage.Stmt`.
-/

public section

open Matrix MeasureTheory

namespace HDHC

open ThreeRatio

private theorem chain_isLevel {d n : ℕ} {S : Type*} [MeasurableSpace S] {V : CellEnv d S}
    {κ c : ℝ} : ∀ {N : ℕ} {F G : Level d n S}, IsLevel V c F → IsChainBelow V κ c N F G →
      IsLevel V c G ∧ G.U ≤ F.U
  | 0, F, G, h, hc => by
    cases (hc : G = F)
    exact ⟨h, le_rfl⟩
  | _ + 1, _, _, _, ⟨_, h1, h2, h3⟩ => by
    have h := chain_isLevel h1 h3
    exact ⟨h.1, h.2.trans h2.le⟩

private theorem det_A_pos {d n : ℕ} {S : Type*} [MeasurableSpace S] {V : CellEnv d S} {c : ℝ}
    {F : Level d n S} (h : IsLevel V c F) : 0 < F.A.det := by
  have hM := posDef_M h
  have hA : F.A * F.A = F.M := psdSqrt_mul_self hM.posSemidef
  refine lt_of_le_of_ne (psdSqrt_posSemidef F.M).det_nonneg fun h0 => ?_
  have h1 := hM.det_pos
  rw [← hA, det_mul] at h1
  change 0 = F.A.det at h0
  rw [← h0] at h1
  simp at h1

/-- AC20c from the limit voltage. -/
theorem ComparisonRatios.proof_of (hlim : LimitVoltage.Stmt) : ComparisonRatios.Stmt := by
  intro 𝔟 E₀ β N c E C₁ h2000 hE hβ hc hEE hC₁
  obtain ⟨C', hC', hdet⟩ := DeterminantRatio.proof_of hlim 3 𝔟 N c le_rfl h2000 hc
  refine ⟨C' + 2 * C₁ + 5, by positivity, ?_⟩
  intro n S _ _ V K hn hK hV F G hF hG hU h1 h2 h3 r l t ht1 ht2
  have hx : 2 < 2 * K := by linarith
  have hx0 : 0 < 2 * K := by linarith
  have hh := hβ.half_lt
  have hρ := threeRho_pos' hh
  have hκ := threeKappa_pos hh
  have hu : 1 < F.U := lt_of_lt_of_le (Real.one_lt_rpow (by linarith) (by positivity)) hU
  have hu0 : 0 < F.U := by linarith
  obtain ⟨hGl, hGU⟩ := chain_isLevel hF hG
  have one := hE.one_level β (1 / 2) c E hβ hc hEE n S V K hn hK hV F hF
  have hr0 : 0 < r := lt_of_lt_of_le (Real.rpow_pos_of_pos hu0 _) one.1
  have p1 : 1 < F.U ^ (1 / 2 + threeRho β) := Real.one_lt_rpow hu (by positivity)
  have hl1 : F.U ^ (1 / 2 + threeRho β) ≤ l := Nat.le_ceil _
  have hl2 : l ≤ 2 * F.U ^ (1 / 2 + threeRho β) := by
    have := Nat.ceil_lt_add_one (a := F.U ^ (1 / 2 + threeRho β)) (by positivity)
    change ((⌈F.U ^ (1 / 2 + threeRho β)⌉₊ : ℕ) : ℝ) ≤ _
    linarith
  have hsq : √F.U ≤ l := by
    refine le_trans ?_ hl1
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hu.le (by linarith)
  have hl0 : 0 < l := by linarith
  refine ⟨?_, h2.trans hsq, (Real.sqrt_le_sqrt hGU).trans hsq, ?_, ?_⟩
  · change (2 : ℝ) ≤ ((⌈F.U ^ (1 / 2 + threeRho β)⌉₊ : ℕ) : ℝ)
    exact_mod_cast Nat.lt_ceil.2 (by exact_mod_cast p1)
  · rw [threeGap_eq_mul hh]
    exact ratio_core hx hu.le hGl.one_le (opNorm_M_pos (by norm_num) hGl)
      (opNorm_M_pos (by norm_num) hF) (det_A_pos hF) (det_A_pos hGl) hh hρ hκ (threeRho_lt hh)
      rfl rfl (hdet n S V K hn hK hV F G hF hG) h1 h3 one.1 hl1 hl2 ht1 ht2
  · have hT : 0 < F.U * r ^ 2 := by positivity
    have q1 : √F.U / l ≤ F.U ^ (-threeRho β) := by
      rw [div_le_iff₀ hl0]
      calc √F.U = F.U ^ (-threeRho β) * F.U ^ (1 / 2 + threeRho β) := by
            rw [← Real.rpow_add hu0, Real.sqrt_eq_rpow]; congr 1; ring
        _ ≤ _ := by gcongr
    have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht1
    have q2 : (t / (F.U * r ^ 2)) ^ (3 / 2 : ℝ) ≤
        (2 * K) ^ (3 / 2 : ℝ) * F.U ^ (3 * threeKappa β) := by
      have : t / (F.U * r ^ 2) ≤ 2 * K * F.U ^ (2 * threeKappa β) := by
        rw [div_le_iff₀ hT]
        refine ht2.trans ?_
        have : 0 < F.U * r ^ 2 * F.U ^ (2 * threeKappa β) := by positivity
        nlinarith
      calc (t / (F.U * r ^ 2)) ^ (3 / 2 : ℝ)
          ≤ (2 * K * F.U ^ (2 * threeKappa β)) ^ (3 / 2 : ℝ) := by gcongr
        _ = _ := by
            rw [Real.mul_rpow hx0.le (by positivity), ← Real.rpow_mul hu0.le]; congr 2; ring
    calc √F.U / l * (t / (F.U * r ^ 2)) ^ (3 / 2 : ℝ)
        ≤ F.U ^ (-threeRho β) * ((2 * K) ^ (3 / 2 : ℝ) * F.U ^ (3 * threeKappa β)) := by gcongr
      _ = (2 * K) ^ (3 / 2 : ℝ) * F.U ^ (3 * threeKappa β - threeRho β) := by
          rw [sub_eq_add_neg, Real.rpow_add hu0]; ring
      _ ≤ _ := by gcongr <;> linarith

end HDHC
