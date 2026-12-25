module

public import HDHC.Statements.Compact.CompactDescent
public import HDHC.Statements.Three.CompactThree
public import HDHC.Statements.Three.GainThree
public import HDHC.Statements.ThreeStart.StartCompact
public import Mathlib.Analysis.PSeries

/-!
# The induction in three dimensions

The closed proposition for all `β ∈ (1/2, 4]` from the start T3.4, the gain AC20e and the common
induction C23.
-/

@[expose] public section

open Filter

namespace HDHC

theorem threeKappa_eq (β : ℝ) : threeKappa β = (β - 1 / 2) ^ 2 / β / 2560 := by
  rw [threeKappa, threeRho, threeGap]; ring

theorem threeKappa_pos {β : ℝ} (hβ : 1 / 2 < β) : 0 < threeKappa β := by
  have h1 : 0 < β - 1 / 2 := by linarith
  have h2 : 0 < β := by linarith
  rw [threeKappa_eq]; positivity

theorem threeKappa_mono {β₀ β : ℝ} (hβ₀ : 1 / 2 < β₀) (h : β₀ ≤ β) :
    threeKappa β₀ ≤ threeKappa β := by
  have h0 : 0 < β₀ := by linarith
  have h1 : 0 < β := by linarith
  rw [threeKappa_eq, threeKappa_eq]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  rw [div_le_div_iff₀ h0 h1]
  nlinarith [mul_nonneg (sub_nonneg.2 h) (by nlinarith : 0 ≤ β * β₀ - 1 / 4)]

/-- The sums of the steps `a / (m₀ + 14)`, with `m₀ = 2 + 6 j`, are unbounded. -/
theorem exists_sum_steps_ge {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ∃ k : ℕ, x ≤ ∑ j ∈ Finset.range k, a / ((2 + j * (3 + 3) : ℕ) + 14) := by
  have h := Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨k, hk⟩ := (h.eventually_ge_atTop (16 * x / a)).exists
  refine ⟨k, ?_⟩
  have h1 : a / 16 * (16 * x / a) ≤
      a / 16 * ∑ i ∈ Finset.range k, (1 : ℝ) / (i + 1) := by gcongr
  have h2 : a / 16 * (16 * x / a) = x := by field_simp
  rw [h2, Finset.mul_sum] at h1
  refine h1.trans (Finset.sum_le_sum fun j _ => ?_)
  rw [div_mul_div_comm, mul_one]
  push_cast
  gcongr
  nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

/-- AC15: the start, the gain and the common induction give the closed proposition. -/
theorem CompactThree_of (hstart : StartCompact.Stmt) (hgain : GainThree.Stmt)
    (hdesc : CompactDescent.Stmt) : CompactThree.Stmt := by
  intro β₀ h0 h4
  have hκ := threeKappa_pos h0
  have ha : 0 < (2 * β₀ - 1) * threeKappa β₀ / 10 ^ 7 := by
    have : 0 < 2 * β₀ - 1 := by linarith
    positivity
  obtain ⟨k, hk⟩ := exists_sum_steps_ge ha (4 - β₀)
  refine ⟨2 + k * (3 + 3), by omega, fun 𝔟 E₀ hb hE => ?_⟩
  refine hdesc 3 𝔟 E₀ β₀ 4 (1 / 2) 2 k
    (fun m => (2 * β₀ - 1) * threeKappa β₀ / 10 ^ 7 / (m + 14)) le_rfl hb hE
    ⟨h0, h4, by norm_num, le_rfl⟩ ⟨by norm_num, le_rfl, by norm_num, le_rfl⟩ h4 le_rfl
    (fun m => by positivity) ?_ hk (hstart 𝔟 E₀ hE)
  intro β m hβ hβ4 hm hC
  have hβ' : 1 / 2 < β := h0.trans hβ
  have hκβ := threeKappa_pos hβ'
  have hmono := threeKappa_mono h0 hβ.le
  have hη : 0 < threeEta β m := by rw [threeEta]; positivity
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hle : threeEta β m ≤ threeKappa β / 10 ^ 6 := by
    rw [threeEta]
    gcongr
    nlinarith
  have hκle : β * threeKappa β ≤ β - 1 / 2 := by
    have : β * threeKappa β = (β - 1 / 2) ^ 2 / 2560 := by
      have : β ≠ 0 := by linarith
      rw [threeKappa_eq]; field_simp
    rw [this]; nlinarith
  have hκ1 : threeKappa β < 1 := by nlinarith
  refine ⟨threeEta β m, threeKappa β / 10, hη, by linarith, ?_, ?_, by linarith,
    hgain 𝔟 E₀ β _ m hb hE ⟨hβ', hβ4, by norm_num, le_rfl⟩ hm hC hη le_rfl⟩
  · have h1 : (2 * β₀ - 1) * threeKappa β₀ ≤ (2 * β - 1) * threeKappa β := by
      exact mul_le_mul (by linarith) hmono hκ.le (by linarith)
    have h2 : 0 < (2 * β - 1) * threeEta β m := by
      have : 0 < 2 * β - 1 := by linarith
      positivity
    calc 6 * ((2 * β₀ - 1) * threeKappa β₀ / 10 ^ 7 / (m + 14))
        ≤ 6 * ((2 * β - 1) * threeKappa β / 10 ^ 7 / (m + 14)) := by gcongr
      _ = 6 / 100 * ((2 * β - 1) * threeEta β m) := by rw [threeEta]; field_simp; norm_num
      _ < (2 * β - 1) * threeEta β m := by linarith
  · have : β * threeEta β m ≤ β * threeKappa β := by
      have : threeEta β m ≤ threeKappa β := by linarith
      have : 0 ≤ β := by linarith
      gcongr
    linarith

end HDHC
