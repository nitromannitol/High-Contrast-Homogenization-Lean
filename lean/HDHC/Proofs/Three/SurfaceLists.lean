module

public import HDHC.Defs.Three.Trial
public import HDHC.Proofs.Exterior.LargeLevels

/-!
# Lists of levels and cutoffs for the surface estimate in three dimensions

The list `1 = Z_0, …, Z_N = U` of a level exists, and the ramps with a ratio of the widths at most
three give strips in the sense of `IsWideStrip`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

/-- The list of levels of a level exists, with the class constant `c_N`. -/
theorem exists_isLevelList {d : ℕ} {𝔟 : CompactBase} {cN : ℝ → ℕ → ℝ} (hcN : IsChainConst d 𝔟 cN)
    {c : ℝ} (hc : 1 ≤ c) {N : ℕ} (hN : 1 ≤ N) {n : ℕ} {S : Type} [MeasurableSpace S]
    [StandardBorelSpace S] {V : CellEnv d S} {K : ℝ} (hn : 1 ≤ n) (hK : 1 < K)
    (hV : IsCellEnv 𝔟 K V) {F : Level d n S} (hF : IsLevel V c F) :
    ∃ G : ℕ → Level d n S, IsLevelList 𝔟 V (cN c N) N F G := by
  have hU := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨G, hG0, hG, hred⟩ := hcN.chain c N hc n S V K hn hK hV F hF
    (fun j => F.U ^ max (1 - (j : ℝ) / N) 0) (by simp)
    (fun i j hij => by
      refine Real.rpow_le_rpow_of_exponent_le hU (max_le_max ?_ le_rfl)
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      gcongr)
    (fun j => Real.one_le_rpow hU (le_max_right _ _))
  have hGU : ∀ i ≤ N, (G (N - i)).U = F.U ^ ((i : ℝ) / N) := by
    intro i hi
    rw [(hG (N - i) (by omega)).1, Nat.cast_sub hi]
    congr 1
    rw [show (1 : ℝ) - ((N : ℝ) - i) / N = i / N by field_simp; ring,
      max_eq_left (by positivity)]
  refine ⟨fun i => G (N - i), fun i _ => (hG _ (by omega)).2, ?_, fun i hi => ⟨?_, ?_⟩, ?_⟩
  · rw [hGU 0 (Nat.zero_le _)]
    simp
  · have := hred (N - (i + 1)) (by omega)
    rwa [show N - (i + 1) + 1 = N - i by omega] at this
  · rw [hGU i hi.le, hGU (i + 1) hi, ← Real.rpow_add hU0]
    refine Real.rpow_le_rpow_of_exponent_le hU (le_of_eq ?_)
    push_cast
    ring
  · simpa using hG0

section Strips

variable {d : ℕ} {z₀ : Fin d → ℤ} {L : ℕ} {a a' : ℝ} {M : ℕ → ℝ} {r r' : Vec d → ℝ}

theorem IsStrip.isWideStrip {ξ : Vec d → ℝ} (h : IsStrip z₀ L a M ξ) (ha : 0 ≤ a) :
    IsWideStrip z₀ L a M ξ where
  contDiff := h.contDiff
  eq_zero y hy := h.eq_zero y (innerBox_anti (by linarith) hy)
  grad_eq_zero := h.grad_eq_zero
  deriv_le := h.deriv_le

theorem IsRamp.isWideStrip_sub (hr : IsRamp z₀ L a M r) (hr' : IsRamp z₀ L a' M r') (ha : 0 ≤ a)
    (h1 : a ≤ a') (h2 : a' ≤ 3 * a) :
    IsWideStrip z₀ L a (fun k => 2 * |M k| + 1) fun y => r y - r' y where
  contDiff := hr.contDiff.sub hr'.contDiff
  eq_zero y hy := by
    rw [hr.eq_one y (innerBox_anti (by linarith) hy), hr'.eq_one y (innerBox_anti (by linarith) hy),
      sub_self]
  grad_eq_zero := vecGrad_eq_zero_of_const (isClosed_innerBox a) (c := 0) fun y hy => by
    rw [hr.eq_zero y hy, hr'.eq_zero y fun h => hy (innerBox_anti h1 h), sub_self]
  deriv_le k j y := by
    rw [coordDeriv_sub j hr.contDiff hr'.contDiff]
    have e1 := hr.deriv_le a ha le_rfl k j y
    have e2 := hr'.deriv_le a ha h1 k j y
    have := abs_sub (coordDeriv (a • 1) j r y) (coordDeriv (a • 1) j r' y)
    linarith [le_abs_self (M k)]

/-- The cutoffs of X5 for ramps whose widths grow at most by the factor three. -/
theorem wideCutoffs_facts {w : ℕ → ℝ} {Mr : ℕ → ℝ} {r : ℕ → Vec d → ℝ}
    (hr : ∀ i, IsRamp z₀ L (w i) Mr (r i)) (hw0 : ∀ i, 1 ≤ w i)
    (hwmono : ∀ i, w i ≤ w (i + 1)) (hw3 : ∀ i, w (i + 1) ≤ 3 * w i) (k : ℕ) :
    (∀ i : Fin (k + 1), IsWideStrip z₀ L (w i) (fun k => 2 * |Mr k| + 1)
      (fun y => cutoffs r k i y - if i = Fin.last k then 1 else 0)) ∧
    (∀ i, ContDiff ℝ ∞ (cutoffs r k i)) ∧
    (∀ i : Fin (k + 1), ∀ y ∉ innerBox z₀ L (w i), cutoffs r k i y = 0) ∧
    ∀ y, ∑ i, cutoffs r k i y = r 0 y := by
  have hik : ∀ i : Fin (k + 1), (i : ℕ) = k ↔ i = Fin.last k := fun i => by
    rw [Fin.ext_iff, Fin.val_last]
  refine ⟨fun i => ?_, fun i => ?_, fun i y hy => ?_, fun y => ?_⟩
  · by_cases h : (i : ℕ) = k
    · have e : (fun y => cutoffs r k i y - if i = Fin.last k then 1 else 0) =
          fun y => r i y - 1 := by
        funext y
        simp only [cutoffs, (hik i).1 h, ite_true, Fin.val_last]
      rw [e]
      exact ((hr i).isStrip_sub_one (by linarith [hw0 i])).isWideStrip (by linarith [hw0 i])
    · have e : (fun y => cutoffs r k i y - if i = Fin.last k then 1 else 0) =
          fun y => r i y - r (i + 1) y := by
        funext y
        simp only [cutoffs, h, mt (hik i).2 h, ite_false, sub_zero]
      rw [e]
      exact (hr i).isWideStrip_sub (hr (i + 1)) (by linarith [hw0 i]) (hwmono i) (hw3 i)
  · by_cases h : (i : ℕ) = k
    · have e : cutoffs r k i = r i := by funext y; simp only [cutoffs, h, ite_true]
      rw [e]
      exact (hr _).contDiff
    · have e : cutoffs r k i = fun y => r i y - r (i + 1) y := by
        funext y; simp only [cutoffs, h, ite_false]
      rw [e]
      exact (hr _).contDiff.sub (hr _).contDiff
  · simp only [cutoffs]
    rw [(hr i).eq_zero y hy, (hr (i + 1)).eq_zero y fun h => hy (innerBox_anti (hwmono i) h)]
    simp
  · rw [Fin.sum_univ_castSucc]
    have e1 : cutoffs r k (Fin.last k) y = r k y := by simp [cutoffs]
    have e2 : ∀ i : Fin k, cutoffs r k i.castSucc y = r i y - r (i + 1) y := fun i => by
      simp [cutoffs, i.isLt.ne]
    rw [e1, Finset.sum_congr rfl fun i _ => e2 i,
      Fin.sum_univ_eq_sum_range (fun i => r i y - r (i + 1) y), Finset.sum_range_sub']
    ring

end Strips

/-- `(2U)^{1+ε/3} ≤ 3 U^{1+ε/3}` for `ε ≤ 1`. -/
theorem two_mul_rpow_le {U x : ℝ} (hU : 0 ≤ U) (hx : x ≤ 3 / 2) : (2 * U) ^ x ≤ 3 * U ^ x := by
  rw [Real.mul_rpow (by norm_num) hU]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hU _)
  have h1 : (2 : ℝ) ^ x ≤ 2 ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hx
  have h2 : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h3 : (0 : ℝ) ≤ 2 ^ (3 / 2 : ℝ) := by positivity
  nlinarith

end HDHC
