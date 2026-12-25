module

public import HDHC.Proofs.CellFour.CellNetworks
public import HDHC.Statements.CellFour.LevelsBelow
public import HDHC.Statements.Network.LevelNetworks

/-!
# The further vertices of a level tree
-/

@[expose] public section

open MeasureTheory

namespace HDHC

theorem LevelsBelow_of (hlev : LevelNetworks.Stmt) : LevelsBelow.Stmt := by
  intro d hd C hC
  obtain ⟨c, hc, hlev⟩ := hlev d hd
  have hC0 : 0 < C := by linarith
  -- `c_k (2^i)^{c_k} ≤ c_k (2 C H^C)^{c_k}`
  refine ⟨fun k => c k * (2 * C) ^ c k + C * c k, fun k => ?_,
    fun n U₀ hU₀ H Λ G hH hΛ hH1 hG => ?_⟩
  · have h1 : 1 ≤ C * c k := one_le_mul_of_one_le_of_one_le hC (hc k)
    have h2 : 0 ≤ c k * (2 * C) ^ c k :=
      mul_nonneg (by linarith [hc k]) (Real.rpow_nonneg (by linarith) _)
    linarith
  obtain ⟨net, h1, h2, h3⟩ := hlev n U₀ hU₀
  let i : CoeffSpace d → ℕ := fun a => ⌈Real.logb 2 (C * H a ^ C)⌉₊
  have hpos : ∀ a, 1 ≤ C * H a ^ C := fun a =>
    one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow (hH1 a) hC0.le)
  have hi1 : ∀ a, C * H a ^ C ≤ 2 ^ i a := fun a => by
    have h := Nat.le_ceil (Real.logb 2 (C * H a ^ C))
    rw [Real.logb_le_iff_le_rpow one_lt_two (by linarith [hpos a]), Real.rpow_natCast] at h
    exact h
  have hi2 : ∀ a, (2 : ℝ) ^ i a ≤ 2 * C * H a ^ C := fun a => by
    have h := (Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_two (hpos a))).le
    have h' : (2 : ℝ) ^ (i a : ℝ) ≤ 2 ^ (Real.logb 2 (C * H a ^ C) + 1) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two h
    rw [Real.rpow_natCast, Real.rpow_add two_pos, Real.rpow_one,
      Real.rpow_logb two_pos (by norm_num) (by linarith [hpos a])] at h'
    linarith
  have him : Measurable[coeffSigma d (unitCell (0 : Fin d → ℤ)).toSet] i :=
    Nat.measurable_ceil.comp
      ((Real.measurable_log.div_const (Real.log 2)).comp ((hH.pow_const C).const_mul C))
  refine ⟨fun p a => net p (i a) (Λ a), funext fun a => h2 _ _,
    fun p => measurable_apply_index (fun e => (h1 p e).comp hΛ) him, fun a ha p hp => ?_⟩
  have hcl : InClass (√U₀) (2 ^ i a) (Λ a) :=
    (hG a ha).mono (Real.sqrt_pos.2 (by linarith)) (by linarith [hpos a]) (hi1 a)
  obtain ⟨h4, -, h5⟩ := h3 (i a) (Λ a) hcl p hp
  have hlevel : 1 ≤ pathLevel U₀ p := by
    cases p with
    | nil => exact hU₀
    | cons U p => exact hp.1
  have hk := hc p.length
  refine ⟨h4.mono (Real.sqrt_pos.2 (by linarith)) (by positivity) ?_, fun U hU hUp => ?_⟩
  · set k := c p.length
    have hHa := hH1 a
    have e1 : ((2 : ℝ) ^ i a) ^ k ≤ (2 * C) ^ k * H a ^ (C * k) := by
      refine (Real.rpow_le_rpow (by positivity) (hi2 a) (by linarith)).trans (le_of_eq ?_)
      rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg (by linarith) _),
        ← Real.rpow_mul (by linarith)]
    have e2 : H a ^ (C * k) ≤ H a ^ (k * (2 * C) ^ k + C * k) :=
      Real.rpow_le_rpow_of_exponent_le hHa
        (le_add_of_nonneg_left (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)))
    have e3 : 0 ≤ k * (2 * C) ^ k := mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
    calc k * ((2 : ℝ) ^ i a) ^ k ≤ k * ((2 * C) ^ k * H a ^ (C * k)) :=
          mul_le_mul_of_nonneg_left e1 (by linarith)
      _ = k * (2 * C) ^ k * H a ^ (C * k) := by ring
      _ ≤ (k * (2 * C) ^ k + C * k) * H a ^ (k * (2 * C) ^ k + C * k) :=
          mul_le_mul (le_add_of_nonneg_right (by positivity)) e2
            (Real.rpow_nonneg (by linarith) _) (by positivity)
  · obtain ⟨g1, g2, g3⟩ := h5 U hU hUp
    have hU0 : 0 < √U := Real.sqrt_pos.2 (by linarith)
    have hp0 : 0 < √(pathLevel U₀ p) := Real.sqrt_pos.2 (by linarith)
    have nW : IsNetwork (net p (i a) (Λ a)) := h4.isNetwork hp0
    have nU : IsNetwork (net (U :: p) (i a) (Λ a)) :=
      (h3 (i a) (Λ a) hcl (U :: p) ⟨hU, hUp, hp⟩).1.isNetwork hU0
    refine ⟨fun f => ⟨(g1 f).1.trans ?_, (g1 f).2.trans ?_⟩, fun z f => (g2 z f).trans ?_, g3⟩
    · have := nW.energy_nonneg f
      gcongr
      norm_num
    · have := nU.energy_nonneg f
      gcongr
      norm_num
    · gcongr
      norm_num

end HDHC
