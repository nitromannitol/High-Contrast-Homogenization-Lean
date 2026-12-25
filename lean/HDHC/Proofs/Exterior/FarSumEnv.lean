module

public import HDHC.Proofs.Exterior.FarSumArith
public import HDHC.Proofs.Exterior.FarSumPoint

/-!
# The common facts for the far sums

The time of a thin setting, the constants of its network, and the norm of a box sum of powers of
the weights.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.ExtE.FarSum

variable {n : ℕ} {S : Type} [MeasurableSpace S] [StandardBorelSpace S] {q : ThinConst}
  {D : ThinData n S}

omit [StandardBorelSpace S] in
/-- The level and the time of a thin setting are at least one, and the time is at most twice the
cube of the level. -/
theorem thin_time (h : IsThinSetting q D) : 1 ≤ D.F.U ∧ 1 ≤ D.t ∧ D.t ≤ 2 * D.F.U ^ 3 := by
  have hU : 1 ≤ D.F.U := h.level.massLevel.level.one_le
  refine ⟨hU, (Real.one_le_rpow hU (by norm_num [Exterior.alp])).trans h.le_time,
    h.time_le.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)⟩
  rw [← Real.rpow_natCast D.F.U 3]
  exact Real.rpow_le_rpow_of_exponent_le hU (by norm_num [Exterior.alp])

omit [StandardBorelSpace S] in
/-- Almost surely the maps form a network field and the masses are speed masses, both with the
constant `c₁`. -/
theorem ae_network_speed (h : IsThinSetting q D) {c₁ : ℝ} (hcs : q.s.c ≤ c₁) (hc₁0 : 0 ≤ c₁) :
    ∀ᵐ x ∂D.V.law,
      IsNetworkField D.F.U c₁ D.κ₀ (D.env.field x) (fun z => D.V.weight (x z)) ∧
        IsSpeedMass c₁ q.s.k (D.env.field x) (fun z => D.V.weight (x z)) (D.m x) := by
  have henv : D.env.IsEnvironment q.s D.K D.F.U :=
    CompactK12.isEnvironment_side h.level.massLevel D.side
  obtain ⟨hrate, hmass, hweight⟩ : D.env.rateBound = D.κ₀ ∧ D.env.mass = D.m ∧
      D.env.weight = D.V.weight := by
    unfold ThinData.env
    cases D.side <;> exact ⟨rfl, rfl, rfl⟩
  have hlaw : D.env.law = D.V.law := by
    unfold ThinData.env
    exact CompactK12.sideEnv_law D.side
  have hae : ∀ᵐ x ∂D.V.law,
      IsNetworkField D.F.U c₁ D.κ₀ (D.env.field x) (fun z => D.V.weight (x z)) ∧
        IsSpeedMass c₁ q.s.k (D.env.field x) (fun z => D.V.weight (x z)) (D.m x) := by
    have h1 := henv.isNetworkField
    have h2 := henv.isSpeedMass
    rw [hlaw] at h1 h2
    filter_upwards [h1, h2] with x hxn hxs
    have hwt : D.env.weights x = fun z => D.V.weight (x z) := by
      change (fun z => D.env.weight (x z)) = _
      rw [hweight]
    rw [hwt, hrate] at hxn
    rw [hwt, hmass] at hxs
    exact ⟨W8.isNetworkField_mono hxn hcs hc₁0,
      W8.isSpeedMass_mono hxs hcs hc₁0 hxn.one_le_H⟩
  exact hae

omit [StandardBorelSpace S] in
/-- The norm of a sum over a box of powers of the weights. -/
theorem lqNorm_weightBox_le (h : IsThinSetting q D) {e p : ℝ} (he : 1 ≤ e) (hp : 1 ≤ p) (m : ℕ)
    (z : Fin 4 → ℤ) :
    lqNorm p (fun x => ∑ y ∈ latticeBox m z, ENNReal.ofReal (D.V.weight (x y) ^ e)) D.V.law ≤
      (((2 * m + 1) ^ 4 : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal ((2 * D.K) ^ max (q.𝔟.moment (e * p)) 0) := by
  have hV := h.level.massLevel.cellEnv
  exact lqNorm_box_le hp m z (fun y => LocalMin.measurable_weight_at hV y e) fun y =>
    LocalMin.lqNorm_weight_le hV h.one_lt.le he hp y

end HDHC.ExtE.FarSum
