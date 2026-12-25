module

public import HDHC.Statements.Walk.AffineResolvent
public import HDHC.Statements.Walk.WalkRange
public import HDHC.Statements.Walk.WalkResolvent
public import HDHC.Statements.Walk.CellEnergyBound
public import HDHC.Statements.Walk.GlobalNetwork
public import HDHC.Statements.Walk.PlateVoltage
public import HDHC.Proofs.Walk.AffineResolvent.Expect
public import HDHC.Proofs.Walk.AffineResolvent.Geometry

/-!
# The massive voltage for an affine datum, samplewise: proof

Target `HDHC.AffineResolvent.Stmt`. The moments of the end point come from the moments of the
visited cells of `WalkRange`; the equation from `WalkResolvent`; the energy of one cell from
`CellEnergyBound` with the plate of the transposed field, which has values in `[0, 1]` by the
uniqueness in `PlateVoltage`.
-/

public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

namespace WalkW7

variable {d n : ℕ} {U κ₀ c₁ c₂ t : ℝ} {k : ℕ} {A : (Fin d → ℤ) → CellMap d n}
  {H : (Fin d → ℤ) → ℝ} {m : Contact d n → ℝ}

theorem fieldWalk_isAdmissible (hgn : GlobalNetwork.Stmt) (hd : 1 ≤ d)
    (hA : IsNetworkField U c₁ κ₀ A H) (hm : IsSpeedMass c₂ k A H m) (ht : 0 < t) :
    (fieldWalk κ₀ A m t).IsAdmissible :=
  ((hgn d n hd A fun z => (hA.regular z).isNetwork).2.2.2.2.2.2 U c₁ κ₀ t H m hA ht
    hm.area_le).1

/-- The energy of a cell does not see constants. -/
theorem cellE_sub_const {z : Fin d → ℤ} (hA : IsNetwork (A z)) (v : Contact d n → ℝ) (c : ℝ) :
    cellE A z (fun y => v y - c) = cellE A z v := by
  rw [cellE, cellE, hA.energy_eq, hA.energy_eq]
  simp only [cellVolt, sub_sub_sub_cancel_right]

theorem cellE_nonneg {z : Fin d → ℤ} (hA : IsNetwork (A z)) (v : Contact d n → ℝ) :
    0 ≤ cellE A z v :=
  hA.energy_nonneg _

/-- The moments of the end point, from the moments of the visited cells. -/
theorem lresolvent_growth (hrange : WalkRange.Stmt) (hd : 1 ≤ d) (q : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (n k : ℕ) (U κ₀ c₁ c₂ : ℝ) (A : (Fin d → ℤ) → CellMap d n)
      (H : (Fin d → ℤ) → ℝ) (m : Contact d n → ℝ),
      IsNetworkField U c₁ κ₀ A H → IsSpeedMass c₂ k A H m → ∀ t : ℝ, 1 ≤ t → ∀ x,
        (fieldWalk κ₀ A m t).lresolvent
            (fun y => ENNReal.ofReal ((1 + ‖y.point‖) ^ q)) x ≤
          ENNReal.ofReal (c * t ^ q * (1 + ‖x.point‖) ^ q) := by
  obtain ⟨c, hc⟩ := (hrange d 1 hd).1 q
  refine ⟨2 ^ q * max c 0, by positivity, fun n k U κ₀ c₁ c₂ A H m hA hm t ht x => ?_⟩
  set W := fieldWalk κ₀ A m t
  have ht0 : 0 ≤ t := by linarith
  have h1 := hc n k U κ₀ c₁ c₂ A H m hA hm t ht x
  rw [lexpectLifetimes_one] at h1
  have h2 : ∀ l : List (WalkStep (Fin d → ℤ) (Contact d n)),
      ENNReal.ofReal ((1 + ‖(WalkPath.endpoint x l).point‖) ^ q) ≤
        ENNReal.ofReal ((2 * (1 + ‖x.point‖)) ^ q) *
          ENNReal.ofReal ((1 + (WalkPath.visited Prod.fst x l).ncard +
            Metric.diam (WalkPath.visited Prod.fst x l)) ^ q) := by
    intro l
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ q)
    have h3 := norm_endpoint_sub_le x l
    have h4 := norm_le_norm_add_norm_sub' (WalkPath.endpoint x l).point x.point
    have h5 : (0 : ℝ) ≤ (WalkPath.visited Prod.fst x l).ncard := Nat.cast_nonneg _
    have h6 : 0 ≤ Metric.diam (WalkPath.visited Prod.fst x l) := Metric.diam_nonneg
    nlinarith [norm_nonneg x.point]
  refine (ENNReal.tsum_le_tsum fun l => mul_le_mul_right (h2 l) _).trans ?_
  simp only [mul_left_comm (W.pathWeight x _)]
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul_right (h1.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_left c 0) (pow_nonneg ht0 q)))) _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), mul_pow]
  ring_nf

/-- `𝔼_x |p · X_N|` is finite. -/
theorem lresolvent_abs_vecDot_lt_top (hrange : WalkRange.Stmt) (hd : 1 ≤ d)
    (hA : IsNetworkField U c₁ κ₀ A H) (hm : IsSpeedMass c₂ k A H m) (ht : 1 ≤ t) (p : Vec d)
    (x : Contact d n) :
    (fieldWalk κ₀ A m t).lresolvent (fun y => ENNReal.ofReal |vecDot p y.point|) x < ∞ := by
  obtain ⟨c, -, hc⟩ := lresolvent_growth hrange hd 1
  set B : ℝ := √(vecNormSq p) * √d with hB
  have h1 : ∀ y : Contact d n, ENNReal.ofReal |vecDot p y.point| ≤
      ENNReal.ofReal B * ENNReal.ofReal ((1 + ‖y.point‖) ^ 1) := by
    intro y
    rw [← ENNReal.ofReal_mul (by positivity), pow_one]
    refine ENNReal.ofReal_le_ofReal ((abs_vecDot_le p y.point).trans ?_)
    rw [← mul_assoc, ← hB]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  set W := fieldWalk κ₀ A m t
  refine lt_of_le_of_lt (b := ENNReal.ofReal B *
    W.lresolvent (fun y => ENNReal.ofReal ((1 + ‖y.point‖) ^ 1)) x) ?_
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((hc n k U κ₀ c₁ c₂ A H m hA hm t ht x).trans_lt ENNReal.ofReal_lt_top))
  rw [KilledWalk.lresolvent, KilledWalk.lresolvent, KilledWalk.lexpect, KilledWalk.lexpect,
    ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun l =>
    (mul_le_mul_right (h1 _) _).trans_eq (mul_left_comm _ _ _)

/-- `(𝖠 + μ m) u_t = μ m f`, written for `φ_t`. -/
theorem op_affineVolt (hrange : WalkRange.Stmt) (hres : WalkResolvent.Stmt)
    (hgn : GlobalNetwork.Stmt) (hd : 1 ≤ d) (hA : IsNetworkField U c₁ κ₀ A H)
    (hm : IsSpeedMass c₂ k A H m) (ht : 1 ≤ t) (p : Vec d) (x : Contact d n) :
    (globalNet A).op (affineVolt κ₀ t A m p) x = -(t⁻¹ * m x * affineCorr κ₀ t A m p x) := by
  have hW := fieldWalk_isAdmissible hgn hd hA hm (t := t) (by linarith)
  have h := (hres (Fin d → ℤ) (Contact d n) _ hW).1 (fun y => vecDot p y.point)
    (lresolvent_abs_vecDot_lt_top hrange hd hA hm ht p) x
  change (globalNet A).op (affineVolt κ₀ t A m p) x + 1 / t * m x * affineVolt κ₀ t A m p x =
    1 / t * m x * vecDot p x.point at h
  rw [affineCorr, inv_eq_one_div]
  linear_combination h

/-- `|φ_t| ≤ c t |p|`, with `c` depending on `d` only. -/
theorem abs_affineCorr_le (hrange : WalkRange.Stmt) (hgn : GlobalNetwork.Stmt) (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (n k : ℕ) (U κ₀ c₁ c₂ : ℝ) (A : (Fin d → ℤ) → CellMap d n)
      (H : (Fin d → ℤ) → ℝ) (m : Contact d n → ℝ),
      IsNetworkField U c₁ κ₀ A H → IsSpeedMass c₂ k A H m → ∀ t : ℝ, 1 ≤ t → ∀ (p : Vec d) x,
        |affineCorr κ₀ t A m p x| ≤ c * t * √(vecNormSq p) := by
  obtain ⟨c, hc⟩ := (hrange d 1 hd).1 1
  refine ⟨√d * max c 0, by positivity, fun n k U κ₀ c₁ c₂ A H m hA hm t ht p x => ?_⟩
  have hW := fieldWalk_isAdmissible hgn hd hA hm (t := t) (by linarith)
  have hfin := lresolvent_abs_vecDot_lt_top hrange hd hA hm ht p x
  have ht0 : 0 ≤ t := by linarith
  have h1 := hc n k U κ₀ c₁ c₂ A H m hA hm t ht x
  rw [lexpectLifetimes_one] at h1
  set W := fieldWalk κ₀ A m t
  set B : ℝ := √(vecNormSq p) * √d with hB
  have h2 : affineCorr κ₀ t A m p x =
      W.expect x (fun l => vecDot p (WalkPath.endpoint x l).point - vecDot p x.point) := by
    rw [expect_sub_const hW
      (Φ := fun l => vecDot p (WalkPath.endpoint x l).point) hfin.ne]
    rfl
  have h3 : W.lexpect x (fun l => ENNReal.ofReal
        |vecDot p (WalkPath.endpoint x l).point - vecDot p x.point|) ≤
      ENNReal.ofReal (B * (max c 0 * t)) := by
    have h4 : ∀ l : List (WalkStep (Fin d → ℤ) (Contact d n)),
        ENNReal.ofReal |vecDot p (WalkPath.endpoint x l).point - vecDot p x.point| ≤
          ENNReal.ofReal B * ENNReal.ofReal ((1 + (WalkPath.visited Prod.fst x l).ncard +
            Metric.diam (WalkPath.visited Prod.fst x l)) ^ 1) := by
      intro l
      rw [← ENNReal.ofReal_mul (by positivity), pow_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have h5 : vecDot p (WalkPath.endpoint x l).point - vecDot p x.point =
          vecDot p ((WalkPath.endpoint x l).point - x.point) := by
        simp only [vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [h5]
      refine (abs_vecDot_le _ _).trans ?_
      rw [← mul_assoc, ← hB]
      refine mul_le_mul_of_nonneg_left ((norm_endpoint_sub_le x l).trans ?_) (by positivity)
      have h6 : (0 : ℝ) ≤ (WalkPath.visited Prod.fst x l).ncard := Nat.cast_nonneg _
      linarith
    refine (ENNReal.tsum_le_tsum fun l => mul_le_mul_right (h4 l) _).trans ?_
    simp only [mul_left_comm (W.pathWeight x _)]
    rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul (p := B) (by positivity)]
    refine mul_le_mul_right (h1.trans (ENNReal.ofReal_le_ofReal ?_)) _
    rw [pow_one]
    exact mul_le_mul_of_nonneg_right (le_max_left c 0) ht0
  rw [h2]
  refine (abs_expect_le hW (by positivity) h3).trans (le_of_eq ?_)
  rw [hB]
  ring

/-- The energy of `u_t` in one cell, (5.11)-s. -/
theorem cellE_affineVolt_le (hrange : WalkRange.Stmt) (hres : WalkResolvent.Stmt)
    (hce : CellEnergyBound.Stmt) (hgn : GlobalNetwork.Stmt) (hpv : PlateVoltage.Stmt)
    (hd : 1 ≤ d) (c₁ : ℝ) (k : ℕ) (hc₁ : 1 ≤ c₁) :
    ∃ (c : ℝ) (k' : ℕ), 1 ≤ c ∧
      ∀ (n : ℕ) (U κ₀ : ℝ) (A : (Fin d → ℤ) → CellMap d n) (H : (Fin d → ℤ) → ℝ)
        (m : Contact d n → ℝ), IsNetworkField U c₁ κ₀ A H → IsSpeedMass c₁ k A H m →
        ∀ (t : ℝ) (p : Vec d) (z : Fin d → ℤ) (h : ℝ), 1 ≤ t → WeightBound H k' z h →
          cellE A z (affineVolt κ₀ t A m p) ≤ c * h ^ c * t ^ 2 * vecNormSq p := by
  obtain ⟨cφ, hcφ, hφ⟩ := abs_affineCorr_le hrange hgn hd
  obtain ⟨cpl, -, hplate⟩ := hpv d c₁ hd hc₁
  set D : ℝ := √d * (102 * d) with hD
  set C₀ : ℝ := cφ + D with hC₀
  set N : ℕ := (2 * (101 * d) + 1) ^ d with hN
  set c : ℝ := max (N * c₁ * C₀ ^ 2) c₁ with hc
  refine ⟨c, k + 101 * d, hc₁.trans (le_max_right _ _), ?_⟩
  intro n U κ₀ A H m hA hm t p z h ht hwb
  have ht0 : 0 < t := by linarith
  have hD0 : 0 ≤ D := by positivity
  have hC₀0 : 0 ≤ C₀ := add_nonneg hcφ hD0
  -- the weights
  have hh : 1 ≤ h := (hA.one_le_H z).trans (hwb z (self_mem_latticeBox _ _))
  have hwb' : ∀ z' ∈ latticeBox (101 * d) z, WeightBound H k z' h := fun z' hz' w hw =>
    hwb w (mem_latticeBox_trans hz' hw)
  -- the plate of the transposed field
  obtain ⟨g, hg, -⟩ := hm.plates_transpose
  have hg01 : ∀ x, 0 ≤ g z x ∧ g z x ≤ 1 := by
    obtain ⟨h', -, huniq, h01, -⟩ := hplate n (fun z => (A z)ᵀ) H hA.one_le_H
      (fun w => IsPlateMap.transpose ⟨(hA.regular w).isNetwork, (hA.regular w).isIrreducible,
        (hA.regular w).bounds.voltage⟩) z
    intro x
    rw [huniq _ (hg z)]
    exact ⟨(h01 x).1, (h01 x).2.1⟩
  -- the voltage relative to the value of `f` at the center
  set f₀ : ℝ := vecDot p (intVec z) with hf₀
  set v : Contact d n → ℝ := fun y => affineVolt κ₀ t A m p y - f₀ with hv
  have hE : cellE A z (affineVolt κ₀ t A m p) = cellE A z v :=
    (cellE_sub_const (hA.regular z).isNetwork _ _).symm
  have hop : ∀ x, (globalNet A).op v x = -(t⁻¹ * m x * affineCorr κ₀ t A m p x) := by
    intro x
    rw [← op_affineVolt hrange hres hgn hd hA hm ht p x]
    simp only [RateNetwork.op, hv, sub_sub_sub_cancel_right]
  set P : ℝ := √(vecNormSq p) with hP
  have hP0 : 0 ≤ P := Real.sqrt_nonneg _
  have hm0 : ∀ x, 0 ≤ m x := fun x => (contactArea_pos d n).le.trans (hm.area_le x)
  set T : Finset (Contact d n) := latticeBox (101 * d) z ×ˢ Finset.univ with hT
  -- the affine function near the plate
  have hgx : ∀ x ∈ T, |vecDot p x.point - f₀| ≤ P * D := by
    intro x hx
    have hx1 : x.1 ∈ latticeBox (101 * d) z := (Finset.mem_product.1 hx).1
    have h1 : vecDot p x.point - f₀ = vecDot p (x.point - intVec z) := by
      simp only [hf₀, vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    have h2 : ‖x.point - intVec z‖ ≤ 102 * d := by
      have h3 : ‖intVec x.1 - intVec z‖ ≤ 101 * d := by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro i
        have h4 := mem_latticeBox.1 hx1 i
        have h5 : ((z i - (101 * d : ℕ) : ℤ) : ℝ) ≤ (x.1 i : ℝ) := by exact_mod_cast h4.1
        have h6 : (x.1 i : ℝ) ≤ ((z i + (101 * d : ℕ) : ℤ) : ℝ) := by exact_mod_cast h4.2
        push_cast at h5 h6
        rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
        simp only [intVec]
        constructor <;> linarith
      have h7 : x.point - intVec z = (x.point - intVec x.1) + (intVec x.1 - intVec z) := by abel
      have h8 := norm_point_sub_cell_le x
      have h9 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      rw [h7]
      exact (norm_add_le _ _).trans (by linarith)
    rw [h1]
    refine (abs_vecDot_le _ _).trans ?_
    rw [hD, ← hP]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)) hP0
  have hvx : ∀ x ∈ T, |v x| ≤ t * P * C₀ := by
    intro x hx
    have h1 : v x = affineCorr κ₀ t A m p x + (vecDot p x.point - f₀) := by
      simp only [hv, affineCorr]; ring
    have h2 := hφ n k U κ₀ c₁ c₁ A H m hA hm t ht p x
    have h3 := hgx x hx
    have h4 : P * D ≤ t * P * D :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hP0 ht) hD0
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    rw [← hP] at h2
    rw [hC₀]
    linarith
  -- the sum over the plate
  set F : Contact d n → ℝ := fun x => g z x ^ 2 * v x * (globalNet A).op v x with hF
  have hFsupp : ∀ x ∉ T, F x = 0 := by
    intro x hx
    have h1 : g z x = 0 := by
      refine (hg z).zero x (le_of_not_gt fun hlt => hx ?_)
      have h2 : x.1 ∈ latticeBox (100 * d + d) z :=
        mem_latticeBox_of_norm_le (by exact_mod_cast hlt)
      rw [show 100 * d + d = 101 * d by ring] at h2
      exact Finset.mem_product.2 ⟨h2, Finset.mem_univ _⟩
    simp [hF, h1]
  have hFle : ∀ x ∈ T, F x ≤ m x * (t ^ 2 * P ^ 2 * C₀ ^ 2 / 2) := by
    intro x hx
    set φ := affineCorr κ₀ t A m p x with hφx
    set a := vecDot p x.point - f₀ with ha
    have h1 : v x = φ + a := by simp only [hv, hφx, ha, affineCorr]; ring
    have h2 : v x * (globalNet A).op v x ≤ t⁻¹ * m x * (a ^ 2 / 4) := by
      rw [hop, h1]
      have : 0 ≤ t⁻¹ * m x := mul_nonneg (inv_nonneg.2 ht0.le) (hm0 x)
      have h3 : -(φ * (φ + a)) ≤ a ^ 2 / 4 := by nlinarith [sq_nonneg (φ + a / 2)]
      calc (φ + a) * -(t⁻¹ * m x * φ) = t⁻¹ * m x * -(φ * (φ + a)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 this
    have h4 : t⁻¹ * m x * (a ^ 2 / 4) ≤ m x * (t ^ 2 * P ^ 2 * C₀ ^ 2 / 2) := by
      have h5 : a ^ 2 ≤ (P * C₀) ^ 2 := by
        rw [← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ((hgx x hx).trans ?_) 2
        exact mul_le_mul_of_nonneg_left (by linarith) hP0
      have h6 : t⁻¹ ≤ t ^ 2 := (inv_le_one_of_one_le₀ ht).trans (one_le_pow₀ ht)
      have h7 : t⁻¹ * (a ^ 2 / 4) ≤ t ^ 2 * ((P * C₀) ^ 2 / 2) :=
        mul_le_mul h6 (by nlinarith [sq_nonneg (P * C₀)]) (by positivity) (by positivity)
      have h8 := mul_le_mul_of_nonneg_left h7 (hm0 x)
      linear_combination h8
    have h9 : 0 ≤ m x * (t ^ 2 * P ^ 2 * C₀ ^ 2 / 2) := mul_nonneg (hm0 x) (by positivity)
    have h10 : g z x ^ 2 ≤ 1 := pow_le_one₀ (hg01 x).1 (hg01 x).2
    calc F x = g z x ^ 2 * (v x * (globalNet A).op v x) := mul_assoc _ _ _
      _ ≤ g z x ^ 2 * (m x * (t ^ 2 * P ^ 2 * C₀ ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left (h2.trans h4) (sq_nonneg _)
      _ ≤ _ := mul_le_of_le_one_left h9 h10
  have hkey := (hce d n k U κ₀ c₁ c₁ A H m hd hA hm z (g z) (hg z) v).1
  have htsum : ∑' x, g z x ^ 2 * v x * (globalNet A).op v x = ∑ x ∈ T, F x :=
    tsum_eq_sum hFsupp
  have hsq : ∀ x ∈ T, m x * v x ^ 2 ≤ m x * (t ^ 2 * P ^ 2 * C₀ ^ 2) := by
    intro x hx
    refine mul_le_mul_of_nonneg_left ?_ (hm0 x)
    rw [← sq_abs, show t ^ 2 * P ^ 2 * C₀ ^ 2 = (t * P * C₀) ^ 2 by ring]
    exact pow_le_pow_left₀ (abs_nonneg _) (hvx x hx) 2
  have hsum : ∑ z' ∈ latticeBox (101 * d) z, faceSum z' (fun x => m x * v x ^ 2) =
      ∑ x ∈ T, m x * v x ^ 2 := by
    simp only [hT, Finset.sum_product, faceSum]
  have hmass : ∑ x ∈ T, m x ≤ N * (c₁ * h ^ c₁) := by
    rw [hT, Finset.sum_product]
    refine (Finset.sum_le_sum (g := fun _ => c₁ * h ^ c₁) fun z' hz' =>
      hm.mass_le z' h (hwb' z' hz')).trans_eq ?_
    rw [Finset.sum_const, card_latticeBox, nsmul_eq_mul]
  have h1 : cellE A z v ≤ (∑ x ∈ T, m x) * (t ^ 2 * P ^ 2 * C₀ ^ 2) := by
    refine hkey.trans ?_
    rw [htsum, hsum, Finset.sum_mul]
    have h2 := Finset.sum_le_sum hsq
    have h3 := Finset.sum_le_sum hFle
    have h4 : ∑ x ∈ T, m x * (t ^ 2 * P ^ 2 * C₀ ^ 2 / 2) =
        (∑ x ∈ T, m x * (t ^ 2 * P ^ 2 * C₀ ^ 2)) / 2 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    linarith
  have hP2 : P ^ 2 = vecNormSq p := by
    refine Real.sq_sqrt ?_
    unfold vecNormSq vecDot
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hpow : h ^ c₁ ≤ h ^ c := Real.rpow_le_rpow_of_exponent_le hh (le_max_right _ _)
  rw [hE, ← hP2]
  refine h1.trans ?_
  refine (mul_le_mul_of_nonneg_right hmass (by positivity)).trans ?_
  have h5 : (N : ℝ) * c₁ * C₀ ^ 2 * h ^ c₁ ≤ c * h ^ c :=
    mul_le_mul (le_max_left _ _) hpow (Real.rpow_nonneg (by linarith) _)
      (le_trans (by linarith) (le_max_right _ _))
  have h6 := mul_le_mul_of_nonneg_right h5 (mul_nonneg (sq_nonneg t) (sq_nonneg P))
  linear_combination h6

end WalkW7

open WalkW7 in
theorem AffineResolvent.proof_of (hrange : WalkRange.Stmt) (hres : WalkResolvent.Stmt)
    (hce : CellEnergyBound.Stmt) (hgn : GlobalNetwork.Stmt) (hpv : PlateVoltage.Stmt) :
    AffineResolvent.Stmt := by
  intro d hd
  refine ⟨fun q => ?_, fun c₁ k hc₁ =>
    cellE_affineVolt_le hrange hres hce hgn hpv hd c₁ k hc₁⟩
  obtain ⟨c, hc0, hc⟩ := lresolvent_growth hrange hd q
  obtain ⟨cφ, -, hφ⟩ := abs_affineCorr_le hrange hgn hd
  refine ⟨max c cφ, fun n k U κ₀ c₁ c₂ A H m hA hm t ht => ?_⟩
  have ht0 : 0 ≤ t := by linarith
  refine ⟨fun x => (hc n k U κ₀ c₁ c₂ A H m hA hm t ht x).trans (ENNReal.ofReal_le_ofReal ?_),
    fun p x => ⟨op_affineVolt hrange hres hgn hd hA hm ht p x, fun _ => ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (pow_nonneg ht0 q)) (by positivity)
  · exact (hφ n k U κ₀ c₁ c₂ A H m hA hm t ht p x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) ht0) (Real.sqrt_nonneg _))

end HDHC
