module

public import HDHC.Statements.Walk.WalkRange
public import HDHC.Proofs.Walk.VisitedCellsMoments
public import HDHC.Proofs.Walk.PlateVoltage
public import HDHC.Proofs.Walk.PlateVoltage.Bounds
public import HDHC.Proofs.Walk.WalkRange.Connected

/-!
# The range of the walk in a network field

`WalkRange.Stmt` from `HittingBound.Stmt` and `WalkInvariance.Stmt`, through `VisitedCells` and
`VisitedCellsMoments`: The plates of the speed mass form a plate family; the diameter of the set of
visited cells is controlled by its size.
-/

public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

namespace W3

variable {d n : ℕ}

theorem card_latticeBox (k : ℕ) (z : Fin d → ℤ) : (latticeBox k z).card = (2 * k + 1) ^ d := by
  rw [latticeBox, Pi.card_Icc]
  simp only [Int.card_Icc]
  rw [Finset.prod_congr rfl (g := fun _ => 2 * k + 1) fun i _ => by omega, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- The plates of the cells form a plate family for the walk in the field. -/
theorem isPlateFamily_fieldWalk (hd : 1 ≤ d) {A : (Fin d → ℤ) → CellMap d n}
    (hA : ∀ z, IsNetwork (A z)) (hi : ∀ z, IsIrreducible (A z)) {κ₀ t : ℝ}
    {m : Contact d n → ℝ} {h : (Fin d → ℤ) → Contact d n → ℝ}
    (hp : ∀ z, IsPlate (globalNet A) z (h z))
    (hg : ∀ x, ∑' z, ENNReal.ofReal (2 * (globalNet A).gamma (h z) x) ≤ ENNReal.ofReal (m x)) :
    IsPlateFamily (fieldWalk κ₀ A m t) Prod.fst h
      (((2 * (100 * d) + 1) ^ d : ℕ) : ℝ) := by
  have hb := fun z x => isPlate_bounds hd hA hi (hp z) x
  have hsub : ∀ x : Contact d n, {z | h z x ≠ 0} ⊆ (latticeBox (100 * d) x.1 : Set _) := by
    intro x z hz
    have hlt : ‖x.point - intVec z‖ < 100 * d :=
      lt_of_not_ge fun hge => hz ((hp z).zero x hge)
    have h1 : z ∈ latticeBox (100 * d) x.1 := by
      have h2 := mem_box_of_near (z := z) (z' := x.1) (a := posTerm x) (by rwa [glue_posTerm])
      rw [mem_latticeBox] at h2 ⊢
      intro i
      have := h2 i
      omega
    exact h1
  refine
    { nonneg := fun z x => (hb z x).1
      le_one := fun z x => (hb z x).2.1
      eq_one := fun x => ?_
      mul_op_nonneg := fun z x => (hb z x).2.2.1
      finite := fun x => (Finset.finite_toSet _).subset (hsub x)
      card_le := fun x => ?_
      gamma_le := hg }
  · refine (hp x.1).one x ?_
    have h1 : ‖x.point - intVec x.1‖ ≤ 1 / 2 := by
      refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
      have := abs_point_le x.1 (posTerm x) i
      rw [glue_posTerm] at this
      simpa [intVec, Real.norm_eq_abs] using this
    have h2 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith only [h1, h2]
  · have h1 := Set.ncard_le_ncard (hsub x) (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset, card_latticeBox] at h1
    exact_mod_cast h1

end W3

open W3 in
theorem WalkRange.proof_of (hH : HittingBound.Stmt) (hI : WalkInvariance.Stmt) :
    WalkRange.Stmt := by
  have hV := VisitedCells.proof_of hH hI
  have hM := VisitedCellsMoments.proof_of hH hI
  intro d q hd
  set N : ℕ := (2 * (100 * d) + 1) ^ d with hN
  refine ⟨fun j => ?_, fun c₁ k hc₁ => ?_⟩
  · obtain ⟨C, hC⟩ := hM N q j
    refine ⟨4 ^ j * C, fun n k U κ₀ c₁ c₂ A H m hA hm t ht x => ?_⟩
    have hA' : ∀ z, IsNetwork (A z) := fun z => (hA.regular z).isNetwork
    obtain ⟨h, hp, hg⟩ := hm.plates
    have hfam := isPlateFamily_fieldWalk (κ₀ := κ₀) (t := t) hd hA'
      (fun z => (hA.regular z).isIrreducible) hp hg
    have hadm : (fieldWalk κ₀ A m t).IsAdmissible :=
      isAdmissible_fieldWalk hd hA (zero_lt_one.trans_le ht) hm.area_le
    have h1 := hC _ _ _ (fieldWalk κ₀ A m t) hadm ht Prod.fst h hfam x
    have h2 : (fieldWalk κ₀ A m t).lexpectLifetimes q x (fun l =>
          ENNReal.ofReal ((1 + (WalkPath.visited Prod.fst x l).ncard +
            Metric.diam (WalkPath.visited Prod.fst x l)) ^ j)) ≤
        ENNReal.ofReal (4 ^ j) * (fieldWalk κ₀ A m t).lexpectLifetimes q x (fun l =>
          ((WalkPath.visited Prod.fst x l).ncard : ℝ≥0∞) ^ j) := by
      unfold KilledWalk.lexpectLifetimes
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun L => ?_
      by_cases hL : (fieldWalk κ₀ A m t).lifetimesWeight q x L = 0
      · simp [hL]
      rw [mul_left_comm]
      refine mul_le_mul_right ?_ _
      dsimp only
      have hfin : (WalkPath.visited Prod.fst x L.flatten).Finite := by
        refine ((WalkPath.positions x L.flatten).finite_toSet.image Prod.fst).subset ?_
        rintro z ⟨y, hy, rfl⟩
        exact ⟨y, hy, rfl⟩
      have hne : (WalkPath.visited Prod.fst x L.flatten).Nonempty :=
        ⟨x.1, x, List.mem_cons_self, rfl⟩
      have h3 : (1 : ℝ) ≤ (WalkPath.visited Prod.fst x L.flatten).ncard := by
        exact_mod_cast (Set.ncard_pos hfin).2 hne
      have h4 := diam_visited_le (close_of_lifetimesWeight hL)
      have h5 := Metric.diam_nonneg (s := WalkPath.visited Prod.fst x L.flatten)
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ _)
      linarith only [h3, h4]
    refine h2.trans ((mul_le_mul_right h1 _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc]
    rfl
  · obtain ⟨cv, hcv, hPV⟩ := PlateVoltage.proof d c₁ hd hc₁
    have hc0 : (0 : ℝ) ≤ c₁ := zero_le_one.trans hc₁
    have hcv0 : (0 : ℝ) ≤ cv := zero_le_one.trans hcv
    set c : ℝ := q * (N * c₁ + 2 * cv) + c₁ + cv with hc
    have hqN : 0 ≤ (q : ℝ) * (N * c₁ + 2 * cv) :=
      mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hc0)
        (mul_nonneg two_pos.le hcv0))
    have hc1 : 1 ≤ c := by rw [hc]; linarith only [hqN, hc₁, hcv0]
    refine ⟨c, k + 100 * d + 1, hc1,
      fun n U κ₀ A H m hA hm t ht z h hw => ?_⟩
    have hA' : ∀ z, IsNetwork (A z) := fun z => (hA.regular z).isNetwork
    have hh1 : 1 ≤ h := (hA.one_le_H z).trans (hw z (by
      rw [mem_latticeBox]; intro i; omega))
    have hh0 : 0 ≤ h := zero_le_one.trans hh1
    have ht0 : 0 ≤ t := zero_le_one.trans ht
    have hface : ∀ w ∈ latticeBox (100 * d) z, faceSum w m ≤ c₁ * h ^ c₁ := by
      intro w hw'
      refine hm.mass_le w h fun y hy => hw y ?_
      rw [mem_latticeBox] at hy hw' ⊢
      intro i
      have := hy i
      have := hw' i
      omega
    have hm0 : ∀ x, 0 ≤ m x := fun x => (contactArea_pos d n).le.trans (hm.area_le x)
    have hface' : ∀ w : Fin d → ℤ, ∑ s : FacePlace d n, ENNReal.ofReal (m (w, s)) =
        ENNReal.ofReal (faceSum w m) := fun w =>
      (ENNReal.ofReal_sum_of_nonneg fun s _ => hm0 _).symm
    -- the sum over the contacts of a finite set of cells
    have hbox : ∀ (B : Finset (Fin d → ℤ)) (f : Contact d n → ℝ≥0∞),
        (∀ x, x.1 ∉ B → f x = 0) → (∀ x, f x ≤ ENNReal.ofReal (m x)) →
        ∑' x, f x ≤ ∑ w ∈ B, ENNReal.ofReal (faceSum w m) := by
      intro B f h0 hle
      rw [ENNReal.tsum_prod', tsum_eq_sum (s := B) fun w hw' => by
        simp [h0 (w, _) hw']]
      refine Finset.sum_le_sum fun w _ => ?_
      rw [tsum_fintype (L := SummationFilter.unconditional _), ← hface']
      exact Finset.sum_le_sum fun s _ => hle _
    have hpow : h ^ c₁ ≤ h ^ c := by
      refine Real.rpow_le_rpow_of_exponent_le hh1 ?_
      rw [hc]; linarith only [hqN, hcv0]
    have hpowv : h ^ cv ≤ h ^ c := by
      refine Real.rpow_le_rpow_of_exponent_le hh1 ?_
      rw [hc]; linarith only [hqN, hc0]
    have hp0 : 0 ≤ h ^ c := Real.rpow_nonneg hh0 _
    have hfinal : ∀ R : ℝ, R ≤ c * t * h ^ c → ENNReal.ofReal R ≤ ENNReal.ofReal (c * t * h ^ c) :=
      fun R hR => ENNReal.ofReal_le_ofReal hR
    obtain ⟨hz, hp, hg⟩ := hm.plates
    have hfam := isPlateFamily_fieldWalk (κ₀ := κ₀) (t := t) hd hA'
      (fun z => (hA.regular z).isIrreducible) hp hg
    have hadm : (fieldWalk κ₀ A m t).IsAdmissible :=
      isAdmissible_fieldWalk hd hA (zero_lt_one.trans_le ht) hm.area_le
    rcases Nat.eq_zero_or_pos q with hq | hq
    · -- no lifetime: only the starts in the cell
      have h0 : ∀ x : Contact d n, (fieldWalk κ₀ A m t).lexpectLifetimes q x
          ({l | z ∈ WalkPath.visited Prod.fst x l}.indicator 1) =
          if x.1 = z then 1 else 0 := by
        intro x
        have hnil : WalkPath.visited Prod.fst x ([] : List (WalkStep (Fin d → ℤ) (Contact d n))) =
            {x.1} := by
          ext w
          simp [WalkPath.visited, WalkPath.positions, eq_comm]
        rw [hq, KilledWalk.lexpectLifetimes, tsum_eq_single []]
        · classical
          rw [Set.indicator_apply]
          simp [KilledWalk.lifetimesWeight, hnil, eq_comm]
        · intro L hL
          cases L with
          | nil => exact absurd rfl hL
          | cons l L => simp [KilledWalk.lifetimesWeight]
      simp only [h0]
      have h1 := hbox {z} (fun x => ENNReal.ofReal (m x) * if x.1 = z then 1 else 0)
        (fun x hx => by
          rw [Finset.mem_singleton] at hx
          simp [hx])
        (fun x => mul_le_of_le_one_right' (by split_ifs <;> simp))
      rw [Finset.sum_singleton] at h1
      refine h1.trans (hfinal _ ((hm.mass_le z h fun y hy => hw y ?_).trans ?_))
      · rw [mem_latticeBox] at hy ⊢
        intro i
        have := hy i
        omega
      · have h3 : c₁ ≤ c * t := by
          refine le_trans ?_ (le_mul_of_one_le_right (zero_le_one.trans hc1) ht)
          rw [hc]; linarith only [hqN, hcv0]
        exact mul_le_mul h3 hpow (Real.rpow_nonneg hh0 _) (mul_nonneg (zero_le_one.trans hc1) ht0)
    · have h1 := ((hV _ _ _ (fieldWalk κ₀ A m t) hadm ht Prod.fst hz _ hfam).2.2 q hq).2.2 z
      refine h1.trans ?_
      -- the norm of the plate
      have hnorm : massNormSq m (hz z) ≤ ENNReal.ofReal (N * (c₁ * h ^ c₁)) := by
        have h2 := hbox (latticeBox (100 * d) z) (fun x => ENNReal.ofReal (m x * hz z x ^ 2))
          (fun x hx => by
            have : hz z x = 0 := by
              refine (hp z).zero x (le_of_not_gt fun hlt => hx ?_)
              exact mem_box_of_near (z := z) (z' := x.1) (a := posTerm x) (by rwa [glue_posTerm])
            simp [this])
          (fun x => by
            refine ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (hm0 x) ?_)
            have h3 := isPlate_bounds hd hA' (fun z => (hA.regular z).isIrreducible) (hp z) x
            exact pow_le_one₀ h3.1 h3.2.1)
        refine h2.trans ((Finset.sum_le_sum fun w hw' =>
          ENNReal.ofReal_le_ofReal (hface w hw')).trans_eq ?_)
        rw [Finset.sum_const, card_latticeBox, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast, hN]
      have hen : (globalNet A).energySum (hz z) ≤ ENNReal.ofReal (cv * h ^ cv) := by
        have hPm : ∀ z', IsPlateMap (c₁ * H z' ^ c₁) (A z') := fun z' =>
          { isNetwork := hA' z'
            isIrreducible := (hA.regular z').isIrreducible
            voltage := (hA.regular z').bounds.voltage }
        obtain ⟨g, -, huniq, -, henergy, -⟩ := hPV n A H hA.one_le_H hPm z
        rw [huniq _ (hp z)]
        refine henergy h fun y hy => hw y ?_
        rw [mem_latticeBox] at hy ⊢
        intro i
        have := hy i
        omega
      have hN0 : (0 : ℝ) ≤ N * (c₁ * h ^ c₁) :=
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hc0 (Real.rpow_nonneg hh0 _))
      refine (mul_le_mul_right (add_le_add hnorm (mul_le_mul_right hen _)) _).trans ?_
      change (q : ℝ≥0∞) * (_ + ENNReal.ofReal (2 * t) * _) ≤ _
      rw [← ENNReal.ofReal_mul (mul_nonneg two_pos.le ht0),
        ← ENNReal.ofReal_add hN0 (mul_nonneg (mul_nonneg two_pos.le ht0)
          (mul_nonneg hcv0 (Real.rpow_nonneg hh0 _))),
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine hfinal _ ?_
      have e1 : (N : ℝ) * (c₁ * h ^ c₁) ≤ N * c₁ * (t * h ^ c) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (hpow.trans (le_mul_of_one_le_left hp0 ht))
          (mul_nonneg (Nat.cast_nonneg _) hc0)
      have e2 : 2 * t * (cv * h ^ cv) ≤ 2 * cv * (t * h ^ c) := by
        have : cv * h ^ cv ≤ cv * h ^ c := mul_le_mul_of_nonneg_left hpowv hcv0
        refine le_trans (mul_le_mul_of_nonneg_left this (mul_nonneg two_pos.le ht0))
          (le_of_eq (by ring))
      have e3 : 0 ≤ (c₁ + cv) * (t * h ^ c) :=
        mul_nonneg (add_nonneg hc0 hcv0) (mul_nonneg ht0 hp0)
      have e4 : c * t * h ^ c = q * (N * c₁ * (t * h ^ c) + 2 * cv * (t * h ^ c)) +
          (c₁ + cv) * (t * h ^ c) := by rw [hc]; ring
      rw [e4]
      have := mul_le_mul_of_nonneg_left (add_le_add e1 e2) (Nat.cast_nonneg (α := ℝ) q)
      linarith only [this, e3]

end HDHC
