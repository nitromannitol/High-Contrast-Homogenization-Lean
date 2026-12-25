module

public import HDHC.Proofs.Compact.ResidualVoltage.Cutoff
public import HDHC.Proofs.Compact.StartFirstMoment.Cell
public import HDHC.Proofs.Compact.TrialPrice
public import HDHC.Proofs.Walk.MeanComparison
public import HDHC.Proofs.Walk.MeanPrice.Matrices
public import HDHC.Proofs.Walk.AffineResolvent.Geometry
public import HDHC.Proofs.Walk.StationaryCancellation.Flat
public import HDHC.Proofs.Walk.AdjointObservation.Points
public import HDHC.Statements.Compact.LocalPrices

/-!
# The two prices of `LocalPriceMeans` in one sample

Helpers for `LocalPriceMeans.Stmt`: the centered price of the first pair and of the local terms of
C10 on one cell, from `LocalPrices.Stmt`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.K9

variable {d n : ℕ}

/-! ## The supremum of a local flux -/

/-- `sup |J_z|²`, over a dense sequence. -/
noncomputable def fluxSup (ρ : Vec d → ℝ) (c : Vec d) (H : Terminal d n → ℝ) (z : Fin d → ℤ) :
    ℝ≥0∞ :=
  ⨆ k : ℕ, ENNReal.ofReal (vecNormSq (cellFlux ρ c H z (TopologicalSpace.denseSeq (Vec d) k)))

theorem fluxSup_le_iSup (ρ : Vec d → ℝ) (c : Vec d) (H : Terminal d n → ℝ) (z : Fin d → ℤ) :
    fluxSup ρ c H z ≤ ⨆ y, ENNReal.ofReal (vecNormSq (cellFlux ρ c H z y)) :=
  iSup_le fun _ => le_iSup (fun y => ENNReal.ofReal (vecNormSq (cellFlux ρ c H z y))) _

theorem ofReal_vecNormSq_le_fluxSup {ρ : Vec d → ℝ} (hρ : IsBump ρ) (c : Vec d)
    (H : Terminal d n → ℝ) (z : Fin d → ℤ) (y : Vec d) :
    ENNReal.ofReal (vecNormSq (cellFlux ρ c H z y)) ≤ fluxSup ρ c H z := by
  have hcl : IsClosed {y : Vec d | ENNReal.ofReal (vecNormSq (cellFlux ρ c H z y)) ≤
      fluxSup ρ c H z} :=
    isClosed_le (ENNReal.continuous_ofReal.comp
      (continuous_vecNormSq.comp (continuous_cellFlux hρ c H z))) continuous_const
  have hsub : Set.range (TopologicalSpace.denseSeq (Vec d)) ⊆
      {y : Vec d | ENNReal.ofReal (vecNormSq (cellFlux ρ c H z y)) ≤ fluxSup ρ c H z} := by
    rintro _ ⟨k, rfl⟩
    exact le_iSup (fun k => ENNReal.ofReal
      (vecNormSq (cellFlux ρ c H z (TopologicalSpace.denseSeq (Vec d) k)))) k
  have h := hcl.closure_subset_iff.2 hsub
  rw [(TopologicalSpace.denseRange_denseSeq (Vec d)).closure_range] at h
  exact h (Set.mem_univ y)

theorem fluxSup_ne_top {ρ : Vec d → ℝ} (hρ : IsBump ρ) (c : Vec d) (H : Terminal d n → ℝ)
    (z : Fin d → ℤ) : fluxSup ρ c H z ≠ ⊤ := by
  obtain ⟨M, hM0, hM, -⟩ := exists_bump_bounds hρ
  set B : Fin d → ℝ := fun i => ∑ a : Terminal d n,
    |H a - flatCurrent c a| * M * |a.point i| with hB
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑ i, B i * B i)) (iSup_le fun k => ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [vecNormSq, vecDot]
  refine Finset.sum_le_sum fun i _ => ?_
  set y := TopologicalSpace.denseSeq (Vec d) k
  have h : |cellFlux ρ c H z y i| ≤ B i := by
    rw [cellFlux, Finset.sum_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
      (abs_nonneg _)
    have := intervalIntegral.norm_integral_le_of_norm_le_const (C := M) (a := (0 : ℝ)) (b := 1)
      (f := fun t => ρ (y - intVec z - t • a.point)) fun t _ => by
        rw [Real.norm_eq_abs]; exact hM _
    simpa using this
  have h' := abs_le.1 h
  nlinarith [h'.1, h'.2]

/-! ## The shift -/

/-- A path crosses only faces in the box spanned by its ends. -/
theorem abs_sub_le_of_pathCrossing {z w u : Fin d → ℤ} {j : Fin d} (h : pathCrossing z w u j ≠ 0)
    (i : Fin d) : |u i - z i| ≤ |w i - z i| := by
  unfold pathCrossing at h
  split_ifs at h with h1 h2 h3
  · rcases lt_trichotomy i j with hi | hi | hi
    · rw [h1.1 i hi]
    · subst hi
      rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
      omega
    · rw [h1.2 i hi, sub_self, abs_zero]
      exact abs_nonneg _
  · rcases lt_trichotomy i j with hi | hi | hi
    · rw [h1.1 i hi]
    · subst hi
      rw [abs_of_nonpos (by omega), abs_of_nonpos (by omega)]
      omega
    · rw [h1.2 i hi, sub_self, abs_zero]
      exact abs_nonneg _
  · exact absurd rfl h
  · exact absurd rfl h

theorem abs_pathCrossing_le (z w u : Fin d → ℤ) (j : Fin d) : |pathCrossing z w u j| ≤ 1 := by
  unfold pathCrossing
  split_ifs <;> norm_num

/-- The amount that goes from `z` to `w`. -/
noncomputable def shiftAmount (ρ θ : Vec d → ℝ) (c : Vec d) (H : Terminal d n → ℝ)
    (z w : Fin d → ℤ) : ℝ :=
  ∫ y in closedCell d, vecDot (cellFlux ρ c H z (intVec w + y)) (vecGrad θ (intVec w + y))

theorem shiftAmount_eq_zero {ρ θ : Vec d → ℝ} (hρ : IsBump ρ) (c : Vec d)
    (H : Terminal d n → ℝ) {z w : Fin d → ℤ} (h : w ∉ latticeBox 2 z) :
    shiftAmount ρ θ c H z w = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
  have h0 : cellFlux ρ c H z (intVec w + y) = 0 := by
    by_contra hc
    refine h ((mem_latticeBox_iff _ _ _).2 fun i => ?_)
    have h1 := abs_sub_le_of_cellFlux_ne hρ c H z hc i
    have h2 : |((w i - z i : ℤ) : ℝ)| < 3 := by
      have h3 : ((w i - z i : ℤ) : ℝ) = ((intVec w + y) i - z i) - y i := by
        simp only [Pi.add_apply, intVec, Int.cast_sub]
        ring
      rw [h3]
      refine (abs_sub _ _).trans_lt ?_
      linarith [hy i]
    rw [← Int.cast_abs] at h2
    have h4 : |w i - z i| < 3 := by exact_mod_cast h2
    rw [abs_lt] at h4
    exact abs_le.2 ⟨by omega, by omega⟩
  rw [h0]
  simp [vecDot]

theorem card_latticeBox_eq (k : ℕ) (z : Fin d → ℤ) : (latticeBox k z).card = (2 * k + 1) ^ d :=
  WalkW7.card_latticeBox k z

/-- The shift of C10 is a finite sum. -/
theorem shift_eq {m : ℕ} (X : CutData d n m) (hρ : IsBump X.ρ) (z : Fin d → ℤ)
    (a : Terminal d n) :
    X.shift z a = -(a.sign * contactArea d n * ∑ z1 ∈ latticeBox 3 z, ∑ w ∈ latticeBox 2 z1,
      pathCrossing z1 w (glue z a).1 a.dir * shiftAmount X.ρ X.θ X.c (X.H z1) z1 w) := by
  have hu : ∀ i, |(glue z a).1 i - z i| ≤ 1 := by
    intro i
    simp only [glue]
    split_ifs
    · simp
    · simp only [Pi.sub_apply, Pi.single_apply]
      split_ifs <;> simp
  have hzero : ∀ z1 w, z1 ∉ latticeBox 3 z → w ∈ latticeBox 2 z1 →
      pathCrossing z1 w (glue z a).1 a.dir = 0 := by
    intro z1 w h1 h2
    by_contra hc
    refine h1 ((mem_latticeBox_iff _ _ _).2 fun i => ?_)
    have h3 := abs_sub_le_of_pathCrossing hc i
    have h4 : |w i - z1 i| ≤ 2 := by exact_mod_cast (mem_latticeBox_iff _ _ _).1 h2 i
    have h5 := abs_le.1 (hu i)
    have h7 := abs_le.1 (h3.trans h4)
    exact abs_le.2 ⟨by push_cast; omega, by push_cast; omega⟩
  have inner : ∀ z1, (∑' w, pathCrossing z1 w (glue z a).1 a.dir *
      shiftAmount X.ρ X.θ X.c (X.H z1) z1 w) = ∑ w ∈ latticeBox 2 z1,
      pathCrossing z1 w (glue z a).1 a.dir * shiftAmount X.ρ X.θ X.c (X.H z1) z1 w :=
    fun z1 => tsum_eq_sum fun w hw => by rw [shiftAmount_eq_zero hρ _ _ hw, mul_zero]
  have e : X.shift z a = -(a.sign * contactArea d n * ∑' z1, ∑' w,
      pathCrossing z1 w (glue z a).1 a.dir * shiftAmount X.ρ X.θ X.c (X.H z1) z1 w) := rfl
  rw [e, tsum_eq_sum (s := latticeBox 3 z) fun z1 h1 => ?_,
    Finset.sum_congr rfl fun z1 _ => inner z1]
  rw [inner]
  exact Finset.sum_eq_zero fun w hw => by rw [hzero z1 w h1 hw, zero_mul]

theorem abs_shiftAmount_le {ρ θ : Vec d → ℝ} (c : Vec d) (H : Terminal d n → ℝ) {w Θ S : ℝ}
    (hθ : IsSmoothAt w Θ θ) (hw : 0 < w) (z z' : Fin d → ℤ)
    (hS : ∀ y, vecNormSq (cellFlux ρ c H z y) ≤ S) :
    |shiftAmount ρ θ c H z z'| ≤ d * (Θ / w) * √S := by
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := closedCell d)
    (C := d * (Θ / w) * √S)
    (f := fun y => vecDot (cellFlux ρ c H z (intVec z' + y)) (vecGrad θ (intVec z' + y)))
    (by rw [volume_closedCell]; exact ENNReal.one_lt_top) fun y _ => by
      rw [Real.norm_eq_abs, vecDot]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ => √S * (Θ / w)) fun i _ => ?_).trans_eq ?_
      · rw [abs_mul]
        refine mul_le_mul ?_ (abs_partial_le hθ hw _ i) (abs_nonneg _) (Real.sqrt_nonneg _)
        exact (abs_le_sqrt_vecNormSq _ i).trans (Real.sqrt_le_sqrt (hS _))
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have e : volume.real (closedCell d) = 1 := by
    rw [Measure.real, volume_closedCell, ENNReal.toReal_one]
  rwa [e, mul_one] at h

/-- The shift is bounded by the local fluxes near the cell. -/
theorem currentNormSq_shift_le {m : ℕ} (X : CutData d n m) (hρ : IsBump X.ρ) {w Θ : ℝ}
    (hθ : IsSmoothAt w Θ X.θ) (hw : 0 < w) (hΘ : 0 ≤ Θ) (z : Fin d → ℤ)
    (S : (Fin d → ℤ) → ℝ) (hS0 : ∀ z1, 0 ≤ S z1)
    (hS : ∀ z1 y, vecNormSq (cellFlux X.ρ X.c (X.H z1) z1 y) ≤ S z1) :
    currentNormSq (X.shift z : Terminal d n → ℝ) ≤
      2 * d * (5 ^ d * d) ^ 2 * 7 ^ d * (Θ / w) ^ 2 * ∑ z1 ∈ latticeBox 3 z, S z1 := by
  have hω := contactArea_pos d n
  set D : ℝ := 5 ^ d * d * (Θ / w) with hD
  have hD0 : 0 ≤ D := mul_nonneg (by positivity) (div_nonneg hΘ hw.le)
  set T : ℝ := ∑ z1 ∈ latticeBox 3 z, √(S z1) with hT
  have hT2 : T ^ 2 ≤ 7 ^ d * ∑ z1 ∈ latticeBox 3 z, S z1 := by
    have h := sq_sum_le_card_mul_sum_sq (s := latticeBox 3 z) (f := fun z1 => √(S z1))
    rw [card_latticeBox_eq, Finset.sum_congr rfl fun z1 _ => Real.sq_sqrt (hS0 z1)] at h
    push_cast at h
    exact h.trans_eq (by norm_num)
  have key : ∀ a : Terminal d n, |X.shift z a| ≤ contactArea d n * (D * T) := by
    intro a
    rw [shift_eq X hρ, abs_neg, abs_mul, abs_mul, abs_of_pos hω]
    have hs : |a.sign| = 1 := by
      unfold Terminal.sign
      split_ifs <;> simp
    rw [hs, one_mul]
    refine mul_le_mul_of_nonneg_left ?_ hω.le
    rw [hT, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z1 _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => d * (Θ / w) * √(S z1)) fun w' _ => ?_).trans_eq ?_
    · rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (abs_pathCrossing_le _ _ _ _)).trans ?_
      exact abs_shiftAmount_le _ _ hθ hw _ _ (hS z1)
    · rw [Finset.sum_const, card_latticeBox_eq, nsmul_eq_mul, hD]
      push_cast
      ring
  have h1 : ∀ a : Terminal d n, ‖X.shift z a‖ ^ 2 / contactArea d n ≤
      contactArea d n * (D * T) ^ 2 := by
    intro a
    rw [div_le_iff₀ hω, Real.norm_eq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (key a) 2).trans_eq ?_
    ring
  refine (Finset.sum_le_sum fun a _ => h1 a).trans ?_
  rw [← Finset.sum_mul, sum_contactArea, mul_pow]
  have h2 := mul_le_mul_of_nonneg_left hT2 (by positivity : (0 : ℝ) ≤ 2 * d * D ^ 2)
  refine (le_of_eq (by ring)).trans (h2.trans_eq ?_)
  rw [hD]
  ring

/-! ## Lipschitz bounds on the terminals -/

theorem bar_lip {w Θ : ℝ} {θ ρ : Vec d → ℝ} (h : IsSmoothAt w Θ θ) (hρ : IsBump ρ) (hw : 0 < w)
    (hΘ : 0 ≤ Θ) (z : Vec d) :
    HasLipBound (fun a : Terminal d n => kernelMean ρ 1 θ (z + a.point)) (d * (Θ / w)) := by
  intro x y
  have h0 : 0 ≤ Θ / w := div_nonneg hΘ hw.le
  refine (abs_sub_le_of_partial convex_univ (fun v _ => differentiable_bar h hρ hw hΘ v) h0
    (fun v _ i => abs_partial_bar_le h hρ hw hΘ v i) (Set.mem_univ _) (Set.mem_univ _)).trans ?_
  rw [add_sub_add_left_eq_sub]
  exact mul_le_mul_of_nonneg_left (norm_le_eucDist _ _) (mul_nonneg d.cast_nonneg h0)

theorem abs_cellFlatVolt_le (b : Vec d) (a : Terminal d n) :
    |cellFlatVolt b a| ≤ d * √(vecNormSq b) := by
  unfold cellFlatVolt vecDot
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => √(vecNormSq b)) fun i _ => ?_).trans_eq ?_
  · rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (abs_le_sqrt_vecNormSq _ i)
    linarith [AdjointObservation.abs_point_le a i]
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem areaNormSq_cellFlatVolt_le (b : Vec d) :
    areaNormSq (cellFlatVolt b : Terminal d n → ℝ) ≤ 2 * d ^ 3 * vecNormSq b := by
  have hω := contactArea_pos d n
  have hb := vecNormSq_nonneg b
  have h : ∀ a : Terminal d n, contactArea d n * ‖cellFlatVolt b a‖ ^ 2 ≤
      contactArea d n * (d ^ 2 * vecNormSq b) := by
    intro a
    refine mul_le_mul_of_nonneg_left ?_ hω.le
    rw [Real.norm_eq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (abs_cellFlatVolt_le b a) 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt hb]
  refine (Finset.sum_le_sum fun a _ => h a).trans_eq ?_
  rw [← Finset.sum_mul, sum_contactArea]
  ring

theorem areaNormSq_add_le (f g : Terminal d n → ℝ) :
    areaNormSq (f + g) ≤ 2 * areaNormSq f + 2 * areaNormSq g := by
  unfold areaNormSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have hω := (contactArea_pos d n).le
  simp only [Pi.add_apply, Real.norm_eq_abs, sq_abs]
  nlinarith [mul_nonneg hω (sq_nonneg (f a - g a))]

theorem currentNormSq_add_le (f g : Terminal d n → ℝ) :
    currentNormSq (f + g) ≤ 2 * currentNormSq f + 2 * currentNormSq g := by
  unfold currentNormSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have hω := contactArea_pos d n
  rw [mul_div_assoc', mul_div_assoc', ← add_div]
  refine div_le_div_of_nonneg_right ?_ hω.le
  simp only [Pi.add_apply, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (f a - g a)]

/-! ## The two prices on one cell -/

/-- The price of the first pair, from the third clause of C11a. -/
theorem first_price_le (hd : 1 ≤ d) {c U H w Θ : ℝ} {A : CellMap d n} (hn : IsNetwork A)
    (hi : IsIrreducible A) (hc : 1 ≤ c) (hU : 1 ≤ U) (hH : 1 ≤ H)
    (h3 : ∀ (ξ v h : Terminal d n → ℝ) (s b : ℝ), (∀ a, |ξ a| ≤ s) → 0 ≤ b → HasLipBound ξ b →
      IsZeroTotal h → √(centeredPrice U A (ξ * v) (ξ * h)) ≤
        c * (s + H ^ c * √U * b) * √(unitPrice U A v h) + c * H ^ c * b * √(areaNormSq v))
    {θ ρ : Vec d → ℝ} (hθ : IsSmoothAt w Θ θ) (hρ : IsBump ρ) (hUw : √U ≤ w) (hΘ : 0 ≤ Θ)
    (z a₀ : Vec d) (f₁ f₂ g v : Terminal d n → ℝ) (κ : ℝ)
    (hvf : v = fun a => (f₁ + f₂) a + κ) (hvg : v = g + cellFlatVolt a₀) :
    centeredPrice U A (fun a => kernelMean ρ 1 θ (z + a.point) * v a)
        (fun a => kernelMean ρ 1 θ (z + a.point) *
          (√U • (A *ᵥ f₁ - Aᵀ *ᵥ f₂)) a) ≤
      8 * c ^ 2 * (1 + d) ^ 2 * d ^ 3 * Θ ^ 2 * H ^ (2 * c) *
        (energy A f₁ + energy A f₂ + areaNormSq g / U + vecNormSq a₀ / U) := by
  have hU0 : 0 < U := by linarith
  have hsU : 0 < √U := Real.sqrt_pos.2 hU0
  have hsU1 : 1 ≤ √U := Real.one_le_sqrt.2 hU
  have hw : 0 < w := hsU.trans_le hUw
  have hH0 : 0 ≤ H := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hHc : 1 ≤ H ^ c := Real.one_le_rpow hH hc0
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨hz, -, hQ, -⟩ := WalkW10.price_exchange_pair hn hi f₁ f₂
  set h : Terminal d n → ℝ := √U • (A *ᵥ f₁ - Aᵀ *ᵥ f₂) with hh
  have hhz : IsZeroTotal h := PriceN2.isZeroTotal_smul hz _
  have hQv : unitPrice U A v h = 2 * energy A f₁ + 2 * energy A f₂ := by
    rw [unitPrice, hh, smul_smul, inv_mul_cancel₀ hsU.ne', one_smul, hvf,
      PriceN2.price_add_const hn, hQ]
  set b : ℝ := d * (Θ / w) with hb
  have hb0 : 0 ≤ b := mul_nonneg d.cast_nonneg (div_nonneg hΘ hw.le)
  have h4 := h3 (fun a => kernelMean ρ 1 θ (z + a.point)) v h Θ b
    (fun a => abs_bar_le hθ hρ _) hb0 (bar_lip hθ hρ hw hΘ z) hhz
  have hbU : b * √U ≤ d * Θ := by
    rw [hb, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ d.cast_nonneg
    rw [div_mul_eq_mul_div, div_le_iff₀ hw]
    exact mul_le_mul_of_nonneg_left hUw hΘ
  have hbU' : b ≤ d * Θ / √U := by
    rw [le_div_iff₀ hsU]
    exact hbU
  set Q := unitPrice U A v h with hQdef
  have hE1 : 0 ≤ energy A f₁ := hn.energy_nonneg _
  have hE2 : 0 ≤ energy A f₂ := hn.energy_nonneg _
  have hQ0 : 0 ≤ Q := by rw [hQv]; linarith
  have har : 0 ≤ areaNormSq v := by
    unfold areaNormSq
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (contactArea_pos d n).le (sq_nonneg _)
  set K : ℝ := c * (1 + d) * Θ * H ^ c with hK
  have hK0 : 0 ≤ K := by
    have : 0 ≤ H ^ c := Real.rpow_nonneg hH0 _
    positivity
  have hle : √(centeredPrice U A (fun a => kernelMean ρ 1 θ (z + a.point) * v a)
      (fun a => kernelMean ρ 1 θ (z + a.point) * h a)) ≤
      K * (√Q + √(areaNormSq v / U)) := by
    refine le_trans h4 ?_
    rw [mul_add K]
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) ?_
    · have h5 : H ^ c * √U * b ≤ H ^ c * (d * Θ) := by
        rw [mul_assoc, mul_comm (√U)]
        exact mul_le_mul_of_nonneg_left hbU (by linarith)
      have h6 : Θ ≤ H ^ c * Θ := le_mul_of_one_le_left hΘ hHc
      have h7 := mul_le_mul_of_nonneg_left (add_le_add h6 h5) hc0
      refine h7.trans_eq ?_
      rw [hK]
      ring
    · rw [Real.sqrt_div' _ hU0.le]
      have h5 : c * H ^ c * b ≤ K / √U := by
        refine (mul_le_mul_of_nonneg_left hbU' (mul_nonneg hc0 (by linarith))).trans ?_
        rw [hK, mul_div_assoc']
        refine div_le_div_of_nonneg_right ?_ hsU.le
        have h6 : (d : ℝ) * (c * Θ * H ^ c) ≤ (1 + d) * (c * Θ * H ^ c) :=
          mul_le_mul_of_nonneg_right (by linarith)
            (mul_nonneg (mul_nonneg hc0 hΘ) (by linarith))
        nlinarith [h6]
      refine (mul_le_mul_of_nonneg_right h5 (Real.sqrt_nonneg _)).trans_eq ?_
      ring
  have hsq := (Real.sqrt_le_left (mul_nonneg hK0
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))).1 hle
  have har' : areaNormSq v ≤ 2 * areaNormSq g + 2 * (2 * d ^ 3 * vecNormSq a₀) := by
    rw [hvg]
    refine (areaNormSq_add_le _ _).trans ?_
    linarith [areaNormSq_cellFlatVolt_le (n := n) a₀]
  have hg0 : 0 ≤ areaNormSq g := by
    unfold areaNormSq
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (contactArea_pos d n).le (sq_nonneg _)
  have ha0 := vecNormSq_nonneg a₀
  have hd3 : (1 : ℝ) ≤ d ^ 3 := one_le_pow₀ hd1
  have hsum : Q + areaNormSq v / U ≤
      4 * d ^ 3 * (energy A f₁ + energy A f₂ + areaNormSq g / U + vecNormSq a₀ / U) := by
    have h5 : areaNormSq v / U ≤ 2 * (areaNormSq g / U) + 4 * d ^ 3 * (vecNormSq a₀ / U) := by
      refine (div_le_div_of_nonneg_right har' hU0.le).trans_eq ?_
      ring
    have h6 : 0 ≤ areaNormSq g / U := div_nonneg hg0 hU0.le
    have h7 : 0 ≤ vecNormSq a₀ / U := div_nonneg ha0 hU0.le
    rw [hQv]
    nlinarith [mul_le_mul_of_nonneg_right hd3 (add_nonneg (add_nonneg hE1 hE2) h6)]
  have h8 : (√Q + √(areaNormSq v / U)) ^ 2 ≤ 2 * (Q + areaNormSq v / U) := by
    have e1 := Real.sq_sqrt hQ0
    have e2 := Real.sq_sqrt (div_nonneg har hU0.le)
    nlinarith [sq_nonneg (√Q - √(areaNormSq v / U))]
  refine hsq.trans ?_
  have hHH : (H ^ c) ^ 2 = H ^ (2 * c) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hH0, mul_comm]
    norm_num
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (h8.trans (mul_le_mul_of_nonneg_left hsum zero_le_two))
    (sq_nonneg K)).trans_eq ?_
  rw [hK, mul_pow, hHH]
  ring

/-- The price of the local terms, from the second clause of C11a. -/
theorem second_price_le (hd : 1 ≤ d) {m : ℕ} (X : CutData d n m) (hρ : IsBump X.ρ)
    {c U H w Θ : ℝ} {A : CellMap d n} (hc : 1 ≤ c) (hH : 1 ≤ H)
    (h2 : ∀ (ℓ r : Terminal d n → ℝ) (b : ℝ), 0 ≤ b → HasLipBound ℓ b →
      centeredPrice U A ℓ r ≤ c * H ^ c * (b ^ 2 + currentNormSq r))
    (hθ : IsSmoothAt w Θ X.θ) (hw : 0 < w) (hΘ : 0 ≤ Θ) (z : Fin d → ℤ)
    (S : (Fin d → ℤ) → ℝ) (hS0 : ∀ z1, 0 ≤ S z1)
    (hS : ∀ z1 y, vecNormSq (cellFlux X.ρ X.c (X.H z1) z1 y) ≤ S z1) :
    centeredPrice U A
        (fun a => (X.θ (intVec z) - kernelMean X.ρ 1 X.θ (intVec z + a.point)) *
          cellFlatVolt X.a a)
        (fun a => (X.θ (intVec z) - kernelMean X.ρ 1 X.θ (intVec z + a.point)) *
          flatCurrent X.c a + X.shift z a) ≤
      c * (16 * d ^ 4 + 2 * (2 * d * (5 ^ d * d) ^ 2 * 7 ^ d)) * (Θ / w) ^ 2 * H ^ c *
        (vecNormSq X.a + vecNormSq X.c + ∑ z1 ∈ latticeBox 3 z, S z1) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hH0 : 0 ≤ H := by linarith
  have hc0 : 0 ≤ c := by linarith
  have h0 : 0 ≤ Θ / w := div_nonneg hΘ hw.le
  set ξ : Terminal d n → ℝ := fun a =>
    X.θ (intVec z) - kernelMean X.ρ 1 X.θ (intVec z + a.point) with hξ
  set s : ℝ := 3 / 2 * d * (Θ / w) with hs
  have hs0 : 0 ≤ s := mul_nonneg (by positivity) h0
  have hξs : ∀ a, |ξ a| ≤ s := by
    intro a
    rw [hξ, abs_sub_comm]
    refine abs_bar_sub_le hθ hρ hw hΘ (intVec z) fun i => ?_
    exact AdjointObservation.abs_point_le a i
  have hna := Real.sqrt_nonneg (vecNormSq X.a)
  set b : ℝ := 4 * d ^ 2 * (Θ / w) * √(vecNormSq X.a) with hb
  have hb0 : 0 ≤ b := mul_nonneg (mul_nonneg (by positivity) h0) hna
  have hlip : HasLipBound (fun a => ξ a * cellFlatVolt X.a a) b := by
    intro x y
    have e : ξ x * cellFlatVolt X.a x - ξ y * cellFlatVolt X.a y =
        ξ x * (cellFlatVolt X.a x - cellFlatVolt X.a y) +
          cellFlatVolt X.a y * (ξ x - ξ y) := by ring
    have h1 := WalkW10.hasLipBound_cellFlatVolt X.a x y
    have h3 : |ξ x - ξ y| ≤ d * (Θ / w) * eucDist x.point y.point := by
      have h4 := bar_lip (n := n) hθ hρ hw hΘ (intVec z) y x
      have e2 : ξ x - ξ y = kernelMean X.ρ 1 X.θ (intVec z + y.point) -
          kernelMean X.ρ 1 X.θ (intVec z + x.point) := by
        simp only [hξ]; ring
      rw [e2]
      refine h4.trans_eq ?_
      rw [eucDist, eucDist]
      congr 2
      simp only [vecNormSq, vecDot, Pi.sub_apply]
      exact Finset.sum_congr rfl fun i _ => by ring
    have he := eucDist_nonneg x.point y.point
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    refine (add_le_add (mul_le_mul (hξs x) h1 (abs_nonneg _) hs0)
      (mul_le_mul (abs_cellFlatVolt_le X.a y) h3 (abs_nonneg _)
        (mul_nonneg d.cast_nonneg hna))).trans ?_
    have h5 : 3 / 2 * (d : ℝ) + d ^ 2 ≤ 4 * d ^ 2 := by nlinarith
    have h6 := mul_le_mul_of_nonneg_right h5 (mul_nonneg (mul_nonneg h0 hna) he)
    refine le_trans (le_of_eq ?_) (h6.trans_eq ?_)
    · rw [hs]; ring
    · rw [hb]; ring
  have h5 := h2 (fun a => ξ a * cellFlatVolt X.a a)
    (fun a => ξ a * flatCurrent X.c a + X.shift z a) b hb0 hlip
  refine h5.trans ?_
  have hflat : currentNormSq (fun a => ξ a * flatCurrent X.c a) ≤
      s ^ 2 * (2 * vecNormSq X.c) := by
    rw [← WalkW10.currentNormSq_flatCurrent (n := n) X.c]
    unfold currentNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have hω := contactArea_pos d n
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hω.le
    rw [norm_mul, mul_pow]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (sq_nonneg _)
    exact hξs a
  have hsh := currentNormSq_shift_le X hρ hθ hw hΘ z S hS0 hS
  have hcur := currentNormSq_add_le (fun a => ξ a * flatCurrent X.c a) (X.shift z)
  have e : ((fun a => ξ a * flatCurrent X.c a) + X.shift z : Terminal d n → ℝ) =
      fun a => ξ a * flatCurrent X.c a + X.shift z a := rfl
  rw [e] at hcur
  have hna2 := vecNormSq_nonneg X.a
  have hnc2 := vecNormSq_nonneg X.c
  set T := ∑ z1 ∈ latticeBox 3 z, S z1 with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun z1 _ => hS0 z1
  set N : ℝ := 2 * d * (5 ^ d * d) ^ 2 * 7 ^ d with hN
  have hN0 : 0 ≤ N := by positivity
  have hb2 : b ^ 2 = 16 * d ^ 4 * (Θ / w) ^ 2 * vecNormSq X.a := by
    rw [hb, mul_pow, Real.sq_sqrt hna2]; ring
  have htot : b ^ 2 + currentNormSq (fun a => ξ a * flatCurrent X.c a + X.shift z a) ≤
      (16 * d ^ 4 + 2 * N) * (Θ / w) ^ 2 * (vecNormSq X.a + vecNormSq X.c + T) := by
    have h6 : s ^ 2 * (2 * vecNormSq X.c) = 9 / 2 * d ^ 2 * (Θ / w) ^ 2 * vecNormSq X.c := by
      rw [hs]; ring
    have h7 : 9 * (d : ℝ) ^ 2 ≤ 16 * d ^ 4 := by
      have h8 : (1 : ℝ) ≤ d ^ 2 := one_le_pow₀ hd1
      nlinarith [mul_le_mul_of_nonneg_left h8 (sq_nonneg (d : ℝ))]
    have hq : 0 ≤ (Θ / w) ^ 2 := sq_nonneg _
    have h9 := mul_le_mul_of_nonneg_right h7 (mul_nonneg hq hnc2)
    have p1 : 0 ≤ 2 * N * (Θ / w) ^ 2 * vecNormSq X.a :=
      mul_nonneg (mul_nonneg (by positivity) hq) hna2
    have p2 : 0 ≤ 2 * N * (Θ / w) ^ 2 * vecNormSq X.c :=
      mul_nonneg (mul_nonneg (by positivity) hq) hnc2
    have p3 : 0 ≤ 16 * (d : ℝ) ^ 4 * (Θ / w) ^ 2 * T :=
      mul_nonneg (mul_nonneg (by positivity) hq) hT0
    have e3 : (16 * (d : ℝ) ^ 4 + 2 * N) * (Θ / w) ^ 2 * (vecNormSq X.a + vecNormSq X.c + T) =
        16 * d ^ 4 * (Θ / w) ^ 2 * vecNormSq X.a + 16 * d ^ 4 * ((Θ / w) ^ 2 * vecNormSq X.c) +
          2 * N * (Θ / w) ^ 2 * T + (2 * N * (Θ / w) ^ 2 * vecNormSq X.a +
          2 * N * (Θ / w) ^ 2 * vecNormSq X.c + 16 * d ^ 4 * (Θ / w) ^ 2 * T) := by ring
    have h10 : 2 * currentNormSq (X.shift z : Terminal d n → ℝ) ≤ 2 * N * (Θ / w) ^ 2 * T := by
      refine (mul_le_mul_of_nonneg_left hsh zero_le_two).trans_eq ?_
      rw [hN]; ring
    rw [hb2, e3]
    linarith
  refine (mul_le_mul_of_nonneg_left htot (mul_nonneg hc0 (Real.rpow_nonneg hH0 _))).trans_eq ?_
  ring

end HDHC.K9
