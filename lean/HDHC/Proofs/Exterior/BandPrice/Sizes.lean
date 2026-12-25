module

public import HDHC.Proofs.Exterior.BandPrice.Size

/-!
# Moments of the size of a band

Helper of `BandPrice.Stmt`. A weighted second moment of the size of the band follows from the
weighted second moments of the derivatives of order at most `N + d` of the two means at all points;
a moment of order `2p` follows from the weighted ones.
-/

public section

open MeasureTheory Matrix Set
open scoped ENNReal ContDiff

namespace HDHC.X8

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

omit [CompleteSpace E] in
theorem measurable_cellSupE_coordDeriv {g : Ω → Vec d → E} (hg : ∀ o, ContDiff ℝ ∞ (g o))
    (hm : ∀ y, Measurable fun o => g o y) (L : Mat d) {k : ℕ} (j : Fin k → Fin d) :
    Measurable fun p : Ω × Vec d => cellSupE (coordDeriv L j (g p.1)) p.2 :=
  measurable_cellSupE (f := fun o => coordDeriv L j (g o))
    (fun o => continuous_coordDeriv (hg o) L j) fun y => measurable_coordDeriv L hg hm j y

omit [CompleteSpace E] in
theorem measurable_cellSize {χ : Vec d → ℝ} (hχ : IsBump χ) (L : Mat d) (M : Fin 2 → Mat d)
    (N : ℕ) {Z : Ω → Vec d → E}
    (hs : ∀ i o, ContDiff ℝ ∞ (kernelMean χ (M i) (Z o)))
    (hm : ∀ i y, Measurable fun o => kernelMean χ (M i) (Z o) y) (a : Vec d) :
    Measurable fun o => cellSize χ L M N (Z o) a := by
  unfold cellSize
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ =>
    Finset.measurable_sum _ fun j _ => ?_
  have h1 := measurable_cellSupE_coordDeriv (hs i) (hm i) L j
  have h2 := X6.measurable_segAvg (χ := χ) hχ.contDiff.continuous (M i.rev)
    (g := fun o => cellSupE (coordDeriv L j (kernelMean χ (M i) (Z o)))) h1
  exact ((h1.comp (measurable_prodMk_right (y := a)) :)).add
    ((h2.comp (measurable_prodMk_right (y := a)) :))

/-- **A weighted second moment of the size** from the derivatives at points. -/
theorem exists_cellSize_sq_le (d N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω]
    {Q : Measure Ω} [SFinite Q] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {χ : Vec d → ℝ}, IsBump χ → ∀ {M : Fin 2 → Mat d}, (∀ i, (M i).PosDef) →
    ∀ {Z : Ω → Vec d → E}, (∀ i o, ContDiff ℝ ∞ (kernelMean χ (M i) (Z o))) →
    (∀ i y, Measurable fun o => kernelMean χ (M i) (Z o) y) →
    ∀ {L : Mat d}, L.PosDef → HasRadiusGE L 1 → ∀ {W : Ω → ℝ≥0∞}, Measurable W → ∀ {T : ℝ≥0∞},
    (∀ i, ∀ m ≤ N + d, ∀ (j : Fin m → Fin d) (y : Vec d),
      ∫⁻ o, W o * ‖coordDeriv L j (kernelMean χ (M i) (Z o)) y‖ₑ ^ 2 ∂Q ≤ T) →
    ∀ a : Vec d, ∫⁻ o, W o * cellSize χ L M N (Z o) a ^ 2 ∂Q ≤ ENNReal.ofReal C * T := by
  obtain ⟨Cs, hCs, hsup⟩ := exists_supMoment d N
  set I := Σ _ : Fin 2, Σ k : Fin (N + 1), (Fin k → Fin d) with hI
  set c : ℝ := (Fintype.card (I × Bool) : ℝ) with hc
  refine ⟨c * c * Cs, by positivity, ?_⟩
  intro Ω _ Q _ E _ _ _ _ _ _ χ hχ M hM Z hs hm L hL hrad W hW T hT a
  set f : I × Bool → Ω → ℝ≥0∞ := fun x o =>
    if x.2 then cellSupE (coordDeriv L x.1.2.2 (kernelMean χ (M x.1.1) (Z o))) a
    else X6.segAvg χ (M x.1.1.rev)
      (cellSupE (coordDeriv L x.1.2.2 (kernelMean χ (M x.1.1) (Z o)))) a with hf
  have hsum : ∀ o, cellSize χ L M N (Z o) a = ∑ x, f x o := by
    intro o
    rw [Fintype.sum_prod_type, cellSize]
    simp only [hf, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_sigma, Finset.sum_range]
  have hm1 : ∀ (i : Fin 2) {k : ℕ} (j : Fin k → Fin d),
      Measurable fun p : Ω × Vec d => cellSupE (coordDeriv L j (kernelMean χ (M i) (Z p.1))) p.2 :=
    fun i k j => measurable_cellSupE_coordDeriv (hs i) (hm i) L j
  have hfm : ∀ x, Measurable (f x) := by
    rintro ⟨x, b⟩
    cases b
    · simp only [hf, Bool.false_eq_true, ite_false]
      have h := X6.measurable_segAvg (χ := χ) hχ.contDiff.continuous (M x.1.rev)
        (g := fun o => cellSupE (coordDeriv L x.2.2 (kernelMean χ (M x.1) (Z o)))) (hm1 x.1 x.2.2)
      exact (h.comp (measurable_prodMk_right (y := a)) :)
    · simp only [hf, ite_true]
      exact ((hm1 x.1 x.2.2).comp (measurable_prodMk_right (y := a)) :)
  have hb : ∀ (i : Fin 2), ∀ k ≤ N, ∀ (j : Fin k → Fin d) (b : Vec d),
      ∫⁻ o, W o * cellSupE (coordDeriv L j (kernelMean χ (M i) (Z o))) b ^ 2 ∂Q ≤
        ENNReal.ofReal Cs * T := fun i k hk j b =>
    hsup (g := fun o => kernelMean χ (M i) (Z o)) (hs i) (hm i) hL hrad hW (hT i) k hk j b
  have hterm : ∀ x, ∫⁻ o, W o * f x o ^ (2 : ℝ) ∂Q ≤ ENNReal.ofReal Cs * T := by
    rintro ⟨x, b⟩
    have hk : (x.2.1 : ℕ) ≤ N := by omega
    cases b
    · simp only [hf, Bool.false_eq_true, ite_false]
      exact lintegral_rpow_segAvg_le hχ (hM _) hW (hm1 x.1 x.2.2) one_le_two fun b => by
        simp only [ENNReal.rpow_two]
        exact hb x.1 _ hk x.2.2 b
    · simp only [hf, ite_true, ENNReal.rpow_two]
      exact hb x.1 _ hk x.2.2 a
  have h := lintegral_rpow_sum_le (Q := Q) Finset.univ hW (f := f) (fun x _ => hfm x) one_le_two
    fun x _ => hterm x
  simp only [ENNReal.rpow_two] at h
  norm_num only at h
  simp only [ENNReal.rpow_one, Finset.card_univ] at h
  simp only [hsum]
  refine h.trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), hc,
    ENNReal.ofReal_natCast]
  ring

/-- A moment of order `2p` from the second moments with all weights. -/
theorem lintegral_rpow_le_of_weighted {Q : Measure Ω} [IsProbabilityMeasure Q] {X : Ω → ℝ≥0∞}
    (hX : Measurable X) {p q : ℝ} (hpq : p.HolderConjugate q) {C : ℝ≥0∞}
    (h : ∀ W : Ω → ℝ≥0∞, Measurable W →
      ∫⁻ o, W o * X o ^ 2 ∂Q ≤ C * (∫⁻ o, W o ^ q ∂Q) ^ (1 / q)) :
    ∫⁻ o, (X o ^ 2) ^ p ∂Q ≤ C ^ p := by
  have hp0 : 0 < p := hpq.pos
  have hp1 : 1 < p := hpq.lt
  have hq0 : 0 < q := hpq.symm.pos
  -- the truncated moments
  have key : ∀ n : ℕ, ∫⁻ o, (min (X o) n ^ 2) ^ p ∂Q ≤ C ^ p := by
    intro n
    set m : Ω → ℝ≥0∞ := fun o => min (X o) n with hm
    have hmm : Measurable m := hX.min measurable_const
    set I := ∫⁻ o, (m o ^ 2) ^ p ∂Q with hI
    have hIfin : I ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := ((n : ℝ≥0∞) ^ 2) ^ p) (ENNReal.rpow_ne_top_of_nonneg hp0.le
        (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))) ?_
      refine (lintegral_mono (g := fun _ => ((n : ℝ≥0∞) ^ 2) ^ p) fun o => ?_).trans (by simp)
      exact ENNReal.rpow_le_rpow (pow_le_pow_left' (min_le_right _ _) 2) hp0.le
    set W : Ω → ℝ≥0∞ := fun o => (m o ^ 2) ^ (p - 1) with hW
    have hWm : Measurable W := (hmm.pow_const 2).pow_const _
    have hWq : ∀ o, W o ^ q = (m o ^ 2) ^ p := by
      intro o
      rw [hW]
      dsimp only
      rw [← ENNReal.rpow_mul, hpq.sub_one_mul_conj]
    have h1 : I ≤ C * I ^ (1 / q) := by
      have h2 : I ≤ ∫⁻ o, W o * X o ^ 2 ∂Q := by
        refine lintegral_mono fun o => ?_
        have e : (m o ^ 2) ^ p = W o * m o ^ 2 := by
          rw [hW]
          dsimp only
          conv_rhs => arg 2; rw [← ENNReal.rpow_one (m o ^ 2)]
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, sub_add_cancel]
        rw [e]
        exact mul_le_mul_right (pow_le_pow_left' (min_le_left _ _) 2) _
      refine h2.trans ((h W hWm).trans_eq ?_)
      rw [lintegral_congr hWq]
    rcases eq_or_ne I 0 with h0 | h0
    · rw [h0]
      exact zero_le
    have h3 : I ^ (1 / p) ≤ C := by
      have h4 : I ^ (1 / p) * I ^ (1 / q) = I := by
        rw [← ENNReal.rpow_add _ _ h0 hIfin, one_div, one_div, hpq.inv_add_inv_eq_one,
          ENNReal.rpow_one]
      have h5 : I ^ (1 / q) ≠ 0 := by
        simp [ENNReal.rpow_eq_zero_iff, h0, hIfin]
      have h6 : I ^ (1 / q) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (by positivity) hIfin
      refine (ENNReal.mul_le_mul_iff_left h5 h6).1 ?_
      rw [h4]
      exact h1
    have h7 := ENNReal.rpow_le_rpow h3 hp0.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at h7
  -- monotone convergence
  have hsup : ∀ o, (X o ^ 2) ^ p = ⨆ n : ℕ, (min (X o) n ^ 2) ^ p := by
    intro o
    have h1 : ⨆ n : ℕ, min (X o) n = X o := by
      rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
    have hmono : Monotone fun x : ℝ≥0∞ => (x ^ 2) ^ p := fun x y hxy =>
      ENNReal.rpow_le_rpow (pow_le_pow_left' hxy 2) hp0.le
    have hcont : Continuous fun x : ℝ≥0∞ => (x ^ 2) ^ p :=
      (ENNReal.continuous_rpow_const).comp (ENNReal.continuous_pow 2)
    have h2 := hmono.map_iSup_of_continuousAt (g := fun n : ℕ => min (X o) n)
      hcont.continuousAt (by simp [hp0])
    rw [h1] at h2
    exact h2
  rw [lintegral_congr hsup, lintegral_iSup (fun n => ?_) fun a b hab o => ?_]
  · exact iSup_le key
  · exact ((hX.min measurable_const).pow_const 2).pow_const _
  · exact ENNReal.rpow_le_rpow
      (pow_le_pow_left' (min_le_min le_rfl (Nat.cast_le.2 hab)) 2) hp0.le

end HDHC.X8
