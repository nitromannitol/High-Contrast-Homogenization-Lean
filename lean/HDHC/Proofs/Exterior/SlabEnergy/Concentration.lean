module

public import HDHC.Proofs.Compact.RandomIntegral
import HDHC.Proofs.Exterior.BoundedSumTail

/-!
# Concentration of the slab energies

The concentration step in the proof of Proposition E41, without the geometry: variables `B j y`,
one family for each slab `j`, independent within each of `N` colour classes, with small sum of means
and bounds for all moments. They are truncated at `M`, the bounded sums have exponential tails, and
the maximum over the slabs is taken.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC.ExtF

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- The sum of the truncated variables is large with small probability. -/
theorem prob_sum_min_le [IsProbabilityMeasure P] {Y : Type} [Fintype Y] (B : Y → Ω → ℝ≥0∞)
    (hB : ∀ y, Measurable (B y)) {N : ℕ} (col : Y → Fin N)
    (hind : ∀ c, iIndepFun (fun y : {y // col y = c} => B y) P) {M s : ℝ} (hM : 0 < M)
    (hs : 0 ≤ s) (hE : ∑ y, ∫⁻ ω, B y ω ∂P ≤ ENNReal.ofReal (s / 4)) :
    P {ω | ENNReal.ofReal (N * s) < ∑ y, min (B y ω) (ENNReal.ofReal M)} ≤
      ENNReal.ofReal (N * Real.exp (-(s / (2 * M)))) := by
  classical
  set X : Y → Ω → ℝ := fun y ω => (min (B y ω) (ENNReal.ofReal M)).toReal with hX
  have hfin : ∀ y ω, min (B y ω) (ENNReal.ofReal M) ≠ ∞ := fun y ω =>
    ((min_le_right _ _).trans_lt ENNReal.ofReal_lt_top).ne
  have hXm : ∀ y, Measurable (X y) := fun y => ((hB y).min measurable_const).ennreal_toReal
  have hXb : ∀ y ω, 0 ≤ X y ω ∧ X y ω ≤ M := fun y ω =>
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal hM.le (min_le_right _ _)⟩
  have hsub : {ω | ENNReal.ofReal (N * s) < ∑ y, min (B y ω) (ENNReal.ofReal M)} ⊆
      ⋃ c ∈ (Finset.univ : Finset (Fin N)), {ω | s ≤ ∑ y : {y // col y = c}, X y ω} := by
    intro ω hω
    by_contra hcon
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, not_exists, Set.mem_ofPred_eq,
      not_le] at hcon
    refine not_le_of_gt (show ENNReal.ofReal (N * s) < _ from hω) ?_
    have h1 : ∑ y, min (B y ω) (ENNReal.ofReal M) = ENNReal.ofReal (∑ y, X y ω) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun y _ => (hXb y ω).1]
      exact Finset.sum_congr rfl fun y _ => (ENNReal.ofReal_toReal (hfin y ω)).symm
    rw [h1]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Fintype.sum_fiberwise col fun y => X y ω]
    refine (Finset.sum_le_sum fun c _ => (hcon c).le).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hclass : ∀ c : Fin N, P {ω | s ≤ ∑ y : {y // col y = c}, X y ω} ≤
      ENNReal.ofReal (Real.exp (-(s / (2 * M)))) := by
    intro c
    have hi : iIndepFun (fun y : {y // col y = c} => X y) P :=
      (hind c).comp (fun _ b => (min b (ENNReal.ofReal M)).toReal)
        fun _ => (measurable_id.min measurable_const).ennreal_toReal
    refine (BoundedSumTail.proof Ω {y // col y = c} P (fun y => X y) M hM (fun y => hXm y) hi
      (fun y ω => hXb y ω) s).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    have hmean : ∑ y : {y // col y = c}, ∫ ω, X y ω ∂P ≤ s / 4 := by
      have h1 : ∀ y, ∫ ω, X y ω ∂P ≤ (∫⁻ ω, B y ω ∂P).toReal := fun y => by
        have hne : ∫⁻ ω, B y ω ∂P ≠ ∞ := by
          refine ((Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ y)).trans_lt
            (hE.trans_lt ENNReal.ofReal_lt_top)).ne
        rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => (hXb y ω).1)
          (hXm y).aestronglyMeasurable]
        refine ENNReal.toReal_mono hne (lintegral_mono fun ω => ?_)
        exact (ENNReal.ofReal_toReal (hfin y ω)).le.trans (min_le_left _ _)
      refine (Finset.sum_le_sum fun (y : {y // col y = c}) _ => h1 y.1).trans ?_
      have hne : ∀ y, ∫⁻ ω, B y ω ∂P ≠ ∞ := fun y =>
        ((Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ y)).trans_lt
          (hE.trans_lt ENNReal.ofReal_lt_top)).ne
      rw [← ENNReal.toReal_sum fun (y : {y // col y = c}) _ => hne y.1]
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans ?_ hE)
      rw [← Finset.sum_subtype (Finset.univ.filter fun y => col y = c) (p := fun y => col y = c)
        (by simp) fun y => ∫⁻ ω, B y ω ∂P]
      exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have h2 : -(s / (2 * M)) = (2 * (s / 4) - s) / M := by ring
    rw [h2]
    gcongr
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun c _ => hclass c).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- The maximum of bounded variables that are rarely larger than `a`. -/
theorem lqNorm_sup_le_of_prob [IsProbabilityMeasure P] {J : Type} [Fintype J]
    (T : J → Ω → ℝ≥0∞) (hT : ∀ j, Measurable (T j)) {a R π : ℝ≥0∞} (hR : ∀ j ω, T j ω ≤ R)
    (hRt : R ≠ ∞) (hπ : ∀ j, P {ω | a < T j ω} ≤ π) {q : ℝ} (hq : 1 ≤ q) :
    lqNorm q (fun ω => ⨆ j, T j ω) P ≤ a + R * (Fintype.card J * π) ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  set E : Set Ω := ⋃ j, {ω | a < T j ω} with hE
  have hEm : MeasurableSet E :=
    MeasurableSet.iUnion fun j => measurableSet_lt measurable_const (hT j)
  have hpt : ∀ ω, (⨆ j, T j ω) ≤ a + R * E.indicator 1 ω := by
    intro ω
    refine iSup_le fun j => ?_
    by_cases h : a < T j ω
    · have hω : ω ∈ E := Set.mem_iUnion.2 ⟨j, h⟩
      rw [Set.indicator_of_mem hω, Pi.one_apply, mul_one]
      exact (hR j ω).trans le_add_self
    · exact (not_lt.1 h).trans le_self_add
  have hind : lqNorm q (E.indicator (1 : Ω → ℝ≥0∞)) P = P E ^ (1 / q) := by
    have h1 : (fun ω => E.indicator (1 : Ω → ℝ≥0∞) ω ^ q) = E.indicator 1 := by
      funext ω
      by_cases h : ω ∈ E
      · simp [Set.indicator_of_mem h]
      · simp [Set.indicator_of_notMem h, ENNReal.zero_rpow_of_pos hq0]
    rw [lqNorm, h1, lintegral_indicator_one hEm]
  have hPE : P E ≤ Fintype.card J * π := by
    refine (measure_iUnion_fintype_le P _).trans ((Finset.sum_le_sum fun j _ => hπ j).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine (lqNorm_mono hq0.le hpt).trans ?_
  refine (lqNorm_add_le hq aemeasurable_const
    ((measurable_one.indicator hEm).const_mul R).aemeasurable).trans ?_
  rw [lqNorm_const hq0, lqNorm_const_mul hq0 hRt, hind]
  exact add_le_add le_rfl
    (mul_le_mul_right (ENNReal.rpow_le_rpow hPE (one_div_nonneg.2 hq0.le)) _)

/-- A variable is at most its truncation plus a high power. -/
theorem le_min_add_pow_div (b : ℝ≥0∞) {M : ℝ≥0∞} (hM0 : M ≠ 0) (hMt : M ≠ ∞) (L : ℕ) :
    b ≤ min b M + b ^ (L + 1) / M ^ L := by
  by_cases h : b ≤ M
  · rw [min_eq_left h]; exact le_self_add
  · refine le_trans ?_ le_add_self
    rw [ENNReal.le_div_iff_mul_le (Or.inl (pow_ne_zero _ hM0)) (Or.inl (ENNReal.pow_ne_top hMt)),
      pow_succ']
    exact mul_le_mul_right (pow_le_pow_left₀ zero_le (not_le.1 h).le L) b

/-- The norm of a power. -/
theorem lqNorm_pow {q : ℝ} (hq : 0 < q) (f : Ω → ℝ≥0∞) (L : ℕ) :
    lqNorm q (fun ω => f ω ^ (L + 1)) P = lqNorm (q * (L + 1 : ℕ)) f P ^ (L + 1) := by
  have hL : (0 : ℝ) < (L + 1 : ℕ) := by positivity
  have h1 : (fun ω => (f ω ^ (L + 1)) ^ q) = fun ω => f ω ^ (q * (L + 1 : ℕ)) := by
    funext ω
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_comm]
  rw [lqNorm, lqNorm, h1, ← ENNReal.rpow_natCast _ (L + 1), ← ENNReal.rpow_mul]
  congr 1
  field_simp

/-- The maximum over the slabs of the sums: truncated part, tail and excess. -/
theorem lqNorm_sup_sum_le [IsProbabilityMeasure P] {J Y : Type} [Fintype J] [Fintype Y]
    (B : J → Y → Ω → ℝ≥0∞) (hB : ∀ j y, Measurable (B j y)) {N : ℕ} (col : Y → Fin N)
    (hind : ∀ j c, iIndepFun (fun y : {y // col y = c} => B j y) P) {M s : ℝ} (hM : 0 < M)
    (hs : 0 ≤ s) (hE : ∀ j, ∑ y, ∫⁻ ω, B j y ω ∂P ≤ ENNReal.ofReal (s / 4)) {q : ℝ}
    (hq : 1 ≤ q) (L : ℕ) (F : ℝ≥0∞)
    (hF : ∀ j y, lqNorm (q * (L + 1 : ℕ)) (B j y) P ≤ F) :
    lqNorm q (fun ω => ⨆ j, ∑ y, B j y ω) P ≤
      ENNReal.ofReal (N * s) +
        ENNReal.ofReal (Fintype.card Y * M) *
          (Fintype.card J * ENNReal.ofReal (N * Real.exp (-(s / (2 * M))))) ^ (1 / q) +
        Fintype.card J * Fintype.card Y * (F ^ (L + 1) / ENNReal.ofReal M ^ L) := by
  have hq0 : 0 < q := by linarith
  have hM0 : ENNReal.ofReal M ≠ 0 := (ENNReal.ofReal_pos.2 hM).ne'
  have hMt : ENNReal.ofReal M ≠ ∞ := ENNReal.ofReal_ne_top
  set T : J → Ω → ℝ≥0∞ := fun j ω => ∑ y, min (B j y ω) (ENNReal.ofReal M) with hT
  set c : ℝ≥0∞ := (ENNReal.ofReal M ^ L)⁻¹ with hc
  have hct : c ≠ ∞ := ENNReal.inv_ne_top.2 (pow_ne_zero _ hM0)
  have hTm : ∀ j, Measurable (T j) := fun j =>
    Finset.measurable_sum _ fun y _ => (hB j y).min measurable_const
  have hXm : ∀ j y, Measurable fun ω => c * B j y ω ^ (L + 1) := fun j y =>
    ((hB j y).pow_const _).const_mul c
  have hpt : ∀ ω, (⨆ j, ∑ y, B j y ω) ≤ (⨆ j, T j ω) + ∑ j, ∑ y, c * B j y ω ^ (L + 1) := by
    intro ω
    refine iSup_le fun j => ?_
    have h1 : ∑ y, B j y ω ≤ T j ω + ∑ y, c * B j y ω ^ (L + 1) := by
      rw [hT, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [hc, mul_comm, ← div_eq_mul_inv]
      exact le_min_add_pow_div _ hM0 hMt L
    exact h1.trans (add_le_add (le_iSup (fun j => T j ω) j)
      (Finset.single_le_sum (f := fun j => ∑ y, c * B j y ω ^ (L + 1)) (fun _ _ => zero_le)
        (Finset.mem_univ j)))
  have hTR : ∀ j ω, T j ω ≤ ENNReal.ofReal (Fintype.card Y * M) := by
    intro j ω
    refine (Finset.sum_le_sum fun y _ => min_le_right _ _).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hfirst := lqNorm_sup_le_of_prob (P := P) T hTm hTR ENNReal.ofReal_ne_top
    (fun j => prob_sum_min_le (P := P) (B j) (hB j) col (hind j) hM hs (hE j)) hq
  have hsecond : lqNorm q (fun ω => ∑ j, ∑ y, c * B j y ω ^ (L + 1)) P ≤
      Fintype.card J * Fintype.card Y * (F ^ (L + 1) / ENNReal.ofReal M ^ L) := by
    refine (lqNorm_finset_sum_le hq _ fun j _ =>
      (Finset.measurable_sum _ fun y _ => hXm j y).aemeasurable).trans ?_
    have h1 : ∀ j, lqNorm q (fun ω => ∑ y, c * B j y ω ^ (L + 1)) P ≤
        Fintype.card Y * (F ^ (L + 1) / ENNReal.ofReal M ^ L) := by
      intro j
      refine (lqNorm_finset_sum_le hq _ fun y _ => (hXm j y).aemeasurable).trans ?_
      refine (Finset.sum_le_sum (g := fun _ => F ^ (L + 1) / ENNReal.ofReal M ^ L)
        fun y _ => ?_).trans_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
      rw [lqNorm_const_mul hq0 hct, lqNorm_pow hq0, hc, mul_comm, ← div_eq_mul_inv]
      exact ENNReal.div_le_div_right (pow_le_pow_left₀ zero_le (hF j y) _) _
    refine (Finset.sum_le_sum fun j _ => h1 j).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  refine (lqNorm_mono hq0.le hpt).trans ?_
  refine (lqNorm_add_le hq (Measurable.iSup hTm).aemeasurable
    (Finset.measurable_sum _ fun j _ =>
      Finset.measurable_sum _ fun y _ => hXm j y).aemeasurable).trans ?_
  exact add_le_add hfirst hsecond

/-- The numbers of the proof: truncation at `U^(-3/100)`, variables of size `U^(-1/25)`, and
polynomially many of them. The result is of size `U^(-1/40)`. -/
theorem lqNorm_sup_sum_tame (N E : ℕ) (hN : 0 < N) {q : ℝ} (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (J Y : Type) [Fintype J] [Fintype Y] (B : J → Y → Ω → ℝ≥0∞),
      (∀ j y, Measurable (B j y)) → ∀ col : Y → Fin N,
      (∀ j c, iIndepFun (fun y : {y // col y = c} => B j y) P) →
      ∀ U κ F : ℝ, 1 ≤ U → 1 ≤ κ → 1 ≤ F → (Fintype.card J : ℝ) ≤ κ * U ^ E →
      (Fintype.card Y : ℝ) ≤ κ * U ^ E →
      (∀ j, ∑ y, ∫⁻ ω, B j y ω ∂P ≤ ENNReal.ofReal (U ^ (-(1 / 40) : ℝ) / (4 * N))) →
      (∀ j y, lqNorm (q * (200 * E + 1 : ℕ)) (B j y) P ≤
        ENNReal.ofReal (F * U ^ (-(1 / 25) : ℝ))) →
      lqNorm q (fun ω => ⨆ j, ∑ y, B j y ω) P ≤
        ENNReal.ofReal (C * κ ^ 2 * F ^ (200 * E + 1) * U ^ (-(1 / 40) : ℝ)) := by
  have hq0 : 0 < q := by linarith
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set n : ℕ := 400 * E + 5 with hn
  set C₀ : ℝ := n.factorial * (2 * N * q) ^ n with hC0
  have hC00 : 0 ≤ C₀ := by positivity
  refine ⟨N * C₀ + 2, by positivity, ?_⟩
  intro Ω _ P _ J Y _ _ B hB col hind U κ F hU hκ hF hJ hY hE hmom
  have hU0 : 0 < U := by linarith
  set M : ℝ := U ^ (-(3 / 100) : ℝ) with hMdef
  set u : ℝ := U ^ (-(1 / 40) : ℝ) with hu
  set x : ℝ := U ^ ((1 : ℝ) / 200) with hx
  have hM : 0 < M := Real.rpow_pos_of_pos hU0 _
  have hu0 : 0 < u := Real.rpow_pos_of_pos hU0 _
  have hx0 : 0 ≤ x := Real.rpow_nonneg hU0.le _
  have hN0 : (0 : ℝ) < N := by linarith
  have hE' : ∀ j, ∑ y, ∫⁻ ω, B j y ω ∂P ≤ ENNReal.ofReal (u / N / 4) := fun j => by
    refine (hE j).trans_eq (congrArg _ ?_)
    rw [div_div, mul_comm]
  have hmain := lqNorm_sup_sum_le (P := P) B hB col hind hM (s := u / N)
    (div_nonneg hu0.le hN0.le) hE' hq (200 * E) _ hmom
  have hsM : u / N / (2 * M) = x / (2 * N) := by
    have h1 : u = x * M := by
      rw [hu, hx, hMdef, ← Real.rpow_add hU0]; congr 1; ring
    rw [h1]; field_simp
  have h1 : ENNReal.ofReal (N * (u / N)) = ENNReal.ofReal u := by
    rw [mul_div_cancel₀ _ hN0.ne']
  have h2 : ENNReal.ofReal (Fintype.card Y * M) *
      (Fintype.card J * ENNReal.ofReal (N * Real.exp (-(u / N / (2 * M))))) ^ (1 / q) ≤
      ENNReal.ofReal (N * C₀ * κ ^ 2 * u) := by
    rw [hsM]
    set a : ℝ := κ * U ^ E * N with ha
    have ha1 : 1 ≤ a :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hκ (one_le_pow₀ hU)) hNr
    have hJ' : (Fintype.card J : ℝ≥0∞) * ENNReal.ofReal (N * Real.exp (-(x / (2 * N)))) ≤
        ENNReal.ofReal (a * Real.exp (-(x / (2 * N)))) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ha, ← mul_assoc]
      exact ENNReal.ofReal_le_ofReal (by gcongr)
    have hroot : (a * Real.exp (-(x / (2 * N)))) ^ (1 / q) ≤
        a * Real.exp (-(x / (2 * N * q))) := by
      rw [Real.mul_rpow (by linarith) (Real.exp_nonneg _), ← Real.exp_mul]
      refine mul_le_mul (Real.rpow_le_self_of_one_le ha1 ((div_le_one hq0).2 hq))
        (le_of_eq (congrArg _ ?_)) (Real.exp_nonneg _) (by linarith)
      field_simp
    have hdecay : (U ^ E) ^ 2 * Real.exp (-(x / (2 * N * q))) ≤ C₀ * u := by
      have hxn : x ^ n = (U ^ E) ^ 2 * u⁻¹ := by
        rw [hx, hu, ← Real.rpow_neg hU0.le, ← pow_mul, ← Real.rpow_natCast U (E * 2),
          ← Real.rpow_add hU0, ← Real.rpow_mul_natCast hU0.le, hn]
        congr 1; push_cast; ring
      have hexp := Real.pow_div_factorial_le_exp (x / (2 * N * q)) (by positivity) n
      rw [div_pow, div_div, div_le_iff₀ (by positivity)] at hexp
      have h3 : x ^ n ≤ C₀ * Real.exp (x / (2 * N * q)) := by
        refine hexp.trans_eq ?_
        rw [hC0]; ring
      rw [hxn, ← div_eq_mul_inv, div_le_iff₀ hu0] at h3
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      exact h3.trans_eq (by ring)
    refine (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hJ' (one_div_nonneg.2 hq0.le))).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.2 hq0.le),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hM1 : M ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hU (by norm_num)
    have hY' : (Fintype.card Y : ℝ) * M ≤ κ * U ^ E :=
      (mul_le_of_le_one_right (Nat.cast_nonneg _) hM1).trans hY
    refine (mul_le_mul hY' hroot (Real.rpow_nonneg (by positivity) _) (by positivity)).trans ?_
    calc κ * U ^ E * (a * Real.exp (-(x / (2 * N * q))))
        = N * κ ^ 2 * ((U ^ E) ^ 2 * Real.exp (-(x / (2 * N * q)))) := by rw [ha]; ring
      _ ≤ N * κ ^ 2 * (C₀ * u) := mul_le_mul_of_nonneg_left hdecay (by positivity)
      _ = N * C₀ * κ ^ 2 * u := by ring
  have h3 : (Fintype.card J : ℝ≥0∞) * Fintype.card Y *
      (ENNReal.ofReal (F * U ^ (-(1 / 25) : ℝ)) ^ (200 * E + 1) / ENNReal.ofReal M ^ (200 * E)) ≤
      ENNReal.ofReal (κ ^ 2 * F ^ (200 * E + 1) * u) := by
    have hF0 : 0 ≤ F := by linarith
    rw [← ENNReal.ofReal_pow (mul_nonneg hF0 (Real.rpow_nonneg hU0.le _)),
      ← ENNReal.ofReal_pow hM.le, ← ENNReal.ofReal_div_of_pos (pow_pos hM _),
      ← ENNReal.ofReal_natCast (Fintype.card J), ← ENNReal.ofReal_natCast (Fintype.card Y),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow : (U ^ E) ^ 2 * ((U ^ (-(1 / 25) : ℝ)) ^ (200 * E + 1) / M ^ (200 * E)) =
        U ^ (-(1 / 25) : ℝ) := by
      rw [hMdef, ← pow_mul, ← Real.rpow_natCast U (E * 2), ← Real.rpow_mul_natCast hU0.le,
        ← Real.rpow_mul_natCast hU0.le, ← Real.rpow_sub hU0, ← Real.rpow_add hU0]
      congr 1; push_cast; ring
    have hle : U ^ (-(1 / 25) : ℝ) ≤ u := Real.rpow_le_rpow_of_exponent_le hU (by norm_num)
    calc (Fintype.card J : ℝ) * Fintype.card Y *
          ((F * U ^ (-(1 / 25) : ℝ)) ^ (200 * E + 1) / M ^ (200 * E))
        ≤ (κ * U ^ E) * (κ * U ^ E) *
          ((F * U ^ (-(1 / 25) : ℝ)) ^ (200 * E + 1) / M ^ (200 * E)) := by gcongr
      _ = κ ^ 2 * F ^ (200 * E + 1) *
          ((U ^ E) ^ 2 * ((U ^ (-(1 / 25) : ℝ)) ^ (200 * E + 1) / M ^ (200 * E))) := by
          rw [mul_pow F]; ring
      _ ≤ κ ^ 2 * F ^ (200 * E + 1) * u := by
          rw [hpow]; exact mul_le_mul_of_nonneg_left hle (by positivity)
  refine hmain.trans ?_
  rw [h1]
  refine (add_le_add (add_le_add le_rfl h2) h3).trans ?_
  rw [← ENNReal.ofReal_add hu0.le (by positivity), ← ENNReal.ofReal_add (by positivity)
    (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hF1 : 1 ≤ F ^ (200 * E + 1) := one_le_pow₀ hF
  have hκF : 1 ≤ κ ^ 2 * F ^ (200 * E + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hκ) hF1
  have hA : u ≤ κ ^ 2 * F ^ (200 * E + 1) * u := le_mul_of_one_le_left hu0.le hκF
  have hB' : N * C₀ * κ ^ 2 * u ≤ N * C₀ * (κ ^ 2 * F ^ (200 * E + 1) * u) := by
    have h4 : κ ^ 2 * u ≤ κ ^ 2 * F ^ (200 * E + 1) * u := by
      refine mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) hF1) hu0.le
    calc N * C₀ * κ ^ 2 * u = N * C₀ * (κ ^ 2 * u) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
  calc u + N * C₀ * κ ^ 2 * u + κ ^ 2 * F ^ (200 * E + 1) * u
      ≤ κ ^ 2 * F ^ (200 * E + 1) * u + N * C₀ * (κ ^ 2 * F ^ (200 * E + 1) * u) +
        κ ^ 2 * F ^ (200 * E + 1) * u := add_le_add (add_le_add hA hB') le_rfl
    _ = (N * C₀ + 2) * κ ^ 2 * F ^ (200 * E + 1) * u := by ring

end HDHC.ExtF

end
