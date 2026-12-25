module

public import HDHC.Statements.Exterior.PlatePrice
public import HDHC.Proofs.Compact.RandomIntegral
public import HDHC.Proofs.Walk.GlobalNetwork.Glue

/-!
# The mass sum over the terminals of the large box

The second assertion of the lemma on the price of the plates: `t⁻¹ Σ m` over the terminals of the
cells of `𝖡₈(y)` is `r`-tame, with `r = U^{9/20}`. The box has at most `C g r³` cells, the mass of a
cell is bounded by a power of the weights nearby, and `g r³ / t ≤ U^{9/4 - 2 - α} ≤ r`. That the box
is finite and has at most `66⁴ U^{9/4}` cells is a hypothesis here.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace HDHC.ExtE

variable {n : ℕ} {S : Type} [MeasurableSpace S]

/-- The maximum of one and the weights at distance at most `k + 1` from `z`, to the power `C`, is at
most one plus the sum of the powers. -/
theorem one_add_sum_bound {ι : Type*} (s : Finset ι) (H : ι → ℝ) {C h : ℝ} (hC : 0 ≤ C)
    (hh : h = 1 ∨ ∃ w ∈ s, h = H w) (h1 : 1 ≤ h) :
    ENNReal.ofReal (h ^ C) ≤ 1 + ∑ w ∈ s, ENNReal.ofReal (H w) ^ C := by
  rcases hh with rfl | ⟨w, hw, rfl⟩
  · simp
  · refine le_add_left ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans h1) hC]
    exact Finset.single_le_sum (f := fun w => ENNReal.ofReal (H w) ^ C) (fun _ _ => zero_le) hw

/-- The mass of the terminals of one cell is at most a power of the weights nearby. -/
theorem cell_mass_le {c C : ℝ} {k : ℕ} {A : (Fin 4 → ℤ) → CellMap 4 n} {H : (Fin 4 → ℤ) → ℝ}
    {m : Contact 4 n → ℝ} (hm : IsSpeedMass c k A H m) (hC1 : 1 ≤ C) (hcC : c ≤ C)
    (z : Fin 4 → ℤ) :
    ∑ a, ENNReal.ofReal (m (glue z a)) ≤ 81 * ENNReal.ofReal C *
      (1 + ∑ w ∈ latticeBox (k + 1) z, ENNReal.ofReal (H w) ^ C) := by
  classical
  have hm0 : ∀ x, 0 ≤ m x := fun x =>
    le_trans (by unfold contactArea mesh; positivity) (hm.area_le x)
  set s := latticeBox (k + 1) z with hs
  set h : ℝ := (insert 1 (s.image H)).max' (Finset.insert_nonempty _ _) with hh
  have h1 : 1 ≤ h := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have hmem : h = 1 ∨ ∃ w ∈ s, h = H w := by
    rcases Finset.mem_insert.1 (Finset.max'_mem _ (Finset.insert_nonempty (1 : ℝ) (s.image H)))
      with h' | h'
    · exact .inl h'
    · obtain ⟨w, hw, hwh⟩ := Finset.mem_image.1 h'
      exact .inr ⟨w, hw, hwh.symm⟩
  have hcell : ∀ z' ∈ latticeBox 1 z, faceSum z' m ≤ C * h ^ C := by
    intro z' hz'
    have hW : WeightBound H k z' h := by
      intro w hw
      refine Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ?_))
      rw [hs, W3.mem_latticeBox]
      intro i
      have a1 := (W3.mem_latticeBox.1 hw) i
      have a2 := (W3.mem_latticeBox.1 hz') i
      push_cast
      omega
    refine (hm.mass_le z' h hW).trans ?_
    exact mul_le_mul hcC (Real.rpow_le_rpow_of_exponent_le h1 hcC)
      (Real.rpow_nonneg (zero_le_one.trans h1) _) (zero_le_one.trans hC1)
  have hsum : ∑ a, m (glue z a) ≤ ∑ z' ∈ latticeBox 1 z, faceSum z' m := by
    have himg : (Finset.univ.image (glue (n := n) z)) ⊆
        (latticeBox 1 z) ×ˢ (Finset.univ : Finset (FacePlace 4 n)) := by
      intro x hx
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_product.2 ⟨W3.glue_fst_mem z a, Finset.mem_univ _⟩
    calc ∑ a, m (glue z a) = ∑ x ∈ Finset.univ.image (glue (n := n) z), m x :=
          (Finset.sum_image fun a _ b _ hab => W3.glue_injective z hab).symm
      _ ≤ ∑ x ∈ (latticeBox 1 z) ×ˢ (Finset.univ : Finset (FacePlace 4 n)), m x :=
          Finset.sum_le_sum_of_subset_of_nonneg himg fun x _ _ => hm0 x
      _ = ∑ z' ∈ latticeBox 1 z, faceSum z' m := by
          rw [Finset.sum_product]
          rfl
  have hcard : (latticeBox 1 z).card = 81 := by
    rw [latticeBox, Pi.card_Icc]
    have : ∀ i : Fin 4, (Finset.Icc (z i - ((1 : ℕ) : ℤ)) (z i + ((1 : ℕ) : ℤ))).card = 3 := by
      intro i
      rw [Int.card_Icc]
      omega
    rw [Finset.prod_congr rfl fun i _ => this i]
    simp
  have htot : ∑ a, m (glue z a) ≤ 81 * C * h ^ C := by
    refine hsum.trans ((Finset.sum_le_sum hcell).trans (le_of_eq ?_))
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
    push_cast
    ring
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => hm0 _]
  refine (ENNReal.ofReal_le_ofReal htot).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_ofNat]
  exact mul_le_mul_right (one_add_sum_bound s H hC0 hmem h1) _

/-- The norm of a power of one weight, from the moments and stationarity. -/
theorem lqNorm_weight_rpow_le {d : ℕ} {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}
    (hE : E.IsEnvironment s K U) (hK : 1 < K) {C q : ℝ} (hC : 1 ≤ C) (hq : 1 ≤ q)
    (w : Fin d → ℤ) :
    lqNorm q (fun x => ENNReal.ofReal (E.weights x w) ^ C) E.law ≤
      ENNReal.ofReal ((2 * K) ^ max (s.cH (C * q)) 0) := by
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hCq : 1 ≤ C * q := one_le_mul_of_one_le_of_one_le hC hq
  have hmeas : Measurable fun x : Sample d S => ENNReal.ofReal (E.weights x 0) ^ (C * q) :=
    ((hE.measurable_weight.comp (measurable_pi_apply 0)).ennreal_ofReal).pow_const _
  have hshift : Measurable (shiftSample (S := S) w) :=
    Measurable.of_eval fun z => measurable_pi_apply (z + w)
  have heq : ∫⁻ x, ENNReal.ofReal (E.weights x w) ^ (C * q) ∂E.law =
      ∫⁻ x, ENNReal.ofReal (E.weights x 0) ^ (C * q) ∂E.law := by
    conv_rhs => rw [← hE.stationary w, lintegral_map hmeas hshift]
    refine lintegral_congr fun x => ?_
    simp [WalkEnv.weights, shiftSample]
  have h := hE.moment (C * q) hCq
  rw [← heq] at h
  unfold lqNorm
  simp only [← ENNReal.rpow_mul]
  refine (ENNReal.rpow_le_rpow h (one_div_nonneg.2 hq0.le)).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg h2K0.le _) (one_div_nonneg.2 hq0.le),
    ← Real.rpow_mul h2K0.le]
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le h2K ?_)
  rw [mul_one_div, div_le_iff₀ hq0]
  exact (le_max_left _ _).trans (le_mul_of_one_le_right (le_max_right _ _) hq)

/-- The norm of the mass sum over the terminals of a finite set of cells. -/
theorem lqNorm_mass_sum_le {E : WalkEnv 4 n S} {s : WalkConst} {K U : ℝ}
    (hE : E.IsEnvironment s K U) (hK : 1 < K) {q : ℝ} (hq : 1 ≤ q) (B : Finset (Fin 4 → ℤ)) :
    lqNorm q (fun x => ∑ z ∈ B, ∑ a, ENNReal.ofReal (E.mass x (glue z a))) E.law ≤
      B.card * (81 * ENNReal.ofReal (max 1 s.c) *
        (1 + ((2 * (s.k + 1) + 1) ^ 4 : ℕ) *
          ENNReal.ofReal ((2 * K) ^ max (s.cH (max 1 s.c * q)) 0))) := by
  have hprob := hE.isProbabilityMeasure
  set C := max 1 s.c with hCdef
  have hC : 1 ≤ C := le_max_left _ _
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hmw : ∀ w : Fin 4 → ℤ, Measurable fun x => ENNReal.ofReal (E.weights x w) ^ C := fun w =>
    ((hE.measurable_weight.comp (measurable_pi_apply w)).ennreal_ofReal).pow_const _
  have hcard : ∀ z : Fin 4 → ℤ, (latticeBox (s.k + 1) z).card = (2 * (s.k + 1) + 1) ^ 4 := by
    intro z
    rw [latticeBox, Pi.card_Icc]
    have : ∀ i : Fin 4, (Finset.Icc (z i - ((s.k + 1 : ℕ) : ℤ)) (z i + ((s.k + 1 : ℕ) : ℤ))).card =
        2 * (s.k + 1) + 1 := by
      intro i
      rw [Int.card_Icc]
      omega
    rw [Finset.prod_congr rfl fun i _ => this i]
    simp
  set M : ℝ≥0∞ := ENNReal.ofReal ((2 * K) ^ max (s.cH (C * q)) 0) with hM
  have hz : ∀ z : Fin 4 → ℤ, lqNorm q (fun x => ∑ a, ENNReal.ofReal (E.mass x (glue z a))) E.law ≤
      81 * ENNReal.ofReal C * (1 + ((2 * (s.k + 1) + 1) ^ 4 : ℕ) * M) := by
    intro z
    have hsum : Measurable fun x =>
        ∑ w ∈ latticeBox (s.k + 1) z, ENNReal.ofReal (E.weights x w) ^ C :=
      Finset.measurable_fun_sum _ fun w _ => hmw w
    refine (lqNorm_mono_ae hq0.le
      (Z' := fun x => 81 * ENNReal.ofReal C *
        (1 + ∑ w ∈ latticeBox (s.k + 1) z, ENNReal.ofReal (E.weights x w) ^ C))
      (hE.isSpeedMass.mono fun x hx => cell_mass_le hx hC (le_max_right _ _) z)).trans ?_
    rw [lqNorm_const_mul hq0 (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)]
    refine mul_le_mul_right ?_ _
    refine (lqNorm_add_le hq aemeasurable_const hsum.aemeasurable).trans ?_
    rw [lqNorm_const hq0]
    refine add_le_add_right ((lqNorm_finset_sum_le hq _ fun w _ => (hmw w).aemeasurable).trans ?_) _
    refine (Finset.sum_le_sum fun w _ => lqNorm_weight_rpow_le hE hK hC hq w).trans (le_of_eq ?_)
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
  refine (lqNorm_finset_sum_le hq B fun z _ => ?_).trans ?_
  · exact (Finset.measurable_fun_sum _ fun a _ =>
      (hE.measurable_mass _).ennreal_ofReal).aemeasurable
  · refine (Finset.sum_le_sum fun z _ => hz z).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]

/-- The mass sum over the terminals of the large box is `U^{9/20}`-tame. -/
theorem massSum_profile {q : ThinConst} :
    ∃ prof : ℝ → ℝ → ℝ, ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S]
      (D : ThinData n S), IsThinSetting q D → ∀ y : Vec 4,
      (D.box 8 y).Finite → ((D.box 8 y).ncard : ℝ) ≤ 66 ^ 4 * D.F.U ^ (9 / 4 : ℝ) →
      HasLossProfile prof D.K D.F.U
        (fun x => ENNReal.ofReal D.t⁻¹ * ∑' z : D.box 8 y, ∑ a, ENNReal.ofReal
          (D.m x (glue z.1 a))) (ENNReal.ofReal (D.F.U ^ (9 / 20 : ℝ))) D.V.law := by
  set C : ℝ := max 1 q.s.c with hC
  set A : ℝ := 66 ^ 4 * (81 * C * (1 + ((2 * (q.s.k + 1) + 1) ^ 4 : ℕ))) with hA
  have hC1 : 1 ≤ C := le_max_left _ _
  have hA0 : 0 ≤ A := by positivity
  refine ⟨fun r _ => A + max (q.s.cH (C * r)) 0, ?_⟩
  intro n S _ _ D h y hfin hcard r δ hr hδ
  have hE := h.level.massLevel.environment
  have hK : 1 < D.K := h.one_lt
  have h2K : 1 ≤ 2 * D.K := by linarith
  have h2K0 : 0 < 2 * D.K := by linarith
  have hU : 1 ≤ D.F.U := h.level.massLevel.level.one_le
  have hU0 : 0 < D.F.U := zero_lt_one.trans_le hU
  have ht0 : 0 < D.t := (Real.rpow_pos_of_pos hU0 _).trans_le h.le_time
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hB : ∀ x, ∑' z : D.box 8 y, ∑ a, ENNReal.ofReal (D.m x (glue z.1 a)) =
      ∑ z ∈ hfin.toFinset, ∑ a, ENNReal.ofReal (D.m x (glue z a)) := by
    intro x
    rw [← Finset.tsum_subtype hfin.toFinset fun z => ∑ a, ENNReal.ofReal (D.m x (glue z a))]
    exact (Equiv.subtypeEquivRight fun z => (hfin.mem_toFinset (a := z)).symm).tsum_eq
      (fun z : {z // z ∈ hfin.toFinset} => ∑ a, ENNReal.ofReal (D.m x (glue z.1 a)))
  have hcard' : (hfin.toFinset.card : ℝ) ≤ 66 ^ 4 * D.F.U ^ (9 / 4 : ℝ) := by
    rwa [← Set.ncard_eq_toFinset_card _ hfin]
  have hmain := lqNorm_mass_sum_le hE hK hr hfin.toFinset
  change lqNorm r (fun x => ∑ z ∈ hfin.toFinset, ∑ a, ENNReal.ofReal (D.m x (glue z a)))
    D.V.law ≤ _ at hmain
  simp only [hB]
  rw [lqNorm_const_mul hr0 ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right hmain _).trans ?_
  set e : ℝ := max (q.s.cH (C * r)) 0 with he
  have he0 : 0 ≤ e := le_max_right _ _
  set P : ℝ := (2 * D.K) ^ e with hP
  have hP1 : 1 ≤ P := Real.one_le_rpow h2K he0
  set N : ℕ := (2 * (q.s.k + 1) + 1) ^ 4 with hN
  set card : ℕ := hfin.toFinset.card with hcd
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  have hcast : (card : ℝ≥0∞) * (81 * ENNReal.ofReal C * (1 + (N : ℝ≥0∞) * ENNReal.ofReal P)) =
      ENNReal.ofReal (card * (81 * C * (1 + N * P))) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add zero_le_one (by positivity),
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [← hC, hcast, ← ENNReal.ofReal_mul (inv_nonneg.2 ht0.le), lossFactor,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have htime : D.t⁻¹ * D.F.U ^ (9 / 4 : ℝ) ≤ D.F.U ^ (9 / 20 : ℝ) := by
    rw [inv_mul_le_iff₀ ht0]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h.le_time (Real.rpow_nonneg hU0.le _))
    rw [← Real.rpow_add hU0]
    refine Real.rpow_le_rpow_of_exponent_le hU ?_
    have : (0 : ℝ) ≤ Exterior.alp := by norm_num [Exterior.alp]
    linarith
  have hAP : 66 ^ 4 * (81 * C * (1 + N * P)) ≤ (2 * D.K) ^ (A + e) := by
    have h1 : 66 ^ 4 * (81 * C * (1 + N * P)) ≤ A * P := by
      have h2 : 1 + (N : ℝ) * P ≤ (1 + N) * P := by
        rw [add_mul, one_mul]
        exact add_le_add_left hP1 _
      calc 66 ^ 4 * (81 * C * (1 + N * P)) ≤ 66 ^ 4 * (81 * C * ((1 + N) * P)) := by
            gcongr
        _ = A * P := by rw [hA]; ring
    have h3 : A ≤ (2 * D.K) ^ A := by
      have h4 : A ≤ (2 : ℝ) ^ A := by
        have h5 := one_add_mul_self_le_rpow_one_add (s := 1) (by norm_num) (p := A) (by
          have : (1 : ℝ) ≤ 66 ^ 4 := by norm_num
          have : (1 : ℝ) ≤ 81 * C * (1 + (N : ℝ)) := by
            have : (0 : ℝ) ≤ N := Nat.cast_nonneg _
            nlinarith
          rw [hA]
          exact one_le_mul_of_one_le_of_one_le (by norm_num) this)
        rw [show (1 : ℝ) + 1 = 2 by norm_num, mul_one] at h5
        linarith
      exact h4.trans (Real.rpow_le_rpow (by norm_num) (by linarith) hA0)
    rw [Real.rpow_add h2K0]
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (zero_le_one.trans hP1))
  have hδ1 : 1 ≤ D.F.U ^ δ := Real.one_le_rpow hU hδ.le
  have hX : 0 ≤ 81 * C * (1 + N * P) := by
    have : 0 ≤ P := zero_le_one.trans hP1
    positivity
  calc D.t⁻¹ * (card * (81 * C * (1 + N * P)))
      ≤ D.t⁻¹ * (66 ^ 4 * D.F.U ^ (9 / 4 : ℝ) * (81 * C * (1 + N * P))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard' hX) (inv_nonneg.2 ht0.le)
    _ = (66 ^ 4 * (81 * C * (1 + N * P))) * (D.t⁻¹ * D.F.U ^ (9 / 4 : ℝ)) := by ring
    _ ≤ (2 * D.K) ^ (A + e) * D.F.U ^ (9 / 20 : ℝ) :=
        mul_le_mul hAP htime (mul_nonneg (inv_nonneg.2 ht0.le) (Real.rpow_nonneg hU0.le _))
          (Real.rpow_nonneg h2K0.le _)
    _ ≤ (2 * D.K) ^ (A + e) * D.F.U ^ δ * D.F.U ^ (9 / 20 : ℝ) :=
        mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (Real.rpow_nonneg h2K0.le _) hδ1) (Real.rpow_nonneg hU0.le _)

end HDHC.ExtE
