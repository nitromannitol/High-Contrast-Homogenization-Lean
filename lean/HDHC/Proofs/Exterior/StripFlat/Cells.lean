module

public import HDHC.Defs.Exterior.Trial
public import HDHC.Proofs.Closing.Walk
public import HDHC.Proofs.Compact.Closing
public import HDHC.Proofs.Compact.TrialPrice
public import HDHC.Proofs.ThreeStart.Levels
public import HDHC.Proofs.Walk.Closing
public import HDHC.Proofs.Walk.UnitPriceBounds

/-!
# The prices of a trial near the boundary of a cube

Helper of `StripFlat.Stmt` and `BandTail.Stmt`. One cell: the second bound of C11a, from (5.1), and
the data of a level (regular cell maps, `|b|² ≤ (2K)^e U 𝒢_U(b)` from (6.22)). The cube: the cells
near the faces, and `HasCost` from a measurable bound for each of them.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.X6

variable {d n : ℕ} {S : Type} [MeasurableSpace S]

/-! ## One cell -/

/-- Centering does not increase the norm of a current. -/
theorem currentNormSq_centerCurrent_le (hd : 1 ≤ d) (r : Terminal d n → ℝ) :
    currentNormSq (centerCurrent r) ≤ currentNormSq r := by
  have hω : 0 < contactArea d n := pow_pos (mesh_pos n) _
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set m := (∑ b, r b) / (2 * d) with hm
  have hm2 : ∑ b, r b = 2 * d * m := by rw [hm]; field_simp
  have h : ∀ a, ‖centerCurrent r a‖ ^ 2 / contactArea d n =
      ‖r a‖ ^ 2 / contactArea d n - 2 * m * r a + m ^ 2 * contactArea d n := by
    intro a
    have e : centerCurrent r a = r a - contactArea d n * m := by
      rw [centerCurrent, hm]; ring
    rw [e, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    field_simp
    ring
  unfold currentNormSq
  rw [Finset.sum_congr rfl fun a _ => h a, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, sum_contactArea, hm2]
  have : 0 ≤ (d : ℝ) * m ^ 2 := mul_nonneg hd0.le (sq_nonneg _)
  linarith

/-- The second bound of C11a: a centered price by the Lipschitz constant of the voltage and the
norm of the current. -/
theorem exists_cellPrice (hd : 1 ≤ d) (c₁ : ℝ) : ∃ k : ℝ, 1 ≤ k ∧
    ∀ (n : ℕ) (U H : ℝ), 1 ≤ U → 1 ≤ H → ∀ A : CellMap d n, IsRegularCellMap U c₁ H A →
      ∀ (ℓ r : Terminal d n → ℝ) (b : ℝ), 0 ≤ b → HasLipBound ℓ b →
        centeredPrice U A ℓ r ≤ k * H ^ k * (b ^ 2 + currentNormSq r) := by
  obtain ⟨k, hk, h⟩ := UnitPriceBounds.proof d c₁ hd
  refine ⟨k, hk, fun n U H hU hH A hA ℓ r b hb hℓ => ?_⟩
  have h1 := (h n U H hU hH A hA).2.2.2 ℓ (centerCurrent r) b hb hℓ
    (isZeroTotal_centerCurrent hd r)
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · exact add_le_add_right (currentNormSq_centerCurrent_le hd r) _
  · exact mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)

/-- A level: almost every cell map is regular with the weight of the cell, and
`|b|² ≤ (2K)^e U 𝒢_U(b)`. -/
theorem exists_cellData (𝔟 : CompactBase) (hd : 3 ≤ d) {c : ℝ} (hc : 1 ≤ c) :
    ∃ c₁ e : ℝ, 1 ≤ c₁ ∧ 0 ≤ e ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
      (∀ᵐ x ∂V.law, ∀ z, 1 ≤ V.weight (x z) ∧
        IsRegularCellMap F.U c₁ (V.weight (x z)) (F.field x z)) ∧
      ∀ b : BlockVec d, vecNormSq b.1 + vecNormSq b.2 ≤ (2 * K) ^ e * F.U * F.form b := by
  obtain ⟨s, hs⟩ := LevelEnvironment.proof d 𝔟 c (by omega) hc
  obtain ⟨c₀, hsol⟩ := StartSolutions.proof d s hd
  obtain ⟨e, he⟩ := MeanComparison.proof d s c₀ (by omega)
  refine ⟨max s.c 1, max e 0, le_max_right _ _, le_max_right _ _, ?_⟩
  intro n S _ _ V K hn hK hV F hF
  obtain ⟨m, κ₀, hE, hm⟩ := hs n S V K hn hK hV F hF.one_le hF.measurable_net hF.inClass
    hF.rate_bounded
  have hsol' := hsol n S _ K F.U hK.le hF.one_le hE hm
  have hU0 : 0 < F.U := by linarith [hF.one_le]
  have h2K : 1 ≤ 2 * K := by linarith
  constructor
  · filter_upwards [hE.isNetworkField] with x hx z
    have hr := hx.regular z
    have hH := hx.one_le_H z
    refine ⟨hH, hr.isNetwork, hr.isIrreducible, ?_⟩
    refine hr.bounds.mono hr.isNetwork (by linarith) (le_max_left _ _) ?_
    have h1 : (0 : ℝ) ≤ (F.walkEnv V m κ₀).weights x z ^ s.c := Real.rpow_nonneg (by linarith) _
    have h2 : (F.walkEnv V m κ₀).weights x z ^ s.c ≤
        (F.walkEnv V m κ₀).weights x z ^ max s.c 1 :=
      Real.rpow_le_rpow_of_exponent_le hH (le_max_left _ _)
    have h3 : (0 : ℝ) < max s.c 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    exact mul_le_mul (le_max_left _ _) h2 h1 h3.le
  · intro b
    have h := ((he n S (F.walkEnv V m κ₀) K F.U hK.le hF.one_le hE hsol' F.T F.Km
      (Level.isMeanMatrix_walkEnv hF.isMeanMatrix m κ₀)).1 b.1 b.2).1
    have hN : 0 ≤ vecNormSq b.1 + vecNormSq b.2 := by
      have h0 : ∀ v : Vec d, 0 ≤ vecNormSq v := fun v => by
        simp only [vecNormSq, vecDot]
        exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
      exact add_nonneg (h0 _) (h0 _)
    have hf : 0 ≤ F.form b := by
      change 0 ≤ meanForm F.T F.Km b.1 b.2 / √F.U
      exact le_trans (div_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) hN) hU0.le) h
    change (2 * K) ^ (-e) * (vecNormSq b.1 + vecNormSq b.2) / F.U ≤ F.form b at h
    rw [Real.rpow_neg (by linarith), inv_mul_eq_div, div_div, div_le_iff₀
      (mul_pos (Real.rpow_pos_of_pos (by linarith) _) hU0)] at h
    refine h.trans ?_
    rw [mul_comm (F.form b)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le h2K (le_max_left _ _)) hU0.le) hf

/-- The moments of the weight of any cell. -/
theorem lintegral_weight_le {𝔟 : CompactBase} {K : ℝ} {V : CellEnv d S} (hV : IsCellEnv 𝔟 K V)
    (z : Fin d → ℤ) {a : ℝ} (ha : 1 ≤ a) :
    ∫⁻ x, ENNReal.ofReal (V.weight (x z) ^ a) ∂V.law ≤
      ENNReal.ofReal ((2 * K) ^ 𝔟.moment a) := by
  have hsh : Measurable (shiftSample z : Sample d S → Sample d S) :=
    Measurable.of_eval fun z' => measurable_pi_apply (z' + z)
  have hm : Measurable fun x : Sample d S => ENNReal.ofReal (V.weight (x 0)) ^ a :=
    (hV.measurable_weight.comp (measurable_pi_apply 0)).ennreal_ofReal.pow_const _
  refine le_trans (le_of_eq ?_) (hV.moment a ha)
  have h1 : ∫⁻ x, ENNReal.ofReal (V.weight (x z) ^ a) ∂V.law =
      ∫⁻ x, ENNReal.ofReal (V.weight (x z)) ^ a ∂V.law := by
    refine lintegral_congr_ae ?_
    filter_upwards [hV.one_le_weight] with x hx
    rw [ENNReal.ofReal_rpow_of_nonneg (by linarith [hx z]) (by linarith)]
  rw [h1]
  conv_rhs => rw [← hV.stationary z]
  rw [lintegral_map hm hsh]
  exact lintegral_congr fun x => by simp only [shiftSample, zero_add]

/-! ## The cells near the faces -/

/-- The cells of the cube at distance less than `t` from a face. -/
noncomputable def nearCells (z₀ : Fin d → ℤ) (L : ℕ) (t : ℝ) : Finset (Fin d → ℤ) :=
  open Classical in
  (cubeCells z₀ L).filter fun z =>
    ∃ i, ((z i - z₀ i : ℤ) : ℝ) < t ∨ ((z₀ i + L - 1 - z i : ℤ) : ℝ) < t

theorem nearCells_subset (z₀ : Fin d → ℤ) (L : ℕ) (t : ℝ) : nearCells z₀ L t ⊆ cubeCells z₀ L := by
  classical
  exact Finset.filter_subset _ _

theorem card_slab (z₀ : Fin d → ℤ) (L : ℕ) (i : Fin d) (a : ℤ) (m : ℕ) :
    (Fintype.piFinset (Function.update (fun j => Finset.Ico (z₀ j) (z₀ j + L)) i
      (Finset.Ico a (a + m)))).card = m * L ^ (d - 1) := by
  classical
  rw [Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    Function.update_self]
  congr 1
  · simp
  · rw [Finset.prod_congr rfl (g := fun _ => L), Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    simp

theorem card_nearCells_le (z₀ : Fin d → ℤ) (L : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ((nearCells z₀ L t).card : ℝ) ≤ 2 * d * (t + 1) * (L : ℝ) ^ (d - 1) := by
  classical
  set m := ⌈t⌉₊ with hm
  set T : Fin d → ℤ → Finset (Fin d → ℤ) := fun i a => Fintype.piFinset
    (Function.update (fun j => Finset.Ico (z₀ j) (z₀ j + L)) i (Finset.Ico a (a + m))) with hT
  have hsub : nearCells z₀ L t ⊆
      Finset.univ.biUnion fun i => T i (z₀ i) ∪ T i (z₀ i + L - m) := by
    intro z hz
    rw [nearCells, Finset.mem_filter] at hz
    obtain ⟨hzc, i, hi⟩ := hz
    have hzc' : ∀ j, z₀ j ≤ z j ∧ z j < z₀ j + L := fun j =>
      Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hzc j)
    have hlt : ∀ k : ℤ, (k : ℝ) < t → k < m := fun k hk => by
      have h1 : (k : ℝ) < (m : ℝ) := hk.trans_le (Nat.le_ceil t)
      exact_mod_cast h1
    have key : ∀ a : ℤ, a ≤ z i → z i < a + m → z ∈ T i a := by
      intro a h1 h2
      refine Fintype.mem_piFinset.2 fun j => ?_
      rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self]; exact Finset.mem_Ico.2 ⟨h1, h2⟩
      · rw [Function.update_of_ne hj]; exact Finset.mem_Ico.2 (hzc' j)
    refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_union.2 ?_⟩
    rcases hi with hi | hi
    · have := hlt _ hi
      have := hzc' i
      exact Or.inl (key _ (by omega) (by omega))
    · have := hlt _ hi
      have := hzc' i
      exact Or.inr (key _ (by omega) (by omega))
  have h1 : (nearCells z₀ L t).card ≤ d * (2 * (m * L ^ (d - 1))) := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    refine (Finset.sum_le_sum (g := fun _ => 2 * (m * L ^ (d - 1))) fun i _ => ?_).trans
      (by simp)
    refine (Finset.card_union_le _ _).trans (le_of_eq ?_)
    simp only [hT, card_slab, two_mul]
  have h2 : (m : ℝ) ≤ t + 1 := (Nat.ceil_lt_add_one ht).le
  have h3 : ((nearCells z₀ L t).card : ℝ) ≤ d * (2 * (m * (L : ℝ) ^ (d - 1))) := by
    exact_mod_cast h1
  refine h3.trans ?_
  have h4 : (d : ℝ) * (2 * (m * (L : ℝ) ^ (d - 1))) = 2 * d * m * (L : ℝ) ^ (d - 1) := by ring
  rw [h4]
  gcongr

/-- A point near a cell that is far from the faces is inside the inner box. -/
theorem mem_innerBox_of_far {z₀ z : Fin d → ℤ} {L : ℕ} {t : ℝ} (hz : z ∈ cubeCells z₀ L)
    (hz' : z ∉ nearCells z₀ L t) {y : Vec d} {ρ a : ℝ} (hy : ∀ i, |y i - z i| ≤ ρ)
    (h : a + ρ ≤ t + 1 / 2) : y ∈ innerBox z₀ L a := by
  classical
  rw [nearCells, Finset.mem_filter, not_and] at hz'
  have h1 := hz' hz
  push Not at h1
  intro i
  obtain ⟨h2, h3⟩ := h1 i
  have h4 := abs_le.1 (hy i)
  push_cast at h2 h3
  constructor <;> linarith [h4.1, h4.2]

/-! ## Costs from a bound for each cell -/

theorem hasCost_of_majorant {V : CellEnv d S} {F : Level d n S} {z₀ : Fin d → ℤ} {L : ℕ}
    {f h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ} {T : Finset (Fin d → ℤ)}
    {g : (Fin d → ℤ) → Sample d S → ℝ≥0∞} (hg : ∀ z, Measurable (g z)) {B : ℝ≥0∞}
    (hB : ∀ z ∈ T, ∫⁻ x, g z x ∂V.law ≤ B)
    (hle : ∀ᵐ x ∂V.law, ∀ z ∈ cubeCells z₀ L,
      ENNReal.ofReal (centeredPrice F.U (F.field x z) (f x z) (h x z)) ≤
        if z ∈ T then g z x else 0) :
    HasCost V F z₀ L f h (T.card * B) := by
  refine ⟨fun x => ∑ z ∈ T, g z x, Finset.measurable_fun_sum _ fun z _ => hg z, ?_, ?_⟩
  · rw [lintegral_finsetSum _ fun z _ => hg z]
    exact (Finset.sum_le_sum hB).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  · filter_upwards [hle] with x hx
    refine (Finset.sum_le_sum hx).trans ?_
    rw [Finset.sum_ite_mem]
    exact Finset.sum_le_sum_of_subset Finset.inter_subset_right

/-- A constant that is at least zero is at most a power of `2K`. -/
theorem le_two_mul_rpow {K x : ℝ} (hK : 1 ≤ K) (hx : 0 ≤ x) : x ≤ (2 * K) ^ x := by
  have h1 : x ≤ (2 : ℝ) ^ x := by
    rcases lt_or_ge x 1 with h | h
    · exact h.le.trans (Real.one_le_rpow (by norm_num) hx)
    · have := one_add_mul_self_le_rpow_one_add (s := 1) (by norm_num) h
      norm_num at this
      linarith
  exact h1.trans (Real.rpow_le_rpow (by norm_num) (by linarith) hx)

end HDHC.X6
