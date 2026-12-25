import HDHCPlane.Defs.Local
import HDHCPlane.Proofs.Iteration.Mean.Samples
import HDHC.Proofs.Foundation.CellWeightLocal.Weights
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Moments.Variance

/-!
# The variance of an average of a local field

The third term in the proof of Lemma `l:var`. A bounded field `B(y)` which on `P_k` depends on the
restriction of `𝐚` to `U_k` only is averaged against a probability density `c`. The pieces `X_k =
∫_{P_k} c (B - 𝔼 B)` of one class modulo `4` are pairwise independent by (P2), so `𝔼 |∑_k X_k|² ≤ 16
∑_k 𝔼 |X_k|²`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace HDHC.Plane.P11

/-! ## The cubes -/

/-- `P_k = T k + T [-1/2, 1/2)²`. -/
def piece (T : ℝ) (k : Fin 2 → ℤ) : Set (Vec 2) := {y | nearest T y = k}

theorem measurable_nearest (T : ℝ) : Measurable (nearest T : Vec 2 → Fin 2 → ℤ) := by
  refine Measurable.of_eval fun i => ?_
  have h : Measurable fun y : Vec 2 => y i := measurable_pi_apply i
  exact Measurable.floor ((h.div_const T).add_const (1 / 2 : ℝ))

theorem measurableSet_piece (T : ℝ) (k : Fin 2 → ℤ) : MeasurableSet (piece T k) :=
  measurable_nearest T (measurableSet_singleton k)

theorem volume_piece_le {T : ℝ} (hT : 0 < T) (k : Fin 2 → ℤ) :
    volume (piece T k) ≤ ENNReal.ofReal (T ^ 2) := by
  have h : piece T k ⊆ Set.Icc (fun i => T * ((k i : ℝ) - 1 / 2))
      (fun i => T * ((k i : ℝ) + 1 / 2)) := by
    intro y hy
    have hi (i : Fin 2) : ⌊y i / T + 1 / 2⌋ = k i := congrFun hy i
    have hb (i : Fin 2) := Int.floor_eq_iff.1 (hi i)
    have e (i : Fin 2) : T * (y i / T) = y i := mul_div_cancel₀ _ hT.ne'
    constructor
    · intro i
      have := mul_le_mul_of_nonneg_left (hb i).1 hT.le
      rw [mul_add, e i] at this
      dsimp only
      linarith
    · intro i
      have := mul_le_mul_of_nonneg_left (hb i).2.le hT.le
      rw [mul_add, e i] at this
      dsimp only
      linarith
  refine (measure_mono h).trans (le_of_eq ?_)
  rw [Real.volume_Icc_pi]
  have e (i : Fin 2) : T * ((k i : ℝ) + 1 / 2) - T * ((k i : ℝ) - 1 / 2) = T := by ring
  simp only [e, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow hT.le]

/-- Cubes `U_k` of one class modulo `4` satisfy the separation in (P2). -/
theorem unitSeparated_localCube {T : ℝ} (hT : 1 ≤ T) {k k' : Fin 2 → ℤ} (hne : k ≠ k')
    (h4 : ∀ i, (4 : ℤ) ∣ k i - k' i) :
    UnitSeparated (localCube T k).toSet (localCube T k').toSet := by
  intro x y hx hy
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  obtain ⟨n, hn⟩ := h4 i
  have hn0 : n ≠ 0 := by rintro rfl; exact hi (by omega)
  have hn1 : 1 ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
  have e : (k i : ℝ) - k' i = 4 * n := by exact_mod_cast hn
  have hx := hx i
  have hy := hy i
  simp only [localCube, Pi.smul_apply, intVec, smul_eq_mul] at hx hy
  refine le_trans ?_ (norm_le_pi_norm (x - y) i)
  rw [Pi.sub_apply, Real.norm_eq_abs]
  have h1 : T * (k i : ℝ) - T * k' i = 4 * T * n := by rw [← mul_sub, e]; ring
  rcases le_abs.1 hn1 with h | h
  · refine le_abs.2 (Or.inl ?_); nlinarith
  · refine le_abs.2 (Or.inr ?_); nlinarith

/-! ## Local fields -/

/-- On `P_k` the field `B` is jointly measurable in the point and in the restriction of `𝐚` to
`U_k`. -/
def IsLocalField (T : ℝ) (B : Vec 2 → CoeffSpace 2 → ℝ) : Prop :=
  ∀ k : Fin 2 → ℤ,
    Measurable[(inferInstance : MeasurableSpace (Vec 2)).prod
      (coeffSigma 2 (localCube T k).toSet)]
      ({z : Vec 2 × CoeffSpace 2 | nearest T z.1 = k}.indicator fun z => B z.1 z.2)

theorem coeffSigma_le_univ (U : Set (Vec 2)) :
    coeffSigma 2 U ≤ (inferInstance : MeasurableSpace (CoeffSpace 2)) :=
  HDHC.F2.coeffSigma_le_of_subset (Set.subset_univ _)

theorem IsLocalField.measurable {T : ℝ} {B : Vec 2 → CoeffSpace 2 → ℝ} (h : IsLocalField T B) :
    Measurable (Function.uncurry B) := by
  intro S hS
  have e : Function.uncurry B ⁻¹' S = ⋃ k : Fin 2 → ℤ,
      {z : Vec 2 × CoeffSpace 2 | nearest T z.1 = k} ∩
        ({z : Vec 2 × CoeffSpace 2 | nearest T z.1 = k}.indicator
          fun z => B z.1 z.2) ⁻¹' S := by
    ext z
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hz
      refine ⟨nearest T z.1, rfl, ?_⟩
      rwa [Set.indicator_of_mem (show z ∈ {w : Vec 2 × CoeffSpace 2 | nearest T w.1 =
        nearest T z.1} from rfl)]
    · rintro ⟨k, hk, hz⟩
      rwa [Set.indicator_of_mem (show z ∈ {w : Vec 2 × CoeffSpace 2 | nearest T w.1 = k}
        from hk)] at hz
  rw [e]
  refine MeasurableSet.iUnion fun k => ?_
  refine ((measurable_nearest T).comp measurable_fst (measurableSet_singleton k)).inter ?_
  exact ((h k).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (coeffSigma_le_univ _)))
    le_rfl) hS

/-- `∫_{P_k} c (B - m)` is measurable for the σ-field of the restriction to `U_k`. -/
theorem measurable_pieceIntegral {T : ℝ} {B : Vec 2 → CoeffSpace 2 → ℝ} (h : IsLocalField T B)
    {c m : Vec 2 → ℝ} (hc : Measurable c) (hm : Measurable m) (k : Fin 2 → ℤ) :
    Measurable[coeffSigma 2 (localCube T k).toSet]
      fun a => ∫ y in piece T k, c y * (B y a - m y) := by
  have hk := h k
  let _ : MeasurableSpace (CoeffSpace 2) := coeffSigma 2 (localCube T k).toSet
  have h1 : Measurable fun z : Vec 2 × CoeffSpace 2 => c z.1 *
      ({z : Vec 2 × CoeffSpace 2 | nearest T z.1 = k}.indicator (fun z => B z.1 z.2) z -
        (piece T k).indicator m z.1) :=
    (hc.comp measurable_fst).mul
      (hk.sub ((hm.indicator (measurableSet_piece T k)).comp measurable_fst))
  have h2 := (h1.stronglyMeasurable.integral_prod_left' (μ := volume)).measurable
  convert h2 using 2 with a
  rw [← integral_indicator (measurableSet_piece T k)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : nearest T y = k
  · have hy1 : y ∈ piece T k := hy
    have hy2 : (y, a) ∈ {z : Vec 2 × CoeffSpace 2 | nearest T z.1 = k} := hy
    simp only [Set.indicator_of_mem hy1, Set.indicator_of_mem hy2]
  · have hy1 : y ∉ piece T k := hy
    have hy2 : (y, a) ∉ {z : Vec 2 × CoeffSpace 2 | nearest T z.1 = k} := hy
    simp only [Set.indicator_of_notMem hy1, Set.indicator_of_notMem hy2, sub_self, mul_zero]

/-! ## The variance -/

variable {P : Measure (CoeffSpace 2)} {D : HomData} {Λ : ℝ}

/-- `𝔼 |∑_{k ∈ s} X_k|² ≤ 16 ∑_{k ∈ s} 𝔼 |X_k|²` for centered local variables. -/
theorem integral_sq_sum_le (F : Facts P D Λ) {T : ℝ} (hT : 1 ≤ T)
    {X : (Fin 2 → ℤ) → CoeffSpace 2 → ℝ}
    (hm : ∀ k, Measurable[coeffSigma 2 (localCube T k).toSet] (X k)) (hL : ∀ k, MemLp (X k) 2 P)
    (h0 : ∀ k, ∫ a, X k a ∂P = 0) (s : Finset (Fin 2 → ℤ)) :
    ∫ a, (∑ k ∈ s, X k a) ^ 2 ∂P ≤ 16 * ∑ k ∈ s, ∫ a, X k a ^ 2 ∂P := by
  have := F.prob
  set col : (Fin 2 → ℤ) → Fin 2 → ZMod 4 := fun k i => (k i : ZMod 4) with hcol
  set S : (Fin 2 → ZMod 4) → CoeffSpace 2 → ℝ :=
    fun g => ∑ k ∈ s.filter (fun k => col k = g), X k with hS
  have hSL (g : Fin 2 → ZMod 4) : MemLp (S g) 2 P :=
    memLp_finsetSum' _ fun k _ => hL k
  have hS0 (g : Fin 2 → ZMod 4) : ∫ a, S g a ∂P = 0 := by
    simp only [hS, Finset.sum_apply]
    rw [integral_finsetSum _ fun k _ => (hL k).integrable one_le_two]
    exact Finset.sum_eq_zero fun k _ => h0 k
  have hvar (g : Fin 2 → ZMod 4) : ∫ a, S g a ^ 2 ∂P =
      ∑ k ∈ s.filter (fun k => col k = g), ∫ a, X k a ^ 2 ∂P := by
    have hind : ((s.filter fun k => col k = g : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ)).Pairwise
        fun k k' => IndepFun (X k) (X k') P := by
      intro k hk k' hk' hne
      have h4 (i : Fin 2) : (4 : ℤ) ∣ k i - k' i := by
        have e : col k = col k' :=
          (Finset.mem_filter.1 hk).2.trans (Finset.mem_filter.1 hk').2.symm
        have := (ZMod.intCast_eq_intCast_iff_dvd_sub (k' i) (k i) 4).1 (congrFun e i).symm
        exact_mod_cast this
      have h := F.unitRange _ _ (localCube T k).measurableSet (localCube T k').measurableSet
        (unitSeparated_localCube hT hne h4)
      refine (IndepFun_iff_Indep _ _ _).2 ?_
      exact indep_of_indep_of_le_right (indep_of_indep_of_le_left h (hm k).comap_le)
        (hm k').comap_le
    have h := IndepFun.variance_sum (μ := P) (X := X)
      (s := s.filter fun k => col k = g) (fun k _ => hL k) hind
    rw [variance_of_integral_eq_zero (hSL g).aestronglyMeasurable.aemeasurable (hS0 g)] at h
    rw [h]
    exact Finset.sum_congr rfl fun k _ =>
      variance_of_integral_eq_zero (hL k).aestronglyMeasurable.aemeasurable (h0 k)
  have hsum (a : CoeffSpace 2) : ∑ k ∈ s, X k a = ∑ g, S g a := by
    simp only [hS, Finset.sum_apply]
    exact (Finset.sum_fiberwise s col fun k => X k a).symm
  have hcard : (Finset.univ : Finset (Fin 2 → ZMod 4)).card = 16 := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    norm_num
  have hpt (a : CoeffSpace 2) : (∑ k ∈ s, X k a) ^ 2 ≤ 16 * ∑ g, S g a ^ 2 := by
    rw [hsum]
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun g => S g a)
    rw [hcard] at this
    exact_mod_cast this
  have i1 : Integrable (fun a => (∑ k ∈ s, X k a) ^ 2) P :=
    (memLp_finsetSum s fun k _ => hL k).integrable_sq
  have i2 : Integrable (fun a => ∑ g, S g a ^ 2) P :=
    integrable_finsetSum _ fun g _ => (hSL g).integrable_sq
  refine (integral_mono i1 (i2.const_mul 16) hpt).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_finsetSum _ fun g _ => (hSL g).integrable_sq]
  congr 1
  simp only [hvar]
  exact Finset.sum_fiberwise s col fun k => ∫ a, X k a ^ 2 ∂P

/-- The variance of `∫ c B` for a local field `B` and a density `c ≤ c₁`. -/
theorem integral_sq_local_le (F : Facts P D Λ) {T : ℝ} (hT : 1 ≤ T)
    {B : Vec 2 → CoeffSpace 2 → ℝ} (hB : IsLocalField T B) {K σ c₁ : ℝ}
    (hK : ∀ y a, |B y a| ≤ K) (hσ : ∀ y, ∫ a, B y a ^ 2 ∂P ≤ σ ^ 2)
    {c : Vec 2 → ℝ} (hcm : Measurable c) (hc0 : ∀ y, 0 ≤ c y) (hc : Integrable c)
    (hc1 : ∫ y, c y = 1) (hcb : ∀ y, c y ≤ c₁) :
    MemLp (fun a => ∫ y, c y * (B y a - ∫ b, B y b ∂P)) 2 P ∧
      ∫ a, (∫ y, c y * (B y a - ∫ b, B y b ∂P)) ^ 2 ∂P ≤ 16 * σ ^ 2 * (c₁ * T ^ 2) := by
  have := F.prob
  have hT0 : 0 < T := one_pos.trans_le hT
  have hBm := hB.measurable
  set m : Vec 2 → ℝ := fun y => ∫ b, B y b ∂P with hm
  have hmm : Measurable m := (hBm.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  have hK0 : 0 ≤ K :=
    (abs_nonneg _).trans (hK 0 (Classical.choice (nonempty_of_isProbabilityMeasure P)))
  have hmK (y : Vec 2) : |m y| ≤ K := by
    have h := norm_integral_le_of_norm_le_const (μ := P) (f := B y) (C := K)
      (Eventually.of_forall fun a => by simpa only [Real.norm_eq_abs] using hK y a)
    simpa using h
  set H : Vec 2 → CoeffSpace 2 → ℝ := fun y a => B y a - m y with hH
  have hHm : Measurable (Function.uncurry H) := hBm.sub (hmm.comp measurable_fst)
  have hHK (y : Vec 2) (a : CoeffSpace 2) : |H y a| ≤ 2 * K := by
    refine (abs_sub _ _).trans ?_
    linarith [hK y a, hmK y]
  have hBy (y : Vec 2) : Measurable (B y) := hBm.comp measurable_prodMk_left
  have hBL (y : Vec 2) : MemLp (B y) 2 P :=
    MemLp.of_bound (hBy y).aestronglyMeasurable K
      (Eventually.of_forall fun a => by simpa only [Real.norm_eq_abs] using hK y a)
  have hHL (y : Vec 2) : MemLp (H y) 2 P := (hBL y).sub (memLp_const (m y))
  have hHσ (y : Vec 2) : ∫ a, H y a ^ 2 ∂P ≤ σ ^ 2 := by
    have e : ∫ a, H y a ^ 2 ∂P = ∫ a, B y a ^ 2 ∂P - m y ^ 2 := by
      have i1 : Integrable (fun a => B y a ^ 2) P := (hBL y).integrable_sq
      have i2 : Integrable (fun a => 2 * m y * B y a) P :=
        ((hBL y).integrable one_le_two).const_mul _
      have i3 : Integrable (fun a => B y a ^ 2 - 2 * m y * B y a) P := i1.sub i2
      have e1 : ∫ a, H y a ^ 2 ∂P = ∫ a, (B y a ^ 2 - 2 * m y * B y a + m y ^ 2) ∂P :=
        integral_congr_ae (Eventually.of_forall fun a => by simp only [hH]; ring)
      rw [e1, integral_add i3 (integrable_const _), integral_sub i1 i2, integral_const_mul,
        integral_const, probReal_univ, one_smul]
      simp only [hm]
      ring
    rw [e]
    linarith [hσ y, sq_nonneg (m y)]
  have hcH (a : CoeffSpace 2) : Integrable fun y => c y * H y a :=
    hc.mul_bdd (hHm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hHK y a)
  set X : (Fin 2 → ℤ) → CoeffSpace 2 → ℝ := fun k a => ∫ y in piece T k, c y * H y a with hX
  set w : (Fin 2 → ℤ) → ℝ := fun k => ∫ y in piece T k, c y with hw
  have hw0 (k : Fin 2 → ℤ) : 0 ≤ w k := integral_nonneg hc0
  have hdisj : Pairwise (Function.onFun Disjoint (piece T)) := fun k k' hne =>
    Set.disjoint_left.2 fun y h1 h2 => hne (h1.symm.trans h2)
  have hcover : ⋃ k, piece T k = Set.univ :=
    Set.eq_univ_of_forall fun y => Set.mem_iUnion.2 ⟨nearest T y, rfl⟩
  have hXsum (a : CoeffSpace 2) : HasSum (fun k => X k a) (∫ y, c y * H y a) := by
    have h := hasSum_integral_iUnion (μ := volume) (f := fun y => c y * H y a)
      (measurableSet_piece T) hdisj (hcH a).integrableOn
    rwa [hcover, setIntegral_univ] at h
  have hwsum (s : Finset (Fin 2 → ℤ)) : ∑ k ∈ s, w k ≤ 1 := by
    have h := hasSum_integral_iUnion (μ := volume) (f := c) (measurableSet_piece T) hdisj
      hc.integrableOn
    rw [hcover, setIntegral_univ, hc1] at h
    exact sum_le_hasSum s (fun k _ => hw0 k) h
  have hXm (k : Fin 2 → ℤ) : Measurable[coeffSigma 2 (localCube T k).toSet] (X k) :=
    measurable_pieceIntegral hB hcm hmm k
  have hXb (k : Fin 2 → ℤ) (a : CoeffSpace 2) : |X k a| ≤ 2 * K * w k := by
    have h := norm_integral_le_of_norm_le (μ := volume.restrict (piece T k))
      (f := fun y => c y * H y a) (hc.integrableOn.const_mul (2 * K))
      (Eventually.of_forall fun y => by
        rw [norm_mul, Real.norm_of_nonneg (hc0 y), Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hHK y a) (hc0 y))
    rwa [integral_const_mul] at h
  have hXL (k : Fin 2 → ℤ) : MemLp (X k) 2 P :=
    MemLp.of_bound ((hXm k).mono (coeffSigma_le_univ _) le_rfl).aestronglyMeasurable (2 * K * w k)
      (Eventually.of_forall fun a => by simpa only [Real.norm_eq_abs] using hXb k a)
  have hX0 (k : Fin 2 → ℤ) : ∫ a, X k a ∂P = 0 := by
    have hprod : Integrable (fun p : Vec 2 × CoeffSpace 2 => c p.1 * H p.1 p.2)
        ((volume.restrict (piece T k)).prod P) := by
      have h1 := (hc.integrableOn (s := piece T k)).mul_prod (integrable_const (μ := P) (1 : ℝ))
      simp only [mul_one] at h1
      exact h1.mul_bdd hHm.aestronglyMeasurable
        (Eventually.of_forall fun p => by simpa only [Real.norm_eq_abs] using hHK p.1 p.2)
    simp only [hX]
    rw [← integral_integral_swap (f := fun y a => c y * H y a) hprod]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    have : ∫ a, H y a ∂P = 0 := by
      simp only [hH]
      rw [integral_sub ((hBL y).integrable one_le_two) (integrable_const _), integral_const,
        probReal_univ, one_smul]
      exact sub_self _
    simp [integral_const_mul, this]
  have hX2 (k : Fin 2 → ℤ) : ∫ a, X k a ^ 2 ∂P ≤ σ ^ 2 * w k ^ 2 := by
    have h := (integral_sq_weight_le (ν := volume.restrict (piece T k)) (P := P) hc0 hcm
      hc.integrableOn hHm hHL hHσ).2
    refine h.trans ?_
    have e : ∫ y in piece T k, c y * ∫ a, H y a ^ 2 ∂P ≤ w k * σ ^ 2 := by
      simp only [hw]
      rw [← integral_mul_const]
      exact integral_mono_of_nonneg (Eventually.of_forall fun y =>
          mul_nonneg (hc0 y) (integral_nonneg fun _ => sq_nonneg _))
        (hc.integrableOn.mul_const _)
        (Eventually.of_forall fun y => mul_le_mul_of_nonneg_left (hHσ y) (hc0 y))
    calc (∫ y in piece T k, c y) * ∫ y in piece T k, c y * ∫ a, H y a ^ 2 ∂P
        ≤ w k * (w k * σ ^ 2) := mul_le_mul_of_nonneg_left e (hw0 k)
      _ = σ ^ 2 * w k ^ 2 := by ring
  have hc10 : 0 ≤ c₁ := (hc0 0).trans (hcb 0)
  have hwmax (k : Fin 2 → ℤ) : w k ≤ c₁ * T ^ 2 := by
    have hfin : volume (piece T k) < ⊤ :=
      (volume_piece_le hT0 k).trans_lt ENNReal.ofReal_lt_top
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := c) (C := c₁) hfin
      (fun y _ => by
        rw [Real.norm_of_nonneg (hc0 y)]
        exact hcb y)
    rw [Real.norm_of_nonneg (hw0 k)] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hc10)
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (volume_piece_le hT0 k)
    rwa [ENNReal.toReal_ofReal (sq_nonneg T)] at this
  have hfin (s : Finset (Fin 2 → ℤ)) :
      ∫ a, (∑ k ∈ s, X k a) ^ 2 ∂P ≤ 16 * σ ^ 2 * (c₁ * T ^ 2) := by
    refine (integral_sq_sum_le F hT hXm hXL hX0 s).trans ?_
    have h1 : ∑ k ∈ s, ∫ a, X k a ^ 2 ∂P ≤ σ ^ 2 * (c₁ * T ^ 2) := by
      have h2 : ∑ k ∈ s, w k ^ 2 ≤ c₁ * T ^ 2 := by
        have h3 : ∑ k ∈ s, w k ^ 2 ≤ ∑ k ∈ s, c₁ * T ^ 2 * w k :=
          Finset.sum_le_sum fun k _ => by
            rw [sq]
            exact mul_le_mul_of_nonneg_right (hwmax k) (hw0 k)
        refine h3.trans ?_
        rw [← Finset.mul_sum]
        exact mul_le_of_le_one_right (mul_nonneg hc10 (sq_nonneg _)) (hwsum s)
      refine (Finset.sum_le_sum fun k _ => hX2 k).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    linarith
  have hlim : Tendsto (fun s : Finset (Fin 2 → ℤ) => ∫ a, (∑ k ∈ s, X k a) ^ 2 ∂P) atTop
      (𝓝 (∫ a, (∫ y, c y * H y a) ^ 2 ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (2 * K) ^ 2)
      (Eventually.of_forall fun s => ?_) (Eventually.of_forall fun s => ?_)
      (integrable_const _) (Eventually.of_forall fun a => (hXsum a).pow 2)
    · exact ((memLp_finsetSum s fun k _ => hXL k).integrable_sq).aestronglyMeasurable
    · refine Eventually.of_forall fun a => ?_
      rw [norm_pow, Real.norm_eq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => hXb k a).trans ?_)
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (mul_nonneg zero_le_two hK0) (hwsum s)
  have hbound := le_of_tendsto' hlim hfin
  have hYm : AEStronglyMeasurable (fun a => ∫ y, c y * H y a) P :=
    (((hcm.comp measurable_fst).mul hHm).stronglyMeasurable.integral_prod_left'
      (μ := volume)).aestronglyMeasurable
  refine ⟨MemLp.of_bound hYm (2 * K) (Eventually.of_forall fun a => ?_), hbound⟩
  have h := norm_integral_le_of_norm_le (μ := volume) (f := fun y => c y * H y a)
    (hc.const_mul (2 * K)) (Eventually.of_forall fun y => by
      rw [norm_mul, Real.norm_of_nonneg (hc0 y), Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hHK y a) (hc0 y))
  rwa [integral_const_mul, hc1, mul_one] at h

end HDHC.Plane.P11
