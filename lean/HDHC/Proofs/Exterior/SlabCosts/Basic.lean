module

public import HDHC.Defs.Exterior.Blocks
public import HDHC.Defs.Walk.Environment
public import HDHC.Proofs.Exterior.BlockCount.Means
public import HDHC.Proofs.Walk.WalkProjection.Ingredients

/-!
# Tails, independence of one block and overlap of boxes

General facts for `SlabCosts.Stmt`: a tame function has a small tail, a function of one block
outside `D` is independent of the merged array, and a sum of sums over boxes counts each term a
bounded number of times.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC.ExtG

section Tails

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}

/-- The integral over a set is at most the second norm times the root of the measure. -/
theorem setLIntegral_le_lqNorm_two {X : Ω → ℝ≥0∞} (hX : AEMeasurable X Q) {A : Set Ω}
    (hA : MeasurableSet A) :
    ∫⁻ x in A, X x ∂Q ≤ lqNorm 2 X Q * Q A ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq Q (p := 2) (q := 2)
    ⟨by norm_num, by norm_num, by norm_num⟩ hX
    (g := A.indicator fun _ => (1 : ℝ≥0∞)) (aemeasurable_const.indicator hA)
  have h1 : ∫⁻ x in A, X x ∂Q =
      ∫⁻ x, (X * A.indicator (fun _ => (1 : ℝ≥0∞)) : Ω → ℝ≥0∞) x ∂Q := by
    rw [← lintegral_indicator hA]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ A <;> simp [hx]
  have h2 : ∫⁻ x, (A.indicator (fun _ => (1 : ℝ≥0∞)) x) ^ (2 : ℝ) ∂Q = Q A := by
    rw [← lintegral_indicator_one hA]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ A <;> simp [hx]
  rw [h1]
  rw [h2] at h
  exact h

/-- The first moment of a tame function. -/
theorem lintegral_le_of_loss {prof : ℝ → ℝ → ℝ} {K U δ : ℝ} {X : Ω → ℝ≥0∞} {y : ℝ≥0∞}
    (h : HasLossProfile prof K U X y Q) (hδ : 0 < δ) :
    ∫⁻ x, X x ∂Q ≤ lossFactor K U (prof 1 δ) δ * y := by
  have h1 := h 1 δ le_rfl hδ
  simpa [lqNorm] using h1

/-- A tame function exceeds `(2K)^c U^(2δ) y` with probability at most `U^(-δp)`. -/
theorem meas_gt_le_of_loss {prof : ℝ → ℝ → ℝ} {K U δ p y : ℝ} {X : Ω → ℝ≥0∞}
    (h : HasLossProfile prof K U X (ENNReal.ofReal y) Q) (hX : AEMeasurable X Q) (hp : 1 ≤ p)
    (hδ : 0 < δ) (hK : 1 < K) (hU : 1 ≤ U) (hy : 0 < y) :
    Q {x | ENNReal.ofReal ((2 * K) ^ prof p δ * U ^ (2 * δ) * y) < X x} ≤
      ENNReal.ofReal (U ^ (-(δ * p))) := by
  have hU0 : 0 < U := zero_lt_one.trans_le hU
  have h2K : 0 < 2 * K := by linarith
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set a : ℝ := (2 * K) ^ prof p δ * U ^ δ * y with ha
  have ha0 : 0 < a := by positivity
  set t : ℝ := (2 * K) ^ prof p δ * U ^ (2 * δ) * y with ht
  have ht0 : 0 < t := by positivity
  have hta : t = U ^ δ * a := by
    rw [ht, ha, two_mul δ, Real.rpow_add hU0]; ring
  have h1 : lqNorm p X Q ≤ ENNReal.ofReal a := by
    refine (h p δ hp hδ).trans_eq ?_
    rw [lossFactor, ← ENNReal.ofReal_mul (by positivity)]
  have h2 : ∫⁻ x, X x ^ p ∂Q ≤ ENNReal.ofReal (a ^ p) := by
    have h3 := ENNReal.rpow_le_rpow h1 hp0.le
    rw [lqNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_pos ha0] at h3
    exact h3
  have h4 : {x | ENNReal.ofReal t < X x} ⊆ {x | ENNReal.ofReal (t ^ p) ≤ X x ^ p} := by
    intro x hx
    rw [Set.mem_ofPred_eq, ← ENNReal.ofReal_rpow_of_pos ht0]
    exact ENNReal.rpow_le_rpow (le_of_lt hx) hp0.le
  have htp : (0 : ℝ) < t ^ p := Real.rpow_pos_of_pos ht0 _
  refine (measure_mono h4).trans ((meas_ge_le_lintegral_div (hX.pow_const p)
    (ENNReal.ofReal_pos.2 htp).ne' ENNReal.ofReal_ne_top).trans ?_)
  refine (ENNReal.div_le_div_right h2 _).trans_eq ?_
  rw [← ENNReal.ofReal_div_of_pos htp]
  congr 1
  have h5 : t ^ p = U ^ (δ * p) * a ^ p := by
    rw [hta, Real.mul_rpow (Real.rpow_nonneg hU0.le _) ha0.le, ← Real.rpow_mul hU0.le]
  rw [h5, Real.rpow_neg hU0.le]
  have h6 : a ^ p ≠ 0 := (Real.rpow_pos_of_pos ha0 _).ne'
  field_simp

end Tails

section Blocks

variable {I J : Type} {S : I → Type} [∀ i, MeasurableSpace (S i)] [DecidableEq J] [Fintype J]
  (b : I → J) (Q : Measure (∀ i, S i)) [IsProbabilityMeasure Q]

/-- A function of the block `j ∉ D` of `X` is independent of the array `(X_D, X'_{Dᶜ})`. -/
theorem lintegral_mul_merge
    (hb : iIndepFun (fun j => restrictTo (S := S) (b ⁻¹' {j})) Q) (D : Finset J) {j : J}
    (hj : j ∉ D) {f g : (∀ i, S i) → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hloc : ∀ x y, (∀ i, b i = j → x i = y i) → f x = f y) :
    ∫⁻ x, ∫⁻ x', f x * g (mergeBlocks b D x x') ∂Q ∂Q = (∫⁻ x, f x ∂Q) * ∫⁻ y, g y ∂Q := by
  have hF : Measurable fun x => ∫⁻ x', f x * g (mergeBlocks b D x x') ∂Q :=
    Measurable.lintegral_prod_right'
      (f := fun p : (∀ i, S i) × (∀ i, S i) => f p.1 * g (mergeBlocks b D p.1 p.2))
      ((hf.comp measurable_fst).mul (hg.comp (X10.measurable_merge b D)))
  have hmp := X10.mp_merge b Q hb {j}
  rw [← hmp.lintegral_comp hF]
  have h1 : ∀ a c : ∀ i, S i,
      (∫⁻ x', f (mergeBlocks b {j} a c) * g (mergeBlocks b D (mergeBlocks b {j} a c) x') ∂Q) =
        f a * ∫⁻ x', g (mergeBlocks b D c x') ∂Q := by
    intro a c
    have h2 : f (mergeBlocks b {j} a c) = f a := by
      refine hloc _ _ fun i hi => ?_
      simp [mergeBlocks, hi]
    have h3 : ∀ x', mergeBlocks b D (mergeBlocks b {j} a c) x' = mergeBlocks b D c x' := by
      intro x'
      funext i
      by_cases hi : b i ∈ D
      · have hij : b i ≠ j := fun h => hj (h ▸ hi)
        simp [mergeBlocks, hi, hij]
      · simp [mergeBlocks, hi]
    simp only [h2, h3]
    exact lintegral_const_mul _ (hg.comp ((X10.measurable_merge b D).comp
      measurable_prodMk_left))
  simp only [h1]
  have hG : Measurable fun c => ∫⁻ x', g (mergeBlocks b D c x') ∂Q :=
    Measurable.lintegral_prod_right'
      (f := fun p : (∀ i, S i) × (∀ i, S i) => g (mergeBlocks b D p.1 p.2))
      (hg.comp (X10.measurable_merge b D))
  rw [lintegral_prod_mul hf.aemeasurable hG.aemeasurable]
  congr 1
  exact (lintegral_prod (fun p : (∀ i, S i) × (∀ i, S i) => g (mergeBlocks b D p.1 p.2))
    (hg.comp (X10.measurable_merge b D)).aemeasurable).symm.trans
    ((X10.mp_merge b Q hb D).lintegral_comp hg)

/-- The part of `q` on the blocks where the sum of `q` is small goes with the weight of `X`; on the
rest `q` of the merged array is independent of the block `σ i` of `X`. -/
theorem tsum_lintegral_split {ι : Type*} [Countable ι]
    (hb : iIndepFun (fun j => restrictTo (S := S) (b ⁻¹' {j})) Q) (D : Finset J) (σ : ι → J)
    (hσ : ∀ i, σ i ∉ D) (a : ι → (∀ i, S i) → ℝ≥0∞) (q : ι → (∀ i, S i) → ℝ≥0∞)
    (H : (∀ i, S i) → ℝ≥0∞) (φ : J → (∀ i, S i) → ℝ≥0∞) (Φ T h : ℝ≥0∞)
    (ham : ∀ i, Measurable (a i)) (hqm : ∀ i, Measurable (q i)) (hHm : Measurable H)
    (hφm : ∀ j, Measurable (φ j))
    (haloc : ∀ i x y, (∀ z, b z = σ i → x z = y z) → a i x = a i y)
    (haH : ∀ i x, a i x ≤ H x) (hφ : ∀ j x, φ j x ≤ Φ) (hh : ∀ i, ∫⁻ x, a i x ∂Q ≤ h) :
    ∑' i, ∫⁻ x, ∫⁻ x', a i x * φ (σ i) x * q i (mergeBlocks b D x x') ∂Q ∂Q ≤
      T * (∑ j ∈ Dᶜ, ∫⁻ x, φ j x * H x ∂Q) +
        Φ * h * ∫⁻ y, ∑ j ∈ Dᶜ,
          {y | T < ∑' i, if σ i = j then q i y else 0}.indicator
            (fun y => ∑' i, if σ i = j then q i y else 0) y ∂Q := by
  classical
  set Qs : J → (∀ i, S i) → ℝ≥0∞ := fun j y => ∑' i, if σ i = j then q i y else 0 with hQs
  have hQm : ∀ j, Measurable (Qs j) := fun j => Measurable.tsum fun i => by
    by_cases h : σ i = j
    · simpa only [h, ite_true] using hqm i
    · simp only [h, ite_false]; exact measurable_const
  have hA : ∀ j, MeasurableSet {y | T < Qs j y} := fun j =>
    measurableSet_lt measurable_const (hQm j)
  set lo : ι → (∀ i, S i) → ℝ≥0∞ := fun i => {y | T < Qs (σ i) y}ᶜ.indicator (q i) with hlo
  set hi : ι → (∀ i, S i) → ℝ≥0∞ := fun i => {y | T < Qs (σ i) y}.indicator (q i) with hhi
  have hlom : ∀ i, Measurable (lo i) := fun i => (hqm i).indicator (hA _).compl
  have hhim : ∀ i, Measurable (hi i) := fun i => (hqm i).indicator (hA _)
  have hsplit : ∀ i y, q i y = lo i y + hi i y := fun i y =>
    (congrFun (Set.indicator_compl_add_self {y | T < Qs (σ i) y} (q i)) y).symm
  have hM : Measurable fun p : (∀ i, S i) × (∀ i, S i) => mergeBlocks b D p.1 p.2 :=
    X10.measurable_merge b D
  have hp : ∀ i (g : (∀ i, S i) → ℝ≥0∞), Measurable g →
      Measurable fun p : (∀ i, S i) × (∀ i, S i) =>
        a i p.1 * φ (σ i) p.1 * g (mergeBlocks b D p.1 p.2) := fun i g hg =>
    (((ham i).comp measurable_fst).mul ((hφm _).comp measurable_fst)).mul (hg.comp hM)
  have hpair : ∀ i (g : (∀ i, S i) → ℝ≥0∞), Measurable g →
      ∫⁻ x, ∫⁻ x', a i x * φ (σ i) x * g (mergeBlocks b D x x') ∂Q ∂Q =
        ∫⁻ p, a i p.1 * φ (σ i) p.1 * g (mergeBlocks b D p.1 p.2) ∂Q.prod Q := fun i g hg =>
    (lintegral_prod _ (hp i g hg).aemeasurable).symm
  have h1 : ∀ i, ∫⁻ x, ∫⁻ x', a i x * φ (σ i) x * q i (mergeBlocks b D x x') ∂Q ∂Q ≤
      (∫⁻ p, a i p.1 * φ (σ i) p.1 * lo i (mergeBlocks b D p.1 p.2) ∂Q.prod Q) +
        Φ * h * ∫⁻ y, hi i y ∂Q := by
    intro i
    rw [hpair i (q i) (hqm i)]
    have h2 : (fun p : (∀ i, S i) × (∀ i, S i) =>
        a i p.1 * φ (σ i) p.1 * q i (mergeBlocks b D p.1 p.2)) =
        fun p => a i p.1 * φ (σ i) p.1 * lo i (mergeBlocks b D p.1 p.2) +
          a i p.1 * φ (σ i) p.1 * hi i (mergeBlocks b D p.1 p.2) := by
      funext p
      rw [hsplit i, mul_add]
    rw [h2, lintegral_add_left (hp i _ (hlom i))]
    refine add_le_add le_rfl ?_
    calc ∫⁻ p, a i p.1 * φ (σ i) p.1 * hi i (mergeBlocks b D p.1 p.2) ∂Q.prod Q
        ≤ ∫⁻ p, Φ * (a i p.1 * hi i (mergeBlocks b D p.1 p.2)) ∂Q.prod Q := by
          refine lintegral_mono fun p => ?_
          rw [mul_comm (a i p.1), mul_assoc]
          exact mul_le_mul' (hφ _ _) le_rfl
      _ = Φ * ∫⁻ p, a i p.1 * hi i (mergeBlocks b D p.1 p.2) ∂Q.prod Q :=
          lintegral_const_mul _ (((ham i).comp measurable_fst).mul ((hhim i).comp hM))
      _ = Φ * ((∫⁻ x, a i x ∂Q) * ∫⁻ y, hi i y ∂Q) := by
          rw [lintegral_prod (fun p : (∀ i, S i) × (∀ i, S i) =>
            a i p.1 * hi i (mergeBlocks b D p.1 p.2))
            (((ham i).comp measurable_fst).mul ((hhim i).comp hM)).aemeasurable]
          rw [lintegral_mul_merge b Q hb D (hσ i) (ham i) (hhim i) (haloc i)]
      _ ≤ Φ * h * ∫⁻ y, hi i y ∂Q := by
          rw [mul_assoc]
          exact mul_le_mul' le_rfl (mul_le_mul' (hh i) le_rfl)
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
  have hfib : ∀ f : ι → ℝ≥0∞, ∑' i, f i = ∑ j ∈ Dᶜ, ∑' i, if σ i = j then f i else 0 := by
    intro f
    rw [← Summable.tsum_finsetSum fun j _ => ENNReal.summable]
    refine tsum_congr fun i => ?_
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_compl.2 (hσ i))]
  refine add_le_add ?_ (mul_le_mul' le_rfl ?_)
  · rw [← lintegral_tsum fun i => (hp i _ (hlom i)).aemeasurable]
    have h3 : ∀ p : (∀ i, S i) × (∀ i, S i),
        ∑' i, a i p.1 * φ (σ i) p.1 * lo i (mergeBlocks b D p.1 p.2) ≤
          ∑ j ∈ Dᶜ, T * (φ j p.1 * H p.1) := by
      intro p
      rw [hfib]
      refine Finset.sum_le_sum fun j _ => ?_
      set y := mergeBlocks b D p.1 p.2 with hy
      have h4 : ∀ i, (if σ i = j then a i p.1 * φ (σ i) p.1 * lo i y else 0) ≤
          (φ j p.1 * H p.1) * (if σ i = j then lo i y else 0) := by
        intro i
        split_ifs with h
        · rw [h, mul_comm (a i p.1)]
          exact mul_le_mul' (mul_le_mul' le_rfl (haH i _)) le_rfl
        · exact zero_le
      refine (ENNReal.tsum_le_tsum h4).trans ?_
      rw [ENNReal.tsum_mul_left, mul_comm T]
      refine mul_le_mul' le_rfl ?_
      by_cases hT : T < Qs j y
      · refine le_of_eq_of_le (ENNReal.tsum_eq_zero.2 fun i => ?_) zero_le
        split_ifs with h
        · exact Set.indicator_of_notMem
            (show y ∉ {y | T < Qs (σ i) y}ᶜ by rw [h]; exact fun hc => hc hT) _
        · rfl
      · refine (ENNReal.tsum_le_tsum fun i => ?_).trans (not_lt.1 hT)
        split_ifs with h
        · exact Set.indicator_le_self _ _ _
        · exact le_rfl
    refine (lintegral_mono h3).trans ?_
    have h5 : ∀ j, Measurable fun x => φ j x * H x := fun j => (hφm j).mul hHm
    rw [lintegral_finsetSum (f := fun j (p : (∀ i, S i) × (∀ i, S i)) => T * (φ j p.1 * H p.1)) _
      fun j _ => ((h5 j).comp measurable_fst).const_mul T, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => le_of_eq ?_
    rw [lintegral_const_mul (f := fun p : (∀ i, S i) × (∀ i, S i) => φ j p.1 * H p.1) T
      ((h5 j).comp measurable_fst), lintegral_prod (fun p : (∀ i, S i) × (∀ i, S i) =>
        φ j p.1 * H p.1) ((h5 j).comp measurable_fst).aemeasurable]
    simp
  · rw [← lintegral_tsum fun i => (hhim i).aemeasurable]
    refine lintegral_mono fun y => ?_
    change ∑' i, hi i y ≤ ∑ j ∈ Dᶜ, {y | T < Qs j y}.indicator (Qs j) y
    rw [hfib]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hT : T < Qs j y
    · rw [Set.indicator_of_mem (show y ∈ {y | T < Qs j y} from hT)]
      refine ENNReal.tsum_le_tsum fun i => ?_
      split_ifs with h
      · exact Set.indicator_le_self _ _ _
      · exact le_rfl
    · refine le_of_eq_of_le (ENNReal.tsum_eq_zero.2 fun i => ?_) zero_le
      split_ifs with h
      · exact Set.indicator_of_notMem (show y ∉ {y | T < Qs (σ i) y} by rw [h]; exact hT) _
      · rfl

end Blocks

/-- The sum over a set of cells of the sums over their boxes, when the boxes lie in `W`. -/
theorem tsum_sum_latticeBox_le {d : ℕ} {ι : Type*} (k : ℕ) (e : ι → Fin d → ℤ)
    (he : Function.Injective e) (W : Set (Fin d → ℤ))
    (hW : ∀ i, ∀ z ∈ latticeBox k (e i), z ∈ W) (f : (Fin d → ℤ) → ℝ≥0∞) :
    ∑' i, ∑ z ∈ latticeBox k (e i), f z ≤
      ((latticeBox k (0 : Fin d → ℤ)).card : ℝ≥0∞) * ∑' w : W, f w := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum, tsum_subtype W f]
  refine iSup_le fun s => ?_
  have h1 : ∑ i ∈ s, ∑ z ∈ latticeBox k (e i), f z =
      ∑ z ∈ s.image e, ∑ w ∈ latticeBox k z, W.indicator f w := by
    rw [Finset.sum_image fun a _ b _ h => he h]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun z hz => ?_
    rw [Set.indicator_of_mem (hW i z hz)]
  rw [h1]
  exact HDHC.W8.sum_sum_latticeBox_le k _ _

/-- The square of a difference of block means of a bounded function. -/
theorem sq_blockPart_le {I J : Type} {S : I → Type} [∀ i, MeasurableSpace (S i)] [DecidableEq J]
    (b : I → J) (Q : Measure (∀ i, S i)) [IsProbabilityMeasure Q] (D : Finset J)
    {G : (∀ i, S i) → ℝ} {M : ℝ} (hG : ∀ x, |G x| ≤ M) (j : J) (x : ∀ i, S i) :
    blockPart b Q D G j x ^ 2 ≤ (2 * M) ^ 2 := by
  have hmean : ∀ E : Finset J, |blockMean b Q E G x| ≤ M := by
    intro E
    have h := norm_integral_le_of_norm_le_const (μ := Q)
      (f := fun y => G (mergeBlocks b E x y)) (C := M) (ae_of_all _ fun y => hG _)
    rwa [probReal_univ, mul_one] at h
  have h : |blockPart b Q D G j x| ≤ 2 * M := by
    refine (abs_sub _ _).trans ?_
    rw [two_mul]
    exact add_le_add (hmean _) (hmean _)
  exact sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2

end HDHC.ExtG
