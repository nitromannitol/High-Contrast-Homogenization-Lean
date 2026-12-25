module

public import HDHC.Defs.Cube.Sanity
public import HDHC.Proofs.Cube.BlockForm
public import HDHC.Proofs.Cube.CubeWellPosed
public import HDHC.Proofs.Network.PriceDuality
public import HDHC.Proofs.ThreeStart.FluxResponse.Cell
public import HDHC.Defs.Walk.Environment
public import Mathlib.Analysis.MeanInequalitiesPow

/-!
# The entries of the matrix of the cube problem for the physical maps

Helpers of `GoodCubes.Stmt`. By the flat pair `‖M_{U,L}‖ ≤ C √U (cell average of H_C^c)`, and this
average has all moments.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.ThreeT2

variable {d n : ℕ}

/-- The price of the flat pair bounds the price of a cube. -/
theorem cubePrice_physMap_bounds [NeZero d] {U c₁ cu : ℝ} (hU : 1 ≤ U) {F : Finset (Fin d → ℤ)}
    (hF : F.Nonempty) {A : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ}
    (hreg : ∀ z, IsRegularCellMap U c₁ (H z) (A z))
    (hu : ∀ z (p q : Vec d), unitPrice U (A z) (flatVolt p z) (flatCurrent q) ≤
      cu * H z ^ cu * (vecNormSq p + 2 * vecNormSq q)) (b : BlockVec d) :
    0 ≤ cubePrice (fun z => physMap U (A z)) F b ∧
      cubePrice (fun z => physMap U (A z)) F b ≤
        √U * cu * ((F.card : ℝ)⁻¹ * ∑ z ∈ F, H z ^ cu) * (vecNormSq b.1 + 2 * vecNormSq b.2) := by
  have hU0 : 0 < U := zero_lt_one.trans_le hU
  have hΛ : ∀ z ∈ F, IsNetwork (physMap U (A z)) ∧ IsIrreducible (physMap U (A z)) :=
    fun z _ => ⟨isNetwork_physMap (hreg z).isNetwork,
      isIrreducible_physMap hU0 (hreg z).isIrreducible⟩
  have hleast := ((CubeWellPosed.proof d n F hF).2 _ hΛ).1 b
  obtain ⟨y, j, hadm, heq⟩ := hleast.1
  have hFi : (0 : ℝ) ≤ (F.card : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  constructor
  · rw [heq]
    refine mul_nonneg hFi (Finset.sum_nonneg fun z hz => ?_)
    exact PriceN2.price_nonneg (hΛ z hz).1 (hΛ z hz).2 _ (hadm.zeroTotal z hz)
  · have h := hleast.2 ⟨_, _, isAdmissiblePair_flat F b, rfl⟩
    refine h.trans ?_
    have h1 : ∑ z ∈ F, price (physMap U (A z)) (flatVolt b.1 z) (flatCurrent b.2) ≤
        ∑ z ∈ F, √U * cu * H z ^ cu * (vecNormSq b.1 + 2 * vecNormSq b.2) := by
      refine Finset.sum_le_sum fun z _ => ?_
      rw [price_physMap hU0]
      exact (mul_le_mul_of_nonneg_left (hu z b.1 b.2) (Real.sqrt_nonneg U)).trans_eq (by ring)
    refine (mul_le_mul_of_nonneg_left h1 hFi).trans_eq ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    ring

/-- `|e_α|² ≤ 1` for the basis loads, and the two load norms of `e_α + e_β`. -/
private theorem blockBasis_norms (α : BlockCoord d) :
    vecNormSq (blockBasis α).1 + 2 * vecNormSq (blockBasis α).2 ≤ 2 := by
  have h : ∀ i : Fin d, vecNormSq (Pi.single i 1 : Vec d) = 1 := fun i => by
    simp [vecNormSq, vecDot, Pi.single_apply]
  have h0 : vecNormSq (0 : Vec d) = 0 := by simp [vecNormSq, vecDot]
  cases α with
  | inl i =>
    change vecNormSq (Pi.single i 1) + 2 * vecNormSq (0 : Vec d) ≤ 2
    rw [h, h0]
    norm_num
  | inr i =>
    change vecNormSq (0 : Vec d) + 2 * vecNormSq (Pi.single i 1) ≤ 2
    rw [h, h0]
    norm_num

private theorem vecNormSq_add_le (a b : Vec d) :
    vecNormSq (a + b) ≤ 2 * vecNormSq a + 2 * vecNormSq b := by
  simp only [vecNormSq, vecDot, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_le_sum fun i _ => by linear_combination mul_self_nonneg (a i - b i)

/-- The entries of `M_{U,L}` are at most `4 √U c (cell average of H^c)`. -/
theorem abs_entry_le [NeZero d] {U c₁ cu : ℝ} (hU : 1 ≤ U) (hcu : 0 ≤ cu)
    {F : Finset (Fin d → ℤ)} (hF : F.Nonempty) {A : (Fin d → ℤ) → CellMap d n}
    {H : (Fin d → ℤ) → ℝ} (hH : ∀ z, 1 ≤ H z) (hreg : ∀ z, IsRegularCellMap U c₁ (H z) (A z))
    (hu : ∀ z (p q : Vec d), unitPrice U (A z) (flatVolt p z) (flatCurrent q) ≤
      cu * H z ^ cu * (vecNormSq p + 2 * vecNormSq q)) (α β : BlockCoord d) :
    |blockMatEntry (cubeMatrix (fun z => physMap U (A z)) F) α β| ≤
      4 * √U * cu * ((F.card : ℝ)⁻¹ * ∑ z ∈ F, H z ^ cu) := by
  set M := √U * cu * ((F.card : ℝ)⁻¹ * ∑ z ∈ F, H z ^ cu) with hM
  have hM0 : 0 ≤ M :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hcu)
      (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun z _ => Real.rpow_nonneg (zero_le_one.trans (hH z)) _))
  have hb := fun b => cubePrice_physMap_bounds hU hF hreg hu b
  have h1 : ∀ γ : BlockCoord d,
      0 ≤ cubePrice (fun z => physMap U (A z)) F (blockBasis γ) ∧
        cubePrice (fun z => physMap U (A z)) F (blockBasis γ) ≤ 2 * M := fun γ =>
    ⟨(hb _).1, (hb _).2.trans ((mul_le_mul_of_nonneg_left (blockBasis_norms γ) hM0).trans_eq
      (by ring))⟩
  have h2 : cubePrice (fun z => physMap U (A z)) F (blockBasis α + blockBasis β) ≤ 8 * M := by
    refine (hb _).2.trans ?_
    have e1 := vecNormSq_add_le (blockBasis α).1 (blockBasis β).1
    have e2 := vecNormSq_add_le (blockBasis α).2 (blockBasis β).2
    have e3 := blockBasis_norms α
    have e4 := blockBasis_norms β
    have e5 := vecNormSq_nonneg (blockBasis α).1
    have e6 := vecNormSq_nonneg (blockBasis β).1
    refine (mul_le_mul_of_nonneg_left (show _ ≤ (8 : ℝ) from ?_) hM0).trans_eq (by ring)
    change vecNormSq ((blockBasis α).1 + (blockBasis β).1) +
      2 * vecNormSq ((blockBasis α).2 + (blockBasis β).2) ≤ 8
    linarith
  rw [show 4 * √U * cu * ((F.card : ℝ)⁻¹ * ∑ z ∈ F, H z ^ cu) = 4 * M by rw [hM]; ring,
    cubeMatrix, blockMatEntry_blockMatOf]
  · split_ifs
    · rw [abs_of_nonneg (h1 α).1]
      linarith [(h1 α).2]
    · rw [abs_le]
      constructor
      · linarith [(h1 α).2, (h1 β).2, (hb (blockBasis α + blockBasis β)).1]
      · linarith [(h1 α).1, (h1 β).1]

variable {S : Type*} [MeasurableSpace S]

/-- The cell average of `H^c` over a set of cells has the moments of `H`. -/
theorem avg_weight_moment (E : WalkEnv d n S) [IsProbabilityMeasure E.law] {s : WalkConst}
    {K cu : ℝ} (hK : 1 ≤ K) (hcu : 1 ≤ cu) (hst : ∀ a, E.law.map (shiftSample a) = E.law)
    (hmeas : Measurable E.weight)
    (hmom : ∀ a : ℝ, 1 ≤ a →
      ∫⁻ x, ENNReal.ofReal (E.weights x 0) ^ a ∂E.law ≤ ENNReal.ofReal ((2 * K) ^ s.cH a))
    (h1 : ∀ᵐ x ∂E.law, ∀ z, 1 ≤ E.weights x z) {q : ℕ} (hq : 1 ≤ q)
    {F : Finset (Fin d → ℤ)} (hF : F.Nonempty) :
    Integrable (fun x => ((F.card : ℝ)⁻¹ * ∑ z ∈ F, E.weight (x z) ^ cu) ^ q) E.law ∧
      ∫ x, ((F.card : ℝ)⁻¹ * ∑ z ∈ F, E.weight (x z) ^ cu) ^ q ∂E.law ≤
        (2 * K) ^ s.cH (cu * q) := by
  have ha : 1 ≤ cu * q := one_le_mul_of_one_le_of_one_le hcu (by exact_mod_cast hq)
  have h2K : 0 ≤ (2 * K) ^ s.cH (cu * q) := Real.rpow_nonneg (by linarith) _
  have hwm : ∀ z : Fin d → ℤ, Measurable fun x : Sample d S => E.weight (x z) := fun z =>
    hmeas.comp (measurable_pi_apply z)
  have h1w : ∀ z : Fin d → ℤ, ∀ᵐ x ∂E.law, 0 ≤ E.weight (x z) := fun z =>
    h1.mono fun x hx => zero_le_one.trans (hx z)
  -- one cell
  have hz : ∀ z : Fin d → ℤ, Integrable (fun x => E.weight (x z) ^ (cu * q)) E.law ∧
      ∫ x, E.weight (x z) ^ (cu * q) ∂E.law ≤ (2 * K) ^ s.cH (cu * q) := by
    intro z
    have hsm : Measurable (shiftSample (S := S) z) :=
      Measurable.of_eval fun w => measurable_pi_apply (w + z)
    have hl : ∫⁻ x, ENNReal.ofReal (E.weight (x z) ^ (cu * q)) ∂E.law ≤
        ENNReal.ofReal ((2 * K) ^ s.cH (cu * q)) := by
      have h0 := hmom (cu * q) ha
      conv_lhs at h0 => rw [← hst z]
      rw [lintegral_map (f := fun x => ENNReal.ofReal (E.weights x 0) ^ (cu * q))
        ((hmeas.comp (measurable_pi_apply 0)).ennreal_ofReal.pow_const _) hsm] at h0
      refine le_trans (le_of_eq (lintegral_congr_ae ?_)) h0
      filter_upwards [h1w z] with x hx
      have e : E.weights (shiftSample z x) 0 = E.weight (x z) := by
        change E.weight (x (0 + z)) = _
        rw [zero_add]
      rw [e, ENNReal.ofReal_rpow_of_nonneg hx (by linarith)]
    have h0 : 0 ≤ᵐ[E.law] fun x => E.weight (x z) ^ (cu * q) :=
      (h1w z).mono fun x hx => Real.rpow_nonneg hx _
    have hm := ((hwm z).pow_const (cu * q)).aestronglyMeasurable (μ := E.law)
    have hint : Integrable (fun x => E.weight (x z) ^ (cu * q)) E.law :=
      ⟨hm, (hasFiniteIntegral_iff_ofReal h0).2 (hl.trans_lt ENNReal.ofReal_lt_top)⟩
    refine ⟨hint, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae h0 hm]
    exact ENNReal.toReal_le_of_le_ofReal h2K hl
  have hcard : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  set G : Sample d S → ℝ := fun x => (F.card : ℝ)⁻¹ * ∑ z ∈ F, E.weight (x z) ^ cu with hG
  have hGm : Measurable G :=
    (Finset.measurable_fun_sum F fun z _ => (hwm z).pow_const cu).const_mul _
  have hjen : ∀ᵐ x ∂E.law, 0 ≤ G x ^ q ∧
      G x ^ q ≤ (F.card : ℝ)⁻¹ * ∑ z ∈ F, E.weight (x z) ^ (cu * q) := by
    filter_upwards [h1] with x hx
    have h0 : ∀ z ∈ F, 0 ≤ E.weight (x z) ^ cu := fun z _ =>
      Real.rpow_nonneg (zero_le_one.trans (hx z)) _
    refine ⟨pow_nonneg (mul_nonneg (inv_nonneg.2 hcard.le) (Finset.sum_nonneg h0)) _, ?_⟩
    have h := Real.pow_arith_mean_le_arith_mean_pow F (fun _ => (F.card : ℝ)⁻¹)
      (fun z => E.weight (x z) ^ cu) (fun _ _ => inv_nonneg.2 hcard.le)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']) h0 q
    rw [← Finset.mul_sum, ← Finset.mul_sum] at h
    refine h.trans_eq (congrArg _ (Finset.sum_congr rfl fun z _ => ?_))
    exact (Real.rpow_mul_natCast (zero_le_one.trans (hx z)) cu q).symm
  have hmaj : Integrable (fun x => (F.card : ℝ)⁻¹ * ∑ z ∈ F, E.weight (x z) ^ (cu * q)) E.law :=
    (integrable_finsetSum _ fun z _ => (hz z).1).const_mul _
  have hint : Integrable (fun x => G x ^ q) E.law := by
    refine hmaj.mono' (hGm.pow_const q).aestronglyMeasurable (hjen.mono fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2
  refine ⟨hint, (integral_mono_ae hint hmaj (hjen.mono fun x hx => hx.2)).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun z _ => (hz z).1]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => (hz z).2)
    (inv_nonneg.2 hcard.le)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hcard.ne']

end HDHC.ThreeT2
