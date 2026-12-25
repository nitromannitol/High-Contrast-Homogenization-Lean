module

public import HDHC.Statements.Cell.CheckTools

/-!
# The energy of a square integrable pair on a box

Helpers for `MeshDomination.Stmt` and `MeshLimit.Stmt`, Lemma `c:smooth`: the bounds of `|X|²_𝓜` by
the Euclidean length, and the continuity of `∫_O |X|²_𝓜` in `L²(O)`.
-/

public section

open MeasureTheory Matrix Filter
open scoped Topology

namespace HDHC.MeshDomination

variable {d : ℕ}

theorem vecNormSq_eq_sum_sq (v : Vec d) : vecNormSq v = ∑ i, v i ^ 2 := by
  simp only [vecNormSq, vecDot, sq]

/-- `|X|²_𝓜 ≤ C (|g|² + |j|²)`. -/
theorem pairEnergy_le {lam Lam : ℝ} {A : Mat d} (hA : IsEllipticMatrix lam Lam A)
    (X : BlockVec d) :
    pairEnergy A X ≤
      (Lam + 2 * lam⁻¹ * Lam ^ 2 + 2 * lam⁻¹) * (vecNormSq X.1 + vecNormSq X.2) := by
  rw [pairEnergy_eq]
  refine (Homogenization.blockMatrixOfCoeff_quadratic_plainUpperBound_of_isEllipticMatrix hA
    X.1 X.2).trans ?_
  change (Lam + 2 * lam⁻¹ * Lam ^ 2) * vecNormSq X.1 + 2 * lam⁻¹ * vecNormSq X.2 ≤ _
  have h1 := vecNormSq_nonneg X.1
  have h2 := vecNormSq_nonneg X.2
  have h3 : 0 ≤ lam⁻¹ := inv_nonneg.2 hA.1.le
  have h4 : 0 ≤ Lam := hA.1.le.trans hA.2.1
  have h5 : 0 ≤ 2 * lam⁻¹ * Lam ^ 2 := by positivity
  nlinarith [mul_nonneg h3 h1, mul_nonneg h4 h2, mul_nonneg h5 h2]

/-- `c (|g|² + |j|²) ≤ |X|²_𝓜`. -/
theorem le_pairEnergy {lam Lam : ℝ} {A : Mat d} (hA : IsEllipticMatrix lam Lam A)
    (X : BlockVec d) :
    lam / (1 + 2 * Lam ^ 2) * (vecNormSq X.1 + vecNormSq X.2) ≤ pairEnergy A X := by
  rw [pairEnergy_eq]
  exact Homogenization.blockMatrixOfCoeff_coercive_of_isEllipticMatrix hA X

/-- The parallelogram identity of the quadratic form `|X|²_𝓜`. -/
theorem pairEnergy_parallelogram (A : Mat d) (X Z : BlockVec d) {s : ℝ} (hs : s ≠ 0) :
    pairEnergy A (X + Z) + pairEnergy A (s • X - s⁻¹ • Z) =
      (1 + s ^ 2) * pairEnergy A X + (1 + (s⁻¹) ^ 2) * pairEnergy A Z := by
  unfold pairEnergy
  simp only [vecDot_eq_dotProduct, matVecMul_eq_mulVec, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, Matrix.mulVec_add, Matrix.mulVec_sub,
    Matrix.mulVec_smul, dotProduct_add, add_dotProduct, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  field_simp
  ring

theorem pairEnergy_add_le {lam Lam : ℝ} {A : Mat d} (hA : IsEllipticMatrix lam Lam A)
    (X Z : BlockVec d) {t : ℝ} (ht : 0 < t) :
    pairEnergy A (X + Z) ≤ (1 + t) * pairEnergy A X + (1 + t⁻¹) * pairEnergy A Z := by
  have h := pairEnergy_parallelogram A X Z (Real.sqrt_ne_zero'.2 ht)
  rw [inv_pow, Real.sq_sqrt ht.le] at h
  linarith [pairEnergy_nonneg hA (√t • X - (√t)⁻¹ • Z)]

theorem pairEnergy_neg (A : Mat d) (X : BlockVec d) : pairEnergy A (-X) = pairEnergy A X := by
  unfold pairEnergy
  simp only [vecDot_eq_dotProduct, matVecMul_eq_mulVec, Prod.fst_neg, Prod.snd_neg,
    Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, sub_neg_eq_add,
    neg_add_eq_sub]
  rw [← neg_sub X.2, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]

theorem memLp_block_components {U : Set (Vec d)} {X : Vec d → BlockVec d}
    (hX : MemLp X 2 (volume.restrict U)) :
    (∀ i, MemLp (fun x => (X x).1 i) 2 (volume.restrict U)) ∧
      ∀ i, MemLp (fun x => (X x).2 i) 2 (volume.restrict U) :=
  ⟨fun i => memLp_pi_iff.1 (hX.continuousLinearMap_comp
      (ContinuousLinearMap.fst ℝ (Vec d) (Vec d))) i,
    fun i => memLp_pi_iff.1 (hX.continuousLinearMap_comp
      (ContinuousLinearMap.snd ℝ (Vec d) (Vec d))) i⟩

theorem integrableOn_pairEnergy {O : Box d} (hO : O.IsNondegenerate) {a : CoeffField d}
    (ha : IsEllipticOn O.toSet a) {X : Vec d → BlockVec d}
    (hX : MemLp X 2 (volume.restrict O.toSet)) :
    IntegrableOn (fun x => pairEnergy (a x) (X x)) O.toSet :=
  integrableOn_pairBilin_box hO ha hX hX

theorem tendsto_integral_sq {μ : Measure (Vec d)} {f : ℕ → Vec d → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (h : Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x ^ 2 ∂μ) atTop (𝓝 0) := by
  have h1 : ∀ n, ∫ x, f n x ^ 2 ∂μ = (eLpNorm (f n) 2 μ).toReal ^ 2 := by
    intro n
    have h2 : 0 ≤ ∫ x, f n x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    rw [(hf n).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    have h3 : ∫ x, ‖f n x‖ ^ (2 : ENNReal).toReal ∂μ = ∫ x, f n x ^ 2 ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    rw [h3, ENNReal.toReal_ofReal (Real.rpow_nonneg h2 _), ENNReal.toReal_ofNat,
      ← Real.rpow_natCast, ← Real.rpow_mul h2]
    norm_num
  have h4 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).pow 2
  simp only [Function.comp_def, ENNReal.toReal_zero] at h4
  rw [zero_pow two_ne_zero] at h4
  exact h4.congr fun n => (h1 n).symm

/-- **Continuity of the energy.** If every coordinate of `Y n` converges in `L²(O)` to that of
`X`, then `∫_O |Y n|²_𝓜 → ∫_O |X|²_𝓜`. -/
theorem tendsto_setIntegral_pairEnergy {O : Box d} (hO : O.IsNondegenerate) {a : CoeffField d}
    (ha : IsEllipticOn O.toSet a) {X : Vec d → BlockVec d}
    (hX : MemLp X 2 (volume.restrict O.toSet)) {Y : ℕ → Vec d → BlockVec d}
    (hY : ∀ n, MemLp (Y n) 2 (volume.restrict O.toSet))
    (h1 : ∀ i, Tendsto (fun n => eLpNorm (fun x => (Y n x).1 i - (X x).1 i) 2
      (volume.restrict O.toSet)) atTop (𝓝 0))
    (h2 : ∀ i, Tendsto (fun n => eLpNorm (fun x => (Y n x).2 i - (X x).2 i) 2
      (volume.restrict O.toSet)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in O.toSet, pairEnergy (a x) (Y n x)) atTop
      (𝓝 (∫ x in O.toSet, pairEnergy (a x) (X x))) := by
  obtain ⟨-, lam, Lam, hell⟩ := id ha
  set μ := volume.restrict O.toSet with hμ
  set I := ∫ x in O.toSet, pairEnergy (a x) (X x) with hI
  set D : ℕ → ℝ := fun n => ∫ x in O.toSet, pairEnergy (a x) (Y n x - X x) with hD
  have hZ : ∀ n, MemLp (fun x => Y n x - X x) 2 μ := fun n => (hY n).sub hX
  have hIX := integrableOn_pairEnergy hO ha hX
  have hIY := fun n => integrableOn_pairEnergy hO ha (hY n)
  have hIZ := fun n => integrableOn_pairEnergy hO ha (hZ n)
  have hI0 : 0 ≤ I := integral_nonneg_of_ae (hell.mono fun x hx => pairEnergy_nonneg hx _)
  have hD0 : ∀ n, 0 ≤ D n := fun n =>
    integral_nonneg_of_ae (hell.mono fun x hx => pairEnergy_nonneg hx _)
  have hDt : Tendsto D atTop (𝓝 0) := by
    set C := Lam + 2 * lam⁻¹ * Lam ^ 2 + 2 * lam⁻¹ with hC
    have hc1 := fun i n => (memLp_block_components (hZ n)).1 i
    have hc2 := fun i n => (memLp_block_components (hZ n)).2 i
    have ht : Tendsto (fun n => C * ∑ i, ((∫ x, (Y n x - X x).1 i ^ 2 ∂μ) +
        ∫ x, (Y n x - X x).2 i ^ 2 ∂μ)) atTop (𝓝 0) := by
      have h3 := (tendsto_finsetSum Finset.univ fun i _ =>
        (tendsto_integral_sq (hc1 i) (h1 i)).add
          (tendsto_integral_sq (hc2 i) (h2 i))).const_mul C
      simpa only [add_zero, Finset.sum_const_zero, mul_zero] using h3
    refine squeeze_zero' (Eventually.of_forall hD0) ?_ ht
    refine Eventually.of_forall fun n => ?_
    have hint : ∀ i, Integrable (fun x => (Y n x - X x).1 i ^ 2 + (Y n x - X x).2 i ^ 2) μ :=
      fun i => (hc1 i n).integrable_sq.add (hc2 i n).integrable_sq
    have h4 : ∑ i, ((∫ x, (Y n x - X x).1 i ^ 2 ∂μ) + ∫ x, (Y n x - X x).2 i ^ 2 ∂μ) =
        ∫ x, ∑ i, ((Y n x - X x).1 i ^ 2 + (Y n x - X x).2 i ^ 2) ∂μ := by
      rw [integral_finsetSum _ fun i _ => hint i]
      exact Finset.sum_congr rfl fun i _ =>
        (integral_add (hc1 i n).integrable_sq (hc2 i n).integrable_sq).symm
    rw [h4, ← integral_const_mul]
    refine integral_mono_ae (hIZ n) ((integrable_finsetSum _ fun i _ => hint i).const_mul C) ?_
    filter_upwards [hell] with x hx
    refine (pairEnergy_le hx _).trans (le_of_eq ?_)
    rw [vecNormSq_eq_sum_sq, vecNormSq_eq_sum_sq, Finset.sum_add_distrib]
  have key : ∀ (t : ℝ), 0 < t → ∀ n,
      (∫ x in O.toSet, pairEnergy (a x) (Y n x)) ≤ (1 + t) * I + (1 + t⁻¹) * D n ∧
      I ≤ (1 + t) * (∫ x in O.toSet, pairEnergy (a x) (Y n x)) + (1 + t⁻¹) * D n := by
    intro t ht n
    constructor
    · have i1 : Integrable (fun x => (1 + t) * pairEnergy (a x) (X x)) μ := hIX.const_mul _
      have i2 : Integrable (fun x => (1 + t⁻¹) * pairEnergy (a x) (Y n x - X x)) μ :=
        (hIZ n).const_mul _
      rw [hI, hD]
      dsimp only
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
      refine integral_mono_ae (hIY n) (i1.add i2) ?_
      filter_upwards [hell] with x hx
      have h := pairEnergy_add_le hx (X x) (Y n x - X x) ht
      rwa [add_sub_cancel] at h
    · have i1 : Integrable (fun x => (1 + t) * pairEnergy (a x) (Y n x)) μ := (hIY n).const_mul _
      have i2 : Integrable (fun x => (1 + t⁻¹) * pairEnergy (a x) (Y n x - X x)) μ :=
        (hIZ n).const_mul _
      rw [hI, hD]
      dsimp only
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
      refine integral_mono_ae hIX (i1.add i2) ?_
      filter_upwards [hell] with x hx
      have h := pairEnergy_add_le hx (Y n x) (-(Y n x - X x)) ht
      rwa [pairEnergy_neg, neg_sub, add_sub_cancel] at h
  rw [Metric.tendsto_nhds]
  intro ε hε
  set t := min 1 (ε / (8 * (I + 1))) with htdef
  have ht : 0 < t := lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have htI : t * I ≤ ε / 8 := by
    have h5 : t ≤ ε / (8 * (I + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h5
    nlinarith
  filter_upwards [hDt.eventually (eventually_lt_nhds (show 0 < ε * t / 16 by positivity))]
    with n hn
  obtain ⟨k1, k2⟩ := key t ht n
  have h6 : (1 + t⁻¹) * D n ≤ ε / 8 := by
    have h7 : 1 + t⁻¹ ≤ 2 * t⁻¹ := by
      have := (one_le_inv₀ ht).2 ht1
      linarith
    refine (mul_le_mul h7 hn.le (hD0 n) (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring
  have h8 : 0 ≤ (1 + t⁻¹) * D n := mul_nonneg (by positivity) (hD0 n)
  rw [Real.dist_eq, abs_sub_lt_iff]
  set J := ∫ x in O.toSet, pairEnergy (a x) (Y n x)
  set E := (1 + t⁻¹) * D n
  have h9 : t * J ≤ t * ((1 + t) * I + E) := mul_le_mul_of_nonneg_left k1 ht.le
  have h10 : t * (t * I) ≤ t * I := by
    have := mul_le_mul_of_nonneg_right ht1 (mul_nonneg ht.le hI0)
    rwa [one_mul] at this
  have h11 : t * E ≤ E := by
    have := mul_le_mul_of_nonneg_right ht1 h8
    rwa [one_mul] at this
  constructor
  · linarith
  · nlinarith

end HDHC.MeshDomination
