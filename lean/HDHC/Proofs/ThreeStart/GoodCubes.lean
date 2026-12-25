module

public import HDHC.Proofs.Cube.CubeMeasurable
public import HDHC.Proofs.Cube.CubeTiling
public import HDHC.Proofs.ThreeStart.GoodCubes.Entries
public import HDHC.Proofs.ThreeStart.GoodCubes.Independence
public import HDHC.Proofs.Walk.GlobalNetwork
public import HDHC.Proofs.Walk.MeanComparison
public import HDHC.Proofs.Walk.StationaryParts
public import HDHC.Proofs.Walk.UnitPriceBounds
public import HDHC.Statements.ThreeStart.CubeMeanDecay
public import HDHC.Statements.ThreeStart.GoodCubes
public import HDHC.Statements.ThreeStart.StartSolutions
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Good cubes

Target `GoodCubes.Stmt`. The statements `CubeMeanDecay.Stmt` ((76')) and `StartSolutions.Stmt` of
the other packets are used as hypotheses; `MeanComparison` is applied from the part Walk.

The cube of side `m²` is tiled by `m³` cubes `D_w` of side `m`, and `M(D) ≤ m⁻³ Σ_w M(D_w)`. The
entries of `M(D_w)` have all moments and depend on `D_w` only, so the average of their fluctuations
has moments of order `m^{-3/2}`. No square root of the mean form is used: the entries are taken in
the coordinates of the load, and `|b|² ≤ C_K √U G_U(b)`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

namespace ThreeT2

variable {n : ℕ}

/-- The quadratic form with small entries. -/
private theorem sum_form_le (b : BlockVec 3) (M : BlockCoord 3 → BlockCoord 3 → ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) (hM : ∀ α β, |M α β| ≤ τ) :
    ∑ α, ∑ β, blockCoordOf b α * (M α β * blockCoordOf b β) ≤
      6 * τ * (vecNormSq b.1 + vecNormSq b.2) := by
  set c := blockCoordOf b with hc
  have h1 : ∑ α, ∑ β, c α * (M α β * c β) ≤ τ * (∑ α, |c α|) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun β _ => (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul_of_nonneg_left (hM α β) (mul_nonneg (abs_nonneg (c α)) (abs_nonneg (c β)))
    linear_combination this
  have h2 : (∑ α, |c α|) ^ 2 ≤ 6 * (vecNormSq b.1 + vecNormSq b.2) := by
    refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun α => |c α|)).trans_eq ?_
    have h3 : ∑ α, |c α| ^ 2 = vecNormSq b.1 + vecNormSq b.2 := by
      simp only [sq_abs]
      simp only [hc, blockCoordOf, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, vecNormSq,
        vecDot, sq]
    rw [h3]
    simp
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 hτ).trans_eq (by ring))

/-- The deterministic step: if the average of the centred entries over the tiles is small and the
mean entries satisfy the bound (76'), then the cube of side `m²` is good. -/
private theorem cubePrice_le_of_tiles {m : ℕ} (hm : 1 ≤ m) (z₀ : Fin 3 → ℤ)
    (Λ : (Fin 3 → ℤ) → CellMap 3 n) (hΛ : ∀ z, IsNetwork (Λ z) ∧ IsIrreducible (Λ z))
    (X μ : (Fin 3 → ℤ) → BlockCoord 3 → BlockCoord 3 → ℝ)
    (hX : ∀ w ∈ cubeCells 0 m, ∀ α β,
      blockMatEntry (cubeMatrix Λ (tile z₀ m w)) α β = X w α β)
    (b : BlockVec 3) {τ δ ε N G : ℝ} (hτ : 0 ≤ τ)
    (hZ : ∀ α β, |((m : ℝ) ^ 3)⁻¹ * ∑ w ∈ cubeCells 0 m, (X w α β - μ w α β)| ≤ τ)
    (hμ : ∀ w ∈ cubeCells 0 m,
      ∑ α, ∑ β, blockCoordOf b α * (μ w α β * blockCoordOf b β) ≤ (1 + δ) * G)
    (hG : vecNormSq b.1 + vecNormSq b.2 ≤ N * G) (hG0 : 0 ≤ G) (h : 6 * τ * N + δ ≤ ε) :
    cubePrice Λ (cubeCells z₀ (m ^ 2)) b ≤ (1 + ε) * G := by
  have htile := (CubeTiling.proof 3 n z₀ Λ b).2 m m hm hm fun z _ => hΛ z
  rw [sq]
  refine htile.trans ?_
  set I := cubeCells (d := 3) 0 m with hI
  have hcard : I.card = m ^ 3 := by simp [hI, cubeCells, Fintype.card_piFinset]
  have hm3 : (0 : ℝ) < (m : ℝ) ^ 3 := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  have hprice : ∀ w ∈ I, cubePrice Λ (cubeCells (z₀ + (m : ℤ) • w) m) b =
      ∑ α, ∑ β, blockCoordOf b α * (X w α β * blockCoordOf b β) := by
    intro w hw
    have hne : (tile z₀ m w).Nonempty := by
      refine ⟨z₀ + (m : ℤ) • w, mem_tile.2 fun i => ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      omega
    have h1 := ((CubeWellPosed.proof 3 n _ hne).2 Λ fun z _ => hΛ z).2.1 b
    change cubePrice Λ (tile z₀ m w) b = _
    rw [← h1, blockForm_eq_sum]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by rw [hX w hw]
  set Z : BlockCoord 3 → BlockCoord 3 → ℝ := fun α β =>
    ((m : ℝ) ^ 3)⁻¹ * ∑ w ∈ I, (X w α β - μ w α β) with hZdef
  have hsum : ((m : ℝ) ^ 3)⁻¹ * ∑ w ∈ I, cubePrice Λ (cubeCells (z₀ + (m : ℤ) • w) m) b =
      (∑ α, ∑ β, blockCoordOf b α * (Z α β * blockCoordOf b β)) +
        ((m : ℝ) ^ 3)⁻¹ * ∑ w ∈ I, ∑ α, ∑ β,
          blockCoordOf b α * (μ w α β * blockCoordOf b β) := by
    have hswap : ∀ f : (Fin 3 → ℤ) → BlockCoord 3 → BlockCoord 3 → ℝ,
        ∑ w ∈ I, ∑ α, ∑ β, blockCoordOf b α * (f w α β * blockCoordOf b β) =
          ∑ α, ∑ β, blockCoordOf b α * ((∑ w ∈ I, f w α β) * blockCoordOf b β) := fun f => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun β _ => by rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_congr rfl hprice, hswap X, hswap μ]
    simp only [Finset.mul_sum (a := ((m : ℝ) ^ 3)⁻¹), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    simp only [hZdef, Finset.sum_sub_distrib]
    ring
  rw [show ((m : ℝ) ^ 3)⁻¹ = (((m : ℝ)) ^ 3)⁻¹ from rfl, hsum]
  have h1 := sum_form_le b Z hτ hZ
  have h2 : ((m : ℝ) ^ 3)⁻¹ * ∑ w ∈ I, ∑ α, ∑ β,
      blockCoordOf b α * (μ w α β * blockCoordOf b β) ≤ (1 + δ) * G := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hμ) (inv_nonneg.2 hm3.le)).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_pow, inv_mul_cancel_left₀ hm3.ne']
  have h3 : 6 * τ * (vecNormSq b.1 + vecNormSq b.2) ≤ 6 * τ * (N * G) :=
    mul_le_mul_of_nonneg_left hG (by positivity)
  have h4 := mul_le_mul_of_nonneg_right h hG0
  linear_combination h1 + h2 + h3 + h4

/-- `√(m³) m^{4/5} / m³ = m^{-7/10}`. -/
private theorem rpow_tiles {m : ℝ} (hm : 0 < m) :
    √(m ^ 3) / m ^ 3 * m ^ (4 / 5 : ℝ) = m ^ (-(7 / 10) : ℝ) := by
  have h1 : √(m ^ 3) = m ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast m 3, ← Real.rpow_mul hm.le]
    norm_num
  rw [h1, ← Real.rpow_natCast m 3, ← Real.rpow_sub hm, ← Real.rpow_add hm]
  norm_num

/-- The mean of a variable to the power `q` is at most the mean of the power, so centring costs a
factor `2`. -/
private theorem integral_abs_sub_mean_pow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hm : Measurable X) {q : ℕ} (hq : 1 ≤ q) {R : ℝ}
    (hint : Integrable (fun ω => |X ω| ^ q) μ) (hb : ∫ ω, |X ω| ^ q ∂μ ≤ R ^ q) :
    Integrable (fun ω => |X ω - ∫ x, X x ∂μ| ^ q) μ ∧
      ∫ ω, (X ω - ∫ x, X x ∂μ) ∂μ = 0 ∧
      ∫ ω, |X ω - ∫ x, X x ∂μ| ^ q ∂μ ≤ (2 * R) ^ q := by
  set a := ∫ x, X x ∂μ with ha
  have hq0 : q ≠ 0 := by omega
  have hX1 : Integrable X μ := by
    refine (integrable_const (1 : ℝ) |>.add hint).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, Pi.add_apply]
    rcases le_total |X ω| 1 with h | h
    · exact h.trans (le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _))
    · exact (le_self_pow₀ h hq0).trans (le_add_of_nonneg_left zero_le_one)
  have haq : |a| ^ q ≤ ∫ ω, |X ω| ^ q ∂μ := by
    have h1 : |a| ≤ ∫ ω, |X ω| ∂μ := abs_integral_le_integral_abs
    refine (pow_le_pow_left₀ (abs_nonneg _) h1 q).trans ?_
    exact (convexOn_pow q).map_integral_le (continuous_pow q).continuousOn isClosed_Ici
      (ae_of_all _ fun ω => Set.mem_Ici.2 (abs_nonneg (X ω))) hX1.abs hint
  have hpt : ∀ ω, |X ω - a| ^ q ≤ 2 ^ (q - 1) * (|X ω| ^ q + |a| ^ q) := fun ω =>
    (pow_le_pow_left₀ (abs_nonneg _) (abs_sub (X ω) a) q).trans
      (add_pow_le (abs_nonneg _) (abs_nonneg _) q)
  have hmaj : Integrable (fun ω => (2 : ℝ) ^ (q - 1) * (|X ω| ^ q + |a| ^ q)) μ :=
    (hint.add (integrable_const _)).const_mul _
  have hint' : Integrable (fun ω => |X ω - a| ^ q) μ := by
    refine hmaj.mono' ((continuous_abs.measurable.comp (hm.sub_const a)).pow_const
      q).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    exact hpt ω
  refine ⟨hint', ?_, ?_⟩
  · rw [integral_sub hX1 (integrable_const a), integral_const, probReal_univ, one_smul, ← ha,
      sub_self]
  · refine (integral_mono hint' hmaj hpt).trans ?_
    rw [integral_const_mul, integral_add hint (integrable_const _), integral_const,
      probReal_univ, one_smul, mul_pow]
    have h2 : (2 : ℝ) ^ q = 2 ^ (q - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hq]
    rw [h2, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith

end ThreeT2

open ThreeT2 in
/-- T3.6 from (76') and the existence of the solutions. -/
theorem GoodCubes.proof_of (hdec : CubeMeanDecay.Stmt) (hsol : StartSolutions.Stmt) :
    GoodCubes.Stmt := by
  have hcmp : MeanComparison.Stmt :=
    MeanComparison.proof_of (StationaryParts.proof_of GlobalNetwork.proof) UnitPriceBounds.proof
  intro s
  obtain ⟨cD, hD⟩ := hdec s
  obtain ⟨c₀, hS⟩ := hsol 3 s le_rfl
  obtain ⟨cM, hM⟩ := hcmp 3 s c₀ (by norm_num)
  obtain ⟨cu, hcu, hu⟩ := unitPrice_flat_le UnitPriceBounds.proof (d := 3) (by norm_num) s.c
  refine ⟨max cD 0 + 1, fun q hq => ?_⟩
  set κ : ℝ := s.cH (cu * q) / q with hκ
  set A : ℝ := 36 * (384 * rosenthalConst q * cu) ^ q with hA
  set a : ℝ := max 0 (Real.logb 2 A) with ha
  set cq : ℝ := max 0 (a + (κ + cM) * q) with hcq
  refine ⟨cq, fun n S _ _ E K U hK hU hE hmass T Km hT z₀ m hm => ?_⟩
  have := hE.isProbabilityMeasure
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have h2KU : (2 : ℝ) ≤ 2 * K * U := by
    have := mul_le_mul (show (2 : ℝ) ≤ 2 * K by linarith) hU zero_le_one (by linarith)
    linarith
  have hU0 : 0 < U := zero_lt_one.trans_le hU
  have hsU0 : 0 < √U := Real.sqrt_pos.2 hU0
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rcases Nat.eq_zero_or_pos q with hq0 | hqpos
  · -- `q = 0`: the bound is at least one
    refine prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_)
    simp only [hq0, pow_zero, mul_one, Nat.cast_zero, mul_zero, zero_div, neg_zero, Real.rpow_zero]
    exact Real.one_le_rpow h2K (le_max_left _ _)
  have hq2 : 2 ≤ q := by
    obtain ⟨k, hk⟩ := hq
    omega
  have hqr : (0 : ℝ) < q := by exact_mod_cast hqpos
  -- the maps, the tiles and measurable versions of the entries
  set I := cubeCells (d := 3) 0 m with hI
  have htne : ∀ w, (tile z₀ m w).Nonempty := fun w => by
    refine ⟨z₀ + (m : ℤ) • w, mem_tile.2 fun i => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    omega
  choose mm hmm hmmeq using fun (w : Fin 3 → ℤ) (α β : BlockCoord 3) =>
    CubeMeasurable.proof 3 n (tile z₀ m w) (htne w) α β
  set g : BlockCoord 3 → BlockCoord 3 → (w : Fin 3 → ℤ) →
      (((tile z₀ m w : Set (Fin 3 → ℤ))) → S) → ℝ := fun α β w y =>
    mm w α β fun z => physMap U (E.map (y ⟨z.1, z.2⟩)) with hg
  have hgm : ∀ α β w, Measurable (g α β w) := fun α β w => by
    refine (hmm w α β).comp (Measurable.of_eval fun z => ?_)
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    exact ((hE.measurable_map i j).comp (measurable_pi_apply _)).const_mul (√U)
  set X : BlockCoord 3 → BlockCoord 3 → (Fin 3 → ℤ) → Sample 3 S → ℝ :=
    fun α β w x => g α β w (restrictTo _ x) with hX
  have hXm : ∀ α β w, Measurable (X α β w) := fun α β w =>
    (hgm α β w).comp (Measurable.of_eval fun c => measurable_pi_apply _)
  have hgood : ∀ᵐ x ∂E.law, (∀ z, IsRegularCellMap U s.c (E.weight (x z)) (E.map (x z))) ∧
      ∀ z, 1 ≤ E.weight (x z) := by
    filter_upwards [hE.isNetworkField] with x hx
    exact ⟨hx.regular, hx.one_le_H⟩
  have hnet : ∀ x : Sample 3 S, (∀ z, IsRegularCellMap U s.c (E.weight (x z)) (E.map (x z))) →
      ∀ z, IsNetwork (physMap U (E.field x z)) ∧ IsIrreducible (physMap U (E.field x z)) :=
    fun x hx z => ⟨isNetwork_physMap (hx z).isNetwork,
      isIrreducible_physMap hU0 (hx z).isIrreducible⟩
  have hXeq : ∀ x : Sample 3 S, (∀ z, IsRegularCellMap U s.c (E.weight (x z)) (E.map (x z))) →
      ∀ α β w, blockMatEntry (cubeMatrix (fun z => physMap U (E.field x z)) (tile z₀ m w)) α β =
        X α β w x := fun x hx α β w =>
    hmmeq w α β (fun z => physMap U (E.field x z)) fun z _ => hnet x hx z
  -- moments of the entries
  set R : ℝ := 2 * √U * cu * (2 * K) ^ κ * 2 with hR
  have hR0 : 0 ≤ R := by positivity
  have hmom : ∀ α β, ∀ w ∈ I, Integrable (fun x => |X α β w x| ^ q) E.law ∧
      ∫ x, |X α β w x| ^ q ∂E.law ≤ R ^ q := by
    intro α β w _
    have havg := avg_weight_moment E hK hcu hE.stationary hE.measurable_weight hE.moment
      (hgood.mono fun x hx => hx.2) (show 1 ≤ q by omega) (htne w)
    set Gw : Sample 3 S → ℝ := fun x =>
      ((tile z₀ m w).card : ℝ)⁻¹ * ∑ z ∈ tile z₀ m w, E.weight (x z) ^ cu with hGw
    have hpt : ∀ᵐ x ∂E.law, |X α β w x| ^ q ≤ (4 * √U * cu) ^ q * Gw x ^ q := by
      filter_upwards [hgood] with x hx
      have h := abs_entry_le hU (by linarith) (htne w) (A := E.field x)
        (H := fun z => E.weight (x z)) hx.2 hx.1
        (fun z p r => hu n U _ hU (hx.2 z) _ (hx.1 z) p r z) α β
      rw [hXeq x hx.1] at h
      rw [← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) h q
    have hmaj : Integrable (fun x => (4 * √U * cu) ^ q * Gw x ^ q) E.law := havg.1.const_mul _
    have hint : Integrable (fun x => |X α β w x| ^ q) E.law := by
      refine hmaj.mono' ((continuous_abs.measurable.comp (hXm α β w)).pow_const
        q).aestronglyMeasurable (hpt.mono fun x hx => ?_)
      rwa [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    refine ⟨hint, (integral_mono_ae hint hmaj hpt).trans ?_⟩
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left havg.2 (by positivity)).trans_eq ?_
    have e : ((2 * K) ^ κ) ^ q = (2 * K) ^ s.cH (cu * q) := by
      rw [← Real.rpow_mul_natCast h2K0.le, hκ, div_mul_cancel₀ _ hqr.ne']
    rw [← e, ← mul_pow, hR]
    ring
  -- the fluctuation of the average over the tiles
  set μ : BlockCoord 3 → BlockCoord 3 → (Fin 3 → ℤ) → ℝ := fun α β w => ∫ x, X α β w x ∂E.law
    with hμ
  set Z : BlockCoord 3 → BlockCoord 3 → Sample 3 S → ℝ := fun α β x =>
    ((m : ℝ) ^ 3)⁻¹ * ∑ w ∈ I, (X α β w x - μ α β w) with hZ
  set τ : ℝ := (m : ℝ) ^ (-(4 / 5) : ℝ) / (6 * ((2 * K) ^ cM * √U)) with hτ
  have hN0 : 0 < (2 * K) ^ cM * √U := mul_pos (Real.rpow_pos_of_pos h2K0 _) hsU0
  have hτ0 : 0 < τ := div_pos (Real.rpow_pos_of_pos hm0 _) (by positivity)
  have hm3 : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
  set Bq : ℝ := 8 * rosenthalConst q * √((m : ℝ) ^ 3) * (2 * R) with hBq
  have hρ := rosenthalConst_nonneg q
  have hBq0 : 0 ≤ Bq := by positivity
  have htail : ∀ α β, E.law.real {x | τ ≤ |Z α β x|} ≤ (Bq / (m : ℝ) ^ 3 / τ) ^ q := by
    intro α β
    have hc := fun w (hw : w ∈ I) => integral_abs_sub_mean_pow_le (μ := E.law) (hXm α β w)
      (show 1 ≤ q by omega) (hmom α β w hw).1 (hmom α β w hw).2
    have hsum := integral_abs_sum_tiles_le (Q := E.law) hE.rangeDependent z₀ hm hq2
      (show 0 ≤ 2 * R by linarith) (fun w y => g α β w y - μ α β w)
      (fun w => (hgm α β w).sub_const _) (fun w x => X α β w x - μ α β w) (fun w x => rfl)
      (fun w hw => (hc w hw).1) (fun w hw => (hc w hw).2.1) (fun w hw => (hc w hw).2.2)
    have hZq : ∀ x, |Z α β x| ^ q =
        (((m : ℝ) ^ 3)⁻¹) ^ q * |∑ w ∈ I, (X α β w x - μ α β w)| ^ q := fun x => by
      rw [hZ]
      dsimp only
      rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hm3.le), mul_pow]
    have hZint : Integrable (fun x => |Z α β x| ^ q) E.law := by
      simp only [hZq]
      exact hsum.1.const_mul _
    have hZle : ∫ x, |Z α β x| ^ q ∂E.law ≤ (Bq / (m : ℝ) ^ 3) ^ q := by
      simp only [hZq]
      rw [integral_const_mul, div_eq_inv_mul, mul_pow (((m : ℝ) ^ 3)⁻¹)]
      exact mul_le_mul_of_nonneg_left hsum.2 (by positivity)
    have hmk := mul_meas_ge_le_integral_of_nonneg (μ := E.law)
      (ae_of_all _ fun x => pow_nonneg (abs_nonneg (Z α β x)) q) hZint (τ ^ q)
    have hsub : {x | τ ≤ |Z α β x|} ⊆ {x | τ ^ q ≤ |Z α β x| ^ q} := fun x hx =>
      pow_le_pow_left₀ hτ0.le hx q
    have h1 := mul_le_mul_of_nonneg_left (measureReal_mono (μ := E.law) hsub)
      (pow_nonneg hτ0.le q)
    rw [div_pow (Bq / (m : ℝ) ^ 3), le_div_iff₀ (pow_pos hτ0 q), mul_comm]
    exact h1.trans (hmk.trans hZle)
  -- the good event
  have hsub : ∀ᵐ x ∂E.law, x ∈ {x | ¬ IsGoodCube U ((2 * K * U) ^ (max cD 0 + 1) *
        (m : ℝ) ^ (-(4 / 5) : ℝ)) (E.field x) T Km (cubeCells z₀ (m ^ 2))} →
      x ∈ ⋃ i : BlockCoord 3 × BlockCoord 3, {x | τ ≤ |Z i.1 i.2 x|} := by
    filter_upwards [hgood] with x hx hbad
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le, Prod.forall] at hcon
    refine hbad fun p r => ?_
    have hHS := hS n S E K U hK hU hE hmass
    have hMc := (hM n S E K U hK hU hE hHS T Km hT).1 p r
    have hQ0 : 0 ≤ vecNormSq p + vecNormSq r := add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _)
    have hG0 : 0 ≤ meanForm T Km p r := by
      have h1 : 0 ≤ meanForm T Km p r / √U :=
        le_trans (div_nonneg (mul_nonneg (Real.rpow_nonneg h2K0.le _) hQ0) hU0.le) hMc.1
      have := mul_nonneg h1 hsU0.le
      rwa [div_mul_cancel₀ _ hsU0.ne'] at this
    have hG : vecNormSq p + vecNormSq r ≤ (2 * K) ^ cM * √U * meanForm T Km p r := by
      have h1 := hMc.1
      rw [Real.rpow_neg h2K0.le, div_le_div_iff₀ hU0 hsU0, inv_mul_eq_div, div_mul_eq_mul_div,
        div_le_iff₀ (Real.rpow_pos_of_pos h2K0 _)] at h1
      have h2 : meanForm T Km p r * U * (2 * K) ^ cM =
          ((2 * K) ^ cM * √U * meanForm T Km p r) * √U := by
        conv_lhs => rw [← Real.mul_self_sqrt hU0.le]
        ring
      rw [h2] at h1
      exact le_of_mul_le_mul_right h1 hsU0
    refine cubePrice_le_of_tiles hm z₀ _ (hnet x hx.1) (fun w α β => X α β w x)
      (fun w α β => μ α β w) (fun w _ α β => hXeq x hx.1 α β w) (p, r) hτ0.le
      (fun α β => (hcon α β).le) (δ := (2 * K * U) ^ cD * (m : ℝ) ^ (-(9 / 10) : ℝ))
      (fun w _ => ?_) hG hG0 ?_
    · -- the mean entries, from (76')
      have hae : ∀ᵐ y ∂E.law,
          cubePrice (fun z => physMap U (E.field y z)) (tile z₀ m w) (p, r) =
            ∑ α, ∑ β, blockCoordOf (p, r) α * (X α β w y * blockCoordOf (p, r) β) ∧
          0 ≤ cubePrice (fun z => physMap U (E.field y z)) (tile z₀ m w) (p, r) := by
        filter_upwards [hgood] with y hy
        have h1 := ((CubeWellPosed.proof 3 n _ (htne w)).2 _
          fun z _ => hnet y hy.1 z).2.1 (p, r)
        refine ⟨?_, (cubePrice_physMap_bounds hU (htne w) (A := E.field y)
          (H := fun z => E.weight (y z)) hy.1
          (fun z p r => hu n U _ hU (hy.2 z) _ (hy.1 z) p r z) (p, r)).1⟩
        rw [← h1, blockForm_eq_sum]
        exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by
          rw [hXeq y hy.1]
      have hXint : ∀ α β, Integrable (X α β w) E.law := fun α β => by
        rename_i hw
        refine (integrable_const (1 : ℝ) |>.add (hmom α β w hw).1).mono'
          (hXm α β w).aestronglyMeasurable (ae_of_all _ fun y => ?_)
        rw [Real.norm_eq_abs, Pi.add_apply]
        rcases le_total |X α β w y| 1 with h | h
        · exact h.trans (le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _))
        · exact (le_self_pow₀ h (by omega)).trans (le_add_of_nonneg_left zero_le_one)
      have hterm : ∀ α β, Integrable (fun y =>
          blockCoordOf (p, r) α * (X α β w y * blockCoordOf (p, r) β)) E.law := fun α β =>
        ((hXint α β).mul_const _).const_mul _
      have hint : Integrable (fun y => ∑ α, ∑ β,
          blockCoordOf (p, r) α * (X α β w y * blockCoordOf (p, r) β)) E.law :=
        integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => hterm α β
      have hmean : ∑ α, ∑ β, blockCoordOf (p, r) α * (μ α β w * blockCoordOf (p, r) β) =
          ∫ y, ∑ α, ∑ β, blockCoordOf (p, r) α * (X α β w y * blockCoordOf (p, r) β) ∂E.law := by
        rw [integral_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => hterm α β]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [integral_finsetSum _ fun β _ => hterm α β]
        exact Finset.sum_congr rfl fun β _ => by
          rw [integral_const_mul, integral_mul_const]
      have h0 : 0 ≤ᵐ[E.law] fun y => ∑ α, ∑ β,
          blockCoordOf (p, r) α * (X α β w y * blockCoordOf (p, r) β) :=
        hae.mono fun y hy => hy.2.trans_eq hy.1
      have hdecw := hD n S E K U hK hU hE hmass T Km hT (z₀ + (m : ℤ) • w) m hm p r
      have hB0 : 0 ≤ (1 + (2 * K * U) ^ cD * (m : ℝ) ^ (-(9 / 10) : ℝ)) * meanForm T Km p r :=
        mul_nonneg (add_nonneg zero_le_one (mul_nonneg (Real.rpow_nonneg (by linarith) _)
          (Real.rpow_nonneg hm0.le _))) hG0
      rw [hmean, integral_eq_lintegral_of_nonneg_ae h0 hint.aestronglyMeasurable]
      refine ENNReal.toReal_le_of_le_ofReal hB0 (le_trans (le_of_eq ?_) hdecw)
      exact lintegral_congr_ae (hae.mono fun y hy => congrArg ENNReal.ofReal hy.1.symm)
    · have h1 : 6 * τ * ((2 * K) ^ cM * √U) = (m : ℝ) ^ (-(4 / 5) : ℝ) := by
        rw [hτ]
        field_simp
      rw [h1]
      have h2 : (m : ℝ) ^ (-(9 / 10) : ℝ) ≤ (m : ℝ) ^ (-(4 / 5) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
      have h3 : (2 * K * U) ^ cD + 1 ≤ (2 * K * U) ^ (max cD 0 + 1) := by
        have h4 : (2 * K * U) ^ cD ≤ (2 * K * U) ^ max cD 0 :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)
        have h5 : 1 ≤ (2 * K * U) ^ max cD 0 :=
          Real.one_le_rpow (by linarith) (le_max_right _ _)
        rw [Real.rpow_add (by linarith), Real.rpow_one]
        have := mul_le_mul_of_nonneg_left h2KU (zero_le_one.trans h5)
        linarith
      have h6 := mul_le_mul_of_nonneg_left h2
        (Real.rpow_nonneg (show 0 ≤ 2 * K * U by linarith) cD)
      have h7 := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hm0.le (-(4 / 5) : ℝ))
      linear_combination h6 + h7
  -- the union bound
  refine (measure_mono_ae hsub).trans ?_
  refine (measure_iUnion_fintype_le _ _).trans ?_
  have hreal : ∀ i : BlockCoord 3 × BlockCoord 3,
      E.law {x | τ ≤ |Z i.1 i.2 x|} ≤ ENNReal.ofReal ((Bq / (m : ℝ) ^ 3 / τ) ^ q) := fun i => by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (htail i.1 i.2)
  refine (Finset.sum_le_sum fun i _ => hreal i).trans ?_
  have hval : Bq / (m : ℝ) ^ 3 / τ =
      384 * rosenthalConst q * cu * (2 * K) ^ (κ + cM) * U * (m : ℝ) ^ (-(7 / 10) : ℝ) := by
    have h1 : (m : ℝ) ^ (-(4 / 5) : ℝ) = ((m : ℝ) ^ (4 / 5 : ℝ))⁻¹ := Real.rpow_neg hm0.le _
    have h2 : (m : ℝ) ^ (4 / 5 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hm0 _).ne'
    rw [← rpow_tiles hm0, Real.rpow_add h2K0, hBq, hτ, h1, hR]
    conv_rhs => arg 1; arg 2; rw [← Real.mul_self_sqrt hU0.le]
    field_simp
    ring
  have hcard : Fintype.card (BlockCoord 3 × BlockCoord 3) = 36 := by simp
  rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hval]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsplit : ((36 : ℕ) : ℝ) * (384 * rosenthalConst q * cu * (2 * K) ^ (κ + cM) * U *
        (m : ℝ) ^ (-(7 / 10) : ℝ)) ^ q =
      A * ((2 * K) ^ ((κ + cM) * q)) * U ^ q * (m : ℝ) ^ (-(7 * q / 10) : ℝ) := by
    have e1 : ((2 * K) ^ (κ + cM)) ^ q = (2 * K) ^ ((κ + cM) * q) :=
      (Real.rpow_mul_natCast h2K0.le _ _).symm
    have e2 : ((m : ℝ) ^ (-(7 / 10) : ℝ)) ^ q = (m : ℝ) ^ (-(7 * q / 10) : ℝ) := by
      rw [← Real.rpow_mul_natCast hm0.le]
      congr 1
      ring
    rw [mul_pow, mul_pow, mul_pow, e1, e2, hA]
    push_cast
    ring
  rw [hsplit]
  have hA0 : 0 ≤ A := by positivity
  have hAle : A ≤ (2 * K) ^ a := by
    have h1 : A ≤ (2 : ℝ) ^ a := by
      rcases hA0.eq_or_lt with h | h
      · rw [← h]
        positivity
      refine le_trans (le_of_eq (Real.rpow_logb two_pos (by norm_num) h).symm) ?_
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (le_max_right _ _)
    exact h1.trans (Real.rpow_le_rpow two_pos.le (by linarith) (le_max_left _ _))
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hU0.le _))
    (Real.rpow_nonneg hm0.le _)
  refine (mul_le_mul_of_nonneg_right hAle (Real.rpow_nonneg h2K0.le _)).trans ?_
  rw [← Real.rpow_add h2K0]
  exact Real.rpow_le_rpow_of_exponent_le h2K (le_max_right _ _)

end HDHC
