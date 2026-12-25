module

public import HDHC.Proofs.Compact.SmoothedGradient.Geometry
public import HDHC.Proofs.Compact.SmoothedOscillation.Smoothing

/-!
# Shifted regions and the sum of the terms of the chain

Helper for `SmoothedOscillation.Stmt`: a bound for the gradient on every open region gives the bound
on the shifted regions that `smoothing_le` asks for, and the squares of a telescoping sum are added
in any measure.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.CompactK10

variable {d n : ℕ}

theorem loadedEnergy_mono {U t : ℝ} {A : (Fin d → ℤ) → CellMap d n} {m v f : Contact d n → ℝ}
    {l k : (Fin d → ℤ) → Terminal d n → ℝ} {O O' : Set (Vec d)} (h : O ⊆ O') :
    loadedEnergy U t A m v f l k O ≤ loadedEnergy U t A m v f l k O' := by
  have h1 : cellsMeeting O ⊆ cellsMeeting O' := fun z ⟨q, hq, hz⟩ => ⟨q, hq, h hz⟩
  exact ENNReal.tsum_mono_subtype (fun z => ENNReal.ofReal (cellE A z v +
    unitPrice U (A z)ᵀ (l z) (k z) + t * ∑ a, m (glue z a) * f (glue z a) ^ 2)) h1

theorem solvesLoaded_mono {U : ℝ} {A : (Fin d → ℤ) → CellMap d n} {m v f : Contact d n → ℝ}
    {l k : (Fin d → ℤ) → Terminal d n → ℝ} {O O' : Set (Vec d)} (h : O ⊆ O')
    (hs : SolvesLoaded U A m v f l k O') : SolvesLoaded U A m v f l k O :=
  ⟨hs.1, fun z ⟨q, hq, hz⟩ a => hs.2 z ⟨q, hq, h hz⟩ a⟩

theorem coordDeriv_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : Mat d)
    (j : Fin 0 → Fin d) (f : Vec d → V) (y : Vec d) : coordDeriv L j f y = f y := by
  simp [coordDeriv, mulVec_zero]

/-- The integral and the counting norm over a shifted region. -/
theorem shifted_bounds (G : Vec d → ℝ≥0∞) (𝒰 : Set (Vec d)) (a : Vec d) {B : ℝ≥0∞}
    (h : ∫⁻ y in (fun y => y + a) ⁻¹' 𝒰, G y ≤ B ∧
      ∀ y₁ : Vec d, ∑' z : {z : Fin d → ℤ | intVec z + y₁ ∈ (fun y => y + a) ⁻¹' 𝒰},
        G (intVec z + y₁) ≤ B) :
    ∫⁻ y in 𝒰, G (y - a) ≤ B ∧
      ∑' z : {z : Fin d → ℤ | intVec z ∈ 𝒰}, G (intVec z - a) ≤ B := by
  constructor
  · have h1 := (measurePreserving_add_right (volume : Measure (Vec d)) a
      ).setLIntegral_comp_preimage_emb (measurableEmbedding_addRight a) (fun y => G (y - a)) 𝒰
    simp only [add_sub_cancel_right] at h1
    exact h1 ▸ h.1
  · have hset : {z : Fin d → ℤ | intVec z + -a ∈ (fun y => y + a) ⁻¹' 𝒰} =
        {z : Fin d → ℤ | intVec z ∈ 𝒰} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, neg_add_cancel_right]
    have h2 := h.2 (-a)
    rw [tsum_congr_set_coe (fun z => G (intVec z + -a)) hset] at h2
    simpa only [← sub_eq_add_neg] using h2

/-- The counting measure on the centers in `𝒰`. -/
theorem lintegral_centers (𝒰 : Set (Vec d)) (f : Vec d → ℝ≥0∞) :
    ∫⁻ y, f y ∂(Measure.sum fun z : {z : Fin d → ℤ | intVec z ∈ 𝒰} => Measure.dirac (intVec z)) =
      ∑' z : {z : Fin d → ℤ | intVec z ∈ 𝒰}, f (intVec z) := by
  rw [lintegral_sum_measure]
  exact tsum_congr fun z => lintegral_dirac _ _

theorem sq_add_sum_le {k : ℕ} (a : ℝ) (x y : ℕ → ℝ) :
    (a + ∑ i ∈ Finset.range k, (x i - y i)) ^ 2 ≤
      (2 * k + 2) * (a ^ 2 + ∑ i ∈ Finset.range k, (x i ^ 2 + y i ^ 2)) := by
  set S := ∑ i ∈ Finset.range k, (x i - y i) with hS
  set T := ∑ i ∈ Finset.range k, (x i ^ 2 + y i ^ 2) with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have h1 : S ^ 2 ≤ k * (2 * T) := by
    have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.range k) (f := fun i => x i - y i)
    rw [Finset.card_range, ← hS] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k))
    rw [hT, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    nlinarith [sq_nonneg (x i + y i)]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h3 : (a + S) ^ 2 ≤ (k + 1) * (a ^ 2 + 2 * T) := by
    rcases eq_or_lt_of_le hk with h | h
    · have h4 : S = 0 := by
        have : k = 0 := by exact_mod_cast h.symm
        simp [hS, this]
      rw [h4, ← h]
      linarith [sq_nonneg a]
    · have h5 : (k : ℝ) * (a + S) ^ 2 ≤ k * ((k + 1) * (a ^ 2 + 2 * T)) := by
        nlinarith [sq_nonneg (k * a - S), mul_le_mul_of_nonneg_left h1 (add_nonneg hk zero_le_one)]
      exact le_of_mul_le_mul_left h5 h
  refine h3.trans ?_
  nlinarith [sq_nonneg a, mul_nonneg hk (sq_nonneg a)]

/-- The squares of the terms of a telescoping sum, in any measure. -/
theorem lintegral_sq_add_sum_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {k : ℕ}
    {g a : α → ℝ} {x y : ℕ → α → ℝ} (ha : Measurable a) (hx : ∀ i, Measurable (x i))
    (hy : ∀ i, Measurable (y i))
    (hg : ∀ z, g z = a z + ∑ i ∈ Finset.range k, (x i z - y i z)) {B : ℝ≥0∞}
    (hBa : ∫⁻ z, ENNReal.ofReal (a z ^ 2) ∂μ ≤ B)
    (hBx : ∀ i < k, ∫⁻ z, ENNReal.ofReal (x i z ^ 2) ∂μ ≤ B)
    (hBy : ∀ i < k, ∫⁻ z, ENNReal.ofReal (y i z ^ 2) ∂μ ≤ B) :
    ∫⁻ z, ENNReal.ofReal (g z ^ 2) ∂μ ≤ ENNReal.ofReal ((2 * k + 2) * (2 * k + 1)) * B := by
  have hk : (0 : ℝ) ≤ 2 * k + 2 := by positivity
  have hpt : ∀ z, ENNReal.ofReal (g z ^ 2) ≤ ENNReal.ofReal (2 * k + 2) *
      (ENNReal.ofReal (a z ^ 2) + ∑ i ∈ Finset.range k,
        (ENNReal.ofReal (x i z ^ 2) + ENNReal.ofReal (y i z ^ 2))) := by
    intro z
    have h1 : ∀ i, ENNReal.ofReal (x i z ^ 2) + ENNReal.ofReal (y i z ^ 2) =
        ENNReal.ofReal (x i z ^ 2 + y i z ^ 2) := fun i =>
      (ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)).symm
    simp only [h1]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => add_nonneg (sq_nonneg _) (sq_nonneg _),
      ← ENNReal.ofReal_add (sq_nonneg _)
        (Finset.sum_nonneg fun i _ => add_nonneg (sq_nonneg _) (sq_nonneg _)),
      ← ENNReal.ofReal_mul hk, hg]
    exact ENNReal.ofReal_le_ofReal (sq_add_sum_le _ _ _)
  have hma : Measurable fun z => ENNReal.ofReal (a z ^ 2) := (ha.pow_const 2).ennreal_ofReal
  have hmx : ∀ i, Measurable fun z => ENNReal.ofReal (x i z ^ 2) := fun i =>
    ((hx i).pow_const 2).ennreal_ofReal
  have hmy : ∀ i, Measurable fun z => ENNReal.ofReal (y i z ^ 2) := fun i =>
    ((hy i).pow_const 2).ennreal_ofReal
  have hms : ∀ i, Measurable fun z => ENNReal.ofReal (x i z ^ 2) + ENNReal.ofReal (y i z ^ 2) :=
    fun i => (hmx i).add (hmy i)
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hma,
    lintegral_finsetSum _ fun i _ => hms i]
  have h2 : ∑ i ∈ Finset.range k,
      ∫⁻ z, ENNReal.ofReal (x i z ^ 2) + ENNReal.ofReal (y i z ^ 2) ∂μ ≤
        ∑ _i ∈ Finset.range k, (B + B) := by
    refine Finset.sum_le_sum fun i hi => ?_
    rw [lintegral_add_left (hmx i)]
    exact add_le_add (hBx i (Finset.mem_range.1 hi)) (hBy i (Finset.mem_range.1 hi))
  refine (mul_le_mul_right (add_le_add hBa h2) _).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul hk, mul_assoc]
  congr 1
  rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, ENNReal.ofReal_one]
  ring

end HDHC.CompactK10
