module

public import HDHC.Defs.Compact.Patches
public import HDHC.Proofs.Compact.LocalMeasurement.Cells
public import HDHC.Proofs.Compact.LocalMeasurement.Test

/-!
# Boxes, energies and bad events

Helper of `LocalMeasurement.Stmt` (node C17a): the monotonicity of ellipsoids and regions, the two
energies of a solution on a finite set of cells, and the union of the bad events of the levels of
the chain.
-/

public section

open Matrix MeasureTheory
open scoped ENNReal ContDiff

namespace HDHC.K11

variable {d : ℕ}

theorem mem_ellipsoid_smul {x₀ y : Vec d} {L : Mat d} {c : ℝ} (hc : 1 ≤ c)
    (h : y ∈ ellipsoid x₀ L) : y ∈ ellipsoid x₀ (c • L) := by
  obtain ⟨w, hw, rfl⟩ := h
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  refine ⟨c⁻¹ • w, ?_, by rw [smul_mulVec, mulVec_smul, smul_smul, mul_inv_cancel₀ hc0.ne',
    one_smul]⟩
  have h1 : vecNormSq (c⁻¹ • w) = (c⁻¹) ^ 2 * vecNormSq w := by
    rw [← elen_sq, ← elen_sq, elen_smul, mul_pow, sq_abs]
  rw [h1]
  refine lt_of_le_of_lt (mul_le_of_le_one_left (vecNormSq_nonneg w) ?_) hw
  exact pow_le_one₀ (inv_nonneg.2 hc0.le) (inv_le_one_of_one_le₀ hc)

theorem mem_ellipsoid_one_mono {x₀ y : Vec d} {ρ ρ' : ℝ} (hρ : 0 < ρ) (h : ρ ≤ ρ')
    (hy : y ∈ ellipsoid x₀ (ρ • 1)) : y ∈ ellipsoid x₀ (ρ' • 1) := by
  have h1 := mem_ellipsoid_smul (c := ρ' / ρ) (by rwa [one_le_div hρ]) hy
  rwa [smul_smul, div_mul_cancel₀ _ hρ.ne'] at h1

theorem enlarge_smul_mono {𝒰 : Set (Vec d)} {L : Mat d} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    enlarge 𝒰 (a • L) ⊆ enlarge 𝒰 (b • L) := by
  rintro y ⟨u, hu, hy⟩
  refine ⟨u, hu, ?_⟩
  have h1 := mem_ellipsoid_smul (c := b / a) (by rwa [one_le_div ha]) hy
  rwa [smul_smul, div_mul_cancel₀ _ ha.ne'] at h1

/-- The two sums that make `massiveEnergy` on a finite set of cells. -/
theorem massiveEnergy_eq_sum {n : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t)
    {B : (Fin d → ℤ) → CellMap d n} (hB : ∀ z, IsNetwork (B z)) {m v : Contact d n → ℝ}
    (hm : ∀ y, contactArea d n ≤ m y) {O : Set (Vec d)} {W : Finset (Fin d → ℤ)}
    (hW : (W : Set (Fin d → ℤ)) = cellsMeeting O) :
    massiveEnergy t B m v O =
      ENNReal.ofReal (∑ z ∈ W, (cellE B z v + t⁻¹ * ∑ a, m (glue z a) * v (glue z a) ^ 2)) := by
  have _ := hd
  have h0 : ∀ z, 0 ≤ cellE B z v + t⁻¹ * ∑ a, m (glue z a) * v (glue z a) ^ 2 := fun z =>
    add_nonneg ((hB z).energy_nonneg _) (mul_nonneg (inv_nonneg.2 ht.le)
      (Finset.sum_nonneg fun _ _ => mul_nonneg ((contactArea_pos d n).le.trans (hm _))
        (sq_nonneg _)))
  rw [ENNReal.ofReal_sum_of_nonneg fun z _ => h0 z]
  unfold massiveEnergy
  rw [← hW]
  exact Finset.tsum_subtype' W fun z =>
    ENNReal.ofReal (cellE B z v + t⁻¹ * ∑ a, m (glue z a) * v (glue z a) ^ 2)

/-- The loaded energy of the load `f = -v / t`, which the equation of `v` gives. -/
theorem loadedEnergy_le {n : ℕ} {U t : ℝ} (ht : 0 < t)
    {B : (Fin d → ℤ) → CellMap d n} (hB : ∀ z, IsNetwork (B z)) {m v : Contact d n → ℝ}
    (hm : ∀ y, contactArea d n ≤ m y) {O : Set (Vec d)} {W : Finset (Fin d → ℤ)}
    (hO : cellsMeeting O ⊆ (W : Set (Fin d → ℤ))) {H : ℝ}
    (hH : ∑ z ∈ W, (cellE B z v + t⁻¹ * ∑ a, m (glue z a) * v (glue z a) ^ 2) ≤ H) :
    loadedEnergy U t B m v (fun y => -(t⁻¹ * v y)) 0 0 O ≤ ENNReal.ofReal H := by
  set T : (Fin d → ℤ) → ℝ := fun z =>
    cellE B z v + t⁻¹ * ∑ a, m (glue z a) * v (glue z a) ^ 2 with hT
  have h0 : ∀ z, 0 ≤ T z := fun z =>
    add_nonneg ((hB z).energy_nonneg _) (mul_nonneg (inv_nonneg.2 ht.le)
      (Finset.sum_nonneg fun _ _ => mul_nonneg ((contactArea_pos d n).le.trans (hm _))
        (sq_nonneg _)))
  have h1 : ∀ z, cellE B z v + unitPrice U (B z)ᵀ ((0 : (Fin d → ℤ) → Terminal d n → ℝ) z)
      ((0 : (Fin d → ℤ) → Terminal d n → ℝ) z) +
      t * ∑ a, m (glue z a) * (-(t⁻¹ * v (glue z a))) ^ 2 = T z := by
    intro z
    have h2 : unitPrice U (B z)ᵀ (0 : Terminal d n → ℝ) 0 = 0 := by
      rw [unitPrice, smul_zero, price_zero_zero (hB z).transpose]
    have h3 : t * ∑ a, m (glue z a) * (-(t⁻¹ * v (glue z a))) ^ 2 =
        t⁻¹ * ∑ a, m (glue z a) * v (glue z a) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      field_simp
    rw [Pi.zero_apply, h2, add_zero, h3]
  unfold loadedEnergy
  refine le_trans (le_of_eq (tsum_congr fun z => by rw [h1])) ?_
  refine (ENNReal.tsum_mono_subtype (fun z => ENNReal.ofReal (T z)) hO).trans ?_
  rw [Finset.tsum_subtype' W fun z => ENNReal.ofReal (T z), ← ENNReal.ofReal_sum_of_nonneg
    fun z _ => h0 z]
  exact ENNReal.ofReal_le_ofReal hH

/-- A tame family at the level `U` is tame at a later time. -/
theorem isTameFamily_mono_time {n : ℕ} {S : Type*} [MeasurableSpace S]
    {Q : Measure (Sample d S)} {prof : ℝ → ℝ → ℝ} {K T T' : ℝ} (hK : 0 ≤ K) (hT : 0 ≤ T)
    (h : T ≤ T') {Z : (Fin d → ℤ) → Sample d S → ℝ≥0∞} (hZ : IsTameFamily Q prof K T Z) :
    IsTameFamily Q prof K T' Z := by
  have _ := n
  refine ⟨hZ.measurable, hZ.one_le, fun k q δ hq hδ => (hZ.tame k q δ hq hδ).trans ?_⟩
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hT h hδ.le)
    (Real.rpow_nonneg (by linarith only [hK]) _)

/-- The union of the bad events of `N + 1` levels. -/
theorem measure_bad_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → Prop} (N : ℕ)
    (B1 B2 B3 : ℕ → Set Ω) (b1 b2 b3 : ℕ → ℝ≥0∞) (h1 : ∀ j ≤ N, μ (B1 j) ≤ b1 j)
    (h2 : ∀ j ≤ N, μ (B2 j) ≤ b2 j) (h3 : ∀ j ≤ N, μ (B3 j) ≤ b3 j)
    (h : ∀ᵐ x ∂μ, (∀ j ≤ N, x ∉ B1 j ∧ x ∉ B2 j ∧ x ∉ B3 j) → P x) :
    μ {x | ¬ P x} ≤ ∑ j ∈ Finset.range (N + 1), (b1 j + b2 j + b3 j) := by
  have h4 : μ {x | ¬ P x} ≤ μ (⋃ j ∈ Finset.range (N + 1), (B1 j ∪ B2 j ∪ B3 j)) := by
    refine measure_mono_ae ?_
    filter_upwards [h] with x hx
    intro hx'
    by_contra hcon
    refine hx' (hx fun j hj => ?_)
    have h5 : x ∉ B1 j ∪ B2 j ∪ B3 j := fun h6 =>
      hcon (Set.mem_iUnion₂.2 ⟨j, Finset.mem_range.2 (by omega), h6⟩)
    simp only [Set.mem_union, not_or] at h5
    exact ⟨h5.1.1, h5.1.2, h5.2⟩
  refine h4.trans ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j hj => ?_))
  have hjN : j ≤ N := by
    rw [Finset.mem_range] at hj
    omega
  refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
    (add_le_add (h1 j hjN) (h2 j hjN))) (h3 j hjN))

theorem sum_three_le {Λ t w : ℝ} (hΛ : 2 ≤ Λ) (ht : 0 ≤ t) (N : ℕ) {C1 C2 C3 : ℕ → ℝ} {C : ℝ}
    (h1 : ∀ j ≤ N, C1 j + (3 * (N + 1) : ℕ) ≤ C) (h2 : ∀ j ≤ N, C2 j + (3 * (N + 1) : ℕ) ≤ C)
    (h3 : ∀ j ≤ N, C3 j + (3 * (N + 1) : ℕ) ≤ C) :
    ∑ j ∈ Finset.range (N + 1), (ENNReal.ofReal (Λ ^ C1 j * t ^ (-w)) +
      ENNReal.ofReal (Λ ^ C2 j * t ^ (-w)) + ENNReal.ofReal (Λ ^ C3 j * t ^ (-w))) ≤
      ENNReal.ofReal (Λ ^ C * t ^ (-w)) := by
  have hΛ0 : 0 < Λ := by linarith only [hΛ]
  have hΛ1 : 1 ≤ Λ := by linarith only [hΛ]
  have htw : 0 ≤ t ^ (-w) := Real.rpow_nonneg ht _
  set M : ℕ := 3 * (N + 1) with hM
  set X : ℝ := Λ ^ (C - M) * t ^ (-w) with hX
  have hX0 : 0 ≤ X := mul_nonneg (Real.rpow_nonneg hΛ0.le _) htw
  have h4 : ∀ c : ℝ, c + M ≤ C → ENNReal.ofReal (Λ ^ c * t ^ (-w)) ≤ ENNReal.ofReal X :=
    fun c hc => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hΛ1 (by linarith only [hc])) htw)
  have h5 : ∑ j ∈ Finset.range (N + 1), (ENNReal.ofReal (Λ ^ C1 j * t ^ (-w)) +
      ENNReal.ofReal (Λ ^ C2 j * t ^ (-w)) + ENNReal.ofReal (Λ ^ C3 j * t ^ (-w))) ≤
      ∑ _j ∈ Finset.range (N + 1), (ENNReal.ofReal X + ENNReal.ofReal X + ENNReal.ofReal X) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hjN : j ≤ N := by
      rw [Finset.mem_range] at hj
      omega
    exact add_le_add (add_le_add (h4 _ (h1 j hjN)) (h4 _ (h2 j hjN))) (h4 _ (h3 j hjN))
  refine h5.trans ?_
  rw [Finset.sum_const, Finset.card_range, ← ENNReal.ofReal_add hX0 hX0,
    ← ENNReal.ofReal_add (add_nonneg hX0 hX0) hX0, ← ENNReal.ofReal_nsmul]
  refine ENNReal.ofReal_le_ofReal ?_
  have h6 : (M : ℝ) ≤ Λ ^ M := by
    have h7 : (M : ℝ) ≤ (2 : ℝ) ^ M := by exact_mod_cast Nat.lt_two_pow_self.le
    exact h7.trans (pow_le_pow_left₀ zero_le_two hΛ _)
  have h8 : Λ ^ C = Λ ^ M * Λ ^ (C - M) := by
    rw [← Real.rpow_natCast Λ M, ← Real.rpow_add hΛ0]
    congr 1
    ring
  have h9 : (N + 1) • (X + X + X) = (M : ℝ) * X := by
    rw [nsmul_eq_mul, hM]
    push_cast
    ring
  rw [h9, h8, mul_assoc, ← hX]
  exact mul_le_mul_of_nonneg_right h6 hX0

end HDHC.K11
