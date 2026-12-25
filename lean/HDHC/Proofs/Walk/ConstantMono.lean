module

public import HDHC.Defs.Walk.Space
public import HDHC.Proofs.Network.PriceDuality

/-!
# The structure constant of a network field and of a mass may be enlarged

Finding R4: `PairMassCube`, `FluxResponse` and `AdjointFar` ask `1 ≤ c`, while the structure
constant of an environment is any real number. Every bound of `IsNetworkField`,
`MassData.IsAdmissible` and `IsSpeedMass` has the form `c · X` or `c H^c · X` with `X ≥ 0` and `H ≥
1`, so the constant may be enlarged. No sign of `c` is assumed: for a network field it follows from
the voltage bound that `c ≥ 0`.
-/

public section

open Matrix

namespace HDHC

variable {d n : ℕ}

/-- The constant of (c4) may be enlarged. -/
theorem HasVoltageBound.mono {M M' : ℝ} {B : CellMap d n} (h : HasVoltageBound M B)
    (hM : M ≤ M') : HasVoltageBound M' B := fun ℓ b hb hℓ =>
  (h ℓ b hb hℓ).trans (mul_le_mul_of_nonneg_right hM (sq_nonneg b))

/-- The constant of a plate map may be enlarged. -/
theorem IsPlateMap.mono {M M' : ℝ} {B : CellMap d n} (h : IsPlateMap M B) (hM : M ≤ M') :
    IsPlateMap M' B :=
  ⟨h.isNetwork, h.isIrreducible, h.voltage.mono hM⟩

/-- The constant of the bounds of a cell map is not negative. -/
theorem IsRegularCellMap.const_nonneg {U c H : ℝ} {A : CellMap d n}
    (h : IsRegularCellMap U c H A) (hH : 1 ≤ H) : 0 ≤ c := by
  have h0 : HasLipBound (0 : Terminal d n → ℝ) 1 := fun x y => by
    simp only [Pi.zero_apply, sub_self, abs_zero, one_mul]
    exact Real.sqrt_nonneg _
  have h1 := h.bounds.voltage 0 1 zero_le_one h0
  have h2 : 0 ≤ price A 0 0 :=
    PriceN2.price_nonneg h.isNetwork h.isIrreducible 0 (by simp [IsZeroTotal])
  have h3 : 0 ≤ c * H ^ c := by simpa using h2.trans h1
  exact nonneg_of_mul_nonneg_left h3 (Real.rpow_pos_of_pos (zero_lt_one.trans_le hH) c)

/-- `c H^c` increases with `c ≥ 0` if `H ≥ 1`. -/
theorem mul_rpow_self_mono {c c' H : ℝ} (hc : 0 ≤ c) (h : c ≤ c') (hH : 1 ≤ H) :
    c * H ^ c ≤ c' * H ^ c' :=
  mul_le_mul h (Real.rpow_le_rpow_of_exponent_le hH h)
    (Real.rpow_nonneg (zero_le_one.trans hH) c) (hc.trans h)

/-- The constant of a regular cell map may be enlarged. -/
theorem IsRegularCellMap.mono_const {U c c' H : ℝ} {A : CellMap d n}
    (h : IsRegularCellMap U c H A) (hU : 0 ≤ U) (hH : 1 ≤ H) (hcc : c ≤ c') :
    IsRegularCellMap U c' H A := by
  have hc := h.const_nonneg hH
  have hM : c * H ^ c ≤ c' * H ^ c' := mul_rpow_self_mono hc hcc hH
  have hM0 : 0 ≤ c * H ^ c := mul_nonneg hc (Real.rpow_nonneg (zero_le_one.trans hH) c)
  have hE : ∀ v : Terminal d n → ℝ, 0 ≤ energy A v := fun v => h.isNetwork.energy_nonneg v
  refine ⟨h.isNetwork, h.isIrreducible, ⟨fun v => ?_, fun ℓ b hb hℓ => ?_,
    fun ℓ v b s hb hℓ hs => ?_, fun ℓ v w b hb hℓ => ?_⟩⟩
  · exact (h.bounds.mean v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hM hU) (hE v))
  · exact (h.bounds.voltage ℓ b hb hℓ).trans (mul_le_mul_of_nonneg_right hM (sq_nonneg b))
  · refine (h.bounds.product ℓ v b s hb hℓ hs).trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcc (sq_nonneg s)) (hE v)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM (sq_nonneg b))
        (add_nonneg (mul_nonneg hU (hE v)) (areaNormSq_nonneg v))
  · refine (h.bounds.comm ℓ v w b hb hℓ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hM hb) ?_)
    positivity

/-- The structure constant of a network field may be enlarged. -/
theorem IsNetworkField.mono_const {U c c' κ₀ : ℝ} {A : (Fin d → ℤ) → CellMap d n}
    {H : (Fin d → ℤ) → ℝ} (h : IsNetworkField U c κ₀ A H) (hcc : c ≤ c') :
    IsNetworkField U c' κ₀ A H :=
  ⟨h.one_le_U, h.one_le_H,
    fun z => (h.regular z).mono_const (zero_le_one.trans h.one_le_U) (h.one_le_H z) hcc,
    h.rate_le⟩

/-- The structure constant of a companion may be enlarged. -/
theorem IsCompanion.mono_const {U c c' H : ℝ} {A B : CellMap d n} (h : IsCompanion U c H A B)
    (hA : IsRegularCellMap U c H A) (hU : 0 ≤ U) (hH : 1 ≤ H) (hcc : c ≤ c') :
    IsCompanion U c' H A B := by
  have hc := hA.const_nonneg hH
  have hM : c * H ^ c ≤ c' * H ^ c' := mul_rpow_self_mono hc hcc hH
  have hN : ∀ v : Terminal d n → ℝ, 0 ≤ localNormSq U A v := fun v =>
    add_nonneg (mul_nonneg hU (hA.isNetwork.energy_nonneg v)) (areaNormSq_nonneg v)
  have hcomm : ∀ B' : CellMap d n, HasCompanionComm U (c * H ^ c) A B' →
      HasCompanionComm U (c' * H ^ c') A B' := fun B' h' ℓ v w b hb hℓ => by
    refine (h' ℓ v w b hb hℓ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM hb) (Real.sqrt_nonneg _)) ?_)
    positivity
  refine ⟨h.toIsPlateMap.mono hM, fun v k hk => ?_, fun ℓ v b s hb hℓ hs => ?_,
    hcomm _ h.comm, hcomm _ h.comm_transpose⟩
  · exact (h.price_le v k hk).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcc (Real.sqrt_nonneg _))
      (PriceN2.price_nonneg hA.isNetwork hA.isIrreducible v hk))
  · exact (h.product ℓ v b s hb hℓ hs).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hM (sq_nonneg _)) (hN v))

/-- The structure constant of an admissible mass may be enlarged. -/
theorem MassData.IsAdmissible.mono_const {N : ℕ} {D : MassData d n N} {U c c' κ₀ : ℝ}
    {A : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ} (h : D.IsAdmissible U c A H)
    (hA : IsNetworkField U c κ₀ A H) (hcc : c ≤ c') : D.IsAdmissible U c' A H := by
  have hU : 0 ≤ U := zero_le_one.trans hA.one_le_U
  have hc : ∀ z, 0 ≤ c := fun z => (hA.regular z).const_nonneg (hA.one_le_H z)
  have hM : ∀ z, c * H z ^ c ≤ c' * H z ^ c' := fun z =>
    mul_rpow_self_mono (hc z) hcc (hA.one_le_H z)
  refine
    { plateMap := fun α z z' => (h.plateMap α z z').mono (hM z')
      plate := h.plate
      plateT := h.plateT
      actual := h.actual
      base_nonneg := h.base_nonneg
      base_sum_le := fun z => (h.base_sum_le z).trans (hM z)
      companion := fun α z z' =>
        (h.companion α z z').mono_const (hA.regular z') hU (hA.one_le_H z') hcc
      base_le := fun z v => (h.base_le z v).trans (mul_le_mul_of_nonneg_right (hM z) ?_) }
  exact add_nonneg (mul_nonneg hU ((hA.regular z).isNetwork.energy_nonneg v))
    (areaNormSq_nonneg v)

/-- The structure constant of a speed mass may be enlarged. -/
theorem IsSpeedMass.mono_const {c c' : ℝ} {k : ℕ} {A : (Fin d → ℤ) → CellMap d n}
    {H : (Fin d → ℤ) → ℝ} {m : Contact d n → ℝ} (h : IsSpeedMass c k A H m) (hc : 0 ≤ c)
    (hH : ∀ z, 1 ≤ H z) (hcc : c ≤ c') : IsSpeedMass c' k A H m := by
  refine ⟨h.area_le, fun z a ha => (h.mass_le z a ha).trans ?_, h.plates, h.plates_transpose⟩
  refine mul_rpow_self_mono hc hcc ((hH z).trans (ha z ?_))
  simp only [latticeBox, Finset.mem_Icc]
  exact ⟨fun i => by dsimp only; omega, fun i => by dsimp only; omega⟩

end HDHC
