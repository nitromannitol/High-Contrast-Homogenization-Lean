module

public import HDHC.Defs.Walk.Space
public import HDHC.Proofs.Network.PriceDuality

/-!
# The structure constant of a network field and of an admissible mass may be enlarged

Finding R4, needed for `StrictGain.Stmt` (node T3.8): `FluxResponse` asks `1 ≤ c`, while the
structure constant of an environment is any real number. Every bound has the form `c · X` or `c H^c
· X` with `X ≥ 0` and `H ≥ 1`, and `c ≥ 0` follows from the voltage bound and `price ≥ 0`.
-/

public section

open Matrix

namespace HDHC.StrictGain

variable {d n : ℕ}

/-- The price of a voltage with current zero is not negative. -/
theorem price_zero_current_nonneg {X : Type} [Fintype X] {Λ : Matrix X X ℝ} (hn : IsNetwork Λ)
    (hi : IsIrreducible Λ) (f : X → ℝ) : 0 ≤ price Λ f 0 :=
  (PriceDuality.proof X Λ hn hi f 0 (by simp [IsZeroTotal])).1

theorem const_nonneg {U c H : ℝ} {A : CellMap d n} (h : IsRegularCellMap U c H A) (hH : 1 ≤ H) :
    0 ≤ c := by
  have h0 : HasLipBound (0 : Terminal d n → ℝ) 1 := fun x y => by
    simp only [Pi.zero_apply, sub_self, abs_zero, one_mul]
    exact Real.sqrt_nonneg _
  have h1 := h.bounds.voltage 0 1 zero_le_one h0
  have h2 := price_zero_current_nonneg h.isNetwork h.isIrreducible 0
  have h3 : 0 ≤ c * H ^ c := by simpa using h2.trans h1
  exact nonneg_of_mul_nonneg_left h3 (Real.rpow_pos_of_pos (zero_lt_one.trans_le hH) c)

theorem mul_rpow_mono {c c' H : ℝ} (hc : 0 ≤ c) (h : c ≤ c') (hH : 1 ≤ H) :
    c * H ^ c ≤ c' * H ^ c' :=
  mul_le_mul h (Real.rpow_le_rpow_of_exponent_le hH h)
    (Real.rpow_nonneg (zero_le_one.trans hH) c) (hc.trans h)

theorem regular_mono {U c c' H : ℝ} {A : CellMap d n} (h : IsRegularCellMap U c H A) (hU : 0 ≤ U)
    (hH : 1 ≤ H) (hcc : c ≤ c') : IsRegularCellMap U c' H A := by
  have hM := mul_rpow_mono (const_nonneg h hH) hcc hH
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

theorem networkField_mono {U c c' κ₀ : ℝ} {A : (Fin d → ℤ) → CellMap d n}
    {H : (Fin d → ℤ) → ℝ} (h : IsNetworkField U c κ₀ A H) (hcc : c ≤ c') :
    IsNetworkField U c' κ₀ A H :=
  ⟨h.one_le_U, h.one_le_H,
    fun z => regular_mono (h.regular z) (zero_le_one.trans h.one_le_U) (h.one_le_H z) hcc,
    h.rate_le⟩

theorem companion_mono {U c c' H : ℝ} {A B : CellMap d n} (h : IsCompanion U c H A B)
    (hA : IsRegularCellMap U c H A) (hU : 0 ≤ U) (hH : 1 ≤ H) (hcc : c ≤ c') :
    IsCompanion U c' H A B := by
  have hM := mul_rpow_mono (const_nonneg hA hH) hcc hH
  have hN : ∀ v : Terminal d n → ℝ, 0 ≤ localNormSq U A v := fun v =>
    add_nonneg (mul_nonneg hU (hA.isNetwork.energy_nonneg v)) (areaNormSq_nonneg v)
  have hcomm : ∀ B' : CellMap d n, HasCompanionComm U (c * H ^ c) A B' →
      HasCompanionComm U (c' * H ^ c') A B' := fun B' h' ℓ v w b hb hℓ => by
    refine (h' ℓ v w b hb hℓ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM hb) (Real.sqrt_nonneg _)) ?_)
    positivity
  have hplate : IsPlateMap (c' * H ^ c') B :=
    ⟨h.isNetwork, h.isIrreducible, fun ℓ b hb hℓ =>
      (h.voltage ℓ b hb hℓ).trans (mul_le_mul_of_nonneg_right hM (sq_nonneg b))⟩
  refine ⟨hplate, fun v k hk => ?_, fun ℓ v b s hb hℓ hs => ?_, hcomm _ h.comm,
    hcomm _ h.comm_transpose⟩
  · have h0 : 0 ≤ price A v k :=
      (PriceDuality.proof _ A hA.isNetwork hA.isIrreducible v k hk).1
    exact (h.price_le v k hk).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcc (Real.sqrt_nonneg _)) h0)
  · exact (h.product ℓ v b s hb hℓ hs).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hM (sq_nonneg _)) (hN v))

theorem admissible_mono {N : ℕ} {D : MassData d n N} {U c c' κ₀ : ℝ}
    {A : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ} (h : D.IsAdmissible U c A H)
    (hA : IsNetworkField U c κ₀ A H) (hcc : c ≤ c') : D.IsAdmissible U c' A H := by
  have hU : 0 ≤ U := zero_le_one.trans hA.one_le_U
  have hM : ∀ z, c * H z ^ c ≤ c' * H z ^ c' := fun z =>
    mul_rpow_mono (const_nonneg (hA.regular z) (hA.one_le_H z)) hcc (hA.one_le_H z)
  refine
    { plateMap := fun α z z' => ⟨(h.plateMap α z z').isNetwork,
        (h.plateMap α z z').isIrreducible, fun ℓ b hb hℓ =>
          ((h.plateMap α z z').voltage ℓ b hb hℓ).trans
            (mul_le_mul_of_nonneg_right (hM z') (sq_nonneg b))⟩
      plate := h.plate
      plateT := h.plateT
      actual := h.actual
      base_nonneg := h.base_nonneg
      base_sum_le := fun z => (h.base_sum_le z).trans (hM z)
      companion := fun α z z' =>
        companion_mono (h.companion α z z') (hA.regular z') hU (hA.one_le_H z') hcc
      base_le := fun z v => (h.base_le z v).trans (mul_le_mul_of_nonneg_right (hM z) ?_) }
  exact add_nonneg (mul_nonneg hU ((hA.regular z).isNetwork.energy_nonneg v))
    (areaNormSq_nonneg v)

end HDHC.StrictGain
