module

public import HDHC.Proofs.Walk.AssemblyProjection

/-!
# The exceptional events in the projection on long records

The sum over the starts cannot be estimated term by term, because the number of terminals on a face
is not bounded independently of the mesh. The bound uses the total mass and the independence of the
second array from the record.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace HDHC

theorem ENNReal.le_add_inv_mul_sq {a c : ℝ≥0∞} (h0 : c ≠ 0) (h1 : c ≠ ∞) :
    a ≤ c + c⁻¹ * a ^ 2 := by
  rcases le_total a c with h | h
  · exact h.trans le_self_add
  · calc a = c⁻¹ * (c * a) := by rw [← mul_assoc, ENNReal.inv_mul_cancel h0 h1, one_mul]
      _ ≤ c⁻¹ * a ^ 2 := by rw [sq]; gcongr
      _ ≤ _ := le_add_self

section

variable {𝓑 Ω X R : Type*} [Fintype 𝓑] [MeasurableSpace Ω] [MeasurableSpace X]
  [MeasurableSpace R] {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Measure X}
  [IsProbabilityMeasure Q] {κ : 𝓑 → Kernel Ω X} [∀ b, IsMarkovKernel (κ b)]
  {w : 𝓑 → Ω → R} {x : Ω → X}

/-- The contribution of the exceptional events, for a scale `σ > 0`. -/
theorem discard_le_of_pos (hx : MeasurePreserving x μ Q) (hw : ∀ b, Measurable (w b))
    (hlaw : ∀ b, ((μ ⊗ₘ κ b).map fun r => (w b r.1, r.2)) = (μ.map (w b)).prod Q)
    {m : 𝓑 → R → ℝ≥0∞} {T : 𝓑 → Set R} {good : Set X} {F : X → ℝ} {M : X → ℝ≥0∞}
    (hm : ∀ b, Measurable (m b)) (hT : ∀ b, MeasurableSet (T b)) (hg : MeasurableSet good)
    (hF : Measurable F) (hMm : Measurable M) {A ε σ Λ : ℝ≥0}
    (hM : ∀ᵐ p ∂μ, ∑ b, m b (w b p) ≤ M (x p)) (hA : ∫⁻ y, M y ^ 2 ∂Q ≤ A) (hε : Q goodᶜ ≤ ε)
    (hTε : ∑ b, ∫⁻ p, (T b)ᶜ.indicator (m b) (w b p) ∂μ ≤ ε)
    (h8 : ∫⁻ y, ENNReal.ofReal |F y| ^ 8 ∂Q ≤ σ ^ 4) (hσ : 0 < σ) (hΛ : 1 ≤ Λ) :
    ∑ b, ∫⁻ r, {r : Ω × X | ¬ (x r.1 ∈ good ∧ r.2 ∈ good ∧ w b r.1 ∈ T b)}.indicator
        (fun r => m b (w b r.1) * ENNReal.ofReal ((F (x r.1) - F r.2) ^ 2)) r ∂(μ ⊗ₘ κ b) ≤
      ((12 * (A + 1) * (Λ⁻¹ + Λ ^ 3 * ε) * σ : ℝ≥0) : ℝ≥0∞) := by
  classical
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  set f : X → ℝ≥0∞ := fun y => ENNReal.ofReal |F y| with hf
  have hfm : Measurable f := (continuous_abs.measurable.comp hF).ennreal_ofReal
  have hf4 : Measurable fun y => f y ^ 4 := hfm.pow_const 4
  set c : ℝ≥0 := Λ * σ with hc
  have hc0 : (c : ℝ≥0∞) ≠ 0 := by simpa [hc] using ⟨hΛ0.ne', hσ.ne'⟩
  set G : X → ℝ≥0∞ := goodᶜ.indicator 1 with hG
  have hGm : Measurable G := measurable_one.indicator hg.compl
  have hT' : ∀ b, Measurable ((T b)ᶜ.indicator (m b)) := fun b => (hm b).indicator (hT b).compl
  have hσ2 : ((σ : ℝ≥0∞) ^ 2) ≠ 0 := pow_ne_zero 2 (by simpa using hσ.ne')
  have hσ2' : ((σ : ℝ≥0∞) ^ 2) ≠ ∞ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  -- the pointwise bound
  have hpt : ∀ b (r : Ω × X),
      {r : Ω × X | ¬ (x r.1 ∈ good ∧ r.2 ∈ good ∧ w b r.1 ∈ T b)}.indicator
        (fun r => m b (w b r.1) * ENNReal.ofReal ((F (x r.1) - F r.2) ^ 2)) r ≤
      4 * c * (m b (w b r.1) * G (x r.1) + m b (w b r.1) * G r.2 +
        (T b)ᶜ.indicator (m b) (w b r.1)) +
      2 * (c : ℝ≥0∞)⁻¹ * (m b (w b r.1) * f (x r.1) ^ 4 + m b (w b r.1) * f r.2 ^ 4) := by
    intro b r
    by_cases hr : x r.1 ∈ good ∧ r.2 ∈ good ∧ w b r.1 ∈ T b
    · rw [Set.indicator_of_notMem (by simpa using hr)]
      exact zero_le
    rw [Set.indicator_of_mem (by exact hr)]
    have h1 : m b (w b r.1) ≤ m b (w b r.1) * G (x r.1) + m b (w b r.1) * G r.2 +
        (T b)ᶜ.indicator (m b) (w b r.1) := by
      by_cases ha : x r.1 ∈ good
      · by_cases hb : r.2 ∈ good
        · have hc' : w b r.1 ∉ T b := fun h => hr ⟨ha, hb, h⟩
          rw [Set.indicator_of_mem (show w b r.1 ∈ (T b)ᶜ from hc')]
          exact le_add_self
        · simp only [hG, Set.indicator_of_mem (show r.2 ∈ goodᶜ from hb), Pi.one_apply, mul_one]
          exact le_add_self.trans le_self_add
      · simp only [hG, Set.indicator_of_mem (show x r.1 ∈ goodᶜ from ha), Pi.one_apply, mul_one]
        exact le_self_add.trans le_self_add
    have h2 : ENNReal.ofReal ((F (x r.1) - F r.2) ^ 2) ≤ 2 * f (x r.1) ^ 2 + 2 * f r.2 ^ 2 := by
      have h3 : (F (x r.1) - F r.2) ^ 2 ≤ 2 * |F (x r.1)| ^ 2 + 2 * |F r.2| ^ 2 := by
        rw [sq_abs, sq_abs]; nlinarith [sq_nonneg (F (x r.1) + F r.2)]
      refine (ENNReal.ofReal_le_ofReal h3).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul zero_le_two,
        ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_pow (abs_nonneg _),
        ENNReal.ofReal_pow (abs_nonneg _), ENNReal.ofReal_ofNat]
    have h4 : ∀ y, f y ^ 2 ≤ c + (c : ℝ≥0∞)⁻¹ * f y ^ 4 := fun y => by
      have := ENNReal.le_add_inv_mul_sq (a := f y ^ 2) hc0 ENNReal.coe_ne_top
      rwa [← pow_mul] at this
    calc m b (w b r.1) * ENNReal.ofReal ((F (x r.1) - F r.2) ^ 2)
        ≤ m b (w b r.1) * (2 * (c + (c : ℝ≥0∞)⁻¹ * f (x r.1) ^ 4) +
            2 * (c + (c : ℝ≥0∞)⁻¹ * f r.2 ^ 4)) := by
          gcongr
          exact h2.trans (add_le_add (mul_le_mul_right (h4 _) _) (mul_le_mul_right (h4 _) _))
      _ = 4 * c * m b (w b r.1) +
          2 * (c : ℝ≥0∞)⁻¹ * (m b (w b r.1) * f (x r.1) ^ 4 + m b (w b r.1) * f r.2 ^ 4) := by
          ring
      _ ≤ _ := by gcongr
  -- moments
  have hmp : ∀ b, Measurable fun p => m b (w b p) := fun b => (hm b).comp (hw b)
  have hmg : ∀ g : X → ℝ≥0∞, Measurable g → ∀ b, Measurable fun p => m b (w b p) * g (x p) :=
    fun g hgm b => (hmp b).mul (hgm.comp hx.measurable)
  have hMint : ∑ b, ∫⁻ p, m b (w b p) ∂μ ≤ A + 1 := by
    rw [← lintegral_finsetSum _ fun b _ => hmp b]
    refine (lintegral_mono_ae hM).trans ?_
    rw [hx.lintegral_comp hMm]
    calc ∫⁻ y, M y ∂Q ≤ ∫⁻ y, (M y ^ 2 + 1) ∂Q := lintegral_mono fun y => by
          have := ENNReal.le_add_inv_mul_sq (a := M y) one_ne_zero ENNReal.one_ne_top
          rwa [inv_one, one_mul, add_comm] at this
      _ ≤ A + 1 := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, one_mul]
          gcongr
  have hpair : ∀ g : X → ℝ≥0∞, Measurable g →
      ∑ b, ∫⁻ p, m b (w b p) * g (x p) ∂μ ≤ ∫⁻ y, M y * g y ∂Q := fun g hgm => by
    have h := hx.lintegral_comp (f := fun y => M y * g y) (hMm.mul hgm)
    rw [← lintegral_finsetSum _ fun b _ => hmg g hgm b, ← h]
    refine lintegral_mono_ae (hM.mono fun p hp => ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_left hp _
  have hprod : ∀ g : X → ℝ≥0∞, Measurable g →
      ∑ b, ∫⁻ r, m b (w b r.1) * g r.2 ∂(μ ⊗ₘ κ b) ≤ (A + 1) * ∫⁻ y, g y ∂Q := fun g hgm => by
    have h : ∀ b, ∫⁻ r, m b (w b r.1) * g r.2 ∂(μ ⊗ₘ κ b) =
        (∫⁻ p, m b (w b p) ∂μ) * ∫⁻ y, g y ∂Q := fun b => by
      rw [lintegral_pair (hw b) (hlaw b) (f := fun q => m b q.1 * g q.2)
        (((hm b).comp measurable_fst).mul (hgm.comp measurable_snd)),
        ← lintegral_mul_const _ (hmp b)]
      exact lintegral_congr fun p => lintegral_const_mul (m b (w b p)) hgm
    rw [Finset.sum_congr rfl fun b _ => h b, ← Finset.sum_mul]
    gcongr
  have hGint : ∫⁻ y, G y ∂Q ≤ ε := by
    rw [hG, lintegral_indicator_one hg.compl]; exact hε
  have hsq : ∀ a : ℝ≥0∞, (σ : ℝ≥0∞) ^ 2 * ((σ : ℝ≥0∞) ^ 2)⁻¹ = 1 := fun _ =>
    ENNReal.mul_inv_cancel hσ2 hσ2'
  have h84 : ((σ : ℝ≥0∞) ^ 2)⁻¹ * ∫⁻ y, f y ^ 8 ∂Q ≤ σ ^ 2 := by
    refine (mul_le_mul_right h8 _).trans (le_of_eq ?_)
    rw [show (σ : ℝ≥0∞) ^ 4 = σ ^ 2 * σ ^ 2 by ring, ← mul_assoc,
      ENNReal.inv_mul_cancel hσ2 hσ2', one_mul]
  -- the five terms
  have i1 : ∑ b, ∫⁻ p, m b (w b p) * G (x p) ∂μ ≤ Λ ^ 2 * ε + ((Λ : ℝ≥0∞) ^ 2)⁻¹ * A := by
    refine (hpair G hGm).trans ?_
    have hL : ((Λ : ℝ≥0∞) ^ 2) ≠ 0 := pow_ne_zero 2 (by simpa using hΛ0.ne')
    have hL' : ((Λ : ℝ≥0∞) ^ 2) ≠ ∞ := ENNReal.pow_ne_top ENNReal.coe_ne_top
    calc ∫⁻ y, M y * G y ∂Q ≤ ∫⁻ y, ((Λ : ℝ≥0∞) ^ 2 * G y + ((Λ : ℝ≥0∞) ^ 2)⁻¹ * M y ^ 2) ∂Q := by
          refine lintegral_mono fun y => ?_
          by_cases hy : y ∈ goodᶜ
          · simp only [hG, Set.indicator_of_mem hy, Pi.one_apply, mul_one]
            exact ENNReal.le_add_inv_mul_sq hL hL'
          · simp [hG, Set.indicator_of_notMem hy]
      _ = (Λ : ℝ≥0∞) ^ 2 * ∫⁻ y, G y ∂Q + ((Λ : ℝ≥0∞) ^ 2)⁻¹ * ∫⁻ y, M y ^ 2 ∂Q := by
          rw [lintegral_add_left (hGm.const_mul _), lintegral_const_mul _ hGm,
            lintegral_const_mul _ (hMm.pow_const 2)]
      _ ≤ _ := by gcongr
  have i4 : ∑ b, ∫⁻ p, m b (w b p) * f (x p) ^ 4 ∂μ ≤ σ ^ 2 * (A + 1) := by
    refine (hpair _ hf4).trans ?_
    calc ∫⁻ y, M y * f y ^ 4 ∂Q
        ≤ ∫⁻ y, ((σ : ℝ≥0∞) ^ 2 * M y ^ 2 + ((σ : ℝ≥0∞) ^ 2)⁻¹ * f y ^ 8) ∂Q := by
          refine lintegral_mono fun y => ?_
          rcases le_total (f y ^ 4) (σ ^ 2 * M y) with h | h
          · calc M y * f y ^ 4 ≤ M y * (σ ^ 2 * M y) := by gcongr
              _ = σ ^ 2 * M y ^ 2 := by ring
              _ ≤ _ := le_self_add
          · calc M y * f y ^ 4 = ((σ : ℝ≥0∞) ^ 2)⁻¹ * (σ ^ 2 * M y * f y ^ 4) := by
                  rw [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hσ2 hσ2', one_mul]
              _ ≤ ((σ : ℝ≥0∞) ^ 2)⁻¹ * (f y ^ 4 * f y ^ 4) := by gcongr
              _ = ((σ : ℝ≥0∞) ^ 2)⁻¹ * f y ^ 8 := by ring
              _ ≤ _ := le_add_self
      _ = (σ : ℝ≥0∞) ^ 2 * ∫⁻ y, M y ^ 2 ∂Q + ((σ : ℝ≥0∞) ^ 2)⁻¹ * ∫⁻ y, f y ^ 8 ∂Q := by
          rw [lintegral_add_left ((hMm.pow_const 2).const_mul _),
            lintegral_const_mul _ (hMm.pow_const 2), lintegral_const_mul _ (hfm.pow_const 8)]
      _ ≤ σ ^ 2 * A + σ ^ 2 := by gcongr
      _ = _ := by ring
  have h4 : ∫⁻ y, f y ^ 4 ∂Q ≤ 2 * σ ^ 2 := by
    calc ∫⁻ y, f y ^ 4 ∂Q ≤ ∫⁻ y, ((σ : ℝ≥0∞) ^ 2 + ((σ : ℝ≥0∞) ^ 2)⁻¹ * f y ^ 8) ∂Q := by
          refine lintegral_mono fun y => ?_
          have := ENNReal.le_add_inv_mul_sq (a := f y ^ 4) hσ2 hσ2'
          rwa [← pow_mul] at this
      _ = (σ : ℝ≥0∞) ^ 2 + ((σ : ℝ≥0∞) ^ 2)⁻¹ * ∫⁻ y, f y ^ 8 ∂Q := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul _ (hfm.pow_const 8)]
      _ ≤ σ ^ 2 + σ ^ 2 := by gcongr
      _ = _ := by ring
  -- the sum
  have hmw : ∀ b, Measurable fun r : Ω × X => m b (w b r.1) := fun b =>
    (hm b).comp ((hw b).comp measurable_fst)
  have hx1 : Measurable fun r : Ω × X => x r.1 := hx.measurable.comp measurable_fst
  have a1 : ∀ b, Measurable fun r : Ω × X => m b (w b r.1) * G (x r.1) := fun b =>
    (hmw b).mul (hGm.comp hx1)
  have a2 : ∀ b, Measurable fun r : Ω × X => m b (w b r.1) * G r.2 := fun b =>
    (hmw b).mul (hGm.comp measurable_snd)
  have a3 : ∀ b, Measurable fun r : Ω × X => (T b)ᶜ.indicator (m b) (w b r.1) := fun b =>
    (hT' b).comp ((hw b).comp measurable_fst)
  have a4 : ∀ b, Measurable fun r : Ω × X => m b (w b r.1) * f (x r.1) ^ 4 := fun b =>
    (hmw b).mul (hf4.comp hx1)
  have a5 : ∀ b, Measurable fun r : Ω × X => m b (w b r.1) * f r.2 ^ 4 := fun b =>
    (hmw b).mul (hf4.comp measurable_snd)
  have hsum : ∀ b, ∫⁻ r, {r : Ω × X | ¬ (x r.1 ∈ good ∧ r.2 ∈ good ∧ w b r.1 ∈ T b)}.indicator
        (fun r => m b (w b r.1) * ENNReal.ofReal ((F (x r.1) - F r.2) ^ 2)) r ∂(μ ⊗ₘ κ b) ≤
      4 * c * (∫⁻ p, m b (w b p) * G (x p) ∂μ + ∫⁻ r, m b (w b r.1) * G r.2 ∂(μ ⊗ₘ κ b) +
        ∫⁻ p, (T b)ᶜ.indicator (m b) (w b p) ∂μ) +
      2 * (c : ℝ≥0∞)⁻¹ * (∫⁻ p, m b (w b p) * f (x p) ^ 4 ∂μ +
        ∫⁻ r, m b (w b r.1) * f r.2 ^ 4 ∂(μ ⊗ₘ κ b)) := fun b => by
    refine (lintegral_mono (hpt b)).trans (le_of_eq ?_)
    have b12 := (a1 b).add (a2 b)
    have b123 := b12.add (a3 b)
    have b45 := (a4 b).add (a5 b)
    rw [lintegral_add_left (by exact b123.const_mul _), lintegral_const_mul _ (by exact b123),
      lintegral_const_mul _ (by exact b45), lintegral_add_left (by exact b12),
      lintegral_add_left (a1 b), lintegral_add_left (a4 b),
      lintegral_first (f := fun p => m b (w b p) * G (x p)) (hmg G hGm b),
      lintegral_first (f := fun p => (T b)ᶜ.indicator (m b) (w b p)) ((hT' b).comp (hw b)),
      lintegral_first (f := fun p => m b (w b p) * f (x p) ^ 4) (hmg _ hf4 b)]
  refine (Finset.sum_le_sum fun b _ => hsum b).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  have i2 := (hprod G hGm).trans (mul_le_mul_right hGint _)
  have i5 := (hprod _ hf4).trans (mul_le_mul_right h4 _)
  refine (add_le_add (mul_le_mul_right (add_le_add (add_le_add i1 i2) hTε) _)
    (mul_le_mul_right (add_le_add i4 i5) _)).trans ?_
  have hcn : c ≠ 0 := by simpa using hc0
  have hL2 : Λ ^ 2 ≠ 0 := pow_ne_zero 2 hΛ0.ne'
  rw [← ENNReal.coe_inv hcn, ← ENNReal.coe_pow, ← ENNReal.coe_inv hL2]
  norm_cast
  rw [← NNReal.coe_le_coe]
  push_cast
  have hs : (0 : ℝ) < σ := hσ
  have hl : (1 : ℝ) ≤ Λ := hΛ
  have hl0 : (0 : ℝ) < Λ := hΛ0
  have hA0 : (0 : ℝ) ≤ A := A.2
  have he0 : (0 : ℝ) ≤ ε := ε.2
  have hcr : (c : ℝ) = Λ * σ := by rw [hc, NNReal.coe_mul]
  rw [hcr]
  generalize (Λ : ℝ) = L at *
  generalize (σ : ℝ) = q at *
  generalize (A : ℝ) = a at *
  generalize (ε : ℝ) = u at *
  have e1 : 4 * (L * q) * (L ^ 2 * u + (L ^ 2)⁻¹ * a + (a + 1) * u + u) +
      2 * (L * q)⁻¹ * (q ^ 2 * (a + 1) + (a + 1) * (2 * q ^ 2)) =
      q * (4 * L ^ 3 * u + 4 * L⁻¹ * a + 4 * L * (a + 2) * u + 6 * L⁻¹ * (a + 1)) := by
    field_simp
    ring
  rw [e1]
  have hl3 : L ≤ L ^ 3 := le_self_pow₀ hl (by norm_num)
  have h5 : L * ((a + 2) * u) ≤ L ^ 3 * ((a + 2) * u) := by gcongr
  have h6 : 0 ≤ L⁻¹ := by positivity
  have h7 : 0 ≤ L ^ 3 * u := by positivity
  have h9 : 4 * L ^ 3 * u + 4 * L⁻¹ * a + 4 * L * (a + 2) * u + 6 * L⁻¹ * (a + 1) ≤
      12 * (a + 1) * (L⁻¹ + L ^ 3 * u) := by
    nlinarith [mul_nonneg h6 hA0, mul_nonneg h7 hA0]
  calc _ ≤ q * (12 * (a + 1) * (L⁻¹ + L ^ 3 * u)) := by gcongr
    _ = _ := by ring

/-- The contribution of the exceptional events. -/
theorem discard_le (hx : MeasurePreserving x μ Q) (hw : ∀ b, Measurable (w b))
    (hlaw : ∀ b, ((μ ⊗ₘ κ b).map fun r => (w b r.1, r.2)) = (μ.map (w b)).prod Q)
    {m : 𝓑 → R → ℝ≥0∞} {T : 𝓑 → Set R} {good : Set X} {F : X → ℝ} {M : X → ℝ≥0∞}
    (hm : ∀ b, Measurable (m b)) (hT : ∀ b, MeasurableSet (T b)) (hg : MeasurableSet good)
    (hF : Measurable F) (hMm : Measurable M) {A ε σ Λ : ℝ≥0}
    (hM : ∀ᵐ p ∂μ, ∑ b, m b (w b p) ≤ M (x p)) (hA : ∫⁻ y, M y ^ 2 ∂Q ≤ A) (hε : Q goodᶜ ≤ ε)
    (hTε : ∑ b, ∫⁻ p, (T b)ᶜ.indicator (m b) (w b p) ∂μ ≤ ε)
    (h8 : ∫⁻ y, ENNReal.ofReal |F y| ^ 8 ∂Q ≤ σ ^ 4) (hΛ : 1 ≤ Λ) :
    ∑ b, ∫⁻ r, {r : Ω × X | ¬ (x r.1 ∈ good ∧ r.2 ∈ good ∧ w b r.1 ∈ T b)}.indicator
        (fun r => m b (w b r.1) * ENNReal.ofReal ((F (x r.1) - F r.2) ^ 2)) r ∂(μ ⊗ₘ κ b) ≤
      ((12 * (A + 1) * (Λ⁻¹ + Λ ^ 3 * ε) * σ : ℝ≥0) : ℝ≥0∞) := by
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  set c : ℝ≥0 := 12 * (A + 1) * (Λ⁻¹ + Λ ^ 3 * ε) with hc
  have h1 : 0 < η / (c + 1) := by positivity
  refine (discard_le_of_pos hx hw hlaw hm hT hg hF hMm hM hA hε hTε
    (σ := σ + η / (c + 1)) (h8.trans ?_) (by positivity) hΛ).trans ?_
  · gcongr
    exact_mod_cast le_self_add
  · rw [← hc]
    norm_cast
    rw [mul_add]
    gcongr
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    calc c * η = η * c := mul_comm _ _
      _ ≤ η * (c + 1) := by gcongr; exact le_self_add

end

end HDHC
