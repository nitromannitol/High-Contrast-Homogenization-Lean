module

public import HDHC.Proofs.ThreeStart.LinearVariance.Samplewise

/-!
# Variance of a linear observation: the adjoint solution away from the data

Target `LinearVariance.Stmt`: `i` steps of (7.9) with increments `t^{1/2+δ/2}`, and the counting of
the starts.
-/

public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC.LinearVarianceT1

variable {d n : ℕ}

/-- The starts on `P_z` are bounded by the whole norm of `w`. -/
theorem faceSum_le_total {m w : Contact d n → ℝ} {t Φ : ℝ} {X : ℝ≥0∞}
    (hm : ∀ x, 0 ≤ m x) (ht : 0 ≤ t) (hΦ : 0 ≤ Φ)
    (hcost : X + ENNReal.ofReal t⁻¹ * massNormSq m w ≤ ENNReal.ofReal Φ) (z : Fin d → ℤ) :
    faceSum z (fun x => t⁻¹ * (m x * w x ^ 2)) ≤ Φ := by
  have ht0 : (0 : ℝ) ≤ t⁻¹ := inv_nonneg.2 ht
  have hmw : ∀ x : Contact d n, 0 ≤ m x * w x ^ 2 := fun x => mul_nonneg (hm x) (sq_nonneg _)
  have h1 : ENNReal.ofReal (faceSum z fun x => m x * w x ^ 2) ≤ massNormSq m w := by
    rw [← tsum_faceSum_mass hm]
    exact ENNReal.le_tsum (f := fun z => ENNReal.ofReal (faceSum z fun x => m x * w x ^ 2)) z
  have h2 : faceSum z (fun x => t⁻¹ * (m x * w x ^ 2)) =
      t⁻¹ * faceSum z (fun x => m x * w x ^ 2) := by
    rw [faceSum, faceSum, Finset.mul_sum]
  rw [← ENNReal.ofReal_le_ofReal_iff hΦ, h2, ENNReal.ofReal_mul ht0]
  exact (mul_le_mul_right h1 _).trans (le_add_self.trans hcost)

/-- The decay on `P_z` when the data vanish near the box of radius `i s` around `z` and the weights
there are small. -/
theorem faceSum_le_decay {C c₁ U κ₀ t h δ Φ : ℝ} (hC : 0 ≤ C)
    (contr : ∀ (n : ℕ) (U κ₀ t D₀ h : ℝ) (A : (Fin d → ℤ) → CellMap d n) (H : (Fin d → ℤ) → ℝ)
      (m w : Contact d n → ℝ), IsNetworkField U c₁ κ₀ A H → (∀ x, contactArea d n ≤ m x) →
      U ≤ t → 1 ≤ D₀ → ∀ (z₀ : Fin d → ℤ) (r₀ r₁ : ℕ), (r₀ : ℝ) + D₀ * √t + 2 ≤ r₁ →
      (∀ z ∈ latticeBox r₁ z₀, H z ≤ h) →
      (∀ x ∈ boxContacts (latticeBox r₁ z₀),
        (globalNet fun z => (A z)ᵀ).op w x + t⁻¹ * m x * w x = 0) →
      boxEnergy A m t w (latticeBox r₀ z₀) ≤
        C * h ^ C / D₀ * boxEnergy A m t w (latticeBox r₁ z₀))
    {A : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ} {m w : Contact d n → ℝ}
    (hA : IsNetworkField U c₁ κ₀ A H) (hm : ∀ x, contactArea d n ≤ m x) (hUt : U ≤ t)
    (hδ : 0 ≤ δ) (hΦ : 0 ≤ Φ) {z : Fin d → ℤ} {s i : ℕ}
    (hs : t ^ (δ / 2) * √t + 2 ≤ s) (hhC : h ^ C = t ^ (δ / 4))
    (hH : ∀ z' ∈ latticeBox (i * s) z, H z' ≤ h) (a : (Fin d → ℤ) → Vec d)
    (ha : ∀ z' ∈ latticeBox (i * s) z, a z' = 0)
    (heq : ∀ x ∈ boxContacts (latticeBox (i * s) z),
      (globalNet fun z => (A z)ᵀ).op w x + t⁻¹ * m x * w x = 0)
    (hcost : ∑' z, ENNReal.ofReal (energy (A z) (cellVolt w z - cellFlatVolt (a z))) +
      ENNReal.ofReal t⁻¹ * massNormSq m w ≤ ENNReal.ofReal Φ) :
    faceSum z (fun x => t⁻¹ * (m x * w x ^ 2)) ≤ (C * t ^ (-(δ / 4))) ^ i * Φ := by
  have ht : 1 ≤ t := hA.one_le_U.trans hUt
  have ht0 : (0 : ℝ) < t := zero_lt_one.trans_le ht
  have hm0 : ∀ x, 0 ≤ m x := fun x => (contactArea_pos d n).le.trans (hm x)
  have hnet : ∀ z, IsNetwork (A z) := fun z => (hA.regular z).isNetwork
  have hq : C * h ^ C / t ^ (δ / 2) = C * t ^ (-(δ / 4)) := by
    rw [hhC, mul_div_assoc, ← Real.rpow_sub ht0]
    congr 2
    ring
  have hq0 : 0 ≤ C * h ^ C / t ^ (δ / 2) := by
    rw [hq]
    exact mul_nonneg hC (Real.rpow_nonneg ht0.le _)
  have hD : 1 ≤ t ^ (δ / 2) := Real.one_le_rpow ht (by linarith)
  refine (faceSum_le_boxEnergy hnet hm0 ht0.le z).trans ?_
  have hsub : ∀ r₁ : ℕ, (∀ z' ∈ latticeBox r₁ z, z' ∈ latticeBox (i * s) z) →
      boxContacts (n := n) (latticeBox r₁ z) ⊆ boxContacts (latticeBox (i * s) z) :=
    fun r₁ h' => Finset.biUnion_subset_biUnion_of_subset_left _ h'
  have h1 := boxEnergy_iterate (C := C) (U := U) (t := t) (D₀ := t ^ (δ / 2)) (h := h) (A := A)
    (m := m) (w := w) (z := z) (s := s) (i := i) hq0
    (fun r₀ r₁ hr hr' => contr n U κ₀ t _ h A H m w hA hm hUt hD z r₀ r₁ hr
      (fun z' hz' => hH z' (hr' z' hz')) fun x hx => heq x (hsub r₁ hr' hx)) hs hUt
  rw [hq] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg ?_ _))
  · exact boxEnergy_le_of_cost hnet hm0 ht0.le hΦ a hcost _ ha
  · exact mul_nonneg hC (Real.rpow_nonneg ht0.le _)

/-! ## The starts -/

/-- A sum over a set of starts is at most the sum over the faces of a finite set of cells that
contains their cells. -/
theorem tsum_subtype_le_sum (f : Contact d n → ℝ≥0∞) (P : Contact d n → Prop)
    (Z : Finset (Fin d → ℤ)) (h : ∀ y, P y → y.1 ∈ Z) :
    ∑' y : {y // P y}, f y ≤ ∑ z ∈ Z, ∑ s : FacePlace d n, f (z, s) := by
  classical
  rw [← Finset.sum_product Z Finset.univ (fun y => f y)]
  refine le_trans (le_of_eq (tsum_subtype {y | P y} f)) ?_
  refine (ENNReal.tsum_le_tsum fun y => ?_).trans_eq (sum_eq_tsum_indicator f _).symm
  by_cases hy : P y
  · rw [Set.indicator_of_mem (show y ∈ {y | P y} from hy),
      Set.indicator_of_mem (by simpa using h y hy)]
  · rw [Set.indicator_of_notMem (show y ∉ {y | P y} from hy)]
    exact zero_le

theorem card_latticeBox (k : ℕ) (z : Fin d → ℤ) : (latticeBox k z).card = (2 * k + 1) ^ d := by
  have h : ∀ i, (Finset.Icc (z i - k) (z i + k)).card = 2 * k + 1 := by
    intro i
    rw [Int.card_Icc]
    omega
  rw [latticeBox, Pi.card_Icc, Finset.prod_congr rfl fun i _ => h i, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

end HDHC.LinearVarianceT1
