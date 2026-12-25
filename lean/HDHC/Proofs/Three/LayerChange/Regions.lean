module

public import HDHC.Statements.ThreeStart.AdjointFar
public import HDHC.Proofs.Walk.WalkProjection.Second
public import HDHC.Proofs.Three.LayerChange.Cost

/-!
# The three regions of the sum of the costs

Helper for node AC19c. The sum over all cells of the square roots of the mean weighted costs is
split into the cells near the data, the middle ones, and the far ones; here are the bounds for one
sample that each region uses.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.H5

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {W : WalkEnv d n S} {s : WalkConst} {K U : ℝ}

/-- A weighted local sum is at most the maximum of the weights over a larger set times the local
sum. -/
theorem weighted_le_sup {x : Sample d S} (hx : ∀ z, 1 ≤ W.weights x z) (k : ℕ) (z : Fin d → ℤ)
    {a : ℝ} (ha : 0 ≤ a) {A : Finset (Fin d → ℤ)} (hA : latticeBox k z ⊆ A)
    (f : (Fin d → ℤ) → ℝ) :
    W8.weighted W k a f x z ≤ (((2 * k + 1) ^ d : ℕ) : ℝ≥0∞) ^ a *
      (A.sup fun w => ENNReal.ofReal (W.weights x w) ^ a) *
        ENNReal.ofReal (∑ w ∈ latticeBox k z, f w) := by
  have h := W8.wsum_rpow_le (E := W) hx k z ha hA
  rw [W8.card_latticeBox] at h
  exact mul_le_mul_left h _

/-- The Cauchy-Schwarz inequality for a sum of square roots. -/
theorem sum_rpow_half_le {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    ∑ i ∈ s, f i ^ (1 / 2 : ℝ) ≤ ((s.card : ℝ≥0∞) * ∑ i ∈ s, f i) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.inner_le_Lp_mul_Lq s (fun _ => (1 : ℝ≥0∞)) (fun i => f i ^ (1 / 2 : ℝ))
    Real.HolderConjugate.two_two
  have hsq : ∀ y : ℝ≥0∞, (y ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = y := fun y => by
    rw [← ENNReal.rpow_mul]
    norm_num
  simp only [one_mul, ENNReal.one_rpow, Finset.sum_const, nsmul_eq_mul, mul_one, hsq] at h
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- A sum over all cells, split into the cells near the data, a finite set that contains all cells
within `D`, and the far ones. -/
theorem tsum_three_le (F : (Fin d → ℤ) → ℝ≥0∞) (Nr Md : Finset (Fin d → ℤ))
    (z₀ : Fin d → ℤ) (D : ℕ) (h : ∀ z, latticeSize (z - z₀) ≤ D → z ∈ Md) :
    ∑' z, F z ≤ (∑ z ∈ Nr, F z) + (∑ z ∈ Md \ Nr, F z) +
      ∑' z, (if D < latticeSize (z - z₀) then F z else 0) := by
  classical
  have h1 : ∀ z, F z ≤ (if z ∈ Nr then F z else 0) + (if z ∈ Md \ Nr then F z else 0) +
      (if D < latticeSize (z - z₀) then F z else 0) := by
    intro z
    by_cases hN : z ∈ Nr
    · rw [ite_eq_left hN, add_assoc]
      exact le_self_add
    by_cases hD : D < latticeSize (z - z₀)
    · rw [ite_eq_left hD]
      exact le_add_self
    have hM : z ∈ Md \ Nr := Finset.mem_sdiff.2 ⟨h z (not_lt.1 hD), hN⟩
    rw [ite_eq_right hN, ite_eq_left hM, zero_add]
    exact le_self_add
  refine (ENNReal.tsum_le_tsum h1).trans_eq ?_
  rw [ENNReal.tsum_add, ENNReal.tsum_add]
  congr 2
  · rw [tsum_eq_sum (s := Nr) fun z hz => ite_eq_right hz]
    exact Finset.sum_congr rfl fun z hz => ite_eq_left hz
  · rw [tsum_eq_sum (s := Md \ Nr) fun z hz => ite_eq_right hz]
    exact Finset.sum_congr rfl fun z hz => ite_eq_left hz

/-- The sum of the local sums of the costs over a finite set counts each cost a bounded number of
times. -/
theorem sum_box_ofReal_le (k : ℕ) (N : Finset (Fin d → ℤ)) {f : (Fin d → ℤ) → ℝ}
    (hf : ∀ w, 0 ≤ f w) :
    ∑ z ∈ N, ENNReal.ofReal (∑ w ∈ latticeBox k z, f w) ≤
      (((2 * k + 1) ^ d : ℕ) : ℝ≥0∞) * ∑' w, ENNReal.ofReal (f w) := by
  have h := W8.sum_sum_latticeBox_le k N fun w => ENNReal.ofReal (f w)
  rw [W8.card_latticeBox] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_)) h
  exact ENNReal.ofReal_sum_of_nonneg fun w _ => hf w

/-- A local sum of the costs is at most the total. -/
theorem box_ofReal_le_tsum (k : ℕ) (z : Fin d → ℤ) {f : (Fin d → ℤ) → ℝ} (hf : ∀ w, 0 ≤ f w) :
    ENNReal.ofReal (∑ w ∈ latticeBox k z, f w) ≤ ∑' w, ENNReal.ofReal (f w) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun w _ => hf w]
  exact ENNReal.sum_le_tsum _

/-- The adjoint energy is at most the sum of the costs. -/
theorem adjointEnergy_le_tsum_cost {A : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ}
    {m : Contact d n → ℝ} {c₁ κ₀ t : ℝ} (hA : IsNetworkField U c₁ κ₀ A H) (hm : ∀ x, 0 ≤ m x)
    (hU : 0 ≤ U) (ht : 0 ≤ t) (o : Observation d) :
    o.adjointEnergy κ₀ U t A m ≤ ∑' z, ENNReal.ofReal (o.cost κ₀ U t A m z) := by
  have ht' : 0 ≤ t⁻¹ := inv_nonneg.2 ht
  set w := o.adjoint κ₀ U t A m with hw
  have h1 : massNormSq m w = ∑' z, ENNReal.ofReal (faceSum z fun x => m x * w x ^ 2) := by
    unfold massNormSq
    rw [ENNReal.tsum_prod']
    refine tsum_congr fun z => ?_
    rw [tsum_fintype, faceSum, ENNReal.ofReal_sum_of_nonneg fun _ _ =>
      mul_nonneg (hm _) (sq_nonneg _)]
  unfold Observation.adjointEnergy
  rw [← hw, h1, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun z => ?_
  have h2 : 0 ≤ energy (A z) (cellVolt w z - cellFlatVolt (o.slope z)) :=
    (hA.regular z).isNetwork.energy_nonneg _
  have h3 : 0 ≤ faceSum z fun x => m x * w x ^ 2 :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (hm _) (sq_nonneg _)
  have h4 : 0 ≤ o.dataCost U t z := by
    cases o with
    | mass r => exact mul_nonneg ht (sq_nonneg _)
    | flux a c =>
      refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun e _ => ?_
      exact add_nonneg (vecNormSq_nonneg _) (mul_nonneg (inv_nonneg.2 hU) (vecNormSq_nonneg _))
  rw [← ENNReal.ofReal_mul ht', ← ENNReal.ofReal_add h2 (mul_nonneg ht' h3)]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold Observation.cost
  rw [← hw]
  linarith

/-- The costs near a far cell are bounded by `AdjointFar`. -/
theorem sum_box_far_le {A : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ}
    {m : Contact d n → ℝ} {c₁ κ₀ t : ℝ} (hA : IsNetworkField U c₁ κ₀ A H) (hm : ∀ x, 0 ≤ m x)
    (hU : 0 ≤ U) (ht : 0 ≤ t) {a c : (Fin d → ℤ) → Vec d} {Sp : Finset (Fin d → ℤ)}
    (hac : ∀ z ∉ Sp, a z = 0 ∧ c z = 0) {Cf r : ℝ} {j kE Rs : ℕ}
    (hfar : ∑' z : farCells (Sp : Set (Fin d → ℤ)) r,
        ENNReal.ofReal (cellE A z ((Observation.flux a c).adjoint κ₀ U t A m) +
          t⁻¹ * faceSum z fun x => m x * (Observation.flux a c).adjoint κ₀ U t A m x ^ 2) ≤
      ENNReal.ofReal (Cf * t * (t / r) ^ j) * (Observation.flux a c).adjointEnergy κ₀ U t A m)
    {z z₀ : Fin d → ℤ} (hSp : ∀ w ∈ Sp, latticeSize (w - z₀) ≤ Rs)
    (hz : 2 * (kE + 1 + Rs) ≤ latticeSize (z - z₀)) (hr : r ≤ latticeSize (z - z₀) / 2) :
    ENNReal.ofReal (∑ w ∈ latticeBox kE z, (Observation.flux a c).cost κ₀ U t A m w) ≤
      ENNReal.ofReal (Cf * t * (t / r) ^ j) *
        ∑' w, ENNReal.ofReal ((Observation.flux a c).cost κ₀ U t A m w) := by
  have ht' : 0 ≤ t⁻¹ := inv_nonneg.2 ht
  set v := (Observation.flux a c).adjoint κ₀ U t A m with hv
  have hc0 : ∀ w, 0 ≤ (Observation.flux a c).cost κ₀ U t A m w := fun w =>
    W8.cost_nonneg ht hU hA hm _ _
  -- every cell within `1` of the box is far from the data
  have key : ∀ w ∈ latticeBox kE z, ∀ w' : Fin d → ℤ, (∀ i, |w' i - w i| ≤ 1) →
      ∀ y ∈ Sp, (latticeSize (z - z₀) : ℝ) / 2 ≤ latticeSize (w' - y) := by
    intro w hw w' hw' y hy
    have h1 : latticeSize (z - z₀) ≤ latticeSize (w' - y) + (kE + 1) + Rs := by
      refine Finset.sup_le fun i _ => ?_
      have h2 := (W8.mem_latticeBox.1 hw) i
      have h3 := hw' i
      have h4 : (w' i - y i).natAbs ≤ latticeSize (w' - y) :=
        Finset.le_sup (f := fun i => ((w' - y) i).natAbs) (Finset.mem_univ i)
      have h5 : (y i - z₀ i).natAbs ≤ latticeSize (y - z₀) :=
        Finset.le_sup (f := fun i => ((y - z₀) i).natAbs) (Finset.mem_univ i)
      have h6 := h5.trans (hSp y hy)
      have h7 := abs_le.1 h2
      have h8 := abs_le.1 h3
      rw [Pi.sub_apply]
      omega
    have h9 : latticeSize (z - z₀) ≤ 2 * latticeSize (w' - y) := by omega
    have h10 : (latticeSize (z - z₀) : ℝ) ≤ 2 * latticeSize (w' - y) := by exact_mod_cast h9
    linarith
  have hmem : ∀ w ∈ latticeBox kE z, w ∈ farCells (Sp : Set (Fin d → ℤ)) r := fun w hw y hy =>
    hr.trans (key w hw w (fun i => by simp) y hy)
  have hfree : ∀ w ∈ latticeBox kE z, (Observation.flux a c).cost κ₀ U t A m w =
      cellE A w v + t⁻¹ * faceSum w fun x => m x * v x ^ 2 := by
    intro w hw
    refine cost_eq_of_free hac w fun w' hw' hmem' => ?_
    have h := key w hw w' hw' w' hmem'
    rw [sub_self] at h
    have h0 : latticeSize (0 : Fin d → ℤ) = 0 := by simp [latticeSize]
    rw [h0, Nat.cast_zero] at h
    have h1 : (0 : ℝ) < latticeSize (z - z₀) := by
      exact_mod_cast (show 0 < latticeSize (z - z₀) by omega)
    linarith
  have h1 : ENNReal.ofReal (∑ w ∈ latticeBox kE z, (Observation.flux a c).cost κ₀ U t A m w) ≤
      ∑' w : farCells (Sp : Set (Fin d → ℤ)) r, ENNReal.ofReal
        (cellE A w v + t⁻¹ * faceSum w fun x => m x * v x ^ 2) := by
    rw [tsum_subtype (farCells (Sp : Set (Fin d → ℤ)) r) fun w => ENNReal.ofReal
      (cellE A w v + t⁻¹ * faceSum w fun x => m x * v x ^ 2),
      ENNReal.ofReal_sum_of_nonneg fun w _ => hc0 w]
    refine le_trans (Finset.sum_le_sum fun w hw => ?_) (ENNReal.sum_le_tsum (latticeBox kE z))
    rw [Set.indicator_of_mem (hmem w hw), hfree w hw]
  refine (h1.trans hfar).trans (mul_le_mul_right ?_ _)
  exact adjointEnergy_le_tsum_cost hA hm hU ht _

end HDHC.H5
