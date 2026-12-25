module

public import HDHC.Defs.Walk.Variance
public import HDHC.Proofs.Network.PriceDuality
public import HDHC.Proofs.Walk.Closing
public import HDHC.Proofs.Walk.MeanComparison
public import HDHC.Proofs.Walk.StationaryCancellation.Flat
public import HDHC.Proofs.Compact.StartSet.Samplewise

/-!
# The variance of sums of cell moments: the flux observation for one sample

Proof of `CellSumVariance.Stmt`, node C7g. The bound of one cell term by the energy, by (2.4) and
(4.2), and the total cost of the observation, by (6.3) with zero correction.
-/

public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC.K7

variable {d n : ℕ}

theorem vecNormSq_nonneg' (v : Vec d) : 0 ≤ vecNormSq v := by
  unfold vecNormSq vecDot
  exact Finset.sum_nonneg fun j _ => mul_self_nonneg _

theorem vecNormSq_smul' (r : ℝ) (v : Vec d) : vecNormSq (r • v) = r ^ 2 * vecNormSq v := by
  unfold vecNormSq vecDot
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul]; ring

theorem vecNormSq_sub_le (v w : Vec d) :
    vecNormSq (v - w) ≤ 2 * vecNormSq v + 2 * vecNormSq w := by
  unfold vecNormSq vecDot
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => by
    rw [Pi.sub_apply]
    nlinarith [sq_nonneg (v j + w j)]

theorem cellFlatVolt_zero : cellFlatVolt (n := n) (0 : Vec d) = 0 := by
  funext x; simp [cellFlatVolt, vecDot]

theorem flatCurrent_zero : flatCurrent (n := n) (0 : Vec d) = 0 := by
  funext x; simp [flatCurrent, vecDot]

/-- The term of one cell of the functional `𝓕`. -/
@[expose] noncomputable def fluxTerm (U : ℝ) (A : (Fin d → ℤ) → CellMap d n)
    (α γ : (Fin d → ℤ) → Vec d)
    (g : Contact d n → ℝ) (z : Fin d → ℤ) : ℝ :=
  (A z *ᵥ cellVolt g z) ⬝ᵥ cellFlatVolt (α z) +
    (√U)⁻¹ * (flatCurrent (γ z) ⬝ᵥ cellVolt g z)

theorem fluxValue_eq_sum {U : ℝ} {A : (Fin d → ℤ) → CellMap d n} {α γ : (Fin d → ℤ) → Vec d}
    {Z : Finset (Fin d → ℤ)} (h : ∀ z ∉ Z, α z = 0 ∧ γ z = 0) (g : Contact d n → ℝ) :
    Observation.fluxValue U A α γ g = ∑ z ∈ Z, fluxTerm U A α γ g z := by
  refine tsum_eq_sum fun z hz => ?_
  obtain ⟨h1, h2⟩ := h z hz
  rw [h1, h2, cellFlatVolt_zero, flatCurrent_zero, dotProduct_zero, zero_dotProduct,
    mul_zero, add_zero]

theorem fluxTerm_sub (U : ℝ) (A : (Fin d → ℤ) → CellMap d n) (α γ : (Fin d → ℤ) → Vec d)
    (g g' : Contact d n → ℝ) (z : Fin d → ℤ) :
    fluxTerm U A α γ (fun y => g y - g' y) z = fluxTerm U A α γ g z - fluxTerm U A α γ g' z := by
  have h : cellVolt (fun y => g y - g' y) z = cellVolt g z - cellVolt g' z := rfl
  simp only [fluxTerm, h, mulVec_sub, sub_dotProduct, dotProduct_sub]
  ring

/-- `|⟨A g, l⟩ + ⟨k, g⟩ / √U|² ≤ C H^C ψ² E_C(g)`, by (2.4) and (4.2). -/
theorem exists_sq_fluxTerm_le (d : ℕ) (hd : 1 ≤ d) (c₁ : ℝ) :
    ∃ cP : ℝ, 1 ≤ cP ∧ ∀ (n : ℕ) (U : ℝ) (A : (Fin d → ℤ) → CellMap d n)
      (H : (Fin d → ℤ) → ℝ) (α γ : (Fin d → ℤ) → Vec d) (z : Fin d → ℤ) (ψ : ℝ),
      1 ≤ U → 1 ≤ H z → IsRegularCellMap U c₁ (H z) (A z) → vecNormSq (α z) ≤ ψ ^ 2 →
      vecNormSq (γ z) ≤ ψ ^ 2 →
      unitPrice U (A z) (cellFlatVolt (α z)) (flatCurrent (γ z)) ≤
        3 * cP * H z ^ cP * ψ ^ 2 ∧
      ∀ g : Contact d n → ℝ,
        fluxTerm U A α γ g z ^ 2 ≤ 6 * cP * H z ^ cP * ψ ^ 2 * cellE A z g := by
  obtain ⟨c, hc, h⟩ := UnitPriceBounds.proof d c₁ hd
  refine ⟨c, hc, fun n U A H α γ z ψ hU hH hA hα hγ => ?_⟩
  obtain ⟨-, hself, -, hlip⟩ := h n U (H z) hU hH (A z) hA
  have hHc : 0 ≤ H z ^ c := Real.rpow_nonneg (by linarith) _
  have hk : IsZeroTotal (flatCurrent (γ z) : Terminal d n → ℝ) := WalkW10.sum_flatCurrent _
  have h1 := hlip (cellFlatVolt (α z)) (flatCurrent (γ z)) √(vecNormSq (α z))
    (Real.sqrt_nonneg _) (WalkW10.hasLipBound_cellFlatVolt _) hk
  rw [Real.sq_sqrt (vecNormSq_nonneg' _), WalkW10.currentNormSq_flatCurrent] at h1
  have h2 : unitPrice U (A z) (cellFlatVolt (α z)) (flatCurrent (γ z)) ≤
      3 * c * H z ^ c * ψ ^ 2 := by
    refine h1.trans ?_
    rw [show 3 * c * H z ^ c * ψ ^ 2 = c * H z ^ c * (3 * ψ ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) hHc)
  refine ⟨h2, fun g => ?_⟩
  set v := cellVolt g z with hv
  set l : Terminal d n → ℝ := cellFlatVolt (α z) with hl
  set k : Terminal d n → ℝ := flatCurrent (γ z) with hkk
  have hE : 0 ≤ energy (A z) v := hA.isNetwork.energy_nonneg _
  have hAv : IsZeroTotal (A z *ᵥ v) := by
    change ∑ x, ∑ y, A z x y * v y = 0
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun y _ => by rw [← Finset.sum_mul, hA.isNetwork.col_sum, zero_mul]
  have hdual := PriceDuality.proof (Terminal d n) (A z) hA.isNetwork hA.isIrreducible
  have h3 := (hdual v (A z *ᵥ v) hAv).2.2.2 l ((√U)⁻¹ • k)
    (by
      change ∑ x, (√U)⁻¹ * k x = 0
      rw [← Finset.mul_sum, show ∑ x, k x = 0 from hk, mul_zero])
  have h4 : price (A z) v (A z *ᵥ v) = 2 * energy (A z) v := by
    have hU0 : √U ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
    have := hself v
    rwa [unitPrice, inv_smul_smul₀ hU0] at this
  have h5 : pairPairing v (A z *ᵥ v) l ((√U)⁻¹ • k) = fluxTerm U A α γ g z := by
    rw [pairPairing, fluxTerm, dotProduct_smul, smul_eq_mul, dotProduct_comm v k, add_comm]
  rw [h5, h4] at h3
  refine h3.trans ?_
  have h6 : price (A z) l ((√U)⁻¹ • k) ≤ 3 * c * H z ^ c * ψ ^ 2 := h2
  refine (mul_le_mul_of_nonneg_left h6 (mul_nonneg zero_le_two hE)).trans_eq ?_
  unfold cellE
  rw [← hv]; ring

/-- The part of the local costs that contains only the data. -/
theorem tsum_dataCost_le {U t : ℝ} (hU : 1 ≤ U) (α γ : (Fin d → ℤ) → Vec d)
    (ψ : (Fin d → ℤ) → ℝ) (hα : ∀ z, vecNormSq (α z) ≤ ψ z ^ 2)
    (hγ : ∀ z, vecNormSq (γ z) ≤ ψ z ^ 2) :
    ∑' z, ENNReal.ofReal ((Observation.flux α γ).dataCost U t z) ≤
      ENNReal.ofReal (16 * d) * ∑' z, ENNReal.ofReal (ψ z ^ 2) := by
  set S := ∑' z, ENNReal.ofReal (ψ z ^ 2) with hS
  set sh : Fin d → Bool → (Fin d → ℤ) := fun i e => Pi.single i (if e then 1 else -1) with hsh
  have h1 : ∀ z, ENNReal.ofReal ((Observation.flux α γ).dataCost U t z) ≤
      ∑ i : Fin d, ∑ e : Bool, ENNReal.ofReal 4 *
        (ENNReal.ofReal (ψ z ^ 2) + ENNReal.ofReal (ψ (z + sh i e) ^ 2)) := by
    intro z
    have h2 : (Observation.flux α γ).dataCost U t z ≤
        ∑ i : Fin d, ∑ e : Bool, 4 * (ψ z ^ 2 + ψ (z + sh i e) ^ 2) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun e _ => ?_
      change vecNormSq (α z - α (z + sh i e)) +
        U⁻¹ * vecNormSq (γ z - γ (z + sh i e)) ≤ _
      have h3 := vecNormSq_sub_le (α z) (α (z + sh i e))
      have h4 := vecNormSq_sub_le (γ z) (γ (z + sh i e))
      have h5 : U⁻¹ * vecNormSq (γ z - γ (z + sh i e)) ≤
          vecNormSq (γ z - γ (z + sh i e)) :=
        mul_le_of_le_one_left (vecNormSq_nonneg' _) (inv_le_one_of_one_le₀ hU)
      linarith [hα z, hα (z + sh i e), hγ z, hγ (z + sh i e)]
    refine (ENNReal.ofReal_le_ofReal h2).trans_eq ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun e _ => by positivity]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun e _ => by positivity]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  refine (ENNReal.tsum_le_tsum h1).trans_eq ?_
  have h3 : ∀ (i : Fin d) (e : Bool), ∑' z, ENNReal.ofReal 4 *
      (ENNReal.ofReal (ψ z ^ 2) + ENNReal.ofReal (ψ (z + sh i e) ^ 2)) =
        ENNReal.ofReal 4 * (S + S) := by
    intro i e
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_add]
    congr 2
    exact (Equiv.addRight (sh i e)).tsum_eq fun z => ENNReal.ofReal (ψ z ^ 2)
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  simp only [Summable.tsum_finsetSum fun _ _ => ENNReal.summable, h3, Finset.sum_const,
    Finset.card_univ, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  rw [show (16 : ℝ) * d = d * 2 * 4 * 2 by ring, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg d),
    ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  push_cast
  ring

/-- The total cost of the observation, by (6.3) with zero correction. -/
theorem totalCost_le (hd : 1 ≤ d) {U t κ₀ c₁ c₂ cP : ℝ} {k : ℕ}
    {A : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ} {m : Contact d n → ℝ} (ht : 1 ≤ t)
    (hA : IsNetworkField U c₁ κ₀ A H) (hm : IsSpeedMass c₂ k A H m)
    {α γ : (Fin d → ℤ) → Vec d} {ψ : (Fin d → ℤ) → ℝ} {Z : Finset (Fin d → ℤ)}
    (h0 : ∀ z ∉ Z, α z = 0 ∧ γ z = 0)
    (hprice : ∀ z, unitPrice U (A z) (cellFlatVolt (α z)) (flatCurrent (γ z)) ≤
      3 * cP * H z ^ cP * ψ z ^ 2) :
    ∑' z, ENNReal.ofReal ((Observation.flux α γ).cost κ₀ U t A m z) ≤
      ENNReal.ofReal 6 * ∑ z ∈ Z, ENNReal.ofReal (3 * cP * H z ^ cP * ψ z ^ 2) +
        ∑' z, ENNReal.ofReal ((Observation.flux α γ).dataCost U t z) := by
  have hU : 1 ≤ U := hA.one_le_U
  have ht0 : 0 < t := by linarith
  have hnet : ∀ z, IsNetwork (A z) := fun z => (hA.regular z).isNetwork
  have hm0 : ∀ x, 0 ≤ m x := fun x => (contactArea_pos d n).le.trans (hm.area_le x)
  set w := (Observation.flux α γ).adjoint κ₀ U t A m with hw
  set l : (Fin d → ℤ) → Terminal d n → ℝ := fun z => cellFlatVolt (α z) with hl
  set kc : (Fin d → ℤ) → Terminal d n → ℝ := fun z => flatCurrent (γ z) with hkc
  have hlfin : l.support.Finite := Z.finite_toSet.subset fun z hz => by
    by_contra h
    exact hz (by rw [hl]; simp only [(h0 z h).1, cellFlatVolt_zero])
  have hkfin : kc.support.Finite := Z.finite_toSet.subset fun z hz => by
    by_contra h
    exact hz (by rw [hkc]; simp only [(h0 z h).2, flatCurrent_zero])
  have hcur : IsCurrentField (0 : (Fin d → ℤ) → Terminal d n → ℝ) :=
    ⟨fun z => by simp [IsZeroTotal], fun x => by
      rw [W3.glueSum_eq]; simp⟩
  have hcp := CorrectionPrice.proof d n k U κ₀ c₁ c₂ t A H m hd ht hA hm l kc 0 hlfin hkfin
    (by simp) (fun z => WalkW10.sum_flatCurrent _) hcur 0 (by simp)
  have hmass0 : massNormSq m (0 : Contact d n → ℝ) = 0 := by simp [massNormSq]
  have hcell0 : ∀ z, cellVolt (0 : Contact d n → ℝ) z = 0 := fun z => rfl
  simp only [hmass0, hcell0, mul_zero, add_zero, Pi.zero_apply] at hcp
  change (∑' z, ENNReal.ofReal (energy (A z) (cellVolt w z - l z))) +
    ENNReal.ofReal t⁻¹ * massNormSq m w ≤ _ at hcp
  have hQ : ∑' z, ENNReal.ofReal (unitPrice U (A z) (l z) (kc z)) ≤
      ∑ z ∈ Z, ENNReal.ofReal (3 * cP * H z ^ cP * ψ z ^ 2) := by
    rw [tsum_eq_sum (s := Z) fun z hz => ?_]
    · exact Finset.sum_le_sum fun z _ => ENNReal.ofReal_le_ofReal (hprice z)
    refine ENNReal.ofReal_eq_zero.2 ?_
    obtain ⟨h1, h2⟩ := h0 z hz
    simp only [hl, hkc, h1, h2, cellFlatVolt_zero, flatCurrent_zero, unitPrice, smul_zero]
    have h3 : dualEnergy (A z) (0 : Terminal d n → ℝ) ≤ 0 := ciSup_le fun f => by
      rw [zero_dotProduct, mul_zero, zero_sub]
      exact neg_nonpos.2 ((hnet z).energy_nonneg _)
    rw [price, mulVec_zero, sub_zero]
    have : energy (A z) (0 : Terminal d n → ℝ) = 0 := by
      simp [energy, pairing_eq_dotProduct]
    linarith
  have hmass : ∑' z, ENNReal.ofReal (t⁻¹ * faceSum z fun x => m x * w x ^ 2) =
      ENNReal.ofReal t⁻¹ * massNormSq m w := by
    rw [massNormSq, ENNReal.tsum_prod' (f := fun x => ENNReal.ofReal (m x * w x ^ 2)),
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun z => ?_
    rw [tsum_fintype, ENNReal.ofReal_mul (inv_nonneg.2 ht0.le), faceSum,
      ENNReal.ofReal_sum_of_nonneg fun s _ => mul_nonneg (hm0 _) (sq_nonneg _)]
  have hsplit : ∀ z, ENNReal.ofReal ((Observation.flux α γ).cost κ₀ U t A m z) =
      ENNReal.ofReal (energy (A z) (cellVolt w z - l z)) +
        ENNReal.ofReal (t⁻¹ * faceSum z fun x => m x * w x ^ 2) +
          ENNReal.ofReal ((Observation.flux α γ).dataCost U t z) := by
    intro z
    have h1 : 0 ≤ energy (A z) (cellVolt w z - l z) := (hnet z).energy_nonneg _
    have h2 : 0 ≤ t⁻¹ * faceSum z fun x => m x * w x ^ 2 :=
      mul_nonneg (inv_nonneg.2 ht0.le) (faceSum_nonneg_sq hm0 _ _)
    rw [← ENNReal.ofReal_add h1 h2,
      ← ENNReal.ofReal_add (add_nonneg h1 h2) (dataCost_flux_nonneg (by linarith) z)]
    rfl
  simp only [hsplit]
  rw [ENNReal.tsum_add, ENNReal.tsum_add, hmass]
  refine add_le_add (hcp.trans ?_) le_rfl
  rw [ENNReal.ofReal_ofNat]
  exact mul_le_mul' le_rfl hQ

end HDHC.K7
