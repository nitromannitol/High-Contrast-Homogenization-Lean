module

public import HDHC.Proofs.Three.EllipsoidChange.Sample
public import HDHC.Proofs.Walk.Closing
public import HDHC.Proofs.Walk.WalkProjection.Samples
public import HDHC.Proofs.Walk.StationaryCancellation.Flat
public import HDHC.Proofs.Compact.LocalMinimizer
public import HDHC.Proofs.Network.PriceAttained.Algebra
public import HDHC.Proofs.Cube.PriceForm

/-!
# The cost of a corrected test in one sample

Helpers for `CorrectedObservation.Stmt`. The adjoint equation is tested with its solution, so the
costs add up to at most three times the prices. The representation (th:repr) of a mass test and of a
unit test, and the measurability of the cost.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal NNReal

namespace HDHC.H9

variable {d n : ℕ}

/-- The data of a corrected test vanish off `B`. -/
structure VanishOff (B : Finset (Fin d → ℤ)) (Y : CorrectedData d n) : Prop where
  l : ∀ z ∉ B, Y.l z = 0
  k : ∀ z ∉ B, Y.k z = 0
  g : ∀ z ∉ B, ∀ a, Y.g (z, a) = 0

theorem unitPrice_zero_zero' (U : ℝ) (A : CellMap d n) : unitPrice U A 0 0 = 0 := by
  rw [unitPrice, smul_zero, LocalMin.price_zero_zero]

theorem price_eq_zero {B : Finset (Fin d → ℤ)} {Y : CorrectedData d n} (hY : VanishOff B Y)
    (U t : ℝ) (A : (Fin d → ℤ) → CellMap d n) (m : Contact d n → ℝ) {z : Fin d → ℤ}
    (hz : z ∉ B) : Y.price U t A m z = 0 := by
  have h : faceSum z (fun y => m y * Y.g y ^ 2) = 0 :=
    Finset.sum_eq_zero fun s _ => by simp [hY.g z hz s]
  rw [CorrectedData.price, hY.l z hz, hY.k z hz, unitPrice_zero_zero', h, mul_zero, add_zero]

/-- **The energy identity**: `E(w) + μ ‖w‖²_m + prices ≤ 3 prices`. -/
theorem tsum_cost_le (hd : 1 ≤ d) {U c κ₀ t : ℝ} {A : (Fin d → ℤ) → CellMap d n}
    {H : (Fin d → ℤ) → ℝ} {m : Contact d n → ℝ} (hA : IsNetworkField U c κ₀ A H)
    (hAT : IsNetworkField U c κ₀ (fun z => (A z)ᵀ) H) (hm : ∀ x, contactArea d n ≤ m x)
    (ht : 0 < t) {B : Finset (Fin d → ℤ)} {Y : CorrectedData d n} (hY : VanishOff B Y)
    (hk : ∀ z, IsZeroTotal (Y.k z)) :
    ∑' z, ENNReal.ofReal (Y.cost κ₀ U t A m z) ≤
      3 * ∑' z, ENNReal.ofReal (Y.price U t A m z) := by
  classical
  have hm0 : ∀ x, 0 ≤ m x := fun x => (AdjointObservation.contactArea_pos d n).le.trans (hm x)
  set F : (Fin d → ℤ) → Terminal d n → ℝ := fun z => (A z)ᵀ *ᵥ Y.l z + (√U)⁻¹ • Y.k z with hF
  have hF0 : ∀ z ∉ B, F z = 0 := fun z hz => by
    simp only [hF, hY.l z hz, hY.k z hz, mulVec_zero, smul_zero, add_zero]
  set σ : Contact d n → ℝ := fun x => glueSum F x + m x * Y.g x with hσ
  have hg0 : ∀ x : Contact d n, x.1 ∉ B → Y.g x = 0 := fun x hx => hY.g x.1 hx x.2
  have hσfin : σ.support.Finite := by
    refine ((AdjointObservation.finite_support_glueSum hF0).union
      (B ×ˢ (Finset.univ : Finset (FacePlace d n))).finite_toSet).subset fun x hx => ?_
    by_contra h
    rw [Set.mem_union, not_or] at h
    refine hx ?_
    have h1 : glueSum F x = 0 := Function.notMem_support.1 h.1
    have h2 : x.1 ∉ B := fun h' =>
      h.2 (Finset.mem_coe.2 (Finset.mem_product.2 ⟨h', Finset.mem_univ _⟩))
    change glueSum F x + m x * Y.g x = 0
    rw [h1, hg0 x h2, mul_zero, add_zero]
  obtain ⟨-, -, -, hcell, -, -, hadm⟩ :=
    GlobalNetwork.proof d n hd (fun z => (A z)ᵀ) fun z => (hAT.regular z).isNetwork
  set W := fieldWalk κ₀ (fun z => (A z)ᵀ) m t with hW
  have hWa : W.IsAdmissible := (hadm U c κ₀ t H m hAT ht hm).1
  obtain ⟨-, -, -, -, -, hid⟩ :=
    AdjointSolution.proof (Fin d → ℤ) (Contact d n) W hWa σ hσfin
  set w := Y.adjoint κ₀ U t A m with hw
  change W.net.energySum w + ENNReal.ofReal (1 / t) * massNormSq m w =
    ENNReal.ofReal (∑' x, σ x * w x) at hid
  -- the pairing
  have hpair : ∑' x, σ x * w x = ∑ z ∈ B, Y.term U A m w w z := by
    have h1 := AdjointObservation.hasSum_glueSum_mul hF0 w
    have h2 : HasSum (fun x => m x * Y.g x * w x)
        (∑ z ∈ B, faceSum z fun x => m x * Y.g x * w x) := by
      have h3 : ∀ x ∉ B ×ˢ (Finset.univ : Finset (FacePlace d n)), m x * Y.g x * w x = 0 := by
        intro x hx
        rw [hg0 x fun h => hx (Finset.mem_product.2 ⟨h, Finset.mem_univ _⟩), mul_zero, zero_mul]
      have h4 := hasSum_sum_of_ne_finset_zero (L := .unconditional _) h3
      rw [Finset.sum_product] at h4
      exact h4
    have h5 := h1.add h2
    rw [← Finset.sum_add_distrib] at h5
    have e1 : (fun x => σ x * w x) = fun x => glueSum F x * w x + m x * Y.g x * w x :=
      funext fun x => add_mul _ _ _
    have e2 : ∀ z, F z ⬝ᵥ cellVolt w z + (faceSum z fun x => m x * Y.g x * w x) =
        Y.term U A m w w z := by
      intro z
      have h6 : ((A z)ᵀ *ᵥ Y.l z) ⬝ᵥ cellVolt w z = (A z *ᵥ cellVolt w z) ⬝ᵥ Y.l z := by
        rw [mulVec_transpose, ← dotProduct_mulVec, dotProduct_comm]
      simp only [CorrectedData.term, hF, add_dotProduct, smul_dotProduct, smul_eq_mul, h6]
    rw [e1, h5.tsum_eq, Finset.sum_congr rfl fun z _ => e2 z]
  -- the two sides in `[0, ∞]`
  set E : (Fin d → ℤ) → ℝ := fun z => cellE A z w with hE
  set M : (Fin d → ℤ) → ℝ := fun z => t⁻¹ * faceSum z fun x => m x * w x ^ 2 with hM
  set Q : (Fin d → ℤ) → ℝ := fun z => Y.price U t A m z with hQ
  have hE0 : ∀ z, 0 ≤ E z := fun z => (hA.regular z).isNetwork.energy_nonneg _
  have hM0 : ∀ z, 0 ≤ M z := fun z => mul_nonneg (inv_nonneg.2 ht.le)
    (EllChange.faceSum_nonneg (fun x => mul_nonneg (hm0 _) (sq_nonneg _)) z)
  have hQ0 : ∀ z, 0 ≤ Q z := fun z => (EllChange.price_nonneg hA hm0 ht hk z).2
  have hX : W.net.energySum w = ∑' z, ENNReal.ofReal (E z) := by
    refine tsum_congr fun z => ?_
    change (globalNet fun z => (A z)ᵀ).cellEnergy z w = _
    rw [hcell]
    exact congrArg ENNReal.ofReal (energy_transpose (A z) (cellVolt w z))
  have hY' : ENNReal.ofReal (1 / t) * massNormSq m w = ∑' z, ENNReal.ofReal (M z) := by
    have h1 : massNormSq m w = ∑' z, ENNReal.ofReal (faceSum z fun x => m x * w x ^ 2) := by
      rw [massNormSq, ENNReal.tsum_prod' (f := fun v : Contact d n =>
        ENNReal.ofReal (m v * w v ^ 2))]
      exact tsum_congr fun z => by
        rw [tsum_fintype, faceSum, ENNReal.ofReal_sum_of_nonneg fun _ _ =>
          mul_nonneg (hm0 _) (sq_nonneg _)]
    rw [h1, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun z => by rw [hM, one_div, ← ENNReal.ofReal_mul (inv_nonneg.2 ht.le)]
  have hP : ∑' z, ENNReal.ofReal (Q z) = ENNReal.ofReal (∑ z ∈ B, Q z) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun z _ => hQ0 z]
    refine tsum_eq_sum fun z hz => ?_
    rw [hQ]
    simp only [price_eq_zero hY U t A m hz, ENNReal.ofReal_zero]
  set T : ℝ := ∑ z ∈ B, Y.term U A m w w z with hT
  set S : ℝ := ∑ z ∈ B, (E z + M z) with hS
  set P : ℝ := ∑ z ∈ B, Q z with hPd
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun z _ => hQ0 z
  have hXY : (∑' z, ENNReal.ofReal (E z)) + ∑' z, ENNReal.ofReal (M z) = ENNReal.ofReal T := by
    rw [← hX, ← hY', hid, hpair]
  have hXY2 : ENNReal.ofReal T ≤ ENNReal.ofReal (2 * P) := by
    rcases le_or_gt T 0 with h | h
    · rw [ENNReal.ofReal_of_nonpos h]
      exact zero_le
    refine ENNReal.ofReal_le_ofReal ?_
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun z _ => add_nonneg (hE0 z) (hM0 z)
    have hST : S ≤ T := by
      rw [← ENNReal.ofReal_le_ofReal_iff h.le, ← hXY, hS,
        ENNReal.ofReal_sum_of_nonneg fun z _ => add_nonneg (hE0 z) (hM0 z)]
      simp only [ENNReal.ofReal_add (hE0 _) (hM0 _), Finset.sum_add_distrib]
      exact add_le_add (ENNReal.sum_le_tsum _) (ENNReal.sum_le_tsum _)
    have h1 : |T| ≤ √((∑ z ∈ B, 2 * (E z + M z)) * P) :=
      EllChange.abs_sum_le_sqrt B
        (fun z _ => mul_nonneg zero_le_two (add_nonneg (hE0 z) (hM0 z))) (fun z _ => hQ0 z)
        fun z _ => EllChange.abs_term_le hd hA hm0 ht hk w w z
    rw [← Finset.mul_sum, ← hS, abs_of_pos h] at h1
    have h2 := (Real.le_sqrt h.le (mul_nonneg (mul_nonneg zero_le_two hS0) hP0)).1 h1
    have h3 : T * T ≤ T * (2 * P) := by
      have := mul_le_mul_of_nonneg_right hST hP0
      nlinarith only [h2, this]
    exact le_of_mul_le_mul_left h3 h
  have hcost : ∀ z, ENNReal.ofReal (Y.cost κ₀ U t A m z) =
      ENNReal.ofReal (E z) + ENNReal.ofReal (M z) + ENNReal.ofReal (Q z) := by
    intro z
    change ENNReal.ofReal (E z + M z + Q z) = _
    rw [ENNReal.ofReal_add (add_nonneg (hE0 z) (hM0 z)) (hQ0 z),
      ENNReal.ofReal_add (hE0 z) (hM0 z)]
  rw [tsum_congr hcost, ENNReal.tsum_add, ENNReal.tsum_add, hXY]
  change _ + ∑' z, ENNReal.ofReal (Q z) ≤ 3 * ∑' z, ENNReal.ofReal (Q z)
  rw [hP]
  refine (add_le_add_left hXY2 _).trans_eq ?_
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  ring

/-! ## The representation -/

/-- A voltage of a correction that is supported in `B` pairs with a source through `B`. -/
theorem sum_dotProduct_cellVolt {B : Finset (Fin d → ℤ)} (A : (Fin d → ℤ) → CellMap d n)
    {u f y : Contact d n → ℝ} {h : (Fin d → ℤ) → Terminal d n → ℝ}
    (hcor : IsCorrection (B : Set (Fin d → ℤ)) y h)
    (heq : ∀ x, glueSum (fun z => A z *ᵥ cellVolt u z) x = f x) :
    ∑ z ∈ B, (A z *ᵥ cellVolt u z) ⬝ᵥ cellVolt y z = ∑ z ∈ B, faceSum z fun x => f x * y x := by
  classical
  set F : (Fin d → ℤ) → Terminal d n → ℝ :=
    fun z => if z ∈ B then A z *ᵥ cellVolt u z else 0 with hF
  have hF0 : ∀ z ∉ B, F z = 0 := fun z hz => by simp [hF, hz]
  have hy0 : ∀ x : Contact d n, x.1 ∉ B → y x = 0 := by
    intro x hx
    exact congrFun (hcor.volt_eq_zero x.1 (by simpa using hx)) ⟨x.2.1, true, x.2.2⟩
  have hy1 : ∀ x : Contact d n, ∀ z ∈ contactCells x, z ∉ B → y x = 0 := by
    intro x z hz hzB
    simp only [contactCells, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hy0 x hzB
    · have hz := congrFun (hcor.volt_eq_zero _ (by simpa using hzB)) ⟨x.2.1, false, x.2.2⟩
      have e : glue (x.1 + Pi.single x.2.1 1) (⟨x.2.1, false, x.2.2⟩ : Terminal d n) = x := by
        simp [glue]
      simpa [cellVolt, e] using hz
  have hglue : ∀ x, glueSum F x * y x = f x * y x := by
    intro x
    by_cases hyx : y x = 0
    · rw [hyx, mul_zero, mul_zero]
    rw [← heq x]
    refine congrArg (· * y x) (tsum_congr fun z => Finset.sum_congr rfl fun b _ => ?_)
    by_cases hb : glue z b = x
    · have hz : z ∈ B := by
        by_contra hz
        exact hyx (hy1 x z (AdjointObservation.mem_contactCells_of_glue hb) hz)
      simp [hF, hz]
    · rw [ite_eq_right hb, ite_eq_right hb]
  have hs := AdjointObservation.hasSum_glueSum_mul (F := F) (s := B) hF0 y
  have e1 : ∑ z ∈ B, F z ⬝ᵥ cellVolt y z = ∑ z ∈ B, (A z *ᵥ cellVolt u z) ⬝ᵥ cellVolt y z :=
    Finset.sum_congr rfl fun z hz => by simp [hF, hz]
  rw [e1] at hs
  refine hs.unique ?_
  have hsupp : ∀ x ∉ B ×ˢ (Finset.univ : Finset (FacePlace d n)), glueSum F x * y x = 0 := by
    intro x hx
    rw [hy0 x (fun h => hx (Finset.mem_product.2 ⟨h, Finset.mem_univ _⟩)), mul_zero]
  have h4 := hasSum_sum_of_ne_finset_zero (L := .unconditional _) hsupp
  rw [Finset.sum_product] at h4
  have e2 : ∑ z ∈ B, ∑ s, glueSum F (z, s) * y (z, s) =
      ∑ z ∈ B, faceSum z fun x => f x * y x :=
    Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun s _ => hglue (z, s)
  rwa [e2] at h4

/-- The currents of a correction pair to zero with every voltage. -/
theorem sum_current_dotProduct {B : Finset (Fin d → ℤ)} {y : Contact d n → ℝ}
    {h : (Fin d → ℤ) → Terminal d n → ℝ} (hcor : IsCorrection (B : Set (Fin d → ℤ)) y h)
    (u : Contact d n → ℝ) : ∑ z ∈ B, h z ⬝ᵥ cellVolt u z = 0 := by
  have hs := AdjointObservation.hasSum_glueSum_mul (F := h) (s := B)
    (fun z hz => hcor.current_eq_zero z (by simpa using hz)) u
  refine hs.unique ?_
  have e : (fun x => glueSum h x * u x) = fun _ => (0 : ℝ) :=
    funext fun x => by rw [hcor.isCurrentField.2 x, zero_mul]
  rw [e]
  exact hasSum_zero

/-- The data of a corrected flux observation: the flat data plus the correction, and `g = y / t`. -/
noncomputable def fluxData (t σ : ℝ) (a c : (Fin d → ℤ) → Vec d) (y : Contact d n → ℝ)
    (h : (Fin d → ℤ) → Terminal d n → ℝ) : CorrectedData d n where
  l z := cellFlatVolt (a z) + cellVolt y z
  k z := flatCurrent (c z) + σ • h z
  g x := y x / t

theorem cellFlatVolt_zero' : (cellFlatVolt (0 : Vec d) : Terminal d n → ℝ) = 0 := by
  funext x; simp [cellFlatVolt, vecDot]

theorem flatCurrent_zero' : (flatCurrent (0 : Vec d) : Terminal d n → ℝ) = 0 := by
  funext x; simp [flatCurrent, vecDot]

theorem vanishOff_fluxData {B : Finset (Fin d → ℤ)} {a c : (Fin d → ℤ) → Vec d}
    (hac : ∀ z ∉ B, a z = 0 ∧ c z = 0) {y : Contact d n → ℝ}
    {h : (Fin d → ℤ) → Terminal d n → ℝ} (hcor : IsCorrection (B : Set (Fin d → ℤ)) y h)
    (t σ : ℝ) : VanishOff B (fluxData t σ a c y h) where
  l z hz := by
    change cellFlatVolt (a z) + cellVolt y z = 0
    rw [(hac z hz).1, cellFlatVolt_zero', hcor.volt_eq_zero z (by simpa using hz), add_zero]
  k z hz := by
    change flatCurrent (c z) + σ • h z = 0
    rw [(hac z hz).2, flatCurrent_zero', hcor.current_eq_zero z (by simpa using hz), smul_zero,
      add_zero]
  g z hz a' := by
    have h1 : y (z, a') = 0 :=
      congrFun (hcor.volt_eq_zero z (by simpa using hz)) ⟨a'.1, true, a'.2⟩
    change y (z, a') / t = 0
    rw [h1, zero_div]

theorem isZeroTotal_fluxData {B : Finset (Fin d → ℤ)} (a c : (Fin d → ℤ) → Vec d)
    {y : Contact d n → ℝ} {h : (Fin d → ℤ) → Terminal d n → ℝ}
    (hcor : IsCorrection (B : Set (Fin d → ℤ)) y h) (t σ : ℝ) (z : Fin d → ℤ) :
    IsZeroTotal ((fluxData t σ a c y h).k z) := by
  have h1 : ∑ b, flatCurrent (n := n) (c z) b = 0 := WalkW10.sum_flatCurrent (c z)
  have h2 : ∑ b, h z b = 0 := hcor.isCurrentField.1 z
  change ∑ b, (flatCurrent (c z) b + σ * h z b) = 0
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2, mul_zero, add_zero]

/-- **(th:repr) for a unit test.** -/
theorem sum_term_fluxData {B : Finset (Fin d → ℤ)} {a c : (Fin d → ℤ) → Vec d}
    (hac : ∀ z ∉ B, a z = 0 ∧ c z = 0) {y : Contact d n → ℝ}
    {h : (Fin d → ℤ) → Terminal d n → ℝ} (hcor : IsCorrection (B : Set (Fin d → ℤ)) y h)
    (U t σ : ℝ) (A : (Fin d → ℤ) → CellMap d n) {m u φ : Contact d n → ℝ}
    (heq : ∀ x, glueSum (fun z => A z *ᵥ cellVolt u z) x = -(t⁻¹ * m x * φ x)) :
    ∑ z ∈ B, (fluxData t σ a c y h).term U A m u φ z = Observation.fluxValue U A a c u := by
  have h1 : Observation.fluxValue U A a c u = ∑ z ∈ B,
      ((A z *ᵥ cellVolt u z) ⬝ᵥ cellFlatVolt (a z) +
        (√U)⁻¹ * (flatCurrent (c z) ⬝ᵥ cellVolt u z)) := by
    refine tsum_eq_sum fun z hz => ?_
    rw [(hac z hz).1, (hac z hz).2, cellFlatVolt_zero', flatCurrent_zero', dotProduct_zero,
      zero_dotProduct, mul_zero, add_zero]
  have h2 : ∑ z ∈ B, (√U)⁻¹ * (σ * (h z ⬝ᵥ cellVolt u z)) = 0 := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, sum_current_dotProduct hcor, mul_zero, mul_zero]
  have h3 := sum_dotProduct_cellVolt A hcor heq
  have e : ∀ z, (fluxData t σ a c y h).term U A m u φ z =
      ((A z *ᵥ cellVolt u z) ⬝ᵥ cellFlatVolt (a z) +
          (√U)⁻¹ * (flatCurrent (c z) ⬝ᵥ cellVolt u z)) +
        (A z *ᵥ cellVolt u z) ⬝ᵥ cellVolt y z + (√U)⁻¹ * (σ * (h z ⬝ᵥ cellVolt u z)) +
        faceSum z fun x => m x * (y x / t) * φ x := by
    intro z
    simp only [CorrectedData.term, fluxData, dotProduct_add, add_dotProduct, smul_dotProduct,
      smul_eq_mul]
    ring
  have h4 : ∑ z ∈ B, (faceSum z fun x => -(t⁻¹ * m x * φ x) * y x) +
      ∑ z ∈ B, (faceSum z fun x => m x * (y x / t) * φ x) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [faceSum, faceSum, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun s _ => by ring
  rw [h1, Finset.sum_congr rfl fun z _ => e z, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, h2, h3, add_zero, add_assoc, h4, add_zero]

/-! ## Measurability -/

variable {S : Type} [MeasurableSpace S]

open Classical in
/-- The cost of measurable data that vanish off a measurable set of good samples. -/
theorem measurable_cost {E : WalkEnv d n S} (hE : W8.IsMeasurableEnv E) (U t : ℝ)
    {Y : Sample d S → CorrectedData d n}
    (hl : ∀ z a, Measurable fun x => (Y x).l z a) (hk : ∀ z a, Measurable fun x => (Y x).k z a)
    (hg : ∀ y, Measurable fun x => (Y x).g y) {good : Set (Sample d S)}
    (hgm : MeasurableSet good)
    (hgood : ∀ x ∈ good, ∀ z, IsNetwork (E.field x z) ∧ IsIrreducible (E.field x z) ∧
      IsZeroTotal ((Y x).k z))
    (hoff : ∀ x ∉ good, ∀ z, (Y x).l z = 0 ∧ (Y x).k z = 0) (z : Fin d → ℤ) :
    Measurable fun x => (Y x).cost E.rateBound U t (E.field x) (E.mass x) z := by
  have hsrc : ∀ y : Contact d n, Measurable fun x =>
      glueSum (fun z => (E.field x z)ᵀ *ᵥ (Y x).l z + (√U)⁻¹ • (Y x).k z) y +
        E.mass x y * (Y x).g y := by
    intro y
    refine Measurable.add ?_ ((hE.mass y).mul (hg y))
    simp only [W8.glueSum_eq]
    refine Finset.measurable_sum _ fun z _ => Finset.measurable_sum _ fun a _ => ?_
    refine Measurable.ite (.const _) ?_ measurable_const
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, transpose_apply]
    exact (Finset.measurable_sum _ fun b _ => (hE.field z b a).mul (hl z b)).add
      ((hk z a).const_mul _)
  have hadj : ∀ y, Measurable fun x =>
      (Y x).adjoint E.rateBound U t (E.field x) (E.mass x) y := by
    intro y
    refine Measurable.const_mul ?_ t
    exact (WalkMeasurable.proof (Fin d → ℤ) (Contact d n) (Sample d S)
      (fun x => fieldWalk E.rateBound (fun z => (E.field x z)ᵀ) (E.mass x) t)
      (hE.rate_transpose t) hE.mass measurable_const measurable_const).2.2.2 y
      (fun x l =>
        (glueSum (fun z => (E.field x z)ᵀ *ᵥ (Y x).l z + (√U)⁻¹ • (Y x).k z)
            (WalkPath.endpoint y l) + E.mass x (WalkPath.endpoint y l) *
              (Y x).g (WalkPath.endpoint y l)) / E.mass x (WalkPath.endpoint y l))
      fun _ => (hsrc _).div (hE.mass _)
  have hprice : Measurable fun x => unitPrice U (E.field x z) ((Y x).l z) ((Y x).k z) := by
    have e : (fun x => unitPrice U (E.field x z) ((Y x).l z) ((Y x).k z)) = fun x =>
        if x ∈ good then CubeQ1.priceForm (E.field x z) ((Y x).l z, (√U)⁻¹ • (Y x).k z)
          ((Y x).l z, (√U)⁻¹ • (Y x).k z) else 0 := by
      funext x
      split_ifs with h
      · obtain ⟨h1, h2, h3⟩ := hgood x h z
        exact CubeQ1.price_eq_priceForm h1 h2 _ (PriceN2.isZeroTotal_smul h3 _)
      · rw [(hoff x h z).1, (hoff x h z).2, unitPrice_zero_zero']
    rw [e]
    refine Measurable.ite hgm ?_ measurable_const
    exact CubeQ1.measurable_priceForm (fun a b => hE.field z a b) (hl z)
      (fun a => (hk z a).const_mul _) (hl z) fun a => (hk z a).const_mul _
  unfold CorrectedData.cost CorrectedData.price
  refine ((hE.cellE (v := fun x => (Y x).adjoint E.rateBound U t (E.field x) (E.mass x)) hadj
    z).add (Measurable.const_mul ?_ _)).add (hprice.add (Measurable.const_mul ?_ _))
  · exact Finset.measurable_sum _ fun s _ => (hE.mass _).mul ((hadj _).pow_const 2)
  · exact Finset.measurable_sum _ fun s _ => (hE.mass _).mul ((hg _).pow_const 2)

end HDHC.H9
