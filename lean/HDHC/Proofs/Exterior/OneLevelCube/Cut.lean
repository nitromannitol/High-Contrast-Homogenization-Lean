module

public import HDHC.Proofs.Exterior.OneLevelCube.Bands
public import HDHC.Proofs.Compact.CutCorrection.Totals
public import HDHC.Proofs.Compact.CutCorrection.Paths
public import HDHC.Proofs.Compact.FieldRegularity

/-!
# The two parts of the first cut, for `OneLevelCube.Stmt`

The first cut with the multiplier `θ` differs from the minimizing pair by the pair `ξ (v̂, H)`, `ξ =
ρ * θ - 1`, and by a second pair whose size on a cell is bounded by the two fields near the cell.
This file bounds the centered prices of both on one cell, in one sample.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.X4

open MeanPotential PotentialMoments PriceRules CutCorrection FieldRegularity

variable {d n : ℕ}

/-- The multiplier `ξ = ρ * θ - 1` of the first cut. -/
@[expose] noncomputable def cutXi (ρ θ : Vec d → ℝ) (y : Vec d) : ℝ := kernelMean ρ 1 θ y - 1

/-- The tensor part `σ ∇θ` of the first cut. -/
@[expose] noncomputable def cutB (ρ θ : Vec d → ℝ) (J : Vec d → Vec d) (y : Vec d) : Vec d :=
  skewPotential ρ 1 J y *ᵥ vecGrad θ y

/-- The transfer `τ` of the first cut. -/
@[expose] noncomputable def cutShift (ρ θ : Vec d → ℝ) (q : Vec d)
    (H : (Fin d → ℤ) → Terminal d n → ℝ) : (Fin d → ℤ) → Terminal d n → ℝ :=
  transferCurrent fun z w => ∫ y in closedCell d,
    vecDot (cellFlux ρ q (H z) z (intVec w + y)) (vecGrad θ (intVec w + y))

/-- The first part of the difference: `ξ (v - p · z - Φ(z))`. -/
@[expose] noncomputable def partAVolt (ρ θ : Vec d → ℝ) (p : Vec d) (v : Contact d n → ℝ)
    (z : Fin d → ℤ) (a : Terminal d n) : ℝ :=
  cutXi ρ θ (intVec z + a.point) *
    (cellVolt v z a - (vecDot p (intVec z) + potential p v (intVec z)))

/-- The first part of the difference: `ξ H`. -/
@[expose] noncomputable def partACurrent (ρ θ : Vec d → ℝ)
    (H : (Fin d → ℤ) → Terminal d n → ℝ) (z : Fin d → ℤ) (a : Terminal d n) : ℝ :=
  cutXi ρ θ (intVec z + a.point) * H z a

/-- The function of the voltage of the second part, on the cell `z`. -/
@[expose] noncomputable def partBFun (ρ θ : Vec d → ℝ) (p : Vec d) (Φ : Vec d → ℝ)
    (z : Fin d → ℤ) (y : Vec d) : ℝ :=
  cutXi ρ θ y * (-(vecDot p (y - intVec z)) + Φ (intVec z) - kernelMean ρ 1 Φ y)

/-- The second part of the difference, voltage. -/
@[expose] noncomputable def partBVolt (ρ θ : Vec d → ℝ) (p : Vec d) (v : Contact d n → ℝ)
    (z : Fin d → ℤ) (a : Terminal d n) : ℝ :=
  partBFun ρ θ p (potential p v) z (intVec z + a.point)

/-- The second part of the difference, current. -/
@[expose] noncomputable def partBCurrent (ρ θ : Vec d → ℝ) (q : Vec d)
    (H : (Fin d → ℤ) → Terminal d n → ℝ) (z : Fin d → ℤ) (a : Terminal d n) : ℝ :=
  -(cutXi ρ θ (intVec z + a.point) * flatCurrent q a) + cutShift ρ θ q H z a +
    faceFlux (cutB ρ θ (fluxField ρ q H)) z a +
    faceFlux (fun y => (1 - θ y) • kernelMean ρ 1 (fluxField ρ q H) y) z a

/-! ## The multiplier -/

/-- The data on the multiplier `θ` of the first cut. -/
structure IsCutMultiplier (θ : Vec d → ℝ) (M : ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ θ
  nonneg : ∀ y, 0 ≤ θ y
  le_one : ∀ y, θ y ≤ 1
  grad_le : ∀ y i, |vecGrad θ y i| ≤ M

variable {ρ θ : Vec d → ℝ} {M₁ : ℝ}

theorem one_eq_length (d : ℕ) : (1 : Mat d) = (1 : ℝ) • (1 : Mat d) := (one_smul _ _).symm

theorem posDef_one' : (1 : Mat d).PosDef := Matrix.PosDef.one

theorem kernelMean_one_const_sub (hρ : IsBump ρ) {g : Vec d → ℝ} (hg : Continuous g) {C : ℝ}
    (hg0 : ∀ y, 0 ≤ g y) (hgC : ∀ y, g y ≤ C) (y : Vec d) :
    0 ≤ kernelMean ρ 1 g y ∧ kernelMean ρ 1 g y ≤ C := by
  have hi := integrable_meanKernel_smul hρ (posDef_one' (d := d)) hg.locallyIntegrable y
  have hκ : Integrable (meanKernel ρ (1 : Mat d)) :=
    (contDiff_meanKernel hρ.contDiff _).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_meanKernel (hasCompactSupport_bump hρ) posDef_one')
  simp only [smul_eq_mul] at hi
  rw [kernelMean_eq_integral]
  simp only [smul_eq_mul]
  refine ⟨integral_nonneg fun t => mul_nonneg (meanKernel_nonneg hρ posDef_one' t) (hg0 _), ?_⟩
  refine (integral_mono hi (hκ.mul_const C) fun t =>
    mul_le_mul_of_nonneg_left (hgC _) (meanKernel_nonneg hρ posDef_one' t)).trans (le_of_eq ?_)
  rw [integral_mul_const, integral_meanKernel hρ posDef_one', one_mul]

theorem abs_cutXi_le (hρ : IsBump ρ) (hθ : IsCutMultiplier θ M₁) (y : Vec d) :
    |cutXi ρ θ y| ≤ 1 := by
  have h := kernelMean_one_const_sub hρ hθ.contDiff.continuous hθ.nonneg hθ.le_one y
  rw [cutXi, abs_le]
  constructor <;> linarith [h.1, h.2]

theorem contDiff_cutXi (hρ : IsBump ρ) (hθ : IsCutMultiplier θ M₁) :
    ContDiff ℝ ∞ (cutXi ρ θ) :=
  (contDiff_kernelMean hρ posDef_one' hθ.contDiff.continuous.locallyIntegrable).sub
    contDiff_const

theorem abs_kernelMean_one_le (hρ : IsBump ρ) {g : Vec d → ℝ} (hg : Continuous g) {C : ℝ}
    (h : ∀ y, |g y| ≤ C) (y : Vec d) : |kernelMean ρ 1 g y| ≤ C := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (h 0)
  have h1 := (kernelMean_one_const_sub hρ (g := fun y => g y + C)
    (hg.add continuous_const) (C := 2 * C) (fun y => by linarith [neg_le_of_abs_le (h y)])
    (fun y => by linarith [le_of_abs_le (h y)]) y)
  have h2 : kernelMean ρ 1 (fun y => g y + C) y = kernelMean ρ 1 g y + C := by
    have e : (fun y => g y + C) = fun y => g y - (fun _ => -C) y := by
      funext y
      ring
    rw [e, kernelMean_sub hρ posDef_one' hg.locallyIntegrable
      (continuous_const.locallyIntegrable)]
    have e2 : kernelMean ρ 1 (fun _ : Vec d => -C) y = -C := by
      rw [kernelMean_eq_integral]
      rw [integral_smul_const, integral_meanKernel hρ posDef_one', one_smul]
    rw [e2, sub_neg_eq_add]
  rw [h2] at h1
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2]

theorem abs_vecGrad_cutXi_le (hρ : IsBump ρ) (hθ : IsCutMultiplier θ M₁) (y : Vec d)
    (i : Fin d) : |vecGrad (cutXi ρ θ) y i| ≤ M₁ := by
  have hLip : LocallyLipschitz θ :=
    (hθ.contDiff.of_le (by exact_mod_cast le_top)).locallyLipschitz
  have e : vecGrad (cutXi ρ θ) y = kernelMean ρ 1 (vecGrad θ) y := by
    rw [← vecGrad_kernelMean hρ posDef_one' hLip]
    funext j
    simp only [vecGrad]
    have : cutXi ρ θ = fun y => kernelMean ρ 1 θ y - 1 := rfl
    rw [this, fderiv_sub_const]
  rw [e, kernelMean_apply hρ posDef_one' (locallyIntegrable_vecGrad hLip)]
  refine abs_kernelMean_one_le hρ ?_ (fun y => hθ.grad_le y i) y
  exact (continuous_apply i).comp (contDiff_vecGrad hθ.contDiff).continuous

theorem hasLipBound_cutXi (hρ : IsBump ρ) (hθ : IsCutMultiplier θ M₁) (hM : 0 ≤ M₁)
    (z : Fin d → ℤ) :
    HasLipBound (fun a : Terminal d n => cutXi ρ θ (intVec z + a.point)) (d * M₁) :=
  hasLipBound_of_deriv_le ((contDiff_cutXi hρ hθ).differentiable (by simp)) z hM
    fun y _ i => abs_vecGrad_cutXi_le hρ hθ y i

/-! ## The first part -/

theorem currentNormSq_nonneg' (r : Terminal d n → ℝ) : 0 ≤ currentNormSq r :=
  Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (contactArea_pos' d n).le

/-- What `LocalPrices.Stmt` gives for a product with a multiplier, on one cell. -/
@[expose] def IsProductBound (U H c : ℝ) (A : CellMap d n) : Prop :=
  ∀ (ξ v h : Terminal d n → ℝ) (s b : ℝ), (∀ a, |ξ a| ≤ s) → 0 ≤ b → HasLipBound ξ b →
    IsZeroTotal h → √(centeredPrice U A (ξ * v) (ξ * h)) ≤
      c * (s + H ^ c * √U * b) * √(unitPrice U A v h) + c * H ^ c * b * √(areaNormSq v)

theorem centeredPrice_partA_le (hρ : IsBump ρ) (hθ : IsCutMultiplier θ M₁) (hM : 0 ≤ M₁)
    {U H c : ℝ} {A : CellMap d n} (hP : IsProductBound U H c A) (hA : IsNetwork A)
    (hc : 0 ≤ c) (hH : 1 ≤ H) (hU : 1 ≤ U) (p : Vec d) (v : Contact d n → ℝ)
    (Hc : (Fin d → ℤ) → Terminal d n → ℝ) (z : Fin d → ℤ) (hz : IsZeroTotal (Hc z))
    (h0 : 0 ≤ unitPrice U A (cellVolt v z) (Hc z)) :
    centeredPrice U A (partAVolt ρ θ p v z) (partACurrent ρ θ Hc z) ≤
      2 * (c * (2 + d * M₁)) ^ 2 * H ^ (2 * c) * U *
        (unitPrice U A (cellVolt v z) (Hc z) + areaNormSq (fun a =>
          cellVolt v z a - (vecDot p (intVec z) + potential p v (intVec z)))) := by
  set k := vecDot p (intVec z) + potential p v (intVec z) with hk
  set w : Terminal d n → ℝ := fun a => cellVolt v z a - k with hw
  set ξ : Terminal d n → ℝ := fun a => cutXi ρ θ (intVec z + a.point) with hξ
  have hsU : 1 ≤ √U := Real.one_le_sqrt.2 hU
  have hsU2 : √U ^ 2 = U := Real.sq_sqrt (zero_le_one.trans hU)
  have hHc : 1 ≤ H ^ c := Real.one_le_rpow hH hc
  have hu : unitPrice U A w (Hc z) = unitPrice U A (cellVolt v z) (Hc z) := by
    have e : w = fun a => cellVolt v z a + -k := by
      funext a
      simp only [hw, sub_eq_add_neg]
    rw [unitPrice, unitPrice, e, PriceN2.price_add_const hA]
  have h1 := hP ξ w (Hc z) 1 (d * M₁) (fun a => abs_cutXi_le hρ hθ _) (by positivity)
    (hasLipBound_cutXi hρ hθ hM z) hz
  have e1 : partAVolt ρ θ p v z = ξ * w := rfl
  have e2 : partACurrent ρ θ Hc z = ξ * Hc z := rfl
  rw [e1, e2]
  rw [hu] at h1
  set P := unitPrice U A (cellVolt v z) (Hc z) with hPdef
  set N := areaNormSq w with hN
  have hN0 : 0 ≤ N := areaNormSq_nonneg w
  set K := c * (2 + d * M₁) * H ^ c * √U with hK
  have hK0 : 0 ≤ K := by positivity
  have hHU : 1 ≤ H ^ c * √U := one_le_mul_of_one_le_of_one_le hHc hsU
  have hdM : 0 ≤ (d : ℝ) * M₁ := by positivity
  have hb1 : c * (1 + H ^ c * √U * (d * M₁)) ≤ K := by
    have : 1 + H ^ c * √U * (d * M₁) ≤ (2 + d * M₁) * (H ^ c * √U) := by
      nlinarith
    refine (mul_le_mul_of_nonneg_left this hc).trans (le_of_eq ?_)
    rw [hK]
    ring
  have hb2 : c * H ^ c * (d * M₁) ≤ K := by
    have : (d : ℝ) * M₁ ≤ (2 + d * M₁) * √U := by
      nlinarith
    refine (mul_le_mul_of_nonneg_left this (mul_nonneg hc (zero_le_one.trans hHc))).trans
      (le_of_eq ?_)
    rw [hK]
    ring
  have h2 : √(centeredPrice U A (ξ * w) (ξ * Hc z)) ≤ K * (√P + √N) := by
    refine h1.trans ?_
    rw [mul_add K]
    exact add_le_add (mul_le_mul_of_nonneg_right hb1 (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right hb2 (Real.sqrt_nonneg _))
  have h3 := (Real.sqrt_le_left (mul_nonneg hK0 (add_nonneg (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)))).1 h2
  have h4 : (√P + √N) ^ 2 ≤ 2 * (P + N) := by
    have := add_sq_le (a := √P) (b := √N)
    rwa [Real.sq_sqrt h0, Real.sq_sqrt hN0] at this
  have h5 : (H ^ c) ^ 2 = H ^ (2 * c) := by
    rw [mul_comm, Real.rpow_mul (zero_le_one.trans hH), Real.rpow_two]
  refine h3.trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left h4 (sq_nonneg K)).trans (le_of_eq ?_)
  rw [hK, mul_pow, mul_pow, h5, hsU2]
  ring

/-! ## The second part -/

/-- The bounds on the two fields near the cell `z`: `F` almost everywhere and every `J_w`. -/
structure IsNearBound (ρ : Vec d → ℝ) (p q : Vec d) (v : Contact d n → ℝ)
    (H : (Fin d → ℤ) → Terminal d n → ℝ) (z : Fin d → ℤ) (m : ℝ) : Prop where
  nonneg : 0 ≤ m
  grad : ∀ w ∈ latticeBox 4 z,
    ∀ᵐ y : Vec d, y - intVec w ∈ closedCell d → ‖gradField p v y‖ ≤ m
  flux : ∀ w ∈ latticeBox 4 z, ∀ y, ‖cellFlux ρ q (H w) w y‖ ≤ m

theorem gradField_eq_vecGrad (p : Vec d) (v : Contact d n → ℝ) :
    gradField p v = vecGrad (potential p v) := rfl

/-- A point at distance at most `k + 1 / 2` from `z` lies in a cell of the box of radius `k`. -/
theorem exists_cell_of_abs_le {y : Vec d} {z : Fin d → ℤ} {k : ℕ}
    (h : ∀ i, |y i - z i| ≤ k + 1 / 2) : ∃ w ∈ latticeBox k z, y - intVec w ∈ closedCell d := by
  have h1 : ∀ i, ∃ w : ℤ, |w - z i| ≤ k ∧ |y i - w| ≤ 1 / 2 := by
    intro i
    have hf := Int.floor_le (y i + 1 / 2)
    have hf' := Int.lt_floor_add_one (y i + 1 / 2)
    have hi := abs_le.1 (h i)
    set f := ⌊y i + 1 / 2⌋ with hfdef
    by_cases h2 : f ≤ z i + k
    · refine ⟨f, ?_, abs_le.2 ⟨by linarith, by linarith⟩⟩
      have h3 : z i - k ≤ f := by
        rw [hfdef, Int.le_floor]
        push_cast
        linarith [hi.1]
      rw [abs_le]
      omega
    · have h3 : (z i : ℝ) + k + 1 ≤ f := by exact_mod_cast (by omega : z i + k + 1 ≤ f)
      refine ⟨z i + k, by simp, abs_le.2 ⟨?_, ?_⟩⟩
      · push_cast
        linarith
      · push_cast
        linarith [hi.2]
  choose w hw1 hw2 using h1
  exact ⟨w, mem_latticeBox.2 hw1, fun i => hw2 i⟩

/-- The number of cells of the box of radius two. -/
@[expose] noncomputable def boxTwo (d : ℕ) : ℝ := 5 ^ d

theorem card_latticeBox_two (z : Fin d → ℤ) : ((latticeBox 2 z).card : ℝ) = boxTwo d := by
  rw [card_latticeBox, boxTwo]
  norm_num

variable {p q : Vec d} {v : Contact d n → ℝ} {H : (Fin d → ℤ) → Terminal d n → ℝ}
  {z : Fin d → ℤ} {m : ℝ}

/-- `F` is bounded almost everywhere at distance at most `7 / 2` from the center `z`. -/
theorem ae_grad_le (h : IsNearBound ρ p q v H z m) :
    ∀ᵐ y : Vec d, (∀ i, |y i - z i| ≤ 7 / 2) → ‖vecGrad (potential p v) y‖ ≤ m := by
  have h1 : ∀ᵐ y : Vec d, ∀ w ∈ latticeBox 4 z, y - intVec w ∈ closedCell d →
      ‖gradField p v y‖ ≤ m := by
    exact (Filter.eventually_all_finset _).2 h.grad
  filter_upwards [h1] with y hy hyz
  obtain ⟨w, hw, hyw⟩ := exists_cell_of_abs_le (y := y) (z := z) (k := 3)
    fun i => (hyz i).trans (by norm_num)
  refine hy w ?_ hyw
  rw [mem_latticeBox] at hw ⊢
  intro i
  exact (hw i).trans (by norm_num)

/-- `J` is bounded at distance at most `5 / 2` from the center `z`. -/
theorem norm_fluxField_le (hρ : IsBump ρ) (h : IsNearBound ρ p q v H z m) {y : Vec d}
    (hy : ∀ i, |y i - z i| ≤ 5 / 2) : ‖fluxField ρ q H y‖ ≤ boxTwo d * m := by
  obtain ⟨w, hwz, hyw⟩ := exists_cell_of_abs_le (y := y) (z := z) (k := 2)
    fun i => (hy i).trans (by norm_num)
  replace hyw : ∀ i, |y i - w i| ≤ 1 / 2 := fun i => hyw i
  have e := (fluxField_eventuallyEq hρ q H w hyw).eq_of_nhds
  rw [e, ← card_latticeBox_two w, ← nsmul_eq_mul]
  refine norm_sum_le_of_le _ (fun u hu => ?_) |>.trans (le_of_eq (Finset.sum_const m))
  refine h.flux u ?_ y
  rw [mem_latticeBox] at hu hwz ⊢
  intro i
  have h1 := hu i
  have h2 := hwz i
  push_cast at h1 h2 ⊢
  calc |u i - z i| ≤ |u i - w i| + |w i - z i| := abs_sub_le _ _ _
    _ ≤ 4 := by omega

theorem abs_apply_sub_le_of_mem {y : Vec d} (hy : y - intVec z ∈ closedCell d) (i : Fin d) :
    |y i - z i| ≤ 1 / 2 := hy i

/-- `‖P F‖ ≤ m` near the cell. -/
theorem norm_mean_grad_le (hρ : IsBump ρ) (h : IsNearBound ρ p q v H z m) {y : Vec d}
    (hy : y - intVec z ∈ closedCell d) :
    ‖kernelMean ρ 1 (vecGrad (potential p v)) y‖ ≤ m := by
  refine (pi_norm_le_iff_of_nonneg h.nonneg).2 fun i => ?_
  have hLip := locallyLipschitz_potential p v
  have hF := locallyIntegrable_vecGrad hLip
  rw [kernelMean_apply hρ posDef_one' hF, Real.norm_eq_abs, kernelMean_eq_integral,
    ← Real.norm_eq_abs]
  have hκ : Integrable (meanKernel ρ (1 : Mat d)) :=
    (contDiff_meanKernel hρ.contDiff _).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_meanKernel (hasCompactSupport_bump hρ) posDef_one')
  refine (norm_integral_le_of_norm_le (hκ.mul_const m) ?_).trans (le_of_eq ?_)
  swap
  · rw [integral_mul_const, integral_meanKernel hρ posDef_one', one_mul]
  have hmp : MeasurePreserving (fun t : Vec d => y - t) volume volume :=
    Measure.measurePreserving_sub_left volume y
  filter_upwards [hmp.quasiMeasurePreserving.ae (ae_grad_le h)] with t ht
  rw [norm_smul, Real.norm_of_nonneg (meanKernel_nonneg hρ posDef_one' t)]
  by_cases h0 : meanKernel ρ (1 : Mat d) t = 0
  · simp [h0]
  refine mul_le_mul_of_nonneg_left ?_ (meanKernel_nonneg hρ posDef_one' t)
  have h1 : ‖t‖ ≤ 1 := by
    rw [one_eq_length d] at h0
    exact norm_le_of_meanKernel_ne_zero hρ one_pos h0
  refine (norm_le_pi_norm (vecGrad (potential p v) (y - t)) i).trans (ht fun j => ?_)
  have h2 := hy j
  have h3 := (norm_le_pi_norm t j).trans h1
  rw [Real.norm_eq_abs] at h3
  simp only [Pi.sub_apply, intVec] at h2 ⊢
  have h4 := abs_sub (y j - z j) (t j)
  rw [sub_right_comm] at h4
  linarith

/-- `|Φ(z) - P Φ(z)| ≤ d m`. -/
theorem abs_potential_sub_mean_le (hρ : IsBump ρ) (h : IsNearBound ρ p q v H z m) :
    |potential p v (intVec z) - kernelMean ρ 1 (potential p v) (intVec z)| ≤ d * m := by
  have hLip := locallyLipschitz_potential p v
  have h1 := enorm_sub_kernelMean_le hρ (posDef_one' (d := d)) hLip (intVec z)
  have hdm : (0 : ℝ) ≤ d * m := mul_nonneg d.cast_nonneg h.nonneg
  have h2 : ∀ᵐ t : Vec d, ∀ᵐ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 → meanKernel ρ (1 : Mat d) t ≠ 0 →
      ‖vecDot t (vecGrad (potential p v) (intVec z - s • t))‖ ≤ d * m := by
    have hae := ae_grad_le h
    obtain ⟨N, hN1, hN2, hN3⟩ := exists_measurable_superset_of_null (ae_iff.1 hae)
    have hm : MeasurableSet {w : ℝ × Vec d | intVec z - w.1 • w.2 ∈ N} :=
      hN2.preimage (measurable_const.sub (measurable_fst.smul measurable_snd))
    have h0 : ∀ᵐ s : ℝ, ∀ᵐ t : Vec d, s ≠ 0 → intVec z - s • t ∉ N := by
      refine Filter.Eventually.of_forall fun s => ?_
      by_cases hs : s = 0
      · exact Filter.Eventually.of_forall fun t hs' => absurd hs hs'
      have hq : Measure.QuasiMeasurePreserving (fun t : Vec d => intVec z - s • t) volume
          volume := by
        refine (Measure.measurePreserving_sub_left volume (intVec z)).quasiMeasurePreserving.comp
          ⟨measurable_const_smul s, ?_⟩
        rw [Measure.map_addHaar_smul volume hs]
        exact Measure.smul_absolutelyContinuous
      have hN0 : ∀ᵐ w : Vec d, w ∉ N := by
        rw [ae_iff]
        simpa using hN3
      filter_upwards [hq.ae hN0] with t ht _ using ht
    have h0' : ∀ᵐ t : Vec d, ∀ᵐ s : ℝ, s ≠ 0 → intVec z - s • t ∉ N := by
      have hms : MeasurableSet {w : ℝ × Vec d | w.1 ≠ 0 → intVec z - w.1 • w.2 ∉ N} := by
        have e : {w : ℝ × Vec d | w.1 ≠ 0 → intVec z - w.1 • w.2 ∉ N} =
            {w | w.1 = 0} ∪ {w | intVec z - w.1 • w.2 ∈ N}ᶜ := by
          ext w
          simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff]
          tauto
        rw [e]
        exact (measurable_fst (measurableSet_singleton 0)).union hm.compl
      exact (Measure.ae_ae_comm (p := fun s t => s ≠ 0 → intVec z - s • t ∉ N) hms).1 h0
    filter_upwards [h0'] with t ht
    filter_upwards [ht, Measure.ae_ne volume (0 : ℝ)] with s hs hs0 hsI hk
    have h3 : ‖t‖ ≤ 1 := by
      rw [one_eq_length d] at hk
      exact norm_le_of_meanKernel_ne_zero hρ one_pos hk
    have h4 : ‖vecGrad (potential p v) (intVec z - s • t)‖ ≤ m := by
      by_contra hcon
      refine hs hs0 (hN1 fun himp => hcon (himp fun j => ?_))
      have h5 := (norm_le_pi_norm t j).trans h3
      rw [Real.norm_eq_abs] at h5
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, intVec, sub_sub_cancel_left,
        abs_neg, abs_mul, abs_of_nonneg hsI.1]
      exact (mul_le_mul hsI.2 h5 (abs_nonneg _) zero_le_one).trans (by norm_num)
    have h6 := enorm_vecDot_le t (vecGrad (potential p v) (intVec z - s • t))
    rw [← ofReal_norm, ← ofReal_norm (vecGrad _ _), ← ENNReal.ofReal_mul (by positivity)] at h6
    refine ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h6).trans ?_
    exact mul_le_mul (mul_le_of_le_one_right d.cast_nonneg h3) h4 (norm_nonneg _)
      d.cast_nonneg
  have h7 : (∫⁻ t, ENNReal.ofReal (meanKernel ρ (1 : Mat d) t) * ∫⁻ s in Set.Icc (0 : ℝ) 1,
      ‖vecDot t (vecGrad (potential p v) (intVec z - s • t))‖ₑ) ≤ ENNReal.ofReal (d * m) := by
    have h8 : ∀ᵐ t : Vec d, ENNReal.ofReal (meanKernel ρ (1 : Mat d) t) *
        (∫⁻ s in Set.Icc (0 : ℝ) 1,
          ‖vecDot t (vecGrad (potential p v) (intVec z - s • t))‖ₑ) ≤
        ENNReal.ofReal (meanKernel ρ (1 : Mat d) t) * ENNReal.ofReal (d * m) := by
      filter_upwards [h2] with t ht
      by_cases h0 : meanKernel ρ (1 : Mat d) t = 0
      · simp [h0]
      refine mul_le_mul' le_rfl ?_
      have h9 : ∀ᵐ s ∂volume.restrict (Set.Icc (0 : ℝ) 1),
          ‖vecDot t (vecGrad (potential p v) (intVec z - s • t))‖ₑ ≤
            ENNReal.ofReal (d * m) := by
        rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards [ht] with s hs hsI
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hs hsI h0)
      exact (lintegral_mono_ae h9).trans (le_of_eq (by simp))
    refine (lintegral_mono_ae h8).trans (le_of_eq ?_)
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, one_eq_length d,
      lintegral_meanKernel_length hρ one_pos, one_mul]
  have h10 := h1.trans h7
  rw [← ofReal_norm] at h10
  exact (ENNReal.ofReal_le_ofReal_iff hdm).1 h10

/-- The constant of the voltage of the second part. -/
@[expose] noncomputable def voltConst (d : ℕ) (M₁ : ℝ) : ℝ := 2 * d * M₁ + 1

theorem abs_vecGrad_partBFun_le (hρ : IsBump ρ) (hθ : IsCutMultiplier θ M₁)
    (h : IsNearBound ρ p q v H z m) {y : Vec d} (hy : y - intVec z ∈ closedCell d)
    (i : Fin d) :
    |vecGrad (partBFun ρ θ p (potential p v) z) y i| ≤ voltConst d M₁ * (‖p‖ + m) := by
  have hLip := locallyLipschitz_potential p v
  have hPsm : ContDiff ℝ ∞ (kernelMean ρ 1 (potential p v)) :=
    contDiff_kernelMean hρ posDef_one' hLip.continuous.locallyIntegrable
  have hd0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have hm0 := h.nonneg
  set P := kernelMean ρ 1 (potential p v) with hPdef
  set g : Vec d → ℝ := fun y => -(vecDot p (y - intVec z)) + potential p v (intVec z) - P y
    with hg
  -- the linear function
  set ℓ : Vec d →L[ℝ] ℝ := ∑ j, p j • ContinuousLinearMap.proj (R := ℝ) j with hℓ
  have hℓv : ∀ u : Vec d, ℓ u = vecDot p u := fun u => by
    simp only [hℓ, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, vecDot]
  have hgd : HasFDerivAt g (-ℓ - fderiv ℝ P y) y := by
    have h1 : HasFDerivAt (fun y => vecDot p (y - intVec z)) ℓ y := by
      have e : (fun y => vecDot p (y - intVec z)) = fun y => ℓ y - ℓ (intVec z) := by
        funext y
        rw [← map_sub, hℓv]
      rw [e]
      exact ℓ.hasFDerivAt.sub_const _
    exact ((h1.neg.add_const (potential p v (intVec z))).sub
      (hPsm.differentiable (by simp) y).hasFDerivAt)
  have hℓi : ℓ (Pi.single i 1) = p i := by
    rw [hℓv]
    simp only [vecDot, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have hPi : fderiv ℝ P y (Pi.single i 1) =
      kernelMean ρ 1 (vecGrad (potential p v)) y i := by
    rw [← vecGrad_kernelMean hρ posDef_one' hLip]
    rfl
  have hPF : ∀ u : Vec d, u - intVec z ∈ closedCell d → ∀ j, |vecGrad P u j| ≤ m := by
    intro u hu j
    rw [hPdef, vecGrad_kernelMean hρ posDef_one' hLip]
    have := (norm_le_pi_norm (kernelMean ρ 1 (vecGrad (potential p v)) u) j).trans
      (norm_mean_grad_le hρ h hu)
    rwa [Real.norm_eq_abs] at this
  have hdg : |vecGrad g y i| ≤ ‖p‖ + m := by
    have e : vecGrad g y i = -(p i) - kernelMean ρ 1 (vecGrad (potential p v)) y i := by
      simp only [vecGrad]
      rw [hgd.fderiv]
      simp only [_root_.sub_apply, _root_.neg_apply, hℓi]
      rw [hPi]
    rw [e]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_neg, ← Real.norm_eq_abs]
      exact norm_le_pi_norm p i
    · rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm (kernelMean ρ 1 (vecGrad (potential p v)) y) i).trans
        (norm_mean_grad_le hρ h hy)
  have hgv : |g y| ≤ 2 * d * (‖p‖ + m) := by
    have h1 : |vecDot p (y - intVec z)| ≤ d * ‖p‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h2 : ∀ j ∈ Finset.univ, |p j * (y - intVec z) j| ≤ ‖p‖ := fun j _ => by
        rw [abs_mul]
        have h3 : |p j| ≤ ‖p‖ := by
          rw [← Real.norm_eq_abs]
          exact norm_le_pi_norm p j
        have h4 : |(y - intVec z) j| ≤ 1 := (hy j).trans (by norm_num)
        exact (mul_le_mul h3 h4 (abs_nonneg _) (norm_nonneg _)).trans (le_of_eq (mul_one _))
      refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h5 := abs_potential_sub_mean_le hρ h
    have h6 : |P (intVec z) - P y| ≤ d * m := by
      have h7 := hasLipBound_of_deriv_le (n := n) (hPsm.differentiable (by simp)) z h.nonneg hPF
      have hc : ∀ u ∈ cellAt (intVec z), ‖fderiv ℝ P u‖ ≤ d * m := by
        intro u hu
        refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hd0 hm0) fun w => ?_
        have e : fderiv ℝ P u w = ∑ j, w j * vecGrad P u j := by
          conv_lhs => rw [pi_eq_sum_univ' w]
          simp only [map_sum, map_smul, smul_eq_mul, vecGrad]
        rw [e]
        refine (norm_sum_le _ _).trans ?_
        have h8 : ∀ j ∈ Finset.univ, ‖w j * vecGrad P u j‖ ≤ ‖w‖ * m := by
          intro j _
          rw [norm_mul]
          exact mul_le_mul (norm_le_pi_norm w j) (hPF u (mem_cell_iff_cellAt.2 hu) j)
            (norm_nonneg _) (norm_nonneg _)
        refine (Finset.sum_le_sum h8).trans (le_of_eq ?_)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      have hcen : intVec z ∈ cellAt (intVec z) := by
        refine mem_cell_iff_cellAt.1 ?_
        rw [sub_self]
        intro j
        norm_num
      have h9 := (convex_cellAt (intVec z)).norm_image_sub_le_of_norm_fderiv_le
        (fun u _ => hPsm.differentiable (by simp) u) hc (mem_cell_iff_cellAt.1 hy) hcen
      rw [Real.norm_eq_abs] at h9
      have h10 : ‖intVec z - y‖ ≤ 1 := by
        refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
        rw [Real.norm_eq_abs, Pi.sub_apply, abs_sub_comm]
        exact (hy j).trans (by norm_num)
      exact h9.trans (mul_le_of_le_one_right (mul_nonneg hd0 hm0) h10)
    have e : g y = -(vecDot p (y - intVec z)) +
        (potential p v (intVec z) - P (intVec z)) + (P (intVec z) - P y) := by
      simp only [hg]
      ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_neg]
    have h11 : 0 ≤ (d : ℝ) * ‖p‖ := mul_nonneg hd0 (norm_nonneg _)
    linarith
  have hξd : DifferentiableAt ℝ (cutXi ρ θ) y :=
    (contDiff_cutXi hρ hθ).differentiable (by simp) y
  have e : vecGrad (partBFun ρ θ p (potential p v) z) y i =
      cutXi ρ θ y * vecGrad g y i + g y * vecGrad (cutXi ρ θ) y i := by
    have e0 : partBFun ρ θ p (potential p v) z = fun y => cutXi ρ θ y * g y := rfl
    simp only [vecGrad, e0]
    rw [fderiv_fun_mul hξd hgd.differentiableAt]
    simp only [_root_.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have t1 := mul_le_mul (abs_cutXi_le hρ hθ y) hdg (abs_nonneg _) zero_le_one
  have t2 := mul_le_mul hgv (abs_vecGrad_cutXi_le hρ hθ y i) (abs_nonneg _)
    (mul_nonneg (mul_nonneg zero_le_two hd0) (add_nonneg (norm_nonneg p) hm0))
  refine (add_le_add t1 t2).trans (le_of_eq ?_)
  rw [voltConst]
  ring

/-- The constant of the current of the second part. -/
@[expose] noncomputable def currentConst (d : ℕ) (M₁ : ℝ) : ℝ :=
  1 + boxTwo d + 2 * d ^ 2 * boxTwo d * M₁ + d * boxTwo d ^ 2 * M₁

theorem abs_cutShift_le (hρ : IsBump ρ) (hθ : IsCutMultiplier θ M₁)
    (h : IsNearBound ρ p q v H z m) (a : Terminal d n) :
    |cutShift ρ θ q H z a| ≤ contactArea d n * (d * boxTwo d ^ 2 * M₁ * m) := by
  set g := (glue z a).1 with hg
  have hgz : ∀ i, |g i - z i| ≤ 1 := by
    intro i
    simp only [hg, glue]
    split_ifs with hpos
    · simp
    · rw [Pi.sub_apply, Pi.single_apply]
      split_ifs <;> simp
  set τ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ := fun u w => ∫ y in closedCell d,
    vecDot (cellFlux ρ q (H u) u (intVec w + y)) (vecGrad θ (intVec w + y)) with hτ
  -- the support of the transfers
  have hτ0 : ∀ u w, w ∉ latticeBox 2 u → τ u w = 0 := by
    intro u w hw
    rw [mem_latticeBox, not_forall] at hw
    obtain ⟨i, hi⟩ := hw
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    have h0 : cellFlux ρ q (H u) u (intVec w + y) = 0 := by
      by_contra hne
      have h1 := abs_sub_le_of_cellFlux_ne_zero hρ hne i
      have h2 := hy i
      simp only [Pi.add_apply, intVec] at h1
      have h3 : |((w i : ℝ) - u i)| ≤ 2 := by
        have h4 := abs_sub ((w i : ℝ) + y i - u i) (y i)
        have e : (w i : ℝ) + y i - u i - y i = w i - u i := by ring
        rw [e] at h4
        linarith
      exact hi (by exact_mod_cast h3)
    simp only [h0, vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  have hcross : ∀ u w, u ∉ latticeBox 2 g → pathCrossing u w g a.dir * τ u w = 0 := by
    intro u w hu
    by_cases hw : w ∈ latticeBox 2 u
    swap
    · rw [hτ0 u w hw, mul_zero]
    by_cases hc : pathCrossing u w g a.dir = 0
    · rw [hc, zero_mul]
    refine absurd ?_ hu
    rw [mem_latticeBox] at hw ⊢
    intro i
    rw [abs_sub_comm]
    exact (abs_sub_le_of_crossing hc i).trans (hw i)
  have hsum : ∑' u, ∑' w, pathCrossing u w g a.dir * τ u w =
      ∑ u ∈ latticeBox 2 g, ∑ w ∈ latticeBox 2 u, pathCrossing u w g a.dir * τ u w := by
    rw [tsum_eq_sum (s := latticeBox 2 g) fun u hu => by
      simp only [hcross u _ hu, tsum_zero]]
    exact Finset.sum_congr rfl fun u _ =>
      tsum_eq_sum (s := latticeBox 2 u) fun w hw => by rw [hτ0 u w hw, mul_zero]
  have hτb : ∀ u ∈ latticeBox 2 g, ∀ w, |τ u w| ≤ d * m * M₁ := by
    intro u hu w
    have hu4 : u ∈ latticeBox 4 z := by
      rw [mem_latticeBox] at hu ⊢
      intro i
      have h1 := hu i
      have h2 := hgz i
      have h3 := abs_sub_le (u i) (g i) (z i)
      push_cast at h1 ⊢
      omega
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := closedCell d)
      (f := fun y => vecDot (cellFlux ρ q (H u) u (intVec w + y)) (vecGrad θ (intVec w + y)))
      (C := d * m * M₁) (by rw [volume_closedCell]; exact ENNReal.one_lt_top) fun y _ => by
        refine (norm_sum_le _ _).trans ?_
        have h2 : ∀ i ∈ Finset.univ, ‖cellFlux ρ q (H u) u (intVec w + y) i *
            vecGrad θ (intVec w + y) i‖ ≤ m * M₁ := fun i _ => by
          rw [norm_mul]
          exact mul_le_mul ((norm_le_pi_norm (cellFlux ρ q (H u) u (intVec w + y)) i).trans
            (h.flux u hu4 _)) (hθ.grad_le _ i) (norm_nonneg _) h.nonneg
        refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    rwa [Real.norm_eq_abs, measureReal_def, volume_closedCell, ENNReal.toReal_one,
      mul_one] at h1
  have htot : |∑' u, ∑' w, pathCrossing u w g a.dir * τ u w| ≤
      d * boxTwo d ^ 2 * M₁ * m := by
    rw [hsum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ u ∈ latticeBox 2 g, |∑ w ∈ latticeBox 2 u, pathCrossing u w g a.dir * τ u w| ≤
        boxTwo d * (d * m * M₁) := by
      intro u hu
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h2 : ∀ w ∈ latticeBox 2 u, |pathCrossing u w g a.dir * τ u w| ≤ d * m * M₁ := by
        intro w _
        rw [abs_mul]
        have h3 : |pathCrossing u w g a.dir| ≤ 1 := by
          unfold pathCrossing
          split_ifs <;> simp
        exact (mul_le_mul h3 (hτb u hu w) (abs_nonneg _) zero_le_one).trans
          (le_of_eq (one_mul _))
      refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul, card_latticeBox_two]
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, card_latticeBox_two]
    ring
  have e : cutShift ρ θ q H z a = -(a.sign * contactArea d n *
      ∑' u, ∑' w, pathCrossing u w g a.dir * τ u w) := rfl
  have hs : |a.sign| = 1 := by
    unfold Terminal.sign
    split_ifs <;> simp
  rw [e, abs_neg, abs_mul, abs_mul, hs, one_mul, abs_of_pos (contactArea_pos' d n)]
  exact mul_le_mul_of_nonneg_left htot (contactArea_pos' d n).le

theorem abs_partBCurrent_le (hρ : IsBump ρ) (hθ : IsCutMultiplier θ M₁) (hM : 0 ≤ M₁)
    (h : IsNearBound ρ p q v H z m) (a : Terminal d n) :
    |partBCurrent ρ θ q H z a| ≤ contactArea d n * (currentConst d M₁ * (‖q‖ + m)) := by
  have hA := contactArea_pos' d n
  have hm0 := h.nonneg
  have hK : (0 : ℝ) ≤ boxTwo d := by unfold boxTwo; positivity
  have hd0 : (0 : ℝ) ≤ d := d.cast_nonneg
  set J := fluxField ρ q H with hJ
  have hJc : Continuous J := (FieldFlux.contDiff_fluxField hρ q H).continuous
  have t1 : |-(cutXi ρ θ (intVec z + a.point) * flatCurrent q a)| ≤ contactArea d n * ‖q‖ := by
    rw [abs_neg, abs_mul, flatCurrent, abs_mul, abs_of_pos hA]
    refine (mul_le_mul (abs_cutXi_le hρ hθ _) (mul_le_mul_of_nonneg_left
      (abs_vecDot_normal_le q a) hA.le) (mul_nonneg hA.le (abs_nonneg _)) zero_le_one).trans
      (le_of_eq (one_mul _))
  have t2 := abs_cutShift_le hρ hθ h a
  have t3 : |faceFlux (cutB ρ θ J) z a| ≤
      contactArea d n * (2 * d ^ 2 * boxTwo d * M₁ * m) := by
    refine abs_faceFlux_le z a fun y hy => ?_
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have hσ : ∀ j, |skewPotential ρ 1 J y i j| ≤ 2 * (boxTwo d * m) := by
      intro j
      have e : skewPotential ρ 1 J y i j = ∫ u, meanKernel ρ (1 : Mat d) u *
          ∫ t in (0 : ℝ)..1, (u j * J (y - t • u) i - u i * J (y - t • u) j) := rfl
      have hκ : Integrable (meanKernel ρ (1 : Mat d)) :=
        (contDiff_meanKernel hρ.contDiff _).continuous.integrable_of_hasCompactSupport
          (hasCompactSupport_meanKernel (hasCompactSupport_bump hρ) posDef_one')
      rw [e, ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (hκ.mul_const (2 * (boxTwo d * m)))
        (Filter.Eventually.of_forall fun u => ?_)).trans (le_of_eq ?_)
      swap
      · rw [integral_mul_const, integral_meanKernel hρ posDef_one', one_mul]
      rw [norm_mul, Real.norm_of_nonneg (meanKernel_nonneg hρ posDef_one' u)]
      by_cases h0 : meanKernel ρ (1 : Mat d) u = 0
      · simp [h0]
      refine mul_le_mul_of_nonneg_left ?_ (meanKernel_nonneg hρ posDef_one' u)
      have hu : ‖u‖ ≤ 1 := by
        rw [one_eq_length d] at h0
        exact norm_le_of_meanKernel_ne_zero hρ one_pos h0
      have h1 : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
          ‖u j * J (y - t • u) i - u i * J (y - t • u) j‖ ≤ 2 * (boxTwo d * m) := by
        intro t ht
        rw [Set.uIoc_of_le zero_le_one] at ht
        have hJt : ‖J (y - t • u)‖ ≤ boxTwo d * m := by
          refine norm_fluxField_le hρ h fun k => ?_
          have h2 := hy k
          have h3 := (norm_le_pi_norm u k).trans hu
          rw [Real.norm_eq_abs] at h3
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, intVec] at h2 ⊢
          have h4 := abs_sub (y k - z k) (t * u k)
          rw [sub_right_comm] at h4
          have h5 : |t * u k| ≤ 1 := by
            rw [abs_mul, abs_of_pos ht.1]
            exact (mul_le_mul ht.2 h3 (abs_nonneg _) zero_le_one).trans (by norm_num)
          linarith
        have h6 : ∀ k l : Fin d, ‖u k * J (y - t • u) l‖ ≤ boxTwo d * m := fun k l => by
          rw [norm_mul]
          exact (mul_le_mul ((norm_le_pi_norm u k).trans hu)
            ((norm_le_pi_norm (J (y - t • u)) l).trans hJt) (norm_nonneg _)
            zero_le_one).trans (le_of_eq (one_mul _))
        refine (norm_sub_le _ _).trans ?_
        rw [two_mul]
        exact add_le_add (h6 j i) (h6 i j)
      refine (intervalIntegral.norm_integral_le_of_norm_le_const h1).trans (le_of_eq ?_)
      simp
    rw [Real.norm_eq_abs, cutB, mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h7 : ∀ j ∈ Finset.univ, |skewPotential ρ 1 J y i j * vecGrad θ y j| ≤
        2 * (boxTwo d * m) * M₁ := fun j _ => by
      rw [abs_mul]
      exact mul_le_mul (hσ j) (hθ.grad_le y j) (abs_nonneg _) (by positivity)
    refine (Finset.sum_le_sum h7).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h8 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero d
    have h9 : 0 ≤ 2 * (boxTwo d * m) * M₁ := by positivity
    refine (mul_le_mul_of_nonneg_right h8 h9).trans (le_of_eq ?_)
    ring
  have t4 : |faceFlux (fun y => (1 - θ y) • kernelMean ρ 1 J y) z a| ≤
      contactArea d n * (boxTwo d * m) := by
    refine abs_faceFlux_le z a fun y hy => ?_
    have h1 : |1 - θ y| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hθ.nonneg y, hθ.le_one y]
    have h2 : ‖kernelMean ρ 1 J y‖ ≤ boxTwo d * m := by
      have hκ : Integrable (meanKernel ρ (1 : Mat d)) :=
        (contDiff_meanKernel hρ.contDiff _).continuous.integrable_of_hasCompactSupport
          (hasCompactSupport_meanKernel (hasCompactSupport_bump hρ) posDef_one')
      rw [kernelMean_eq_integral]
      refine (norm_integral_le_of_norm_le (hκ.mul_const (boxTwo d * m))
        (Filter.Eventually.of_forall fun u => ?_)).trans (le_of_eq ?_)
      swap
      · rw [integral_mul_const, integral_meanKernel hρ posDef_one', one_mul]
      rw [norm_smul, Real.norm_of_nonneg (meanKernel_nonneg hρ posDef_one' u)]
      by_cases h0 : meanKernel ρ (1 : Mat d) u = 0
      · simp [h0]
      refine mul_le_mul_of_nonneg_left ?_ (meanKernel_nonneg hρ posDef_one' u)
      have hu : ‖u‖ ≤ 1 := by
        rw [one_eq_length d] at h0
        exact norm_le_of_meanKernel_ne_zero hρ one_pos h0
      refine norm_fluxField_le hρ h fun k => ?_
      have h3 := hy k
      have h4 := (norm_le_pi_norm u k).trans hu
      rw [Real.norm_eq_abs] at h4
      simp only [Pi.sub_apply, intVec] at h3 ⊢
      have h5 := abs_sub (y k - z k) (u k)
      rw [sub_right_comm] at h5
      linarith
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
  have htot : |partBCurrent ρ θ q H z a| ≤
      contactArea d n * ‖q‖ + contactArea d n * (d * boxTwo d ^ 2 * M₁ * m) +
        contactArea d n * (2 * d ^ 2 * boxTwo d * M₁ * m) +
        contactArea d n * (boxTwo d * m) := by
    unfold partBCurrent
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3)) t4)
  refine htot.trans ?_
  have e1 : 1 ≤ currentConst d M₁ := by
    unfold currentConst
    have h1 : 0 ≤ 2 * (d : ℝ) ^ 2 * boxTwo d * M₁ := by positivity
    have h2 : 0 ≤ (d : ℝ) * boxTwo d ^ 2 * M₁ := by positivity
    linarith
  have e2 : d * boxTwo d ^ 2 * M₁ + 2 * d ^ 2 * boxTwo d * M₁ + boxTwo d ≤
      currentConst d M₁ := by
    unfold currentConst
    linarith
  have h3 := mul_le_mul_of_nonneg_right e1 (norm_nonneg q)
  have h4 := mul_le_mul_of_nonneg_right e2 hm0
  have h5 : ‖q‖ + d * boxTwo d ^ 2 * M₁ * m + 2 * d ^ 2 * boxTwo d * M₁ * m + boxTwo d * m ≤
      currentConst d M₁ * (‖q‖ + m) := by
    linear_combination h3 + h4
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h5 hA.le)
  ring

/-- The constant of the price of the second part. -/
@[expose] noncomputable def partBConst (d : ℕ) (M₁ : ℝ) : ℝ :=
  3 * (d ^ 2 * voltConst d M₁ ^ 2 + 2 * d * currentConst d M₁ ^ 2)

theorem norm_sq_le_vecNormSq (u : Vec d) : ‖u‖ ^ 2 ≤ vecNormSq u := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (b := √(vecNormSq u)) ?_ 2).trans
    (le_of_eq (Real.sq_sqrt (vecNormSq_nonneg u)))
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  refine Real.abs_le_sqrt ?_
  rw [vecNormSq, vecDot, sq]
  exact Finset.single_le_sum (f := fun j => u j * u j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

theorem centeredPrice_partB_le (hρ : IsBump ρ) (hθ : IsCutMultiplier θ M₁) (hM : 0 ≤ M₁)
    {U Hw c : ℝ} {A : CellMap d n} (hP : IsPriceBound U Hw c A) (hc : 0 ≤ c) (hH : 1 ≤ Hw)
    (h : IsNearBound ρ p q v H z m) :
    centeredPrice U A (partBVolt ρ θ p v z) (partBCurrent ρ θ q H z) ≤
      c * Hw ^ c * (partBConst d M₁ * (vecNormSq p + vecNormSq q + m ^ 2)) := by
  have hm0 := h.nonneg
  have hd0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have hLip := locallyLipschitz_potential p v
  have hgd : Differentiable ℝ (partBFun ρ θ p (potential p v) z) := by
    have h1 : Differentiable ℝ (kernelMean ρ 1 (potential p v)) :=
      (contDiff_kernelMean hρ posDef_one' hLip.continuous.locallyIntegrable).differentiable
        (by simp)
    have h2 : Differentiable ℝ (cutXi ρ θ) := (contDiff_cutXi hρ hθ).differentiable (by simp)
    have h3 : Differentiable ℝ fun y : Vec d => vecDot p (y - intVec z) := by
      unfold vecDot
      simp only [Pi.sub_apply]
      fun_prop
    exact h2.mul ((h3.neg.add_const _).sub h1)
  have hV : 0 ≤ voltConst d M₁ := by unfold voltConst; positivity
  have hC : 0 ≤ currentConst d M₁ := by
    unfold currentConst boxTwo
    positivity
  set Bv := voltConst d M₁ * (‖p‖ + m) with hBv
  set Bc := currentConst d M₁ * (‖q‖ + m) with hBc
  have hBv0 : 0 ≤ Bv := mul_nonneg hV (add_nonneg (norm_nonneg _) hm0)
  have h1 := hP (partBVolt ρ θ p v z) (partBCurrent ρ θ q H z) (d * Bv)
    (mul_nonneg hd0 hBv0)
    (hasLipBound_of_deriv_le hgd z hBv0 fun y hy i =>
      abs_vecGrad_partBFun_le hρ hθ h hy i)
  refine h1.trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg hc (Real.rpow_nonneg (zero_le_one.trans hH) _)))
  have h2 := currentNormSq_le (abs_partBCurrent_le hρ hθ hM h)
  refine (add_le_add le_rfl h2).trans ?_
  have hp := norm_sq_le_vecNormSq p
  have hq := norm_sq_le_vecNormSq q
  have e1 : (‖p‖ + m) ^ 2 ≤ 3 * (vecNormSq p + vecNormSq q + m ^ 2) := by
    nlinarith [sq_nonneg (‖p‖ - m), vecNormSq_nonneg p, vecNormSq_nonneg q, sq_nonneg m]
  have e2 : (‖q‖ + m) ^ 2 ≤ 3 * (vecNormSq p + vecNormSq q + m ^ 2) := by
    nlinarith [sq_nonneg (‖q‖ - m), vecNormSq_nonneg p, vecNormSq_nonneg q, sq_nonneg m]
  have f1 := mul_le_mul_of_nonneg_left e1
    (show 0 ≤ (d : ℝ) ^ 2 * voltConst d M₁ ^ 2 by positivity)
  have f2 := mul_le_mul_of_nonneg_left e2
    (show 0 ≤ 2 * (d : ℝ) * currentConst d M₁ ^ 2 by positivity)
  rw [hBv, partBConst]
  linear_combination f1 + f2

end HDHC.X4
