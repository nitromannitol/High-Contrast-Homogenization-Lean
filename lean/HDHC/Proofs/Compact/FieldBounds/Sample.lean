module

public import HDHC.Defs.Network.Facts
public import HDHC.Defs.Walk.Companion
public import HDHC.Proofs.Compact.KernelDerivative
public import HDHC.Proofs.Compact.FieldIdentities.Potential
public import HDHC.Proofs.Compact.FieldRegularity.Flux
public import HDHC.Proofs.Walk.InterpolationBounds
public import HDHC.Proofs.Walk.AreaOscillation
public import HDHC.Proofs.Walk.UnitPriceBounds
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.MeasureTheory.Function.EssSup

/-!
# The two continuous fields: bounds on one sample

Used for node C4, part 3. For one network field and any two voltages, the essential supremum of `F`
on a cell, the oscillation of `φ` and the derivatives of `J_z` are bounded by the energies of the
cells near `C_z` and the load. Nothing is random here.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.PairBounds

open FieldInterp FieldFlux PairFields

variable {d n : ℕ}

/-! ## Currents against Lipschitz functions -/

theorem sum_mulVec_eq_zero {A : CellMap d n} (hA : IsNetwork A) (v : Terminal d n → ℝ) :
    ∑ a, (A *ᵥ v) a = 0 := by
  simp only [mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [← Finset.sum_mul, hA.col_sum, zero_mul]

/-- The duality of the unit price, for the current of one voltage against a Lipschitz function. -/
theorem sq_current_le {c₁ c : ℝ} (hc : 0 ≤ c)
    (hQ : ∀ (n : ℕ) (U H : ℝ), 1 ≤ U → 1 ≤ H → ∀ A : CellMap d n, IsRegularCellMap U c₁ H A →
      (∀ v h v' h' : Terminal d n → ℝ, IsZeroTotal h → IsZeroTotal h' →
        |pairPairing v h v' h'| / √U ≤ √(unitPrice U A v h * unitPrice U A v' h')) ∧
      (∀ v, unitPrice U A v (√U • A *ᵥ v) = 2 * energy A v) ∧
      (∀ v h : Terminal d n → ℝ, IsZeroTotal h → energy A v ≤ unitPrice U A v h) ∧
      ∀ (ℓ h : Terminal d n → ℝ) (b : ℝ), 0 ≤ b → HasLipBound ℓ b → IsZeroTotal h →
        unitPrice U A ℓ h ≤ c * H ^ c * (b ^ 2 + currentNormSq h))
    {U H L : ℝ} (hU : 1 ≤ U) (hH : 1 ≤ H) {A : CellMap d n}
    (hA : IsRegularCellMap U c₁ H A) (hL : 0 ≤ L)
    {ξ : Terminal d n → ℝ} (hξ : HasLipBound ξ L) (v : Terminal d n → ℝ) :
    (∑ a, (√U • (A *ᵥ v)) a * ξ a) ^ 2 ≤ 2 * c * H ^ c * U * L ^ 2 * energy A v := by
  obtain ⟨h1, h2, h3, h4⟩ := hQ n U H hU hH A hA
  have hU0 : (0 : ℝ) < U := by linarith
  have hsU : 0 < √U := Real.sqrt_pos.2 hU0
  have hE : 0 ≤ energy A v := hA.isNetwork.energy_nonneg v
  have hz : IsZeroTotal (√U • (A *ᵥ v)) := by
    simp only [IsZeroTotal, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      sum_mulVec_eq_zero hA.isNetwork, mul_zero]
  have h0 : IsZeroTotal (0 : Terminal d n → ℝ) := by simp [IsZeroTotal]
  have hQ0 : unitPrice U A ξ 0 ≤ c * H ^ c * L ^ 2 := by
    have h := h4 ξ 0 L hL hξ h0
    have e : currentNormSq (0 : Terminal d n → ℝ) = 0 := by simp [currentNormSq]
    rwa [e, add_zero] at h
  have hd := h1 v _ ξ 0 hz h0
  have e : pairPairing v (√U • (A *ᵥ v)) ξ 0 = ∑ a, (√U • (A *ᵥ v)) a * ξ a := by
    rw [pairPairing, dotProduct_zero, zero_add]
    rfl
  rw [e, h2 v, div_le_iff₀ hsU] at hd
  set S := ∑ a, (√U • (A *ᵥ v)) a * ξ a
  have hM : 0 ≤ c * H ^ c * L ^ 2 := by
    have := Real.rpow_nonneg (zero_le_one.trans hH) c
    positivity
  have hd' : |S| ≤ √(2 * energy A v * (c * H ^ c * L ^ 2)) * √U :=
    hd.trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hQ0 (by positivity))) hsU.le)
  have := pow_le_pow_left₀ (abs_nonneg S) hd' 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hU0.le] at this
  linarith

/-- The same for the current `√U (𝖠 v₁ - 𝖠^T v₂)` of a pair. -/
theorem sq_pair_current_le {c₁ c : ℝ} (hc : 0 ≤ c)
    (hQ : ∀ (n : ℕ) (U H : ℝ), 1 ≤ U → 1 ≤ H → ∀ A : CellMap d n, IsRegularCellMap U c₁ H A →
      (∀ v h v' h' : Terminal d n → ℝ, IsZeroTotal h → IsZeroTotal h' →
        |pairPairing v h v' h'| / √U ≤ √(unitPrice U A v h * unitPrice U A v' h')) ∧
      (∀ v, unitPrice U A v (√U • A *ᵥ v) = 2 * energy A v) ∧
      (∀ v h : Terminal d n → ℝ, IsZeroTotal h → energy A v ≤ unitPrice U A v h) ∧
      ∀ (ℓ h : Terminal d n → ℝ) (b : ℝ), 0 ≤ b → HasLipBound ℓ b → IsZeroTotal h →
        unitPrice U A ℓ h ≤ c * H ^ c * (b ^ 2 + currentNormSq h))
    {U H L : ℝ} (hU : 1 ≤ U) (hH : 1 ≤ H) {A : CellMap d n}
    (hA : IsRegularCellMap U c₁ H A) (hA' : IsRegularCellMap U c₁ H Aᵀ) (hL : 0 ≤ L)
    {ξ : Terminal d n → ℝ} (hξ : HasLipBound ξ L) (v₁ v₂ : Terminal d n → ℝ) :
    (∑ a, (√U • (A *ᵥ v₁ - Aᵀ *ᵥ v₂)) a * ξ a) ^ 2 ≤
      4 * c * H ^ c * U * L ^ 2 * (energy A v₁ + energy A v₂) := by
  have h1 := sq_current_le hc hQ hU hH hA hL hξ v₁
  have h2 := sq_current_le hc hQ hU hH hA' hL hξ v₂
  rw [energy_transpose] at h2
  have e : ∑ a, (√U • (A *ᵥ v₁ - Aᵀ *ᵥ v₂)) a * ξ a =
      (∑ a, (√U • (A *ᵥ v₁)) a * ξ a) - ∑ a, (√U • (Aᵀ *ᵥ v₂)) a * ξ a := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [smul_sub, Pi.sub_apply]
    ring
  rw [e]
  set x := ∑ a, (√U • (A *ᵥ v₁)) a * ξ a
  set y := ∑ a, (√U • (Aᵀ *ᵥ v₂)) a * ξ a
  have h3 : (x - y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x + y)]
  linarith

/-! ## The interpolation -/

theorem interp_eq (v : Contact d n → ℝ) : interp v = cornerInterp (cornerValue v) := rfl

theorem interp_add (v w : Contact d n → ℝ) (y : Vec d) :
    interp (v + w) y = interp v y + interp w y := by
  have h : ∀ q, cornerValue (v + w) q = cornerValue v q + cornerValue w q := by
    intro q
    have e : ∀ z, areaMean (cellVolt (v + w) z) =
        areaMean (cellVolt v z) + areaMean (cellVolt w z) := by
      intro z
      simp only [areaMean, cellVolt, Pi.add_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    simp only [cornerValue, e, Finset.sum_add_distrib, mul_add]
  simp only [interp_eq]
  have hy : ∀ i, |y i - y i| < 1 := fun i => by simp
  rw [cornerInterp_eq_sum_near _ hy, cornerInterp_eq_sum_near _ hy,
    cornerInterp_eq_sum_near _ hy]
  simp only [h, mul_add, Finset.sum_add_distrib]

theorem boxMean_add (B : Finset (Fin d → ℤ)) (v w : Contact d n → ℝ) :
    boxMean B (v + w) = boxMean B v + boxMean B w := by
  simp only [boxMean, faceSum, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- `Φ = 𝓟v - a · y`, by the affine reproduction. -/
theorem potential_eq_interp_sub
    (haff : ∀ (p y : Vec d) (e : ℝ),
      interp (fun x : Contact d n => vecDot p x.point + e) y = vecDot p y + e)
    (a : Vec d) (v : Contact d n → ℝ) (y : Vec d) :
    potential a v y = interp v y - vecDot a y := by
  have h : interp v y = potential a v y +
        interp (fun x : Contact d n => vecDot a x.point + 0) y := by
    have e : v = (fun x => v x - vecDot a x.point) +
        fun x : Contact d n => vecDot a x.point + 0 := by
      funext x; simp
    conv_lhs => rw [e]
    rw [interp_add]
    rfl
  rw [haff, add_zero] at h
  linarith

theorem sq_sum_abs_le (a : Vec d) : (∑ i, |a i|) ^ 2 ≤ d * vecNormSq a := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin d => |a i|)
  simpa [vecNormSq, vecDot, sq_abs, ← sq] using h

theorem abs_vecDot_sub_le (a y y' : Vec d) {r : ℝ} (hy : ∀ i, |y i - y' i| ≤ r) :
    |vecDot a y - vecDot a y'| ≤ (∑ i, |a i|) * r := by
  rw [vecDot, vecDot, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (hy i) (abs_nonneg _)

theorem eucDist_le_mul_norm (y y' : Vec d) : eucDist y y' ≤ √d * ‖y - y'‖ := by
  have h : vecNormSq (y - y') ≤ d * ‖y - y'‖ ^ 2 := by
    have : ∀ i, (y - y') i * (y - y') i ≤ ‖y - y'‖ ^ 2 := by
      intro i
      rw [← sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (by
        rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (y - y') i) 2
    unfold vecNormSq vecDot
    refine (Finset.sum_le_sum fun i _ => this i).trans ?_
    simp
  refine (Real.sqrt_le_sqrt h).trans ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (norm_nonneg _)]

/-- The gradient of `Φ` in the interior of a cell on which `𝓟v` is Lipschitz. -/
theorem vecNormSq_gradField_le
    (haff : ∀ (p y : Vec d) (e : ℝ),
      interp (fun x : Contact d n => vecDot p x.point + e) y = vecDot p y + e)
    (hd : 1 ≤ d) (a : Vec d) (v : Contact d n → ℝ) (z : Fin d → ℤ) {e : ℝ} (he : 0 ≤ e)
    (hlip : ∀ y, y - intVec z ∈ closedCell d → ∀ y', y' - intVec z ∈ closedCell d →
      |interp v y - interp v y'| ≤ e * eucDist y y')
    {y : Vec d} (hy : y ∈ openCell z) :
    vecNormSq (gradField a v y) ≤ 4 * d ^ 2 * (e ^ 2 + vecNormSq a) := by
  have hcell : ∀ y ∈ openCell z, y - intVec z ∈ closedCell d := fun y hy i => (hy i).le
  set C := e * √d + ∑ i, |a i| with hC
  have hC0 : 0 ≤ C := by
    have : 0 ≤ ∑ i, |a i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    positivity
  have h1 : ∀ᶠ y' in nhds y, ‖potential a v y' - potential a v y‖ ≤ C * ‖y' - y‖ := by
    filter_upwards [(isOpen_openCell z).mem_nhds hy] with y' hy'
    rw [Real.norm_eq_abs, potential_eq_interp_sub haff, potential_eq_interp_sub haff]
    have h2 := (hlip y' (hcell y' hy') y (hcell y hy)).trans
      (mul_le_mul_of_nonneg_left (eucDist_le_mul_norm y' y) he)
    have h3 := abs_vecDot_sub_le a y' y (r := ‖y' - y‖) fun i => by
      rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (y' - y) i
    calc |interp v y' - vecDot a y' - (interp v y - vecDot a y)|
        = |(interp v y' - interp v y) - (vecDot a y' - vecDot a y)| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
      _ ≤ e * (√d * ‖y' - y‖) + (∑ i, |a i|) * ‖y' - y‖ := add_le_add h2 h3
      _ = C * ‖y' - y‖ := by rw [hC]; ring
  have h4 := norm_fderiv_le_of_lip' ℝ hC0 h1
  have h5 : ∀ i, gradField a v y i * gradField a v y i ≤ C ^ 2 := by
    intro i
    rw [← sq, ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have h6 := (fderiv ℝ (potential a v) y).le_opNorm (Pi.single i 1)
    rw [Pi.norm_single, norm_one, mul_one] at h6
    exact h6.trans h4
  have h7 : vecNormSq (gradField a v y) ≤ d * C ^ 2 := by
    unfold vecNormSq vecDot
    refine (Finset.sum_le_sum fun i _ => h5 i).trans ?_
    simp
  have h8 : C ^ 2 ≤ 2 * (e ^ 2 * d) + 2 * (d * vecNormSq a) := by
    have h9 := sq_sum_abs_le a
    have h10 : (e * √d) ^ 2 = e ^ 2 * d := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    have h11 := add_sq_le (a := e * √d) (b := ∑ i, |a i|)
    rw [h10, ← hC] at h11
    linarith
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ha0 : 0 ≤ vecNormSq a := vecNormSq_nonneg a
  calc vecNormSq (gradField a v y) ≤ d * (2 * (e ^ 2 * d) + 2 * (d * vecNormSq a)) :=
        h7.trans (mul_le_mul_of_nonneg_left h8 (by positivity))
    _ ≤ 4 * d ^ 2 * (e ^ 2 + vecNormSq a) := by
        nlinarith [mul_nonneg (sq_nonneg (d : ℝ)) (sq_nonneg e),
          mul_nonneg (sq_nonneg (d : ℝ)) ha0]

/-! ## The oscillation on the terminals of a cell -/

theorem areaNormSq_add3_le (f g k : Terminal d n → ℝ) :
    areaNormSq (fun i => f i + g i + k i) ≤ 3 * (areaNormSq f + areaNormSq g + areaNormSq k) := by
  simp only [areaNormSq, Real.norm_eq_abs, sq_abs, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have ha : 0 ≤ contactArea d n := by unfold contactArea mesh; positivity
  have h : (f i + g i + k i) ^ 2 ≤ 3 * (f i ^ 2 + g i ^ 2 + k i ^ 2) := by
    nlinarith [sq_nonneg (f i - g i), sq_nonneg (f i - k i), sq_nonneg (g i - k i)]
  nlinarith [mul_le_mul_of_nonneg_left h ha]

theorem areaNormSq_le_of_abs_le {f : Terminal d n → ℝ} {B : ℝ} (h : ∀ i, |f i| ≤ B) :
    areaNormSq f ≤ 2 * d * B ^ 2 := by
  have ha : 0 ≤ contactArea d n := by unfold contactArea mesh; positivity
  rw [← sum_contactArea d n, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ ha
  exact pow_le_pow_left₀ (norm_nonneg _) (h i) 2

theorem areaNormSq_nonneg' (f : Terminal d n → ℝ) : 0 ≤ areaNormSq f :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (by unfold contactArea mesh; positivity) (sq_nonneg _)

theorem abs_point_le (i : Terminal d n) (j : Fin d) : |i.point j| ≤ 1 / 2 :=
  abs_point_le_half i j

/-! ## The derivatives of the field of one cell -/

/-- The `j`-th derivative of a bump function. -/
noncomputable def bumpDeriv (ρ : Vec d → ℝ) {k : ℕ} (j : Fin k → Fin d) (u : Vec d) : ℝ :=
  iteratedFDeriv ℝ k ρ u fun i => Pi.single (j i) 1

theorem bumpDeriv_eq (ρ : Vec d → ℝ) {k : ℕ} (j : Fin k → Fin d) :
    bumpDeriv ρ j = coordDeriv 1 j ρ :=
  funext fun u => (KernelDerivative.coordDeriv_one_eq ρ j u).symm

theorem exists_bumpDeriv_bound {ρ : Vec d → ℝ} (hρ : IsBump ρ) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j : Fin k → Fin d, Continuous (bumpDeriv ρ j) ∧
      (∀ u, |bumpDeriv ρ j u| ≤ M) ∧
      ∀ u u', |bumpDeriv ρ j u - bumpDeriv ρ j u'| ≤ M * ‖u - u'‖ := by
  have h : ∀ j : Fin k → Fin d, ∃ M : ℝ, 0 ≤ M ∧ Continuous (bumpDeriv ρ j) ∧
      (∀ u, |bumpDeriv ρ j u| ≤ M) ∧
      ∀ u u', |bumpDeriv ρ j u - bumpDeriv ρ j u'| ≤ M * ‖u - u'‖ := by
    intro j
    have hs : ContDiff ℝ ∞ (bumpDeriv ρ j) := by
      rw [bumpDeriv_eq]; exact KernelDerivative.contDiff_coordDeriv_one hρ.contDiff j
    have hc : HasCompactSupport (bumpDeriv ρ j) := by
      rw [bumpDeriv_eq]
      exact (IsBump.hasCompactSupport hρ).mono'
        ((subset_tsupport _).trans (KernelDerivative.tsupport_coordDeriv_one_subset ρ j))
    obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hs.continuous
    obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc
      (hs.of_le (by exact_mod_cast le_top) : ContDiff ℝ 1 (bumpDeriv ρ j)) one_ne_zero
    refine ⟨max B L, (NNReal.coe_nonneg L).trans (le_max_right _ _), hs.continuous,
      fun u => (hB u).trans (le_max_left _ _), fun u u' => ?_⟩
    rw [← Real.norm_eq_abs]
    exact (hL.norm_sub_le u u').trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  choose M hM0 hM using h
  refine ⟨∑ j, M j, Finset.sum_nonneg fun j _ => hM0 j, fun j => ?_⟩
  have hle : M j ≤ ∑ j, M j := Finset.single_le_sum (fun j _ => hM0 j) (Finset.mem_univ j)
  exact ⟨(hM j).1, fun u => ((hM j).2.1 u).trans hle, fun u u' =>
    ((hM j).2.2 u u').trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))⟩

theorem coordDeriv_cellFlux {ρ : Vec d → ℝ} (hρ : IsBump ρ) (c : Vec d) (h : Terminal d n → ℝ)
    (z : Fin d → ℤ) {k : ℕ} (j : Fin k → Fin d) (y : Vec d) :
    coordDeriv 1 j (cellFlux ρ c h z) y = ∑ a : Terminal d n,
      ((h a - flatCurrent c a) * segMean (bumpDeriv ρ j) a.point (y - intVec z)) • a.point := by
  have hs : ∀ a : Terminal d n, ContDiff ℝ ∞ fun x => segMean ρ a.point (x - intVec z) :=
    fun a => (contDiff_segMean hρ.contDiff a.point).comp (contDiff_id.sub contDiff_const)
  let T : Terminal d n → ℝ →L[ℝ] Vec d := fun a =>
    ContinuousLinearMap.smulRight ((h a - flatCurrent c a) • (1 : ℝ →L[ℝ] ℝ)) a.point
  have e : cellFlux ρ c h z = fun x => ∑ a,
      (T a ∘ fun x => segMean ρ a.point (x - intVec z)) x := by
    funext x
    rw [cellFlux_eq]
    rfl
  rw [KernelDerivative.coordDeriv_one_eq, e,
    iteratedFDeriv_fun_sum_apply (fun a _ => ((T a).contDiff.comp (hs a)).contDiffAt.of_le
      (by exact_mod_cast le_top))]
  simp only [_root_.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [(T a).iteratedFDeriv_comp_left (hs a).contDiffAt (by exact_mod_cast le_top),
    iteratedFDeriv_comp_sub]
  change (T a) (iteratedFDeriv ℝ k (segMean ρ a.point) (y - intVec z) _) = _
  rw [iteratedFDeriv_segMean a.point hρ.contDiff]
  rfl

theorem sum_abs_flatCurrent_le (c : Vec d) :
    ∑ a : Terminal d n, |flatCurrent c a| ≤ 2 * d * √(vecNormSq c) := by
  have ha : 0 ≤ contactArea d n := by unfold contactArea mesh; positivity
  rw [← sum_contactArea d n, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [flatCurrent, abs_mul, abs_of_nonneg ha]
  refine mul_le_mul_of_nonneg_left ?_ ha
  have e : vecDot c a.normal = a.sign * c a.dir := by
    simp [vecDot, Terminal.normal, Pi.single_apply, mul_comm]
  have h1 : |a.sign| = 1 := by
    unfold Terminal.sign
    split_ifs <;> simp
  rw [e, abs_mul, h1, one_mul, Real.le_sqrt (abs_nonneg _) (vecNormSq_nonneg _), sq_abs, sq]
  exact Finset.single_le_sum (f := fun i => c i * c i) (fun i _ => mul_self_nonneg _)
    (Finset.mem_univ a.dir)

/-- The derivatives of `J_z` are bounded by the pairings of the current with the Lipschitz
functions `x ↦ (∂^α segment mean) x_i`. -/
theorem vecNormSq_coordDeriv_cellFlux_le {ρ : Vec d → ℝ} (hρ : IsBump ρ) (c : Vec d)
    (h : Terminal d n → ℝ) (z : Fin d → ℤ) {k : ℕ} (j : Fin k → Fin d) (y : Vec d) {M P : ℝ}
    (hM : 0 ≤ M) (hcont : Continuous (bumpDeriv ρ j)) (hb : ∀ u, |bumpDeriv ρ j u| ≤ M)
    (hlip : ∀ u u', |bumpDeriv ρ j u - bumpDeriv ρ j u'| ≤ M * ‖u - u'‖)
    (hP : ∀ ξ : Terminal d n → ℝ, HasLipBound ξ (2 * M) → (∑ a, h a * ξ a) ^ 2 ≤ P) :
    vecNormSq (coordDeriv 1 j (cellFlux ρ c h z) y) ≤
      2 * d * P + 2 * d ^ 3 * M ^ 2 * vecNormSq c := by
  set ψ : Terminal d n → ℝ := fun a => segMean (bumpDeriv ρ j) a.point (y - intVec z) with hψ
  have hψb : ∀ a, |ψ a| ≤ M := fun a => abs_segMean_le hb _ _
  have hi : ∀ i, (coordDeriv 1 j (cellFlux ρ c h z) y) i *
      (coordDeriv 1 j (cellFlux ρ c h z) y) i ≤ 2 * P + 2 * (d ^ 2 * M ^ 2 * vecNormSq c) := by
    intro i
    set ξ : Terminal d n → ℝ := fun a => ψ a * a.point i with hξ
    have e : (coordDeriv 1 j (cellFlux ρ c h z) y) i =
        (∑ a, h a * ξ a) - ∑ a, flatCurrent c a * ξ a := by
      rw [coordDeriv_cellFlux hρ, Finset.sum_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, hξ, hψ]
      ring
    have hlipξ : HasLipBound ξ (2 * M) := by
      intro a a'
      have h1 : |ψ a - ψ a'| ≤ M * ‖a.point - a'.point‖ := abs_segMean_sub_le hcont hM hlip _ _ _
      have h2 : ‖a.point - a'.point‖ ≤ eucDist a.point a'.point := by
        refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun m => ?_
        rw [Real.norm_eq_abs, Real.le_sqrt (abs_nonneg _) (vecNormSq_nonneg _), sq_abs]
        exact sq_le_vecNormSq _ m
      have h3 : |a.point i - a'.point i| ≤ ‖a.point - a'.point‖ := by
        rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (a.point - a'.point) i
      have e' : ξ a - ξ a' = (ψ a - ψ a') * a.point i + ψ a' * (a.point i - a'.point i) := by
        simp only [hξ]; ring
      rw [e']
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h4 : |ψ a - ψ a'| * |a.point i| ≤ M * ‖a.point - a'.point‖ * 1 :=
        mul_le_mul h1 ((abs_point_le a i).trans (by norm_num)) (abs_nonneg _) (by positivity)
      have h5 : |ψ a'| * |a.point i - a'.point i| ≤ M * ‖a.point - a'.point‖ :=
        mul_le_mul (hψb a') h3 (abs_nonneg _) hM
      have h6 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * M by positivity)
      linarith
    have h1 := hP ξ hlipξ
    have h2 : (∑ a, flatCurrent c a * ξ a) ^ 2 ≤ d ^ 2 * M ^ 2 * vecNormSq c := by
      have h3 : |∑ a, flatCurrent c a * ξ a| ≤ 2 * d * √(vecNormSq c) * (M / 2) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_abs_flatCurrent_le (n := n) c)
          (by positivity))
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun a _ => ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [hξ, abs_mul]
        calc |ψ a| * |a.point i| ≤ M * (1 / 2) :=
              mul_le_mul (hψb a) (abs_point_le a i) (abs_nonneg _) hM
          _ = M / 2 := by ring
      have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
      rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (vecNormSq_nonneg _)] at h4
      calc _ ≤ (2 * (d : ℝ)) ^ 2 * vecNormSq c * (M / 2) ^ 2 := h4
        _ = d ^ 2 * M ^ 2 * vecNormSq c := by ring
    rw [e]
    nlinarith [sq_nonneg ((∑ a, h a * ξ a) + ∑ a, flatCurrent c a * ξ a)]
  unfold vecNormSq vecDot
  refine (Finset.sum_le_sum fun i _ => hi i).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold vecNormSq vecDot
  ring

/-! ## The size of the pair near one cell -/

/-- `‖F‖²_{L^∞(C_z)} + ‖φ - Φ(z)‖²_{ω, C_z} + sup |∂^α J_z|²` for the slope `a`, the load current
`c` and the current `J`. -/
@[expose] noncomputable def cellSize (ρ : Vec d → ℝ) (a c : Vec d) (v : Contact d n → ℝ)
    (J : Terminal d n → ℝ) {k : ℕ} (j : Fin k → Fin d) (z : Fin d → ℤ) : ℝ≥0∞ :=
  essSup (fun y => ENNReal.ofReal (vecNormSq (gradField a v y)))
      (volume.restrict {y | y - intVec z ∈ closedCell d}) +
    ENNReal.ofReal (areaNormSq fun i => v (glue z i) -
      vecDot a (glue z i).point - potential a v (intVec z)) +
    ⨆ y, ENNReal.ofReal (vecNormSq (coordDeriv 1 j (cellFlux ρ c J z) y))

theorem ae_mem_openCell_of_closed (z : Fin d → ℤ) :
    ∀ᵐ y ∂volume.restrict {y : Vec d | y - intVec z ∈ closedCell d}, y ∈ openCell z := by
  have hm : MeasurableSet {y : Vec d | y - intVec z ∈ closedCell d} := by
    have e : {y : Vec d | y - intVec z ∈ closedCell d} =
        ⋂ i, {y : Vec d | |y i - z i| ≤ 1 / 2} := by
      ext y; simp [closedCell, intVec]
    rw [e]
    refine MeasurableSet.iInter fun i => measurableSet_le ?_ measurable_const
    fun_prop
  filter_upwards [ae_restrict_of_ae ae_mem_openCell, ae_restrict_mem hm] with y h1 h2
  have e : (fun i => ⌊y i + 1 / 2⌋) = z := by
    funext i
    have h3 := abs_lt.1 (h1 i)
    have h4 := abs_le.1 (show |y i - z i| ≤ 1 / 2 from h2 i)
    have h5 : ((z i - 1 : ℤ) : ℝ) < (⌊y i + 1 / 2⌋ : ℝ) := by push_cast; linarith [h3.1, h4.1]
    have h6 : (⌊y i + 1 / 2⌋ : ℝ) < ((z i + 1 : ℤ) : ℝ) := by
      push_cast; linarith [h3.2, h4.2]
    have h7 : z i - 1 < ⌊y i + 1 / 2⌋ := by exact_mod_cast h5
    have h8 : ⌊y i + 1 / 2⌋ < z i + 1 := by exact_mod_cast h6
    omega
  rwa [e] at h1

/-- The essential supremum of `F = ∇𝓟φ` on a cell, for a pair of voltages. -/
theorem essSup_grad_le
    (haff : ∀ (p y : Vec d) (e : ℝ),
      interp (fun x : Contact d n => vecDot p x.point + e) y = vecDot p y + e)
    (hd : 1 ≤ d) (a : Vec d) (v₁ v₂ : Contact d n → ℝ) (z : Fin d → ℤ) {e₁ e₂ : ℝ}
    (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂)
    (h₁ : ∀ y, y - intVec z ∈ closedCell d → ∀ y', y' - intVec z ∈ closedCell d →
      |interp v₁ y - interp v₁ y'| ≤ e₁ * eucDist y y')
    (h₂ : ∀ y, y - intVec z ∈ closedCell d → ∀ y', y' - intVec z ∈ closedCell d →
      |interp v₂ y - interp v₂ y'| ≤ e₂ * eucDist y y') :
    essSup (fun y => ENNReal.ofReal (vecNormSq (gradField a (v₁ + v₂) y)))
        (volume.restrict {y | y - intVec z ∈ closedCell d}) ≤
      ENNReal.ofReal (4 * d ^ 2 * ((e₁ + e₂) ^ 2 + vecNormSq a)) := by
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [ae_mem_openCell_of_closed z] with y hy
  refine ENNReal.ofReal_le_ofReal (vecNormSq_gradField_le haff hd a (v₁ + v₂) z
    (add_nonneg he₁ he₂) (fun y hy y' hy' => ?_) hy)
  rw [interp_add, interp_add]
  have h3 := h₁ y hy y' hy'
  have h4 := h₂ y hy y' hy'
  calc _ = |(interp v₁ y - interp v₁ y') + (interp v₂ y - interp v₂ y')| := by
        congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ e₁ * eucDist y y' + e₂ * eucDist y y' := add_le_add h3 h4
    _ = (e₁ + e₂) * eucDist y y' := by ring

theorem areaNormSq_add_le (f g : Terminal d n → ℝ) :
    areaNormSq (fun i => f i + g i) ≤ 2 * (areaNormSq f + areaNormSq g) := by
  simp only [areaNormSq, Real.norm_eq_abs, sq_abs, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hca : 0 ≤ contactArea d n := by unfold contactArea mesh; positivity
  have h6 : (f i + g i) ^ 2 ≤ 2 * (f i ^ 2 + g i ^ 2) := add_sq_le
  nlinarith [mul_le_mul_of_nonneg_left h6 hca]

/-- The oscillation `‖φ - Φ(z)‖²_{ω, C_z}`, for a pair of voltages. -/
theorem areaNormSq_osc_le
    (haff : ∀ (p y : Vec d) (e : ℝ),
      interp (fun x : Contact d n => vecDot p x.point + e) y = vecDot p y + e)
    (hd : 1 ≤ d) (a : Vec d) (v₁ v₂ : Contact d n → ℝ) (z : Fin d → ℤ) {e₁ e₂ b₁ b₂ : ℝ}
    (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂)
    (h₁ : |interp v₁ (intVec z) - b₁| ≤ e₁) (h₂ : |interp v₂ (intVec z) - b₂| ≤ e₂)
    (ha₁ : areaNormSq (fun i => cellVolt v₁ z i - b₁) ≤ e₁ ^ 2)
    (ha₂ : areaNormSq (fun i => cellVolt v₂ z i - b₂) ≤ e₂ ^ 2) :
    areaNormSq (fun i => (v₁ + v₂) (glue z i) - vecDot a (glue z i).point -
        potential a (v₁ + v₂) (intVec z)) ≤
      12 * d ^ 2 * ((e₁ + e₂) ^ 2 + vecNormSq a) := by
  have ha0 : 0 ≤ vecNormSq a := vecNormSq_nonneg a
  set f : Terminal d n → ℝ := fun i => (cellVolt v₁ z i - b₁) + (cellVolt v₂ z i - b₂) with hf
  set g : ℝ := (b₁ - interp v₁ (intVec z)) + (b₂ - interp v₂ (intVec z)) with hg
  set l : Terminal d n → ℝ := fun i => -vecDot a i.point with hl
  have hsplit : (fun i => (v₁ + v₂) (glue z i) - vecDot a (glue z i).point -
      potential a (v₁ + v₂) (intVec z)) = fun i => f i + g + l i := by
    funext i
    have e1 : vecDot a (glue z i).point = vecDot a i.point + vecDot a (intVec z) := by
      rw [glue_point]
      simp only [vecDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      ring
    rw [potential_eq_interp_sub haff, interp_add, e1]
    simp only [hf, hg, hl, cellVolt, Pi.add_apply]
    ring
  have hfn : areaNormSq f ≤ 2 * (e₁ ^ 2 + e₂ ^ 2) := by
    refine (areaNormSq_add_le _ _).trans ?_
    linarith
  have hgn : areaNormSq (fun _ : Terminal d n => g) ≤ 2 * d * (e₁ + e₂) ^ 2 := by
    refine areaNormSq_le_of_abs_le fun _ => ?_
    have eg : g = -((interp v₁ (intVec z) - b₁) + (interp v₂ (intVec z) - b₂)) := by
      rw [hg]; ring
    rw [eg, abs_neg]
    exact (abs_add_le _ _).trans (add_le_add h₁ h₂)
  have hln : areaNormSq l ≤ 2 * d * (d * vecNormSq a / 4) := by
    have h3 : ∀ i : Terminal d n, |l i| ≤ (∑ m, |a m|) * (1 / 2) := by
      intro i
      have h4 := abs_vecDot_sub_le a i.point 0 (r := 1 / 2) fun m => by
        simpa using abs_point_le i m
      have h5 : vecDot a 0 = 0 := by simp [vecDot]
      rwa [h5, sub_zero, ← abs_neg] at h4
    refine (areaNormSq_le_of_abs_le h3).trans ?_
    have h4 := sq_sum_abs_le a
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [mul_pow]
    linarith
  rw [hsplit]
  refine (areaNormSq_add3_le f (fun _ => g) l).trans ?_
  have h12 : e₁ ^ 2 + e₂ ^ 2 ≤ (e₁ + e₂) ^ 2 := by nlinarith [mul_nonneg he₁ he₂]
  have h13 : 3 * (areaNormSq f + areaNormSq (fun _ : Terminal d n => g) + areaNormSq l) ≤
      3 * (2 * (e₁ + e₂) ^ 2 + 2 * d * (e₁ + e₂) ^ 2 + 2 * d * (d * vecNormSq a / 4)) := by
    linarith
  refine h13.trans ?_
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h14 : (d : ℝ) ≤ d ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) hd1
  have h15 : (1 : ℝ) ≤ d ^ 2 := hd1.trans h14
  have t1 := mul_le_mul_of_nonneg_right h14 (sq_nonneg (e₁ + e₂))
  have t2 := mul_le_mul_of_nonneg_right h15 (sq_nonneg (e₁ + e₂))
  have t3 := mul_nonneg (sq_nonneg (d : ℝ)) ha0
  linarith

/-- The final arithmetic of `exists_cellSize_le`. -/
theorem add_bounds_le {d cI cQ M T A C E : ℝ} (hd : 0 ≤ d) (hcQ : 0 ≤ cQ) (hT : 0 ≤ T)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hE : E ≤ 2 * (cI ^ 2 * T)) :
    4 * d ^ 2 * (E + A) + 12 * d ^ 2 * (E + A) +
        (2 * d * (4 * cQ * (2 * M) ^ 2 * T) + 2 * d ^ 3 * M ^ 2 * C) ≤
      (32 * d ^ 2 * cI ^ 2 + 16 * d ^ 2 + 2 * d * (4 * cQ * (2 * M) ^ 2) + 2 * d ^ 3 * M ^ 2) *
        (T + A + C) := by
  have e1 : 16 * d ^ 2 * (E + A) ≤ 32 * d ^ 2 * cI ^ 2 * T + 16 * d ^ 2 * A := by
    have := mul_le_mul_of_nonneg_left hE (show 0 ≤ 16 * d ^ 2 by positivity)
    linarith
  have e2 : 0 ≤ (32 * d ^ 2 * cI ^ 2) * (A + C) := by positivity
  have e3 : 0 ≤ (16 * d ^ 2) * (T + C) := by positivity
  have e4 : 0 ≤ (2 * d * (4 * cQ * (2 * M) ^ 2)) * (A + C) := by positivity
  have e5 : 0 ≤ (2 * d ^ 3 * M ^ 2) * (T + A) := by positivity
  linarith

/-- The bound of the size of the pair near one cell, for one network field. The exponent `γ` of the
weight and the constant do not depend on the field. -/
theorem exists_cellSize_le (hd : 1 ≤ d) {c₁ : ℝ} (hc₁ : 1 ≤ c₁) {ρ : Vec d → ℝ} (hρ : IsBump ρ)
    (k : ℕ) : ∃ γ K₁ : ℝ, 0 ≤ γ ∧ 0 ≤ K₁ ∧
    ∀ (n : ℕ) (U κ : ℝ) (A : (Fin d → ℤ) → CellMap d n) (H : (Fin d → ℤ) → ℝ),
      IsNetworkField U c₁ κ A H → IsNetworkField U c₁ κ (fun z => (A z)ᵀ) H →
      ∀ (h : ℝ) (z : Fin d → ℤ), 1 ≤ h → WeightBound H 2 z h →
      ∀ (v₁ v₂ : Contact d n → ℝ) (a c : Vec d) (j : Fin k → Fin d),
        cellSize ρ a c (v₁ + v₂)
            (√U • (A z *ᵥ cellVolt v₁ z - (A z)ᵀ *ᵥ cellVolt v₂ z)) j z ≤
          ENNReal.ofReal (K₁ * (U * h ^ γ *
              ∑ z' ∈ latticeBox 2 z, (cellE A z' v₁ + cellE A z' v₂) +
            vecNormSq a + vecNormSq c)) := by
  obtain ⟨c₀, haff, -, -, hI⟩ := InterpolationBounds.proof_of AreaOscillation.proof d hd
  obtain ⟨cI, hcI, hI⟩ := hI c₁ hc₁
  obtain ⟨cQ, hcQ, hQ⟩ := UnitPriceBounds.proof d c₁ hd
  obtain ⟨M, hM, hMj⟩ := exists_bumpDeriv_bound hρ k
  set γ := max (2 * cI) cQ with hγ
  have hcI0 : 0 ≤ cI := by linarith
  have hcQ0 : 0 ≤ cQ := by linarith
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = 32 * d ^ 2 * cI ^ 2 + 16 * d ^ 2 +
      2 * d * (4 * cQ * (2 * M) ^ 2) +
    2 * d ^ 3 * M ^ 2 := ⟨_, rfl⟩
  refine ⟨γ, K₁, le_trans (by positivity) (le_max_left _ _), by rw [hK₁]; positivity, ?_⟩
  intro n U κ A H hA hAt h z h1 hh v₁ v₂ a c j
  have hU : 1 ≤ U := hA.one_le_U
  have hU0 : 0 ≤ U := by linarith
  have h0 : 0 ≤ h := by linarith
  set S := ∑ z' ∈ latticeBox 2 z, (cellE A z' v₁ + cellE A z' v₂) with hS
  have hcell : ∀ (w : Fin d → ℤ) (v : Contact d n → ℝ), 0 ≤ cellE A w v := fun w v =>
    (hA.regular w).isNetwork.energy_nonneg _
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun w _ => add_nonneg (hcell _ _) (hcell _ _)
  have hz : z ∈ latticeBox 2 z := by
    simp only [latticeBox, Finset.mem_Icc, Pi.le_def]
    exact ⟨fun i => by omega, fun i => by omega⟩
  set e₁ := cI * h ^ cI * √(U * ∑ z' ∈ latticeBox 2 z, cellE A z' v₁) with he₁
  set e₂ := cI * h ^ cI * √(U * ∑ z' ∈ latticeBox 2 z, cellE A z' v₂) with he₂
  have he₁0 : 0 ≤ e₁ := by have := Real.rpow_nonneg h0 cI; positivity
  have he₂0 : 0 ≤ e₂ := by have := Real.rpow_nonneg h0 cI; positivity
  have hI1 := hI n U κ A H hA v₁ z h hh
  have hI2 := hI n U κ A H hA v₂ z h hh
  -- the square of the error
  have hpow : ∀ t : ℝ, t ≤ γ → h ^ t ≤ h ^ γ := fun t ht =>
    Real.rpow_le_rpow_of_exponent_le h1 ht
  have hsq : e₁ ^ 2 + e₂ ^ 2 = cI ^ 2 * h ^ (2 * cI) * (U * S) := by
    have hh2 : (h ^ cI) ^ 2 = h ^ (2 * cI) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
      congr 1
      push_cast
      ring
    rw [he₁, he₂, mul_pow, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (mul_nonneg hU0 (Finset.sum_nonneg fun w _ => hcell _ _)),
      Real.sq_sqrt (mul_nonneg hU0 (Finset.sum_nonneg fun w _ => hcell _ _)), hh2, hS,
      Finset.sum_add_distrib]
    ring
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = U * h ^ γ * S := ⟨_, rfl⟩
  have hhγ : 0 ≤ h ^ γ := Real.rpow_nonneg h0 γ
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have hsqT : e₁ ^ 2 + e₂ ^ 2 ≤ cI ^ 2 * T := by
    rw [hsq, hT]
    have := mul_le_mul_of_nonneg_right (hpow (2 * cI) (le_max_left _ _))
      (mul_nonneg hU0 hS0)
    calc cI ^ 2 * h ^ (2 * cI) * (U * S) = cI ^ 2 * (h ^ (2 * cI) * (U * S)) := by ring
      _ ≤ cI ^ 2 * (h ^ γ * (U * S)) := mul_le_mul_of_nonneg_left this (sq_nonneg _)
      _ = cI ^ 2 * (U * h ^ γ * S) := by ring
  have heT : (e₁ + e₂) ^ 2 ≤ 2 * (cI ^ 2 * T) := by
    have := add_sq_le (a := e₁) (b := e₂)
    linarith
  have ha0 : 0 ≤ vecNormSq a := vecNormSq_nonneg a
  have hc0 : 0 ≤ vecNormSq c := vecNormSq_nonneg c
  have hz0 : intVec z - intVec z ∈ closedCell d := fun i => by simp
  have hF := essSup_grad_le (haff n) hd a v₁ v₂ z he₁0 he₂0
    (fun y hy => (hI1.1 y hy).2) (fun y hy => (hI2.1 y hy).2)
  have h3 := hI1.2
  have h4 := hI2.2
  rw [Real.sqrt_le_left he₁0] at h3
  rw [Real.sqrt_le_left he₂0] at h4
  have hosc := areaNormSq_osc_le (haff n) hd a v₁ v₂ z he₁0 he₂0 (hI1.1 _ hz0).1
    (hI2.1 _ hz0).1 h3 h4
  have hflux : ∀ y, vecNormSq (coordDeriv 1 j (cellFlux ρ c
      (√U • (A z *ᵥ cellVolt v₁ z - (A z)ᵀ *ᵥ cellVolt v₂ z)) z) y) ≤
      2 * d * (4 * cQ * (2 * M) ^ 2 * T) + 2 * d ^ 3 * M ^ 2 * vecNormSq c := by
    intro y
    refine vecNormSq_coordDeriv_cellFlux_le hρ c _ z j y hM (hMj j).1 (hMj j).2.1
      (hMj j).2.2 fun ξ hξ => ?_
    have hHz : 1 ≤ H z := hA.one_le_H z
    have hHh : H z ≤ h := hh z hz
    have h3 := sq_pair_current_le hcQ0 (hQ) hU hHz (hA.regular z) (hAt.regular z)
      (show 0 ≤ 2 * M by positivity) hξ (cellVolt v₁ z) (cellVolt v₂ z)
    refine h3.trans ?_
    have h4 : H z ^ cQ ≤ h ^ γ :=
      (Real.rpow_le_rpow (by linarith) hHh hcQ0).trans (hpow cQ (le_max_right _ _))
    have h5 : cellE A z v₁ + cellE A z v₂ ≤ S :=
      Finset.single_le_sum (f := fun z' => cellE A z' v₁ + cellE A z' v₂)
        (fun w _ => add_nonneg (hcell _ _) (hcell _ _)) hz
    have h6 : H z ^ cQ * (cellE A z v₁ + cellE A z v₂) ≤ h ^ γ * S :=
      mul_le_mul h4 h5 (add_nonneg (hcell _ _) (hcell _ _)) hhγ
    have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 4 * cQ * U * (2 * M) ^ 2 by positivity)
    rw [hT]
    calc 4 * cQ * H z ^ cQ * U * (2 * M) ^ 2 * (cellE A z v₁ + cellE A z v₂)
        = 4 * cQ * U * (2 * M) ^ 2 * (H z ^ cQ * (cellE A z v₁ + cellE A z v₂)) := by ring
      _ ≤ 4 * cQ * U * (2 * M) ^ 2 * (h ^ γ * S) := h7
      _ = 4 * cQ * (2 * M) ^ 2 * (U * h ^ γ * S) := by ring
  unfold cellSize
  refine (add_le_add (add_le_add hF (ENNReal.ofReal_le_ofReal hosc))
    (iSup_le fun y => ENNReal.ofReal_le_ofReal (hflux y))).trans ?_
  have p1 : 0 ≤ 4 * (d : ℝ) ^ 2 * ((e₁ + e₂) ^ 2 + vecNormSq a) := by positivity
  have p2 : 0 ≤ 12 * (d : ℝ) ^ 2 * ((e₁ + e₂) ^ 2 + vecNormSq a) := by positivity
  have p3 : 0 ≤ 2 * (d : ℝ) * (4 * cQ * (2 * M) ^ 2 * T) + 2 * d ^ 3 * M ^ 2 * vecNormSq c := by
    positivity
  rw [← ENNReal.ofReal_add p1 p2, ← ENNReal.ofReal_add (add_nonneg p1 p2) p3]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← hT, hK₁]
  exact add_bounds_le (Nat.cast_nonneg d) hcQ0 hT0 ha0 hc0 heT

end HDHC.PairBounds
