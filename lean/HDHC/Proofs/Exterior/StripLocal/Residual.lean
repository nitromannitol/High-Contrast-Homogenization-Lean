module

public import HDHC.Proofs.Compact.CutCorrection.Paths
public import HDHC.Proofs.Compact.CutCorrection.Totals
public import HDHC.Proofs.Compact.ErrorResidual
public import HDHC.Proofs.Compact.FaceValues
public import HDHC.Proofs.Compact.MeanPotential
public import HDHC.Proofs.Compact.ResidualVoltage
public import HDHC.Proofs.Exterior.StripFlat.Cells
public import HDHC.Proofs.Exterior.StripLocal.Cells

/-!
# One cell of a strip

Helper of `StripLocal.Stmt`: (th:divide) in one sample. The voltage and the current of a strip
without the first slope are split into the first pair, the second pair minus the flat pair of the
difference, the residual voltage with the face error, and the flat pair of `-ξ (PF, PJ)`; all of
them vanish in the cells far from the faces. `hasLipBound_residualMean` is a copy
of the second half of `ResidualVoltage.proof` (`Proofs/Compact/ResidualVoltage.lean`) that asks only
for the smoothness of `PΦ`, so that the cutoff need not have compact support.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix
open scoped ENNReal ContDiff
open HDHC.X6 (nearCells mem_innerBox_of_far)

namespace HDHC.X7

open K9 TrialLoad

variable {d n m : ℕ}

/-! ## The identities -/

theorem sum_castSucc_sub_succ : ∀ (m : ℕ) (g : Fin (m + 1) → ℝ),
    ∑ i : Fin m, (g i.castSucc - g i.succ) = g 0 - g (Fin.last m)
  | 0, g => by simp
  | m + 1, g => by
    rw [Fin.sum_univ_castSucc]
    have h := sum_castSucc_sub_succ m fun i => g i.castSucc
    simp only [Fin.succ_castSucc, Fin.succ_last, Fin.castSucc_zero] at h ⊢
    rw [h]
    ring

/-- The signed potentials of the list add up to `Φ - P Φ`. -/
theorem sum_termPot (hd : 2 ≤ d) (X : CutData d n m) (hχ : IsBump X.χ)
    (hL : ∀ i, (X.L i).PosDef) (hΦ : LocallyIntegrable X.Φ) (y : Vec d) :
    ∑ k, (chainTerm X.L X.K k).sign * X.termPot k y = X.Φ y - X.meanPot y := by
  have h1 := (MeanPotential.proof d X.χ hd hχ).1
  have h2 : ∀ i : Fin m, (chainTerm X.L X.K (some (i, true))).sign * X.termPot (some (i, true)) y +
      (chainTerm X.L X.K (some (i, false))).sign * X.termPot (some (i, false)) y =
      kernelMean X.χ (X.L i.castSucc) X.Φ y - kernelMean X.χ (X.L i.succ) X.Φ y := fun i => by
    rw [h1 _ _ (hL i.castSucc) (hL i.succ) _ hΦ y]
    simp only [CutData.termPot, chainTerm]
    ring
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, h2]
  rw [sum_castSucc_sub_succ m fun i => kernelMean X.χ (X.L i) X.Φ y]
  simp only [CutData.termPot, chainTerm, meanDiff, optMean, CutData.meanPot]
  ring

/-- The voltage of a strip without the first slope. -/
theorem stripVolt_sub_slopeVolt (X : CutData d n m) (z : Fin d → ℤ) (a : Terminal d n)
    (hs : ∑ k, (chainTerm X.L X.K k).sign * X.termPot k (intVec z) =
      X.Φ (intVec z) - X.meanPot (intVec z)) :
    X.stripVolt z a - X.slopeVolt z a =
      X.θbar (intVec z + a.point) * (X.v (glue z a) - X.cellValue z) + X.residualMean z a +
        cellFlatVolt (-(X.θ (intVec z) • vecGrad X.meanPot (intVec z))) a +
        (X.Φ (intVec z) - X.meanPot (intVec z)) * X.θ (intVec z) := by
  have h1 : X.slopeVolt z a = (X.Φ (intVec z) - X.meanPot (intVec z)) *
      cellFlatVolt (vecGrad X.θ (intVec z)) a := by
    rw [CutData.slopeVolt, ← Finset.sum_mul, hs]
  have h2 : cellFlatVolt (-(X.θ (intVec z) • vecGrad X.meanPot (intVec z))) a =
      -(X.θ (intVec z) * vecDot (vecGrad X.meanPot (intVec z)) a.point) := by
    simp only [cellFlatVolt, vecDot, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, h2]
  simp only [CutData.stripVolt, CutData.residualMean, CutData.taylorError, CutData.cellValue,
    cellFlatVolt]
  ring

/-- The current of a strip without the first slope. -/
theorem stripCurrent_sub_slopeCurrent (X : CutData d n m) (z : Fin d → ℤ) (a : Terminal d n) :
    X.stripCurrent z a - X.slopeCurrent z a =
      X.θbar (intVec z + a.point) * X.H z a + X.shift z a -
        faceFlux (fun y => X.θ y • X.meanFlux y) z a := by
  simp only [CutData.stripCurrent, CutData.slopeCurrent]
  ring

/-! ## The five pairs of a cell -/

/-- The face error of `-ξ PJ` on the cell `z`. -/
def faceErr (X : CutData d n m) (z : Fin d → ℤ) (a : Terminal d n) : ℝ :=
  -faceFlux (fun y => X.θ y • X.meanFlux y) z a +
    flatCurrent (X.θ (intVec z) • X.meanFlux (intVec z)) a

theorem flatCurrent_neg (c : Vec d) (a : Terminal d n) :
    flatCurrent (-c) a = -flatCurrent c a := by
  have h : vecDot (-c) a.normal = -vecDot c a.normal := neg_dotProduct c a.normal
  simp only [flatCurrent, h, mul_neg]

/-- The price of a cell of the strip by the prices of the five pairs. -/
theorem price_strip_le [NeZero d] {A : CellMap d n} (hn : IsNetwork A) (hi : IsIrreducible A)
    (U : ℝ) (X : CutData d n m) (z : Fin d → ℤ) (y : Contact d n → ℝ) (h : Terminal d n → ℝ)
    (hs : ∑ k, (chainTerm X.L X.K k).sign * X.termPot k (intVec z) =
      X.Φ (intVec z) - X.meanPot (intVec z)) :
    let θ' : Terminal d n → ℝ := fun a => X.θbar (intVec z + a.point)
    let e : Terminal d n → ℝ := fun a => (X.θ (intVec z) - θ' a) * cellFlatVolt X.a a
    centeredPrice U A (fun a => X.stripVolt z a - X.slopeVolt z a + cellVolt y z a)
        (fun a => X.stripCurrent z a - X.slopeCurrent z a + h a) ≤
      5 * (centeredPrice U A (fun a => θ' a * (X.v (glue z a) - X.cellValue z))
          (fun a => θ' a * X.H z a) +
        centeredPrice U A e
          (fun a => (X.θ (intVec z) - θ' a) * flatCurrent X.c a + X.shift z a) +
        centeredPrice U A e (fun a => (X.θ (intVec z) - θ' a) * flatCurrent X.c a) +
        centeredPrice U A (X.residualMean z) (faceErr X z) +
        centeredPrice U A
          (fun a => cellFlatVolt (-(X.θ (intVec z) • vecGrad X.meanPot (intVec z))) a +
            cellVolt y z a)
          (fun a => flatCurrent (-(X.θ (intVec z) • X.meanFlux (intVec z))) a + h a)) := by
  intro θ' e
  set f : Fin 5 → Terminal d n → ℝ := ![fun a => θ' a * (X.v (glue z a) - X.cellValue z), e, -e,
    X.residualMean z, fun a => cellFlatVolt (-(X.θ (intVec z) • vecGrad X.meanPot (intVec z))) a +
      cellVolt y z a] with hf
  set g : Fin 5 → Terminal d n → ℝ := ![fun a => θ' a * X.H z a,
    fun a => (X.θ (intVec z) - θ' a) * flatCurrent X.c a + X.shift z a,
    -(fun a => (X.θ (intVec z) - θ' a) * flatCurrent X.c a), faceErr X z,
    fun a => flatCurrent (-(X.θ (intVec z) • X.meanFlux (intVec z))) a + h a] with hg
  have h1 : (fun a => X.stripVolt z a - X.slopeVolt z a + cellVolt y z a) =
      fun a => (∑ i, f i) a + (X.Φ (intVec z) - X.meanPot (intVec z)) * X.θ (intVec z) := by
    funext a
    rw [stripVolt_sub_slopeVolt X z a hs, Finset.sum_apply, Fin.sum_univ_five]
    simp only [hf, Matrix.cons_val, Pi.neg_apply, θ', e]
    ring
  have h2 : (fun a => X.stripCurrent z a - X.slopeCurrent z a + h a) = ∑ i, g i := by
    funext a
    rw [stripCurrent_sub_slopeCurrent X z a, Finset.sum_apply, Fin.sum_univ_five]
    simp only [hg, Matrix.cons_val, Pi.neg_apply, θ', faceErr, flatCurrent_neg]
    ring
  rw [h1, h2, centeredPrice_add_const hn]
  refine (centeredPrice_sum_le hn hi U Finset.univ f g).trans_eq ?_
  rw [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_five]
  have h3 : centeredPrice U A (f 2) (g 2) =
      centeredPrice U A e (fun a => (X.θ (intVec z) - θ' a) * flatCurrent X.c a) :=
    centeredPrice_neg U _ _
  rw [h3]
  rfl

/-! ## The flat pair of the difference -/

variable {ρ ξ : Vec d → ℝ} {w Θ : ℝ}

/-- The voltage `(ξ(z) - θ̄) b₁ · x` has a Lipschitz bound of size `Θ / w`. -/
theorem hasLipBound_flatDiff (hρ : IsBump ρ) (hξ : IsSmoothAt w Θ ξ) (hw : 0 < w) (hΘ : 0 ≤ Θ)
    (hd : 1 ≤ d) (b : Vec d) (z : Fin d → ℤ) :
    HasLipBound (fun a : Terminal d n =>
        (ξ (intVec z) - kernelMean ρ 1 ξ (intVec z + a.point)) * cellFlatVolt b a)
      (2 * d ^ 2 * (Θ / w) * √(vecNormSq b)) := by
  intro a a'
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h0 : 0 ≤ Θ / w := div_nonneg hΘ hw.le
  have hN : 0 ≤ √(vecNormSq b) := Real.sqrt_nonneg _
  have hE : 0 ≤ eucDist a.point a'.point := eucDist_nonneg _ _
  have hdot : ∀ v : Vec d, |vecDot b v| ≤ √(vecNormSq b) * √(vecNormSq v) := fun v => by
    rw [← Real.sqrt_mul (vecNormSq_nonneg b), ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    simp only [vecDot, vecNormSq, ← sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hp : √(vecNormSq a'.point) ≤ d / 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    have h1 : vecNormSq a'.point ≤ ∑ _i : Fin d, (1 / 2 : ℝ) ^ 2 := by
      simp only [vecNormSq, vecDot]
      refine Finset.sum_le_sum fun j _ => ?_
      have := a'.point_mem j
      rw [abs_le] at this
      nlinarith
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    nlinarith
  have h1 : |ξ (intVec z) - kernelMean ρ 1 ξ (intVec z + a.point)| ≤ 3 / 2 * d * (Θ / w) := by
    rw [abs_sub_comm]
    exact abs_bar_sub_le hξ hρ hw hΘ (intVec z) a.point_mem
  have h2 : |cellFlatVolt b a - cellFlatVolt b a'| ≤
      √(vecNormSq b) * eucDist a.point a'.point := by
    have e : cellFlatVolt b a - cellFlatVolt b a' = vecDot b (a.point - a'.point) :=
      (dotProduct_sub b a.point a'.point).symm
    rw [e]
    exact hdot _
  have h3 : |kernelMean ρ 1 ξ (intVec z + a'.point) - kernelMean ρ 1 ξ (intVec z + a.point)| ≤
      d * (Θ / w) * eucDist a.point a'.point := by
    have h := abs_sub_le_of_partial (f := fun y => kernelMean ρ 1 ξ (intVec z + y))
      convex_closedCell (M := Θ / w)
      (fun y _ => ((hasFDerivAt_comp_add_left (intVec z)).2
        ((differentiable_bar hξ hρ hw hΘ) (intVec z + y)).hasFDerivAt).differentiableAt) h0
      (fun y _ i => by
        rw [fderiv_comp_add_left]
        exact abs_partial_bar_le hξ hρ hw hΘ _ _) a'.point_mem a.point_mem
    have hcomm : eucDist a.point a'.point = eucDist a'.point a.point := by
      unfold eucDist
      congr 1
      simp only [vecNormSq, vecDot, Pi.sub_apply]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hcomm]
    refine h.trans (mul_le_mul_of_nonneg_left (norm_le_eucDist _ _) ?_)
    exact mul_nonneg d.cast_nonneg h0
  have h4 : |cellFlatVolt b a'| ≤ √(vecNormSq b) * (d / 2) :=
    (hdot _).trans (mul_le_mul_of_nonneg_left hp hN)
  have e : (ξ (intVec z) - kernelMean ρ 1 ξ (intVec z + a.point)) * cellFlatVolt b a -
      (ξ (intVec z) - kernelMean ρ 1 ξ (intVec z + a'.point)) * cellFlatVolt b a' =
      (ξ (intVec z) - kernelMean ρ 1 ξ (intVec z + a.point)) *
        (cellFlatVolt b a - cellFlatVolt b a') +
      (kernelMean ρ 1 ξ (intVec z + a'.point) - kernelMean ρ 1 ξ (intVec z + a.point)) *
        cellFlatVolt b a' := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  refine (add_le_add (mul_le_mul h1 h2 (abs_nonneg _) (by positivity))
    (mul_le_mul h3 h4 (abs_nonneg _) (by positivity))).trans ?_
  have h5 : (d : ℝ) ≤ d ^ 2 := by nlinarith
  have h6 : 0 ≤ Θ / w * √(vecNormSq b) * eucDist a.point a'.point :=
    mul_nonneg (mul_nonneg h0 hN) hE
  have h7 := mul_le_mul_of_nonneg_right h5 h6
  nlinarith only [h7, h6, h5, hd1]

/-- The norm of the current `(ξ(z) - θ̄) face(b₂)`. -/
theorem currentNormSq_flatDiff_le (hρ : IsBump ρ) (hξ : IsSmoothAt w Θ ξ) (hw : 0 < w)
    (hΘ : 0 ≤ Θ) (b : Vec d) (z : Fin d → ℤ) :
    currentNormSq (fun a : Terminal d n =>
        (ξ (intVec z) - kernelMean ρ 1 ξ (intVec z + a.point)) * flatCurrent b a) ≤
      (3 / 2 * d * (Θ / w)) ^ 2 * (2 * d * vecNormSq b) := by
  have hω : 0 < contactArea d n := pow_pos (mesh_pos n) _
  have h : ∀ a : Terminal d n, ‖(ξ (intVec z) - kernelMean ρ 1 ξ (intVec z + a.point)) *
      flatCurrent b a‖ ^ 2 / contactArea d n ≤
        (3 / 2 * d * (Θ / w)) ^ 2 * vecNormSq b * contactArea d n := by
    intro a
    have h1 : |ξ (intVec z) - kernelMean ρ 1 ξ (intVec z + a.point)| ≤ 3 / 2 * d * (Θ / w) := by
      rw [abs_sub_comm]
      exact abs_bar_sub_le hξ hρ hw hΘ (intVec z) a.point_mem
    have h2 : (vecDot b a.normal) ^ 2 ≤ vecNormSq b := by
      rw [vecDot_normal, mul_pow, sign_sq, mul_one]
      exact sq_le_vecNormSq b a.dir
    rw [div_le_iff₀ hω, Real.norm_eq_abs, sq_abs, flatCurrent, mul_pow, mul_pow]
    have h3 : (ξ (intVec z) - kernelMean ρ 1 ξ (intVec z + a.point)) ^ 2 ≤
        (3 / 2 * d * (Θ / w)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h4 := mul_le_mul h3 (mul_le_mul_of_nonneg_left h2 (sq_nonneg (contactArea d n)))
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
    refine h4.trans_eq ?_
    ring
  unfold currentNormSq
  refine (Finset.sum_le_sum fun a _ => h a).trans_eq ?_
  rw [← Finset.mul_sum, sum_contactArea]
  ring

/-! ## The residual voltage and the face error -/

/-- The Lipschitz bound of the residual voltage for the closing (b). -/
theorem hasLipBound_residualMean (hd : 2 ≤ d) (X : CutData d n m) (hρ : IsBump X.ρ)
    (hPs : ContDiff ℝ ∞ X.meanPot) (w Θ : ℝ) (z : Fin d → ℤ) (hw : 0 < w) (hΘ : 0 ≤ Θ)
    (hθ : IsSmoothAt w Θ X.θ) (s₁ s₂ : ℝ)
    (hs₁ : ∀ y ∈ closedCell d, √(vecNormSq (vecGrad X.meanPot (intVec z + y))) ≤ s₁)
    (hs₂ : ∀ y ∈ closedCell d, ∀ y' ∈ closedCell d, eucDist (vecGrad X.meanPot (intVec z + y))
      (vecGrad X.meanPot (intVec z + y')) ≤ s₂ * eucDist y y')
    (hs₂0 : 0 ≤ s₂) :
    HasLipBound (X.residualMean z)
      (2 * d ^ 2 * Θ * (|X.Φ (intVec z) - X.meanPot (intVec z)| / w ^ 2 + s₁ / w + s₂)) := by
  intro a b
  set P : Vec d → ℝ := X.meanPot with hP
  have hPd : Differentiable ℝ P := hPs.differentiable (by simp)
  have hbar : Differentiable ℝ X.θbar := differentiable_bar hθ hρ hw hΘ
  have hs10 : 0 ≤ s₁ := (Real.sqrt_nonneg _).trans (hs₁ 0 zero_mem_closedCell)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set v : Vec d := vecGrad P (intVec z) with hv
  set β : Vec d → ℝ := fun y => X.θbar (intVec z + y) * (P (intVec z + y) - P (intVec z)) -
    X.θ (intVec z) * dotL v y with hβ
  have hder : ∀ y, HasFDerivAt β (X.θbar (intVec z + y) • fderiv ℝ P (intVec z + y) +
      (P (intVec z + y) - P (intVec z)) • fderiv ℝ X.θbar (intVec z + y) -
      X.θ (intVec z) • dotL v) y := fun y => by
    have h1 : HasFDerivAt (fun y => X.θbar (intVec z + y))
        (fderiv ℝ X.θbar (intVec z + y)) y :=
      (hasFDerivAt_comp_add_left (intVec z)).2 (hbar (intVec z + y)).hasFDerivAt
    have h2 : HasFDerivAt (fun y => P (intVec z + y)) (fderiv ℝ P (intVec z + y)) y :=
      (hasFDerivAt_comp_add_left (intVec z)).2 (hPd (intVec z + y)).hasFDerivAt
    exact (h1.mul (h2.sub_const _)).sub ((dotL v).hasFDerivAt.const_mul _)
  have hgrad : ∀ y ∈ closedCell d, ∀ i,
      |fderiv ℝ P (intVec z + y) (Pi.single i 1)| ≤ s₁ := fun y hy i =>
    (abs_le_sqrt_vecNormSq (vecGrad P (intVec z + y)) i).trans (hs₁ y hy)
  have hosc : ∀ y ∈ closedCell d, |P (intVec z + y) - P (intVec z)| ≤ d * s₁ * (1 / 2) := by
    intro y hy
    have hc : Convex ℝ ((fun u => intVec z + u) '' closedCell d) := by
      simpa using convex_closedCell.translate (intVec z)
    have h := abs_sub_le_of_partial (f := P) hc (fun x _ => hPd x) hs10
      (by
        rintro x ⟨u, hu, rfl⟩ i
        exact hgrad u hu i)
      (a := intVec z + y) (b := intVec z) ⟨y, hy, rfl⟩ ⟨0, zero_mem_closedCell, by simp⟩
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg d.cast_nonneg hs10))
    rw [add_sub_cancel_left]
    exact norm_le_half_of_mem hy
  set M : ℝ := 2 * d * Θ * (s₁ / w + s₂) with hM
  have hM0 : 0 ≤ M := by
    have := div_nonneg hs10 hw.le
    positivity
  have hbound : ∀ y ∈ closedCell d, ∀ i, |fderiv ℝ β y (Pi.single i 1)| ≤ M := by
    intro y hy i
    have e : fderiv ℝ β y (Pi.single i 1) =
        (P (intVec z + y) - P (intVec z)) * fderiv ℝ X.θbar (intVec z + y) (Pi.single i 1) +
        (X.θbar (intVec z + y) - X.θ (intVec z)) *
          fderiv ℝ P (intVec z + y) (Pi.single i 1) +
        X.θ (intVec z) * (fderiv ℝ P (intVec z + y) (Pi.single i 1) - v i) := by
      rw [(hder y).fderiv]
      simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul, dotL_single]
      ring
    have h1 : |(P (intVec z + y) - P (intVec z)) *
        fderiv ℝ X.θbar (intVec z + y) (Pi.single i 1)| ≤ d * s₁ * (1 / 2) * (Θ / w) := by
      rw [abs_mul]
      exact mul_le_mul (hosc y hy) (abs_partial_bar_le hθ hρ hw hΘ _ _)
        (abs_nonneg _) (by positivity)
    have h2 : |(X.θbar (intVec z + y) - X.θ (intVec z)) *
        fderiv ℝ P (intVec z + y) (Pi.single i 1)| ≤ 3 / 2 * d * (Θ / w) * s₁ := by
      rw [abs_mul]
      refine mul_le_mul (abs_bar_sub_le hθ hρ hw hΘ (intVec z) hy) (hgrad y hy i)
        (abs_nonneg _) ?_
      have := div_nonneg hΘ hw.le
      positivity
    have h3 : |X.θ (intVec z) * (fderiv ℝ P (intVec z + y) (Pi.single i 1) - v i)| ≤
        Θ * (s₂ * (d / 2)) := by
      rw [abs_mul]
      refine mul_le_mul (abs_le_of_isSmoothAt hθ _) ?_ (abs_nonneg _) hΘ
      have h4 := hs₂ y hy 0 zero_mem_closedCell
      rw [add_zero] at h4
      have h5 : |fderiv ℝ P (intVec z + y) (Pi.single i 1) - v i| ≤
          eucDist (vecGrad P (intVec z + y)) v :=
        (norm_le_pi_norm (vecGrad P (intVec z + y) - v) i).trans (norm_le_eucDist _ _)
      refine h5.trans (h4.trans (mul_le_mul_of_nonneg_left ?_ hs₂0))
      have h6 : eucDist y 0 ≤ √(d : ℝ) * (1 / 2) := by
        rw [eucDist, sub_zero, Real.sqrt_le_left (by positivity), mul_pow,
          Real.sq_sqrt d.cast_nonneg]
        calc vecNormSq y ≤ ∑ _i : Fin d, (1 / 2 : ℝ) ^ 2 := by
              simp only [vecNormSq, vecDot]
              refine Finset.sum_le_sum fun j _ => ?_
              have := hy j
              rw [abs_le] at this
              nlinarith
          _ = d * (1 / 2) ^ 2 := by simp
      have h7 : √(d : ℝ) ≤ d := by
        rw [Real.sqrt_le_left d.cast_nonneg]; nlinarith
      refine h6.trans ?_
      linarith
    rw [e]
    refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add h1 h2) h3).trans ?_)
    have h4 : 0 ≤ (d : ℝ) * Θ * s₂ := by positivity
    have e2 : d * s₁ * (1 / 2) * (Θ / w) + 3 / 2 * d * (Θ / w) * s₁ + Θ * (s₂ * (d / 2)) =
        2 * d * Θ * (s₁ / w) + d * Θ * s₂ / 2 := by ring
    rw [e2, hM]
    linear_combination (3 / 2) * h4
  have hβL := abs_sub_le_of_partial (f := β) convex_closedCell
    (fun y _ => (hder y).differentiableAt) hM0 hbound a.point_mem b.point_mem
  have hT := abs_taylorError_sub_le hρ hw hΘ hθ z a b
  set D : ℝ := X.Φ (intVec z) - P (intVec z) with hD
  have e : ∀ c : Terminal d n, X.residualMean z c =
      D * X.taylorError z c - (β c.point - X.θ (intVec z) * P (intVec z) +
        X.θ (intVec z) * P (intVec z)) := by
    intro c
    simp only [CutData.residualMean, CutData.taylorError, hβ, ← hP, ← hv, dotL_apply, hD]
    ring
  have hE0 : 0 ≤ eucDist a.point b.point := eucDist_nonneg _ _
  rw [e, e]
  have e2 : D * X.taylorError z a - (β a.point - X.θ (intVec z) * P (intVec z) +
        X.θ (intVec z) * P (intVec z)) - (D * X.taylorError z b -
        (β b.point - X.θ (intVec z) * P (intVec z) + X.θ (intVec z) * P (intVec z))) =
      D * (X.taylorError z a - X.taylorError z b) - (β a.point - β b.point) := by ring
  rw [e2]
  have h8 : |D * (X.taylorError z a - X.taylorError z b)| ≤
      |D| * (3 / 2 * d ^ 2 * (Θ / w ^ 2) * eucDist a.point b.point) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hT (abs_nonneg _)
  have h9 : |β a.point - β b.point| ≤ d * M * eucDist a.point b.point := by
    refine hβL.trans (mul_le_mul_of_nonneg_left (norm_le_eucDist _ _) ?_)
    exact mul_nonneg d.cast_nonneg hM0
  refine (abs_sub _ _).trans ((add_le_add h8 h9).trans ?_)
  rw [hM]
  have h10 : 0 ≤ |D| * (d ^ 2 * (Θ / w ^ 2) * eucDist a.point b.point) := by
    have := div_nonneg hΘ (sq_nonneg w)
    positivity
  have h11 : 0 ≤ (d : ℝ) ^ 2 * Θ * s₂ * eucDist a.point b.point := by positivity
  have h12 : 0 ≤ (d : ℝ) ^ 2 * Θ * (s₁ / w) * eucDist a.point b.point := by
    have := div_nonneg hs10 hw.le
    positivity
  have e3 : 2 * (d : ℝ) ^ 2 * Θ * (|D| / w ^ 2 + s₁ / w + s₂) * eucDist a.point b.point =
      |D| * (3 / 2 * d ^ 2 * (Θ / w ^ 2) * eucDist a.point b.point) +
      d * (2 * d * Θ * (s₁ / w + s₂)) * eucDist a.point b.point +
      |D| * (d ^ 2 * (Θ / w ^ 2) * eucDist a.point b.point) / 2 := by ring
  rw [e3]
  linarith

/-- The Lipschitz bound of the residual voltage by the cell suprema of `PF = ∇PΦ`. -/
theorem hasLipBound_residual_resLip (hd : 2 ≤ d) (X : CutData d n m) (hρ : IsBump X.ρ)
    (hPs : ContDiff ℝ ∞ X.meanPot) {PF : Vec d → Vec d} (hPF : vecGrad X.meanPot = PF)
    (hF : ContDiff ℝ ∞ PF) (z : Fin d → ℤ) (hw : 0 < w) (hΘ : 0 ≤ Θ) (hθ : IsSmoothAt w Θ X.θ) :
    HasLipBound (X.residualMean z) (2 * d ^ 2 * Θ *
      resLip 1 1 w (X.Φ (intVec z) - X.meanPot (intVec z)) PF z) := by
  have h := hasLipBound_residualMean hd X hρ hPs w Θ z hw hΘ hθ (d * (cellSup PF z).toReal)
    (cellLip PF z) (fun y hy => ?_) (fun y hy y' hy' => ?_) (cellLip_nonneg _ _)
  · have e : resLip 1 1 w (X.Φ (intVec z) - X.meanPot (intVec z)) PF z =
        |X.Φ (intVec z) - X.meanPot (intVec z)| / w ^ 2 + d * (cellSup PF z).toReal / w +
          cellLip PF z := by rw [resLip, one_mul, one_mul]
    rwa [e]
  · have h1 : ‖PF (intVec z + y)‖ ≤ (cellSup PF z).toReal :=
      norm_le_cellSup hF z (add_mem_cellAt z hy)
    rw [hPF, Real.sqrt_le_left (by positivity)]
    have h4 : vecNormSq (PF (intVec z + y)) ≤ d * ‖PF (intVec z + y)‖ ^ 2 := by
      simp only [vecNormSq, vecDot]
      refine (Finset.sum_le_sum (g := fun _ => ‖PF (intVec z + y)‖ ^ 2) fun i _ => ?_).trans
        (by simp)
      rw [← sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm (PF (intVec z + y)) i) 2
    have h5 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    refine h4.trans ?_
    rw [mul_pow]
    exact mul_le_mul (by nlinarith) (pow_le_pow_left₀ (norm_nonneg _) h1 2) (sq_nonneg _)
      (sq_nonneg _)
  · rw [hPF]
    exact eucDist_le_cellLip hF z hy hy'

/-- The values of `squarePoint` scaled towards the center stay in the cell. -/
theorem smul_mem_closedCell {p : Vec d} (hp : p ∈ closedCell d) {s : ℝ} (hs : |s| ≤ 1) :
    s • p ∈ closedCell d := fun i => by
  rw [Pi.smul_apply, smul_eq_mul, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans (hp i)

/-- The face error of `ξ G` on a cell, by the cell suprema of `G`. -/
theorem exists_currentNormSq_faceError_le (d : ℕ) (hd : 1 ≤ d) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ (n : ℕ) (ξ : Vec d → ℝ) (G : Vec d → Vec d) (w Θ : ℝ) (z : Fin d → ℤ), 0 < w → 0 ≤ Θ →
      IsSmoothAt w Θ ξ → ContDiff ℝ ∞ G →
      currentNormSq (fun a : Terminal d n => faceFlux (fun y => ξ y • G y) z a -
          flatCurrent (ξ (intVec z) • G (intVec z)) a) ≤
        c * Θ ^ 2 * resLip 1 1 w 0 G z ^ 2 := by
  obtain ⟨c, hc, h⟩ := FaceValues.proof d hd
  refine ⟨c * (2 * d * d ^ 2), by positivity, fun n ξ G w Θ z hw hΘ hξ hG => ?_⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set V : Vec d → Vec d := fun y => ξ y • G y with hV
  have hVs : ContDiff ℝ ∞ V := hξ.contDiff.smul hG
  set R : ℝ := resLip 1 1 w 0 G z with hR
  have hR0 : 0 ≤ R := resLip_nonneg zero_le_one zero_le_one hw _ _ _
  have hpt : ∀ u ∈ closedCell d,
      ∑ i, vecNormSq (fderiv ℝ V (intVec z + u) (Pi.single i 1)) ≤ d * (d * (Θ * R) ^ 2) := by
    intro u hu
    set x : Vec d := intVec z + u with hx
    have hmem : x ∈ cellAt (intVec z) := add_mem_cellAt z hu
    have hsup : ∀ {f : Vec d → Vec d}, ContDiff ℝ ∞ f → ‖f x‖ ≤ (cellSup f z).toReal :=
      fun hf => norm_le_cellSup hf z hmem
    have hi : ∀ i, ‖fderiv ℝ V x (Pi.single i 1)‖ ≤ Θ * R := by
      intro i
      have e : fderiv ℝ V x (Pi.single i 1) = ξ x • fderiv ℝ G x (Pi.single i 1) +
          (fderiv ℝ ξ x (Pi.single i 1)) • G x := by
        have h1 := fderiv_smul (𝕜 := ℝ) (hξ.contDiff.differentiable (by simp) x)
          (hG.differentiable (by simp) x)
        change fderiv ℝ V x = _ at h1
        rw [h1]
        rfl
      have h2 : (cellSup (fun y => fderiv ℝ G y (Pi.single i 1)) z).toReal ≤ cellLip G z := by
        refine le_trans ?_ (le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ =>
          ENNReal.toReal_nonneg) hd1)
        exact Finset.single_le_sum (f := fun j =>
          (cellSup (fun y => fderiv ℝ G y (Pi.single j 1)) z).toReal)
          (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)
      have h3 : (cellSup G z).toReal / w ≤ d * (cellSup G z).toReal / w :=
        div_le_div_of_nonneg_right (le_mul_of_one_le_left ENNReal.toReal_nonneg hd1) hw.le
      have eR : R = d * (cellSup G z).toReal / w + cellLip G z := by
        rw [hR, resLip, one_mul, one_mul, abs_zero, zero_div, zero_add]
      rw [e, eR]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_add, add_comm]
      refine add_le_add ?_ ?_
      · refine (mul_le_mul (abs_partial_le hξ hw x i) (hsup hG) (norm_nonneg _)
          (div_nonneg hΘ hw.le)).trans ?_
        rw [div_mul_eq_mul_div, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left ENNReal.toReal_nonneg hd1) hΘ) hw.le
      · exact mul_le_mul (abs_le_of_isSmoothAt hξ x)
          ((hsup (contDiff_partial hG i)).trans h2) (norm_nonneg _) hΘ
    refine (Finset.sum_le_sum (g := fun _ => d * (Θ * R) ^ 2) fun i _ => ?_).trans (by simp)
    have h4 : vecNormSq (fderiv ℝ V x (Pi.single i 1)) ≤
        d * ‖fderiv ℝ V x (Pi.single i 1)‖ ^ 2 := by
      simp only [vecNormSq, vecDot]
      refine (Finset.sum_le_sum (g := fun _ => ‖fderiv ℝ V x (Pi.single i 1)‖ ^ 2)
        fun j _ => ?_).trans (by simp)
      rw [← sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm (fderiv ℝ V x (Pi.single i 1)) j) 2
    exact h4.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hi i) 2)
      d.cast_nonneg)
  set B : ℝ := d * (d * (Θ * R) ^ 2) with hB
  have hB0 : 0 ≤ B := by positivity
  have hint : ∀ a : Terminal d n, (∫ t in closedCell d, ∫ s in (0 : ℝ)..1,
      ∑ i, vecNormSq (fderiv ℝ V (intVec z + s • squarePoint a t) (Pi.single i 1))) ≤ B := by
    intro a
    have h1 : ∀ t ∈ closedCell d, ‖∫ s in (0 : ℝ)..1,
        ∑ i, vecNormSq (fderiv ℝ V (intVec z + s • squarePoint a t) (Pi.single i 1))‖ ≤ B := by
      intro t ht
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B) fun s hs => ?_).trans
        (by simp)
      rw [Set.uIoc_of_le zero_le_one] at hs
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => vecNormSq_nonneg _)]
      refine hpt _ (smul_mem_closedCell (squarePoint_mem a ht) ?_)
      rw [abs_of_pos hs.1]
      exact hs.2
    have h2 := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (by rw [K9.volume_closedCell]; exact ENNReal.one_lt_top) h1
    rw [measureReal_def, K9.volume_closedCell, ENNReal.toReal_one, mul_one] at h2
    exact (le_abs_self _).trans h2
  have h3 := h n V z hVs
  change currentNormSq (fun a : Terminal d n => faceFlux V z a - flatCurrent (V (intVec z)) a) ≤ _
  refine h3.trans ?_
  have h4 : ∑ a : Terminal d n, contactArea d n * (∫ t in closedCell d, ∫ s in (0 : ℝ)..1,
      ∑ i, vecNormSq (fderiv ℝ V (intVec z + s • squarePoint a t) (Pi.single i 1))) ≤
      2 * d * B := by
    refine (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hint a)
      (pow_nonneg (mesh_pos n).le _)).trans_eq ?_
    rw [← Finset.sum_mul]
    exact congrArg (· * B) (sum_contactArea (d := d) (n := n))
  refine (mul_le_mul_of_nonneg_left h4 hc).trans_eq ?_
  rw [hB]
  ring

/-! ## The cells far from the faces -/

/-- Where `ξ` vanishes together with its derivative around a far cell, the strip vanishes. -/
theorem far_cell (X : CutData d n m) (hρ : IsBump X.ρ)
    (hξ : Continuous X.θ) (z : Fin d → ℤ)
    (h0 : ∀ y : Vec d, (∀ i, |y i - z i| ≤ 11 / 2) → X.θ y = 0 ∧ fderiv ℝ X.θ y = 0)
    (a : Terminal d n) :
    X.stripVolt z a - X.slopeVolt z a = 0 ∧ X.stripCurrent z a - X.slopeCurrent z a = 0 ∧
      X.θ (intVec z) = 0 := by
  have hz : ∀ i, |intVec z i - z i| ≤ 11 / 2 := fun i => by
    simp only [intVec, sub_self, abs_zero]
    norm_num
  have hθz : X.θ (intVec z) = 0 := (h0 _ hz).1
  have hbar : X.θbar (intVec z + a.point) = 0 := by
    have h := abs_mean_sub_le (ρ := X.ρ) hρ hξ (x := intVec z + a.point) (c := 0) (M := 0)
      fun t ht => by
        have h1 := norm_le_one_of_vecNormSq ht
        have h2 : X.θ (intVec z + a.point - t) = 0 := by
          refine (h0 _ fun i => ?_).1
          have h3 := a.point_mem i
          have h4 := (norm_le_pi_norm t i).trans h1
          rw [Real.norm_eq_abs] at h4
          have e : (intVec z + a.point - t) i - z i = a.point i - t i := by
            simp only [Pi.sub_apply, Pi.add_apply, intVec]
            ring
          rw [e]
          exact (abs_sub _ _).trans (by linarith)
        rw [h2, sub_zero, abs_zero]
    rw [sub_zero] at h
    exact abs_nonpos_iff.1 h
  have hgrad : vecGrad X.θ (intVec z) = 0 := by
    funext i
    simp only [vecGrad, (h0 _ hz).2, _root_.zero_apply, Pi.zero_apply]
  have hslope : X.slopeVolt z a = 0 := by
    simp only [CutData.slopeVolt, hgrad, cellFlatVolt, vecDot, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, mul_zero]
  have hshift : X.shift z a = 0 := by
    by_contra hne
    obtain ⟨z', w', hq, hdist⟩ := CutCorrection.exists_of_transferCurrent_ne_zero hne
    obtain ⟨y, hy, hint⟩ : ∃ y ∈ closedCell d, vecDot
        (cellFlux X.ρ X.c (X.H z') z' (intVec w' + y)) (vecGrad X.θ (intVec w' + y)) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hq (setIntegral_eq_zero_of_forall_eq_zero hcon)
    have hflux : cellFlux X.ρ X.c (X.H z') z' (intVec w' + y) ≠ 0 := fun h => hint (by
      rw [h]
      exact zero_dotProduct _)
    have hg : fderiv ℝ X.θ (intVec w' + y) ≠ 0 := fun h => hint (by
      have e : vecGrad X.θ (intVec w' + y) = 0 := by
        funext i
        simp only [vecGrad, h, _root_.zero_apply, Pi.zero_apply]
      rw [e]
      exact dotProduct_zero _)
    refine hg (h0 _ fun i => ?_).2
    have h1 := CutCorrection.abs_sub_le_of_cellFlux_ne_zero hρ hflux i
    have h2 := hy i
    have e : (intVec w' + y) i = (w' i : ℝ) + y i := rfl
    rw [e] at h1 ⊢
    have h3 : |w' i - z' i| ≤ 2 := by
      have h4 : |((w' i : ℝ) - z' i)| ≤ 2 := by
        have := abs_le.1 h1
        have := abs_le.1 h2
        rw [abs_le]
        constructor <;> linarith
      exact_mod_cast h4
    have h5 : |z i - w' i| ≤ 5 := by
      have h6 := hdist i
      have h7 := abs_le.1 h3
      have h8 : |z i - z' i| ≤ 3 := h6.trans (by omega)
      have h9 := abs_le.1 h8
      rw [abs_le]
      omega
    have h10 : |((z i : ℝ) - w' i)| ≤ 5 := by exact_mod_cast h5
    have := abs_le.1 h10
    have := abs_le.1 h2
    rw [abs_le]
    constructor <;> linarith
  have hface : faceFlux (fun y => X.θ y • X.meanFlux y) z a = 0 := by
    have h1 : ∀ t ∈ closedCell d, X.θ (intVec z + squarePoint a t) = 0 := by
      intro t ht
      refine (h0 _ fun i => ?_).1
      have h2 := squarePoint_mem a ht i
      have e : (intVec z + squarePoint a t) i - z i = squarePoint a t i := by
        simp only [Pi.add_apply, intVec]
        ring
      rw [e]
      linarith
    unfold faceFlux
    refine mul_eq_zero_of_right _ (setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_)
    simp only [h1 t ht, zero_smul]
    exact zero_dotProduct _
  refine ⟨?_, ?_, hθz⟩
  · rw [hslope, sub_zero, CutData.stripVolt, hbar, zero_mul]
  · rw [stripCurrent_sub_slopeCurrent, hbar, hshift, hface]
    ring

/-- The multiplier of a strip vanishes with its derivative around a cell far from the faces. -/
theorem eq_zero_of_far {z₀ z : Fin d → ℤ} {L : ℕ} {M : ℕ → ℝ} (hξ : IsStrip z₀ L w M ξ)
    (hz : z ∈ cubeCells z₀ L) (hz' : z ∉ nearCells z₀ L (4 * w + 6)) (y : Vec d)
    (hy : ∀ i, |y i - z i| ≤ 11 / 2) : ξ y = 0 ∧ fderiv ℝ ξ y = 0 := by
  have h1 : y ∈ innerBox z₀ L (4 * w + 1) :=
    mem_innerBox_of_far hz hz' hy (by ring_nf; exact le_rfl)
  have h2 : ∀ᶠ y' in nhds y, ξ y' = 0 := by
    have h3 : Metric.ball y 1 ⊆ innerBox z₀ L (4 * w) := by
      intro y' hy' i
      have h4 := h1 i
      have h5 : |y' i - y i| < 1 := by
        rw [Metric.mem_ball, dist_eq_norm] at hy'
        have h6 := (norm_le_pi_norm (y' - y) i).trans_lt hy'
        rwa [Real.norm_eq_abs] at h6
      have h7 := abs_lt.1 h5
      constructor <;> linarith [h4.1, h4.2]
    exact Filter.mem_of_superset (Metric.ball_mem_nhds y one_pos) fun y' hy' =>
      hξ.eq_zero y' (h3 hy')
  refine ⟨h2.self_of_nhds, ?_⟩
  have h8 : ξ =ᶠ[nhds y] fun _ => 0 := h2
  rw [h8.fderiv_eq]
  exact fderiv_const_apply 0

end HDHC.X7
