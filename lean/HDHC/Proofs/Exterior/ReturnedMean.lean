module

public import HDHC.Statements.Exterior.ReturnedMean
public import HDHC.Proofs.Exterior.ReturnedMean.Faces
public import HDHC.Proofs.Compact.MeanPotential
public import HDHC.Proofs.Compact.FieldRegularity

/-!
# `ReturnedMean.Stmt`: returning the last mean, algebra

The row divergence of the tensor of a band is computed from the third clause of `MeanPotential.Stmt`
(C9), and the two identities are telescoping sums.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

namespace X5

variable {d n : ℕ}

/-- The row divergence of a smooth skew tensor has no divergence. -/
theorem divergence_rowDiv_skew {T : Vec d → Mat d} (hT : ∀ i k, ContDiff ℝ ∞ fun y => T y i k)
    (hskew : ∀ y, IsSkewMat (T y)) (x : Vec d) : divergence (rowDiv T) x = 0 := by
  have hfd : ∀ i k, DifferentiableAt ℝ (fderiv ℝ fun y => T y i k) x := fun i k =>
    ((hT i k).fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have hcd : ∀ i k, ContDiff ℝ ∞ fun y => fderiv ℝ (fun y => T y i k) y (Pi.single k 1) :=
    fun i k => ((hT i k).fderiv_right (by simp)).clm_apply contDiff_const
  set H : Fin d → Fin d → ℝ := fun i k =>
    fderiv ℝ (fderiv ℝ fun y => T y i k) x (Pi.single i 1) (Pi.single k 1) with hH
  have hder : ∀ i k, fderiv ℝ (fun y => fderiv ℝ (fun y => T y i k) y (Pi.single k 1)) x
      (Pi.single i 1) = H i k := by
    intro i k
    rw [fderiv_clm_apply (hfd i k) (differentiableAt_const _)]
    simp [hH]
  have hrow : ∀ i, (fun y => rowDiv T y i) =
      fun y => ∑ k, fderiv ℝ (fun y => T y i k) y (Pi.single k 1) := by
    intro i
    funext y
    change ∑ k, fderiv ℝ (fun y' => T y' i) y (Pi.single k 1) k = _
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [fderiv_pi fun k => (hT i k).differentiable (by simp) y]
    rfl
  have hrs : ∀ i, DifferentiableAt ℝ (fun y => rowDiv T y i) x := fun i => by
    rw [hrow i]
    exact (ContDiff.sum fun k _ => hcd i k).differentiable (by simp) x
  have hsum : divergence (rowDiv T) x = ∑ i, ∑ k, H i k := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_pi hrs]
    change fderiv ℝ (fun y => rowDiv T y i) x (Pi.single i 1) = _
    rw [hrow i, fderiv_fun_sum fun k _ => (hcd i k).differentiable (by simp) x,
      _root_.sum_apply]
    exact Finset.sum_congr rfl fun k _ => hder i k
  have hanti : ∀ i k, H k i = -H i k := by
    intro i k
    have e : (fun y => T y k i) = fun y => -(T y i k) := by
      funext y
      have := congrFun (congrFun (hskew y) i) k
      simpa using this
    have e' : fderiv ℝ (fderiv ℝ fun y => T y k i) x =
        -fderiv ℝ (fderiv ℝ fun y => T y i k) x := by
      have e1 : (fderiv ℝ fun y => T y k i) = -fderiv ℝ fun y => T y i k := by
        funext y
        rw [e, fderiv_fun_neg]
        rfl
      rw [e1, fderiv_neg]
    have hsymm := (hT i k).contDiffAt.isSymmSndFDerivAt (x := x)
      (by rw [minSmoothness_of_isRCLikeNormedField]; norm_cast) (Pi.single k 1) (Pi.single i 1)
    simp only [hH, e', _root_.neg_apply]
    rw [hsymm]
  have h1 : ∑ i, ∑ k, H i k = -∑ i, ∑ k, H i k := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => hanti i k
  rw [hsum]
  linarith

theorem contDiff_rowDiv {T : Vec d → Mat d} (hT : ∀ i k, ContDiff ℝ ∞ fun y => T y i k) :
    ContDiff ℝ ∞ (rowDiv T) := by
  refine contDiff_pi.2 fun i => ?_
  have hi : ContDiff ℝ ∞ fun y => T y i := contDiff_pi.2 (hT i)
  change ContDiff ℝ ∞ fun y => ∑ k, fderiv ℝ (fun y' => T y' i) y (Pi.single k 1) k
  refine ContDiff.sum fun k _ => ?_
  exact contDiff_pi.1 ((hi.fderiv_right (by simp)).clm_apply contDiff_const) k

/-- The row divergence of `(r - 1) s`. -/
theorem rowDiv_sub_one_smul {r : Vec d → ℝ} {s : Vec d → Mat d} (hr : ContDiff ℝ ∞ r)
    (hs : ∀ i, ContDiff ℝ ∞ fun y => s y i) (y : Vec d) :
    rowDiv (fun y => (r y - 1) • s y) y = rowDiv (fun y => r y • s y) y - rowDiv s y := by
  funext i
  have h1 : DifferentiableAt ℝ (fun y => r y • s y i) y :=
    (hr.smul (hs i)).differentiable (by simp) y
  have h2 : DifferentiableAt ℝ (fun y => s y i) y := (hs i).differentiable (by simp) y
  have e : (fun y' => ((r y' - 1) • s y') i) = fun y' => r y' • s y' i - s y' i := by
    funext y'
    change (r y' - 1) • s y' i = r y' • s y' i - s y' i
    rw [sub_smul, one_smul]
  have e' : (fun y' => (r y' • s y') i) = fun y' => r y' • s y' i := rfl
  simp only [rowDiv, divergence, Pi.sub_apply, e, e', fderiv_fun_sub h1 h2, _root_.sub_apply,
    Finset.sum_sub_distrib]

/-- The divergence of the row `f K + σ - τ`. -/
theorem divergence_smul_row_add_sub {f : Vec d → ℝ} {v : Vec d} {g h : Vec d → Vec d} {y : Vec d}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) (hh : DifferentiableAt ℝ h y) :
    divergence (fun x => f x • v + g x - h x) y =
      vecDot v (vecGrad f y) + divergence g y - divergence h y := by
  have h1 : DifferentiableAt ℝ (fun x => f x • v) y := hf.smul_const v
  have e : fderiv ℝ (fun x => f x • v + g x - h x) y =
      (fderiv ℝ f y).smulRight v + fderiv ℝ g y - fderiv ℝ h y :=
    (((hf.hasFDerivAt.smul_const v).add hg.hasFDerivAt).sub hh.hasFDerivAt).fderiv
  simp only [divergence, e, _root_.sub_apply, _root_.add_apply,
    ContinuousLinearMap.smulRight_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, vecDot, vecGrad]
  have e' : ∑ i, fderiv ℝ f y (Pi.single i 1) * v i =
      ∑ i, v i * fderiv ℝ f y (Pi.single i 1) := Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [e']

theorem locallyIntegrable_mulVec (K : Mat d) {g : Vec d → Vec d} (hg : LocallyIntegrable g) :
    LocallyIntegrable fun x => K *ᵥ g x := by
  intro x
  obtain ⟨s, hs, hi⟩ := hg x
  exact ⟨s, hs, (Matrix.mulVecLin K).toContinuousLinearMap.integrable_comp hi⟩

/-- The band tensor between two length matrices: it is smooth and skew, and its row divergence is
the difference of the two means of the flux. -/
theorem bandTensor_facts {χ : Vec d → ℝ} (hd : 2 ≤ d) (hχ : IsBump χ) {L L' K' : Mat d}
    (hL : L.PosDef) (hL' : L'.PosDef) (hK : IsSkewMat K') {Φ : Vec d → ℝ}
    (hΦ : LocallyLipschitz Φ) {J : Vec d → Vec d} (hJ : ContDiff ℝ ∞ J)
    (hweak : ∀ g : Vec d → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∫ y, fderiv ℝ g y (J y) = 0) :
    let f : Vec d → ℝ := fun y => kernelMean χ L Φ y - kernelMean χ L' Φ y
    let s : Vec d → Mat d := fun y => f y • K' +
      skewPotential χ L' (driftField χ (some L) K' (vecGrad Φ) J) y -
      skewPotential χ L (driftField χ (some L') K' (vecGrad Φ) J) y
    ContDiff ℝ ∞ f ∧ (∀ i, ContDiff ℝ ∞ fun y => s y i) ∧
      ∀ y, IsSkewMat (s y) ∧ rowDiv s y = kernelMean χ L J y - kernelMean χ L' J y := by
  intro f s
  have hF := MeanPotential.locallyIntegrable_vecGrad hΦ
  have hJi : LocallyIntegrable J := hJ.continuous.locallyIntegrable
  have hΦi : LocallyIntegrable Φ := hΦ.continuous.locallyIntegrable
  have hfL : ∀ M : Mat d, M.PosDef → ContDiff ℝ ∞ (kernelMean χ M Φ) := fun M hM =>
    MeanPotential.contDiff_kernelMean hχ hM hΦi
  have hf : ContDiff ℝ ∞ f := (hfL L hL).sub (hfL L' hL')
  set D0 : Vec d → Vec d := fun x => J x - K' *ᵥ vecGrad Φ x with hD0
  have hKF := locallyIntegrable_mulVec K' hF
  have hD0i : LocallyIntegrable D0 := hJi.sub hKF
  have hD : ∀ M : Mat d, driftField χ (some M) K' (vecGrad Φ) J = kernelMean χ M D0 :=
    fun _ => rfl
  have hDs : ∀ M : Mat d, M.PosDef → ContDiff ℝ ∞ (driftField χ (some M) K' (vecGrad Φ) J) :=
    fun M hM => by rw [hD]; exact MeanPotential.contDiff_kernelMean hχ hM hD0i
  -- the clauses of C9 for the zero cutoff
  have hC9 : ∀ M M' : Mat d, M.PosDef → M'.PosDef →
      (∀ x, divergence (driftField χ (some M) K' (vecGrad Φ) J) x = 0) := by
    intro M M' hM hM'
    have h := (MeanPotential.proof d χ hd hχ).2.2 (some M) M' K' (fun _ => 0) Φ J
      (fun N hN => Option.some.inj hN ▸ hM) hM' hK (fun h => by simp at h) contDiff_const
      HasCompactSupport.zero hΦ hJ hweak
    exact h.2.2.2.1
  have hσ : ∀ M M' : Mat d, M.PosDef → M'.PosDef → ∀ i j, ContDiff ℝ ∞ fun y =>
      skewPotential χ M' (driftField χ (some M) K' (vecGrad Φ) J) y i j :=
    fun M M' hM hM' => MeanPotential.contDiff_skewPotential hχ hM' (hDs M hM)
  have hrow : ∀ M M' : Mat d, M.PosDef → M'.PosDef → ∀ x i,
      divergence (fun y => skewPotential χ M' (driftField χ (some M) K' (vecGrad Φ) J) y i) x =
        kernelMean χ M D0 x i - kernelMean χ M' (kernelMean χ M D0) x i := by
    intro M M' hM hM' x i
    exact MeanPotential.divergence_skewPotential hχ hM' (hDs M hM) (hC9 M M' hM hM') x i
  have hs : ∀ i k, ContDiff ℝ ∞ fun y => s y i k := fun i k =>
    ((hf.mul contDiff_const).add (hσ L L' hL hL' i k)).sub (hσ L' L hL' hL i k)
  refine ⟨hf, fun i => contDiff_pi.2 (hs i), fun y => ⟨?_, ?_⟩⟩
  · have h1 := MeanPotential.isSkewMat_skewPotential χ L'
      (driftField χ (some L) K' (vecGrad Φ) J) y
    have h2 := MeanPotential.isSkewMat_skewPotential χ L
      (driftField χ (some L') K' (vecGrad Φ) J) y
    unfold IsSkewMat at h1 h2 hK ⊢
    simp only [s, transpose_sub, transpose_add, transpose_smul, h1, h2, hK, smul_neg]
    abel
  funext i
  have hrowσ : ∀ M M' : Mat d, M.PosDef → M'.PosDef → DifferentiableAt ℝ
      (fun y => skewPotential χ M' (driftField χ (some M) K' (vecGrad Φ) J) y i) y :=
    fun M M' hM hM' => (contDiff_pi.2 (hσ M M' hM hM' i)).differentiable (by simp) y
  have e : (fun y' => s y' i) = fun y' => f y' • K' i +
      skewPotential χ L' (driftField χ (some L) K' (vecGrad Φ) J) y' i -
      skewPotential χ L (driftField χ (some L') K' (vecGrad Φ) J) y' i := rfl
  have hgrad : vecGrad f y =
      kernelMean χ L (vecGrad Φ) y - kernelMean χ L' (vecGrad Φ) y := by
    rw [← MeanPotential.vecGrad_kernelMean hχ hL hΦ, ← MeanPotential.vecGrad_kernelMean hχ hL' hΦ]
    funext j
    simp only [vecGrad, f, Pi.sub_apply]
    rw [fderiv_fun_sub ((hfL L hL).differentiable (by simp) y)
      ((hfL L' hL').differentiable (by simp) y), _root_.sub_apply]
  have hmean : ∀ M : Mat d, M.PosDef → kernelMean χ M D0 y =
      kernelMean χ M J y - K' *ᵥ kernelMean χ M (vecGrad Φ) y := by
    intro M hM
    have h1 := MeanPotential.clm_kernelMean (Matrix.mulVecLin K').toContinuousLinearMap hχ hM hF y
    simp only [LinearMap.coe_toContinuousLinearMap', mulVecLin_apply] at h1
    rw [h1]
    exact MeanPotential.kernelMean_sub hχ hM hJi hKF y
  have hcomm : kernelMean χ L' (kernelMean χ L D0) y = kernelMean χ L (kernelMean χ L' D0) y :=
    MeanPotential.kernelMean_comm hχ hL hL' hD0i y
  change divergence (fun y' => s y' i) y = _
  rw [e, divergence_smul_row_add_sub (hf.differentiable (by simp) y) (hrowσ L L' hL hL')
    (hrowσ L' L hL' hL), hrow L L' hL hL', hrow L' L hL' hL, hgrad, hcomm, hmean L hL,
    hmean L' hL']
  have hmv : vecDot (K' i) (kernelMean χ L (vecGrad Φ) y - kernelMean χ L' (vecGrad Φ) y) =
      (K' *ᵥ kernelMean χ L (vecGrad Φ) y) i - (K' *ᵥ kernelMean χ L' (vecGrad Φ) y) i := by
    change K' i ⬝ᵥ (_ - _) = _
    rw [dotProduct_sub]
    rfl
  rw [hmv]
  simp only [Pi.sub_apply]
  ring

end X5

open X5

/-- E30a. -/
theorem ReturnedMean.proof : ReturnedMean.Stmt := by
  intro d n ρ χ a c v H A l K' hd hρ hχ hH hA hl hK Φ J f s P
  have hreg := FieldRegularity.proof d n ρ (by omega) hρ
  have hΦ : LocallyLipschitz Φ := (hreg.1 a v).1
  have hJ : ContDiff ℝ ∞ J := (hreg.2 c H).1
  have hweak := (hreg.2 c H).2 hH
  have hP : ∀ j, (P j).PosDef := fun j => hA.smul (by positivity)
  have htwo : ∀ j : ℕ, (2 * (2 ^ j * l)) • A = P (j + 1) := fun j => by
    change _ = (2 ^ (j + 1) * l) • A
    rw [pow_succ]
    congr 1
    ring
  have hband : ∀ j, ContDiff ℝ ∞ (f j) ∧ (∀ i, ContDiff ℝ ∞ fun y => s j y i) ∧
      ∀ y, IsSkewMat (s j y) ∧
        rowDiv (s j) y = kernelMean χ (P j) J y - kernelMean χ (P (j + 1)) J y := by
    intro j
    have h := bandTensor_facts hd hχ (hP j) (hP (j + 1)) (hK j) hΦ hJ hweak
    have ef : f j = fun y => kernelMean χ (P j) Φ y - kernelMean χ (P (j + 1)) Φ y := by
      funext y
      simp only [f, bandPot, htwo, P]
    have es : s j = fun y => f j y • K' j +
        skewPotential χ (P (j + 1)) (driftField χ (some (P j)) (K' j) (vecGrad Φ) J) y -
        skewPotential χ (P j) (driftField χ (some (P (j + 1))) (K' j) (vecGrad Φ) J) y := by
      funext y
      simp only [s, f, bandTensor, htwo, P]
    rw [es, ef]
    exact h
  refine ⟨hband, fun j z₀ L w r hw hr hr0 => ?_, fun r hr N z x => ⟨?_, ?_⟩⟩
  · obtain ⟨-, hs, hsk⟩ := hband j
    set T : Vec d → Mat d := fun y => r y • s j y with hT
    have hTs : ∀ i k, ContDiff ℝ ∞ fun y => T y i k := fun i k =>
      hr.mul (contDiff_pi.1 (hs i) k)
    have hTk : ∀ y, IsSkewMat (T y) := fun y => by
      have h := (hsk y).1
      unfold IsSkewMat at h ⊢
      rw [hT]
      simp only [transpose_smul, h, smul_neg]
    -- a point of a cell outside the cube is outside the inner box, with a neighbourhood
    have hout : ∀ (z : Fin d → ℤ), z ∉ cubeCells z₀ L → ∀ y : Vec d,
        (∀ i, |y i - z i| ≤ 1 / 2) → y ∉ innerBox z₀ L w := by
      intro z hz y hy hin
      obtain ⟨i, hi⟩ : ∃ i, ¬(z₀ i ≤ z i ∧ z i < z₀ i + L) := by
        by_contra h
        refine hz (Fintype.mem_piFinset.2 fun i => Finset.mem_Ico.2 ?_)
        by_contra hi
        exact h ⟨i, hi⟩
      have h1 := abs_le.1 (hy i)
      have h2 := hin i
      rcases not_and_or.1 hi with h | h
      · have h3 : (z i : ℝ) + 1 ≤ z₀ i := by exact_mod_cast (show z i + 1 ≤ z₀ i by omega)
        linarith [h1.2, h2.1]
      · have h3 : (z₀ i : ℝ) + L ≤ z i := by exact_mod_cast (show z₀ i + L ≤ z i by omega)
        linarith [h1.1, h2.2]
    have hclosed : IsClosed (innerBox z₀ L w) := by
      have e : innerBox z₀ L w =
          ⋂ i, (fun y : Vec d => y i) ⁻¹' Set.Icc (z₀ i - 1 / 2 + w) (z₀ i + L - 1 / 2 - w) := by
        ext y
        simp only [innerBox, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Icc]
      rw [e]
      exact isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i)
    have hV : ∀ y ∉ innerBox z₀ L w, rowDiv T y = 0 := by
      intro y hy
      funext i
      have h : (fun y' => T y' i) =ᶠ[nhds y] fun _ => 0 := by
        filter_upwards [hclosed.isOpen_compl.mem_nhds hy] with y' hy'
        simp only [hT, hr0 y' hy', zero_smul]
        rfl
      simp only [rowDiv, divergence, h.fderiv_eq, fderiv_const_apply, _root_.zero_apply,
        Pi.zero_apply, Finset.sum_const_zero]
    refine ⟨isCurrentField_faceFlux (contDiff_infty.1 (contDiff_rowDiv hTs) 1)
      (divergence_rowDiv_skew hTs hTk), fun z hz => ?_, fun z hz => ?_⟩
    · funext y
      exact faceFlux_eq_zero (fun x hx => hV x (hout z hz x hx)) y
    · funext y
      have h1 : (glue z y).point ∉ innerBox z₀ L w := by
        refine hout z hz _ fun i => ?_
        rw [glue_point]
        simpa [intVec] using Terminal.point_mem y i
      simp only [cellVolt, bandVolt, hr0 _ h1, zero_mul, Pi.zero_apply]
  · induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc, ih]
      have ef : f N (intVec z + x.point) = kernelMean χ (P N) Φ (intVec z + x.point) -
          kernelMean χ (P (N + 1)) Φ (intVec z + x.point) := by
        simp only [f, bandPot, htwo, P]
      simp only [cellVolt, bandVolt, glue_point, ef]
      ring
  · have hc : ∀ j, Continuous (kernelMean χ (P j) J) := fun j =>
      (MeanPotential.contDiff_kernelMean hχ (hP j) hJ.continuous.locallyIntegrable).continuous
    have hstep : ∀ j, bandCurrent (r j) (s j) z x =
        bandCurrent (fun y => r j y - 1) (s j) z x +
          (faceFlux (kernelMean χ (P j) J) z x - faceFlux (kernelMean χ (P (j + 1)) J) z x) := by
      intro j
      obtain ⟨-, hs, hsk⟩ := hband j
      have e : (rowDiv fun y => (r j y - 1) • s j y) = fun y =>
          rowDiv (fun y => r j y • s j y) y -
            (kernelMean χ (P j) J y - kernelMean χ (P (j + 1)) J y) := by
        funext y
        rw [rowDiv_sub_one_smul (hr j) hs, (hsk y).2]
      have h1 : Continuous (rowDiv fun y => r j y • s j y) :=
        (contDiff_rowDiv fun i k => (hr j).mul (contDiff_pi.1 (hs i) k)).continuous
      unfold bandCurrent
      rw [e, faceFlux_sub h1 (W := fun y => kernelMean χ (P j) J y - kernelMean χ (P (j + 1)) J y)
        ((hc j).sub (hc (j + 1))), faceFlux_sub (hc j) (hc (j + 1))]
      ring
    have htel : ∑ j ∈ Finset.range N,
        (faceFlux (kernelMean χ (P j) J) z x - faceFlux (kernelMean χ (P (j + 1)) J) z x) =
          faceFlux (kernelMean χ (P 0) J) z x - faceFlux (kernelMean χ (P N) J) z x :=
      Finset.sum_range_sub' (fun j => faceFlux (kernelMean χ (P j) J) z x) N
    rw [Finset.sum_congr rfl fun j _ => hstep j, Finset.sum_add_distrib, htel]
    ring

end HDHC
