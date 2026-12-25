module

public import HDHC.Proofs.Exterior.OneLevelCube.Cut
public import HDHC.Proofs.Exterior.ReturnedMean
public import HDHC.Proofs.Exterior.TrialDifference
public import HDHC.Proofs.Exterior.TrialMeasurable
public import HDHC.Proofs.Exterior.TrialParts
public import HDHC.Proofs.Compact.FieldIdentities.Environment

/-!
# The trial pair of `OneLevelCube.Stmt`

The trial pair is the flat pair, plus the first cut of the minimizing pair, plus the returned bands
of the lengths `2^j`, `j < N`. It is admissible, and it differs from the minimizing pair by the two
parts of the first cut, the bands with the multipliers `r_j - 1`, and the remainder of length `2^N`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.X4

open MeanPotential

variable {d n : ℕ} {S : Type} [MeasurableSpace S]

/-- The data of the first cut in one sample. -/
@[expose] noncomputable def cutData (ρ θ : Vec d → ℝ) (b : BlockVec d) (v : Contact d n → ℝ)
    (H : (Fin d → ℤ) → Terminal d n → ℝ) : CutData d n 0 :=
  ⟨ρ, ρ, θ, b.1, b.2, v, H, fun _ => 1, fun i => i.elim0⟩

/-- The voltage of the trial pair. -/
@[expose] noncomputable def trialVolt (ρ θ : Vec d → ℝ) (r : ℕ → Vec d → ℝ) (N : ℕ)
    (b : BlockVec d) (v : Contact d n → ℝ) (H : (Fin d → ℤ) → Terminal d n → ℝ)
    (z : Fin d → ℤ) (a : Terminal d n) : ℝ :=
  flatVolt b.1 z a +
    cellVolt ((cutData ρ θ b v H).voltage (cutData ρ θ b v H).meanPot) z a +
    ∑ j ∈ Finset.range N, cellVolt (bandVolt (r j) (bandPot ρ 1 (2 ^ j) (potential b.1 v))) z a

/-- The current of the trial pair. -/
@[expose] noncomputable def trialCurrent (ρ θ : Vec d → ℝ) (r : ℕ → Vec d → ℝ) (N : ℕ)
    (b : BlockVec d) (v : Contact d n → ℝ) (H : (Fin d → ℤ) → Terminal d n → ℝ)
    (z : Fin d → ℤ) (a : Terminal d n) : ℝ :=
  flatCurrent b.2 a + (cutData ρ θ b v H).current z a +
    ∑ j ∈ Finset.range N, bandCurrent (r j)
      (bandTensor ρ 1 (2 ^ j) 0 (potential b.1 v) (fluxField ρ b.2 H)) z a

variable {ρ θ : Vec d → ℝ} {r : ℕ → Vec d → ℝ} {N : ℕ} {b : BlockVec d}
  {v : Contact d n → ℝ} {H : (Fin d → ℤ) → Terminal d n → ℝ}

/-- What `ReturnedMean.Stmt` gives for the bands of one sample. -/
theorem returned_bands (hd : 2 ≤ d) (hρ : IsBump ρ) (hH : IsCurrentField H) (b : BlockVec d)
    (v : Contact d n → ℝ) :
    let Φ := potential b.1 v
    let J := fluxField ρ b.2 H
    (∀ j : ℕ, ContDiff ℝ ∞ (bandPot ρ 1 (2 ^ j) Φ) ∧
      (∀ i, ContDiff ℝ ∞ fun y => bandTensor ρ 1 (2 ^ j) 0 Φ J y i) ∧
      ∀ y, rowDiv (bandTensor ρ 1 (2 ^ j) 0 Φ J) y =
        kernelMean ρ (((2 : ℝ) ^ j) • (1 : Mat d)) J y -
          kernelMean ρ ((2 * (2 : ℝ) ^ j) • (1 : Mat d)) J y) ∧
    (∀ (j : ℕ) (z₀ : Fin d → ℤ) (L : ℕ) (w : ℝ) (r : Vec d → ℝ), 0 < w → ContDiff ℝ ∞ r →
      (∀ y ∉ innerBox z₀ L w, r y = 0) →
      IsCorrection (cubeCells z₀ L : Set (Fin d → ℤ))
        (bandVolt (n := n) r (bandPot ρ 1 (2 ^ j) Φ))
        (bandCurrent r (bandTensor ρ 1 (2 ^ j) 0 Φ J))) ∧
    ∀ r : ℕ → Vec d → ℝ, (∀ j, ContDiff ℝ ∞ (r j)) → ∀ (N : ℕ) z (a : Terminal d n),
      -kernelMean ρ 1 Φ (intVec z + a.point) +
          ∑ j ∈ Finset.range N, cellVolt (bandVolt (r j) (bandPot ρ 1 (2 ^ j) Φ)) z a =
        ∑ j ∈ Finset.range N,
            cellVolt (bandVolt (fun y => r j y - 1) (bandPot ρ 1 (2 ^ j) Φ)) z a -
          kernelMean ρ (((2 : ℝ) ^ N) • (1 : Mat d)) Φ (intVec z + a.point) ∧
      -faceFlux (kernelMean ρ 1 J) z a +
          ∑ j ∈ Finset.range N, bandCurrent (r j) (bandTensor ρ 1 (2 ^ j) 0 Φ J) z a =
        ∑ j ∈ Finset.range N,
            bandCurrent (fun y => r j y - 1) (bandTensor ρ 1 (2 ^ j) 0 Φ J) z a -
          faceFlux (kernelMean ρ (((2 : ℝ) ^ N) • (1 : Mat d)) J) z a := by
  intro Φ J
  have h := ReturnedMean.proof d n ρ ρ b.1 b.2 v H 1 1 (fun _ => 0) hd hρ hρ hH
    Matrix.PosDef.one one_pos (fun _ => by simp [IsSkewMat])
  dsimp only at h
  simp only [mul_one, pow_zero, one_smul] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun j => ?_, h2, h3⟩
  obtain ⟨hf, hs, hrest⟩ := h1 j
  refine ⟨hf, hs, fun y => ?_⟩
  rw [(hrest y).2, pow_succ']

theorem isAdmissible_cutData (hρ : IsBump ρ) (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (hH : IsCurrentField H) : (cutData ρ θ b v H).IsAdmissible where
  bump_ρ := hρ
  bump_χ := hρ
  contDiff := hθ
  hasCompactSupport := hθc
  isCurrentField := hH
  posDef _ := Matrix.PosDef.one
  isSkew i := i.elim0

/-- The trial pair is admissible, when the first multiplier vanishes near the boundary. -/
theorem exists_isAdmissiblePair_trial (hd : 2 ≤ d) : ∃ r₀ : ℝ, 0 ≤ r₀ ∧
    ∀ (n : ℕ) (ρ θ : Vec d → ℝ) (r : ℕ → Vec d → ℝ) (N : ℕ) (b : BlockVec d)
      (v : Contact d n → ℝ) (H : (Fin d → ℤ) → Terminal d n → ℝ) (z₀ : Fin d → ℤ) (L : ℕ),
      1 ≤ L → IsBump ρ → IsCurrentField H → ContDiff ℝ ∞ θ → HasCompactSupport θ →
      (∀ y ∉ innerBox z₀ L r₀, θ y = 0) → (∀ j, ContDiff ℝ ∞ (r j)) →
      (∀ (j : ℕ), ∀ y ∉ innerBox z₀ L (2 ^ j), r j y = 0) →
      IsAdmissiblePair (cubeCells z₀ L) b (trialVolt ρ θ r N b v H)
        (trialCurrent ρ θ r N b v H) := by
  obtain ⟨r₀, hr₀, h⟩ := TrialDifference.proof d hd
  refine ⟨r₀, hr₀, fun n ρ θ r N b v H z₀ L hL hρ hH hθ hθc hθ0 hr hr0 => ?_⟩
  have h1 := (h n 0 (fun _ => 0) (fun _ => cutData ρ θ b v H) ρ b.1 b.2 z₀ L hL
    (fun _ => ⟨isAdmissible_cutData hρ hθ hθc hH, rfl, rfl, rfl⟩) (fun _ => hθ0)).1
  simp only [Nat.reduceAdd, Fin.sum_univ_one, Prod.mk.eta] at h1
  have h2 := returned_bands hd hρ hH b v
  dsimp only at h2
  exact h1.add_corrections (Finset.range N) fun j _ =>
    h2.2.1 j z₀ L (2 ^ j) (r j) (by positivity) (hr j) (hr0 j)

theorem continuous_squarePoint_add (z : Fin d → ℤ) (a : Terminal d n) :
    Continuous fun t : Vec d => intVec z + squarePoint a t :=
  continuous_const.add (K9.continuous_squarePoint a)

theorem faceFlux_sub {V W : Vec d → Vec d} (hV : Continuous V) (hW : Continuous W)
    (z : Fin d → ℤ) (a : Terminal d n) :
    faceFlux (fun y => V y - W y) z a = faceFlux V z a - faceFlux W z a := by
  have hc : ∀ {G : Vec d → Vec d}, Continuous G → IntegrableOn
      (fun t => vecDot (G (intVec z + squarePoint a t)) a.normal) (closedCell d) := by
    intro G hG
    have h1 := hG.comp (continuous_squarePoint_add z a)
    have h2 : Continuous fun t => vecDot (G (intVec z + squarePoint a t)) a.normal :=
      continuous_finsetSum _ fun i _ => ((continuous_apply i).comp h1).mul continuous_const
    refine h2.continuousOn.integrableOn_compact ?_
    exact CutCorrection.isCompact_closedCell d
  simp only [faceFlux]
  rw [← mul_sub, ← integral_sub (hc hV) (hc hW)]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem vecDot_add_right' (p x y : Vec d) : vecDot p (x + y) = vecDot p x + vecDot p y := by
  simp only [vecDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem current_cutData (ρ θ : Vec d → ℝ) (b : BlockVec d) (v : Contact d n → ℝ)
    (H : (Fin d → ℤ) → Terminal d n → ℝ) (z : Fin d → ℤ) (a : Terminal d n) :
    (cutData ρ θ b v H).current z a =
      kernelMean ρ 1 θ (intVec z + a.point) * (H z a - flatCurrent b.2 a) +
        cutShift ρ θ b.2 H z a + faceFlux (cutB ρ θ (fluxField ρ b.2 H)) z a -
        faceFlux (fun y => θ y • kernelMean ρ 1 (fluxField ρ b.2 H) y) z a := by
  have e : (cutData ρ θ b v H).termField none = cutB ρ θ (fluxField ρ b.2 H) := by
    funext x
    change cutField ρ none 1 0 θ (cutData ρ θ b v H).Φ (cutData ρ θ b v H).F
      (fluxField ρ b.2 H) x = _
    simp only [cutField, zero_mulVec, smul_zero, zero_add, driftField, optMean, sub_zero, cutB]
  have hs : ∑ k : Option (Fin 0 × Bool),
      (chainTerm (cutData ρ θ b v H).L (cutData ρ θ b v H).K k).sign *
        faceFlux ((cutData ρ θ b v H).termField k) z a =
      faceFlux (cutB ρ θ (fluxField ρ b.2 H)) z a := by
    rw [Fintype.sum_option, Finset.univ_eq_empty, Finset.sum_empty, add_zero, e]
    exact one_mul _
  unfold CutData.current
  rw [hs]
  rfl

/-- The difference of the trial pair and the minimizing pair. -/
theorem trial_sub (hd : 2 ≤ d) (hρ : IsBump ρ) (hθ : ContDiff ℝ ∞ θ) (hH : IsCurrentField H)
    (hr : ∀ j, ContDiff ℝ ∞ (r j)) (z : Fin d → ℤ) (a : Terminal d n) :
    trialVolt ρ θ r N b v H z a - cellVolt v z a =
      partAVolt ρ θ b.1 v z a + partBVolt ρ θ b.1 v z a +
        ∑ j ∈ Finset.range N,
          cellVolt (bandVolt (fun y => r j y - 1) (bandPot ρ 1 (2 ^ j) (potential b.1 v))) z a -
        kernelMean ρ (((2 : ℝ) ^ N) • (1 : Mat d)) (potential b.1 v) (intVec z + a.point) ∧
    trialCurrent ρ θ r N b v H z a - H z a =
      partACurrent ρ θ H z a + partBCurrent ρ θ b.2 H z a +
        ∑ j ∈ Finset.range N, bandCurrent (fun y => r j y - 1)
          (bandTensor ρ 1 (2 ^ j) 0 (potential b.1 v) (fluxField ρ b.2 H)) z a -
        faceFlux (kernelMean ρ (((2 : ℝ) ^ N) • (1 : Mat d)) (fluxField ρ b.2 H)) z a := by
  have h := (returned_bands hd hρ hH b v).2.2 r hr N z a
  obtain ⟨h1, h2⟩ := h
  constructor
  · have ev : cellVolt ((cutData ρ θ b v H).voltage (cutData ρ θ b v H).meanPot) z a =
        kernelMean ρ 1 θ (intVec z + a.point) * (v (glue z a) -
          vecDot b.1 (intVec z + a.point) -
          kernelMean ρ 1 (potential b.1 v) (intVec z + a.point)) := by
      change kernelMean ρ 1 θ (glue z a).point * (v (glue z a) - vecDot b.1 (glue z a).point -
        kernelMean ρ 1 (potential b.1 v) (glue z a).point) = _
      rw [glue_point]
    have eA : partAVolt ρ θ b.1 v z a = (kernelMean ρ 1 θ (intVec z + a.point) - 1) *
        (v (glue z a) - (vecDot b.1 (intVec z) + potential b.1 v (intVec z))) := rfl
    have eB : partBVolt ρ θ b.1 v z a = (kernelMean ρ 1 θ (intVec z + a.point) - 1) *
        (-(vecDot b.1 a.point) + potential b.1 v (intVec z) -
          kernelMean ρ 1 (potential b.1 v) (intVec z + a.point)) := by
      simp only [partBVolt, partBFun, cutXi, add_sub_cancel_left]
    have ec : cellVolt v z a = v (glue z a) := rfl
    have ef : flatVolt b.1 z a = vecDot b.1 (intVec z) + vecDot b.1 a.point :=
      vecDot_add_right' _ _ _
    rw [trialVolt, ev, eA, eB, ec, ef, vecDot_add_right']
    linear_combination h1
  · have hJ : Continuous (fluxField ρ b.2 H) := (FieldFlux.contDiff_fluxField hρ b.2 H).continuous
    have hPJ : Continuous (kernelMean ρ 1 (fluxField ρ b.2 H)) :=
      (contDiff_kernelMean hρ posDef_one' hJ.locallyIntegrable).continuous
    have e : faceFlux (fun y => θ y • kernelMean ρ 1 (fluxField ρ b.2 H) y) z a =
        faceFlux (kernelMean ρ 1 (fluxField ρ b.2 H)) z a -
          faceFlux (fun y => (1 - θ y) • kernelMean ρ 1 (fluxField ρ b.2 H) y) z a := by
      rw [← faceFlux_sub (n := n) hPJ (show Continuous fun y =>
        (1 - θ y) • kernelMean ρ 1 (fluxField ρ b.2 H) y from
          (continuous_const.sub hθ.continuous).smul hPJ)]
      congr 1
      funext y
      rw [sub_smul, one_smul, sub_sub_cancel]
    rw [trialCurrent, current_cutData, e, partACurrent, partBCurrent, cutXi]
    linear_combination h2

end HDHC.X4
