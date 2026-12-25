module

public import HDHC.Proofs.Exterior.BandTail.Loads

/-!
# The terms of a strip are linear in the load

Helper of `StripLocal.Stmt`, and of the wide strips. The minimizing pair and the data of C10 are
linear in the load and in the two solutions, so the statement follows for every load from the loads
with `𝒢_U(b) = 1`; for `𝒢_U(b) = 0` the load is zero, the solutions are constants by (6.19) and all
terms of the strip vanish.

The first lemmas on the fields and `isMinimizer_smul` are in `Proofs/Exterior/BandTail/Loads.lean`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff
open HDHC.X6 (potential_smul pairCurrent_smul)

namespace HDHC.X7

open PairFields FieldInterp

variable {d n : ℕ}

/-! ## The fields are linear -/

theorem vecGrad_smul (t : ℝ) (f : Vec d → ℝ) : vecGrad (t • f) = t • vecGrad f := by
  funext x i
  simp only [vecGrad, fderiv_const_smul_field, Pi.smul_apply, _root_.smul_apply]

theorem flatCurrent_smul (t : ℝ) (c : Vec d) (a : Terminal d n) :
    flatCurrent (t • c) a = t * flatCurrent c a := by
  simp only [flatCurrent, vecDot, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

theorem cellFlux_smul (t : ℝ) (ρ : Vec d → ℝ) (c : Vec d) (h : Terminal d n → ℝ)
    (z : Fin d → ℤ) (x : Vec d) : cellFlux ρ (t • c) (t • h) z x = t • cellFlux ρ c h z x := by
  simp only [cellFlux, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [flatCurrent_smul]
  congr 1
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem fluxField_smul (t : ℝ) (ρ : Vec d → ℝ) (c : Vec d)
    (H : (Fin d → ℤ) → Terminal d n → ℝ) :
    fluxField ρ (t • c) (t • H) = t • fluxField ρ c H := by
  funext x
  simp only [fluxField, Pi.smul_apply]
  rw [← tsum_const_smul'' t]
  exact tsum_congr fun z => cellFlux_smul t ρ c (H z) z x

variable {S : Type}

/-! ## The data of C10 -/

/-- The data of C10 for the load and the solutions multiplied by `t`. -/
def scaled {m : ℕ} (X : CutData d n m) (t : ℝ) : CutData d n m :=
  { X with a := t • X.a, c := t • X.c, v := t • X.v, H := t • X.H }

theorem minCut_smul {m : ℕ} (F : Level d n S) (ρ χ θ : Vec d → ℝ) (b : BlockVec d)
    (u₁ u₂ : Sample d S → Contact d n → ℝ) (L : Fin (m + 1) → Mat d)
    (K : Fin m → Bool → Mat d) (t : ℝ) (x : Sample d S) :
    minCut F ρ χ θ (t • b) (t • u₁) (t • u₂) L K x =
      scaled (minCut F ρ χ θ b u₁ u₂ L K x) t := by
  have h1 : (t • u₁) x + (t • u₂) x = t • (u₁ x + u₂ x) := by
    simp only [Pi.smul_apply, smul_add]
  have h2 : pairCurrent F ((t • u₁) x) ((t • u₂) x) x = t • pairCurrent F (u₁ x) (u₂ x) x :=
    pairCurrent_smul F t (u₁ x) (u₂ x) x
  simp only [minCut, scaled, h1, h2, Prod.smul_fst, Prod.smul_snd]

theorem kernelMean_smul_fun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (χ : Vec d → ℝ)
    (L : Mat d) (t : ℝ) (g : Vec d → E) : kernelMean χ L (t • g) = t • kernelMean χ L g := by
  funext x
  simp only [kernelMean, Pi.smul_apply]
  rw [← integral_smul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => smul_comm _ _ _)

theorem optMean_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (χ : Vec d → ℝ)
    (o : Option (Mat d)) (t : ℝ) (g : Vec d → E) : optMean χ o (t • g) = t • optMean χ o g := by
  cases o with
  | none => rfl
  | some L => exact kernelMean_smul_fun χ L t g

theorem meanDiff_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (χ : Vec d → ℝ)
    (o : Option (Mat d)) (L' : Mat d) (t : ℝ) (g : Vec d → E) (x : Vec d) :
    meanDiff χ o L' (t • g) x = t • meanDiff χ o L' g x := by
  simp only [meanDiff, optMean_smul, kernelMean_smul_fun, Pi.smul_apply, smul_sub]

theorem skewPotential_smul (χ : Vec d → ℝ) (L' : Mat d) (t : ℝ) (D : Vec d → Vec d) (x : Vec d) :
    skewPotential χ L' (t • D) x = t • skewPotential χ L' D x := by
  ext i j
  simp only [skewPotential, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have h : (∫ s in (0 : ℝ)..1, (y j * (t • D) (x - s • y) i - y i * (t • D) (x - s • y) j)) =
      t * ∫ s in (0 : ℝ)..1, (y j * D (x - s • y) i - y i * D (x - s • y) j) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp only [h]
  ring

theorem faceFlux_smul (t : ℝ) (V : Vec d → Vec d) (z : Fin d → ℤ) (a : Terminal d n) :
    faceFlux (t • V) z a = t * faceFlux V z a := by
  have h : ∀ u w : Vec d, vecDot (t • u) w = t * vecDot u w := fun u w => smul_dotProduct t u w
  simp only [faceFlux, Pi.smul_apply, h, integral_const_mul]
  ring

theorem transferCurrent_smul (t : ℝ) (q : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (u : Fin d → ℤ)
    (a : Terminal d n) :
    transferCurrent (fun z w => t * q z w) u a = t * transferCurrent q u a := by
  have h : (∑' z, ∑' w, pathCrossing z w (glue u a).1 a.dir * (t * q z w)) =
      t * ∑' z, ∑' w, pathCrossing z w (glue u a).1 a.dir * q z w := by
    rw [← tsum_mul_left]
    refine tsum_congr fun z => ?_
    rw [← tsum_mul_left]
    exact tsum_congr fun w => by ring
  simp only [transferCurrent, h]
  ring

section

variable {m : ℕ} (X : CutData d n m) (t : ℝ)

theorem scaled_Φ : (scaled X t).Φ = t • X.Φ := potential_smul t X.a X.v

theorem scaled_F : (scaled X t).F = t • X.F := by
  change vecGrad (scaled X t).Φ = _
  rw [scaled_Φ, vecGrad_smul]
  rfl

theorem scaled_J : (scaled X t).J = t • X.J := fluxField_smul t X.ρ X.c X.H

theorem scaled_meanPot : (scaled X t).meanPot = t • X.meanPot := by
  change kernelMean X.χ (X.L (Fin.last m)) (scaled X t).Φ = _
  rw [scaled_Φ, kernelMean_smul_fun]
  rfl

theorem scaled_meanFlux : (scaled X t).meanFlux = t • X.meanFlux := by
  change kernelMean X.χ (X.L (Fin.last m)) (scaled X t).J = _
  rw [scaled_J, kernelMean_smul_fun]
  rfl

theorem scaled_termPot (k : Option (Fin m × Bool)) :
    (scaled X t).termPot k = t • X.termPot k := by
  funext x
  change meanDiff X.χ _ _ (scaled X t).Φ x = _
  rw [scaled_Φ, meanDiff_smul]
  rfl

theorem scaled_termField (k : Option (Fin m × Bool)) :
    (scaled X t).termField k = t • X.termField k := by
  funext x
  change cutField X.χ (chainTerm X.L X.K k).inner (chainTerm X.L X.K k).outer
    (chainTerm X.L X.K k).skew X.θ (scaled X t).Φ (scaled X t).F (scaled X t).J x = _
  have hD : driftField X.χ (chainTerm X.L X.K k).inner (chainTerm X.L X.K k).skew (t • X.F)
      (t • X.J) = t • driftField X.χ (chainTerm X.L X.K k).inner (chainTerm X.L X.K k).skew
        X.F X.J := by
    unfold driftField
    rw [← optMean_smul]
    congr 1
    funext y
    simp only [Pi.smul_apply, mulVec_smul, smul_sub]
  rw [scaled_Φ, scaled_F, scaled_J]
  simp only [cutField, meanDiff_smul, hD, skewPotential_smul, smul_mulVec, smul_assoc,
    ← smul_add]
  rfl

theorem scaled_shift (z : Fin d → ℤ) (a : Terminal d n) :
    (scaled X t).shift z a = t * X.shift z a := by
  have h : ∀ z w : Fin d → ℤ, (∫ y in closedCell d,
      vecDot (cellFlux X.ρ (t • X.c) ((t • X.H) z) z (intVec w + y)) (vecGrad X.θ (intVec w + y)))
      = t * ∫ y in closedCell d,
        vecDot (cellFlux X.ρ X.c (X.H z) z (intVec w + y)) (vecGrad X.θ (intVec w + y)) := by
    intro z w
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    have e : cellFlux X.ρ (t • X.c) ((t • X.H) z) z (intVec w + y) =
        t • cellFlux X.ρ X.c (X.H z) z (intVec w + y) := cellFlux_smul t _ _ _ _ _
    simp only [e]
    exact smul_dotProduct _ _ _
  unfold CutData.shift
  change transferCurrent (fun z w => ∫ y in closedCell d,
    vecDot (cellFlux X.ρ (t • X.c) ((t • X.H) z) z (intVec w + y)) (vecGrad X.θ (intVec w + y)))
    z a = _
  simp only [h]
  exact transferCurrent_smul t _ z a

theorem scaled_stripVolt (z : Fin d → ℤ) (a : Terminal d n) :
    (scaled X t).stripVolt z a = t * X.stripVolt z a := by
  have h1 : (scaled X t).v (glue z a) = t * X.v (glue z a) := rfl
  have h2 : vecDot (scaled X t).a (intVec z) = t * vecDot X.a (intVec z) :=
    smul_dotProduct _ _ _
  have h3 : (scaled X t).θbar = X.θbar := rfl
  unfold CutData.stripVolt
  rw [h1, h2, h3, scaled_meanPot, Pi.smul_apply, smul_eq_mul]
  ring

theorem scaled_slopeVolt (z : Fin d → ℤ) (a : Terminal d n) :
    (scaled X t).slopeVolt z a = t * X.slopeVolt z a := by
  unfold CutData.slopeVolt
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [scaled_termPot, Pi.smul_apply, smul_eq_mul]
  change (chainTerm X.L X.K k).sign * _ * cellFlatVolt (vecGrad X.θ (intVec z)) a = _
  ring

theorem scaled_slopeCurrent (z : Fin d → ℤ) (a : Terminal d n) :
    (scaled X t).slopeCurrent z a = t * X.slopeCurrent z a := by
  unfold CutData.slopeCurrent
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [scaled_termField, faceFlux_smul]
  change (chainTerm X.L X.K k).sign * _ = _
  ring

theorem scaled_stripCurrent (z : Fin d → ℤ) (a : Terminal d n) :
    (scaled X t).stripCurrent z a = t * X.stripCurrent z a := by
  have h1 : (scaled X t).H z a = t * X.H z a := rfl
  have h3 : (scaled X t).θbar = X.θbar := rfl
  have h4 : (fun y => (scaled X t).θ y • (scaled X t).meanFlux y) =
      t • fun y => X.θ y • X.meanFlux y := by
    funext y
    rw [scaled_meanFlux]
    change X.θ y • t • X.meanFlux y = t • X.θ y • X.meanFlux y
    rw [smul_smul, smul_smul, mul_comm]
  have h5 : ∑ k, (chainTerm (scaled X t).L (scaled X t).K k).sign *
      faceFlux ((scaled X t).termField k) z a = t * ∑ k, (chainTerm X.L X.K k).sign *
        faceFlux (X.termField k) z a := scaled_slopeCurrent X t z a
  unfold CutData.stripCurrent
  rw [h1, h3, h4, h5, scaled_shift, faceFlux_smul]
  ring

end

/-! ## The zero load -/

theorem potential_const (hd : 1 ≤ d) (κ : ℝ) (y : Vec d) :
    potential (0 : Vec d) (fun _ : Contact d n => κ) y = κ := by
  have hc : ∀ q, cornerValue (corrector (0 : Vec d) (fun _ : Contact d n => κ)) q = κ := by
    intro q
    have h1 : ∀ z : Fin d → ℤ,
        areaMean (cellVolt (corrector (0 : Vec d) (fun _ : Contact d n => κ)) z) = κ := by
      intro z
      have h2 : cellVolt (corrector (0 : Vec d) (fun _ : Contact d n => κ)) z =
          fun a => (0 : Terminal d n → ℝ) a + κ := by
        funext a
        simp [cellVolt, corrector, vecDot]
      have h3 : areaMean (0 : Terminal d n → ℝ) = 0 := by simp [areaMean]
      rw [h2, areaMean_add_const hd, h3, zero_add]
    simp only [cornerValue, h1, Finset.sum_const, card_cornerCells, nsmul_eq_mul]
    rw [Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel_left₀ (by positivity)]
  set z : Fin d → ℤ := fun i => ⌊y i + 1 / 2⌋ with hz
  have hy : y - intVec z ∈ closedCell d := by
    intro i
    have h1 := Int.floor_le (y i + 1 / 2)
    have h2 := Int.lt_floor_add_one (y i + 1 / 2)
    simp only [hz, Pi.sub_apply, intVec, abs_le]
    constructor <;> linarith
  rw [potential_eq, cornerInterp_eq_cellPoly _ hy]
  simp only [cellPoly, hc, ← Finset.sum_mul, sum_cellWeight, one_mul]

/-- For the zero load the two voltages are constants and the current of the pair vanishes, almost
surely. -/
theorem zero_load {S : Type} [MeasurableSpace S] [StandardBorelSpace S] {𝔟 : CompactBase}
    (hd : 3 ≤ d) {c : ℝ} (hc : 1 ≤ c) {V : CellEnv d S} {K : ℝ} (hn : 1 ≤ n) (hK : 1 < K)
    (hV : IsCellEnv 𝔟 K V) {F : Level d n S} (hF : IsLevel V c F)
    {u₁ u₂ : Sample d S → Contact d n → ℝ} (hu : IsMinimizer V F 0 u₁ u₂) :
    ∀ᵐ x ∂V.law, (∃ κ : ℝ, u₁ x + u₂ x = fun _ => κ) ∧
      pairCurrent F (u₁ x) (u₂ x) x = 0 := by
  obtain ⟨s, hs⟩ := LevelEnvironment.proof d 𝔟 c (by omega) hc
  obtain ⟨m, κ₀, hE, -⟩ := hs n S V K hn hK hV F hF.one_le hF.measurable_net hF.inClass
    hF.rate_bounded
  have hET := (EnvironmentTranspose.proof d n s S (F.walkEnv V m κ₀) K F.U hE).1
  have hslope : ∀ σ : ℝ, splitSlope F.T F.Km (0 : BlockVec d).1 (0 : BlockVec d).2 σ = 0 := by
    intro σ
    simp [splitSlope]
  have key : ∀ (E : WalkEnv d n S), E.IsEnvironment s K F.U →
      ∀ u : Sample d S → Contact d n → ℝ, E.IsSolution F.U 0 u →
      ∀ᵐ x ∂E.law, ∀ y y', u x y = u x y' := by
    intro E hE u hsol
    have h0 : E.IsSolution F.U 0 (0 : Sample d S → Contact d n → ℝ) := by
      have h1 := WalkW10.isStationaryPair_smul
        (show IsStationaryPair E.law 0 u (E.physCurrent F.U u) from hsol) 0 0
      have e : E.physCurrent F.U (0 : Sample d S → Contact d n → ℝ) =
          (0 : ℝ) • E.physCurrent F.U u := by
        funext x z
        have hv : cellVolt (0 : Contact d n → ℝ) z = 0 := rfl
        simp only [WalkEnv.physCurrent, zero_smul, Pi.zero_apply]
        rw [hv, mulVec_zero, smul_zero]
      unfold WalkEnv.IsSolution
      rw [e]
      simpa only [zero_smul] using h1
    have h := (StationaryCancellation.proof d s (by omega) n S E K F.U hK.le hF.one_le hE).2 0 u 0
      hsol h0
    filter_upwards [h] with x hx y y'
    have := hx y y'
    simp only [Pi.zero_apply, sub_self] at this
    linarith
  have h1 := key _ hE u₁ (by
    have h := hu.forward
    rw [hslope] at h
    exact h)
  have h2 := key _ hET u₂ (by
    have h := hu.adjoint
    rw [hslope] at h
    exact h)
  replace h2 : ∀ᵐ x ∂V.law, ∀ y y', u₂ x y = u₂ x y' := h2
  replace h1 : ∀ᵐ x ∂V.law, ∀ y y', u₁ x y = u₁ x y' := h1
  filter_upwards [h1, h2, hF.isNetwork] with x hx1 hx2 hnet
  have hne : Nonempty (Terminal d n) :=
    ⟨⟨⟨0, by omega⟩, true, fun _ => ⟨0, by positivity⟩⟩⟩
  obtain ⟨a₀⟩ := hne
  set y₀ : Contact d n := glue 0 a₀ with hy₀
  refine ⟨⟨u₁ x y₀ + u₂ x y₀, funext fun y => ?_⟩, ?_⟩
  · rw [Pi.add_apply, hx1 y y₀, hx2 y y₀]
  funext z
  have hA := (hnet z).1
  have hrow : ∀ i, ∑ j, F.field x z i j = 0 := fun i => by
    simp only [Level.field, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hA.row_sum,
      mul_zero]
  have hcol : ∀ i, ∑ j, F.field x z j i = 0 := fun i => by
    simp only [Level.field, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hA.col_sum,
      mul_zero]
  have h3 : F.field x z *ᵥ cellVolt (u₁ x) z = 0 := by
    funext i
    have : cellVolt (u₁ x) z = fun _ => u₁ x y₀ := funext fun a => hx1 _ _
    rw [this]
    simp only [mulVec, dotProduct, ← Finset.sum_mul, hrow, zero_mul, Pi.zero_apply]
  have h4 : (F.field x z)ᵀ *ᵥ cellVolt (u₂ x) z = 0 := by
    funext i
    have : cellVolt (u₂ x) z = fun _ => u₂ x y₀ := funext fun a => hx2 _ _
    rw [this]
    simp only [mulVec, dotProduct, transpose_apply, ← Finset.sum_mul, hcol, zero_mul,
      Pi.zero_apply]
  simp only [pairCurrent, h3, h4, sub_zero, smul_zero, Pi.zero_apply]

end HDHC.X7
