module

public import HDHC.Defs.Compact.Minimum
public import HDHC.Proofs.Exterior.TrialPrices
public import HDHC.Proofs.Walk.StationaryCancellation.Flat
public import HDHC.Proofs.Exterior.StripLocal.Moments
public import HDHC.Proofs.Exterior.StripLocal.Residual

/-!
# The price of one cell of a strip

Helper of `StripLocal.Stmt`. In one sample, a cell near the faces is priced by the five pairs of
`price_strip_le`: the first two stay as they are, the third is bounded by a power of the weight, the
fourth by a power of the weight times the norm of the residual voltage, and the fifth is a flat
load. A cell far from the faces is the flat load alone.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.X7

open TrialLoad

variable {d n m : ℕ}

/-- The fifth pair is below the weight times `loadPrice`. -/
theorem flat_le_load {S : Type} [MeasurableSpace S] (F : Level d n S) (x : Sample d S)
    (b : Vec d → BlockVec d) (y : Contact d n → ℝ) (h : (Fin d → ℤ) → Terminal d n → ℝ)
    (z : Fin d → ℤ) {H : ℝ} (hH : 1 ≤ H) (hz : IsZeroTotal (h z)) :
    ENNReal.ofReal (centeredPrice F.U (F.field x z)
        (fun a => cellFlatVolt (b (intVec z)).1 a + cellVolt y z a)
        (fun a => flatCurrent (b (intVec z)).2 a + h z a)) ≤
      ENNReal.ofReal (H ^ (1 : ℝ)) * loadPrice F x b y h z := by
  have h0 : IsZeroTotal (fun a => flatCurrent (b (intVec z)).2 a + h z a) := by
    unfold IsZeroTotal
    rw [Finset.sum_add_distrib, WalkW10.sum_flatCurrent, hz, add_zero]
  rw [centeredPrice_of_isZeroTotal F.U _ _ h0]
  refine le_mul_of_one_le_left zero_le ?_
  rw [ENNReal.one_le_ofReal, Real.rpow_one]
  exact hH

/-- A cell far from the faces carries only the correction. -/
theorem cell_far (X : CutData d n m) (hρ : IsBump X.ρ) (hξ : Continuous X.θ) (z : Fin d → ℤ)
    (h0 : ∀ y : Vec d, (∀ i, |y i - z i| ≤ 11 / 2) → X.θ y = 0 ∧ fderiv ℝ X.θ y = 0)
    (y : Contact d n → ℝ) (h : Terminal d n → ℝ) {b : BlockVec d} (hb : b = 0) :
    (fun a => X.stripVolt z a - X.slopeVolt z a + cellVolt y z a) =
        (fun a => cellFlatVolt b.1 a + cellVolt y z a) ∧
      (fun a => X.stripCurrent z a - X.slopeCurrent z a + h a) =
        fun a => flatCurrent b.2 a + h a := by
  have h1 := fun a => far_cell X hρ hξ z h0 a
  subst hb
  constructor
  · funext a
    rw [(h1 a).1]
    simp [cellFlatVolt, vecDot]
  · funext a
    rw [(h1 a).2.1]
    simp [flatCurrent, vecDot]

/-- A cell near the faces. -/
theorem cell_near [NeZero d] {A : CellMap d n} (hn : IsNetwork A) (hi : IsIrreducible A)
    (X : CutData d n m) (z : Fin d → ℤ) (y : Contact d n → ℝ) (h : Terminal d n → ℝ)
    {U H K e w Θ kp cF c3 c4 : ℝ} (hd2 : 2 ≤ d) (hH1 : 1 ≤ H) (hK : 0 < 2 * K) (hkp0 : 0 ≤ kp)
    (hcF : 0 ≤ cF)
    (hprice : ∀ (ℓ r : Terminal d n → ℝ) (b : ℝ), 0 ≤ b → HasLipBound ℓ b →
      centeredPrice U A ℓ r ≤ kp * H ^ kp * (b ^ 2 + currentNormSq r))
    (hface : ∀ (ξ : Vec d → ℝ) (G : Vec d → Vec d) (w Θ : ℝ) (z : Fin d → ℤ), 0 < w → 0 ≤ Θ →
      IsSmoothAt w Θ ξ → ContDiff ℝ ∞ G →
      currentNormSq (fun a : Terminal d n => faceFlux (fun y => ξ y • G y) z a -
          flatCurrent (ξ (intVec z) • G (intVec z)) a) ≤
        cF * Θ ^ 2 * resLip 1 1 w 0 G z ^ 2)
    (hρ : IsBump X.ρ) (hsm : IsSmoothAt w Θ X.θ) (hw0 : 0 < w) (hΘ0 : 0 ≤ Θ) (hwsq : U ≤ w ^ 2)
    (hbb : vecNormSq X.a + vecNormSq X.c ≤ (2 * K) ^ e * U)
    (hPs : ContDiff ℝ ∞ X.meanPot) (hF : ContDiff ℝ ∞ (vecGrad X.meanPot))
    (hG : ContDiff ℝ ∞ X.meanFlux)
    (hc3 : kp * (4 * (d : ℝ) ^ 4 + 9 / 2 * d ^ 3) * Θ ^ 2 = c3)
    (hc4 : kp * (4 * (d : ℝ) ^ 4 + cF) * Θ ^ 2 = c4)
    (hs : ∑ k, (chainTerm X.L X.K k).sign * X.termPot k (intVec z) =
      X.Φ (intVec z) - X.meanPot (intVec z)) :
    ENNReal.ofReal (centeredPrice U A (fun a => X.stripVolt z a - X.slopeVolt z a + cellVolt y z a)
        (fun a => X.stripCurrent z a - X.slopeCurrent z a + h a)) ≤
      5 * (ENNReal.ofReal (centeredPrice U A
            (fun a => X.θbar (intVec z + a.point) * (X.v (glue z a) - X.cellValue z))
            (fun a => X.θbar (intVec z + a.point) * X.H z a)) +
        ENNReal.ofReal (centeredPrice U A
            (fun a => (X.θ (intVec z) - X.θbar (intVec z + a.point)) * cellFlatVolt X.a a)
            (fun a => (X.θ (intVec z) - X.θbar (intVec z + a.point)) * flatCurrent X.c a +
              X.shift z a)) +
        ENNReal.ofReal (c3 * (2 * K) ^ e) * ENNReal.ofReal (H ^ kp) +
        ENNReal.ofReal c4 * (ENNReal.ofReal (H ^ kp) * stripG w
          (X.Φ (intVec z) - X.meanPot (intVec z)) (vecGrad X.meanPot) X.meanFlux z) +
        ENNReal.ofReal (centeredPrice U A
          (fun a => cellFlatVolt (-(X.θ (intVec z) • vecGrad X.meanPot (intVec z))) a +
            cellVolt y z a)
          (fun a => flatCurrent (-(X.θ (intVec z) • X.meanFlux (intVec z))) a + h a))) := by
  have hd1 : 1 ≤ d := by omega
  have hsplit := price_strip_le hn hi U X z y h hs
  dsimp only at hsplit
  set p1 := centeredPrice U A
    (fun a => X.θbar (intVec z + a.point) * (X.v (glue z a) - X.cellValue z))
    (fun a => X.θbar (intVec z + a.point) * X.H z a) with hp1'
  set e' : Terminal d n → ℝ := fun a =>
    (X.θ (intVec z) - X.θbar (intVec z + a.point)) * cellFlatVolt X.a a with he'
  set p2 := centeredPrice U A e' (fun a =>
    (X.θ (intVec z) - X.θbar (intVec z + a.point)) * flatCurrent X.c a + X.shift z a) with hp2'
  set p3 := centeredPrice U A e' (fun a =>
    (X.θ (intVec z) - X.θbar (intVec z + a.point)) * flatCurrent X.c a) with hp3'
  set p4 := centeredPrice U A (X.residualMean z) (faceErr X z) with hp4'
  set p5 := centeredPrice U A
    (fun a => cellFlatVolt (-(X.θ (intVec z) • vecGrad X.meanPot (intVec z))) a + cellVolt y z a)
    (fun a => flatCurrent (-(X.θ (intVec z) • X.meanFlux (intVec z))) a + h a) with hp5'
  have hp10 : 0 ≤ p1 := centeredPrice_nonneg hn hi _ _ _
  have hp20 : 0 ≤ p2 := centeredPrice_nonneg hn hi _ _ _
  have hp30 : 0 ≤ p3 := centeredPrice_nonneg hn hi _ _ _
  have hp40 : 0 ≤ p4 := centeredPrice_nonneg hn hi _ _ _
  have hp50 : 0 ≤ p5 := centeredPrice_nonneg hn hi _ _ _
  have hH0 : 0 ≤ H ^ kp := Real.rpow_nonneg (by linarith) _
  have hc30 : 0 ≤ c3 := by rw [← hc3]; positivity
  have hc40 : 0 ≤ c4 := by rw [← hc4]; positivity
  have hKe : 0 ≤ (2 * K) ^ e := Real.rpow_nonneg hK.le _
  have h3 : ENNReal.ofReal p3 ≤
      ENNReal.ofReal (c3 * (2 * K) ^ e) * ENNReal.ofReal (H ^ kp) := by
    have hΘw : 0 ≤ Θ / w := div_nonneg hΘ0 hw0.le
    have hlip := hasLipBound_flatDiff (n := n) hρ hsm hw0 hΘ0 hd1 X.a z
    have hcur := currentNormSq_flatDiff_le (n := n) hρ hsm hw0 hΘ0 X.c z
    have h2 : p3 ≤ kp * H ^ kp * ((2 * d ^ 2 * (Θ / w) * √(vecNormSq X.a)) ^ 2 +
        (3 / 2 * d * (Θ / w)) ^ 2 * (2 * d * vecNormSq X.c)) := by
      have h4 := hprice e' (fun a => (X.θ (intVec z) - X.θbar (intVec z + a.point)) *
        flatCurrent X.c a) (2 * d ^ 2 * (Θ / w) * √(vecNormSq X.a))
        (mul_nonneg (mul_nonneg (by positivity) hΘw) (Real.sqrt_nonneg _)) hlip
      exact h4.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hcur) (mul_nonneg hkp0 hH0))
    have hn1 := vecNormSq_nonneg X.a
    have hn2 := vecNormSq_nonneg X.c
    have h5 : (2 * d ^ 2 * (Θ / w) * √(vecNormSq X.a)) ^ 2 +
        (3 / 2 * d * (Θ / w)) ^ 2 * (2 * d * vecNormSq X.c) ≤
        (4 * (d : ℝ) ^ 4 + 9 / 2 * d ^ 3) * Θ ^ 2 * (2 * K) ^ e := by
      have h6 : (vecNormSq X.a + vecNormSq X.c) / w ^ 2 ≤ (2 * K) ^ e := by
        rw [div_le_iff₀ (pow_pos hw0 2)]
        exact hbb.trans (mul_le_mul_of_nonneg_left hwsq hKe)
      have h7 : (2 * d ^ 2 * (Θ / w) * √(vecNormSq X.a)) ^ 2 +
          (3 / 2 * d * (Θ / w)) ^ 2 * (2 * d * vecNormSq X.c) ≤
          (4 * (d : ℝ) ^ 4 + 9 / 2 * d ^ 3) * Θ ^ 2 *
            ((vecNormSq X.a + vecNormSq X.c) / w ^ 2) := by
        have h8 : 0 ≤ 4 * (d : ℝ) ^ 4 * Θ ^ 2 * (vecNormSq X.c / w ^ 2) :=
          mul_nonneg (by positivity) (div_nonneg hn2 (sq_nonneg _))
        have h9 : 0 ≤ 9 / 2 * (d : ℝ) ^ 3 * Θ ^ 2 * (vecNormSq X.a / w ^ 2) :=
          mul_nonneg (by positivity) (div_nonneg hn1 (sq_nonneg _))
        have e1 : (4 * (d : ℝ) ^ 4 + 9 / 2 * d ^ 3) * Θ ^ 2 *
            ((vecNormSq X.a + vecNormSq X.c) / w ^ 2) =
            (2 * d ^ 2 * (Θ / w)) ^ 2 * vecNormSq X.a +
            (3 / 2 * d * (Θ / w)) ^ 2 * (2 * d * vecNormSq X.c) +
            (4 * (d : ℝ) ^ 4 * Θ ^ 2 * (vecNormSq X.c / w ^ 2) +
              9 / 2 * (d : ℝ) ^ 3 * Θ ^ 2 * (vecNormSq X.a / w ^ 2)) := by
          field_simp
          ring
        rw [mul_pow, Real.sq_sqrt hn1, e1]
        linarith only [h8, h9]
      exact h7.trans (mul_le_mul_of_nonneg_left h6 (by positivity))
    have h10 : p3 ≤ c3 * (2 * K) ^ e * H ^ kp := by
      refine h2.trans ((mul_le_mul_of_nonneg_left h5 (mul_nonneg hkp0 hH0)).trans_eq ?_)
      rw [← hc3]
      ring
    rw [← ENNReal.ofReal_mul (mul_nonneg hc30 hKe)]
    exact ENNReal.ofReal_le_ofReal h10
  have h4 : ENNReal.ofReal p4 ≤ ENNReal.ofReal c4 * (ENNReal.ofReal (H ^ kp) * stripG w
      (X.Φ (intVec z) - X.meanPot (intVec z)) (vecGrad X.meanPot) X.meanFlux z) := by
    set R1 := resLip 1 1 w (X.Φ (intVec z) - X.meanPot (intVec z)) (vecGrad X.meanPot) z with hR1
    set R2 := resLip 1 1 w 0 X.meanFlux z with hR2
    have hR10 : 0 ≤ R1 := resLip_nonneg zero_le_one zero_le_one hw0 _ _ _
    have hlip := hasLipBound_residual_resLip hd2 X hρ hPs rfl hF z hw0 hΘ0 hsm
    have hfe : currentNormSq (faceErr X z) ≤ cF * Θ ^ 2 * R2 ^ 2 := by
      have h1 := hface X.θ X.meanFlux w Θ z hw0 hΘ0 hsm hG
      have e1 : faceErr X z = fun a : Terminal d n =>
          -(faceFlux (fun v => X.θ v • X.meanFlux v) z a -
            flatCurrent (X.θ (intVec z) • X.meanFlux (intVec z)) a) := by
        funext a
        unfold faceErr
        ring
      have e2 : ∀ r : Terminal d n → ℝ, currentNormSq (fun a => -r a) = currentNormSq r := by
        intro r
        unfold currentNormSq
        exact Finset.sum_congr rfl fun a _ => by rw [norm_neg]
      rw [e1, e2]
      exact h1
    have h2 : p4 ≤ kp * H ^ kp * ((2 * d ^ 2 * Θ * R1) ^ 2 + currentNormSq (faceErr X z)) :=
      hprice (X.residualMean z) (faceErr X z) (2 * d ^ 2 * Θ * R1)
        (mul_nonneg (by positivity) hR10) hlip
    have h6 : p4 ≤ c4 * (H ^ kp * (R1 ^ 2 + R2 ^ 2)) := by
      refine h2.trans ?_
      have h7 : (2 * d ^ 2 * Θ * R1) ^ 2 + currentNormSq (faceErr X z) ≤
          (4 * (d : ℝ) ^ 4 + cF) * Θ ^ 2 * (R1 ^ 2 + R2 ^ 2) := by
        have h8 : 0 ≤ 4 * (d : ℝ) ^ 4 * Θ ^ 2 * R2 ^ 2 := by positivity
        have h9 : 0 ≤ cF * Θ ^ 2 * R1 ^ 2 :=
          mul_nonneg (mul_nonneg hcF (sq_nonneg _)) (sq_nonneg _)
        have e1 : (4 * (d : ℝ) ^ 4 + cF) * Θ ^ 2 * (R1 ^ 2 + R2 ^ 2) =
            (2 * d ^ 2 * Θ * R1) ^ 2 + cF * Θ ^ 2 * R2 ^ 2 +
              (4 * (d : ℝ) ^ 4 * Θ ^ 2 * R2 ^ 2 + cF * Θ ^ 2 * R1 ^ 2) := by ring
        rw [e1]
        linarith only [hfe, h8, h9]
      refine (mul_le_mul_of_nonneg_left h7 (mul_nonneg hkp0 hH0)).trans_eq ?_
      rw [← hc4]
      ring
    have e3 : stripG w (X.Φ (intVec z) - X.meanPot (intVec z)) (vecGrad X.meanPot) X.meanFlux z =
        ENNReal.ofReal (R1 ^ 2 + R2 ^ 2) := by
      rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      rfl
    rw [e3, ← ENNReal.ofReal_mul hH0, ← ENNReal.ofReal_mul hc40]
    exact ENNReal.ofReal_le_ofReal h6
  refine (ENNReal.ofReal_le_ofReal hsplit).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5), ENNReal.ofReal_ofNat]
  refine mul_le_mul_right ?_ _
  rw [ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg hp10 hp20) hp30) hp40) hp50,
    ENNReal.ofReal_add (add_nonneg (add_nonneg hp10 hp20) hp30) hp40,
    ENNReal.ofReal_add (add_nonneg hp10 hp20) hp30, ENNReal.ofReal_add hp10 hp20]
  exact add_le_add (add_le_add (add_le_add le_rfl h3) h4) le_rfl

end HDHC.X7
