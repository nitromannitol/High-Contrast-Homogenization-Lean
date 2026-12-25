module

public import HDHC.Proofs.Walk.WalkProjection.Ingredients

/-!
# The first factor of the projection, for one sample

For a fixed sample, the sum over the starts is bounded by a near part, with the maximum of the
weights over a deterministic box and the total cost, and a far part, with a summable weight. -/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.W8

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {U : ℝ}

theorem range_pointwise (E E' : WalkEnv d n S) (x : Sample d S) (s : WalkConst) (q : ℕ)
    (kE KN kR kbar : ℕ) (hkbar : kbar = kR + KN + kE) {c1 cE cR cJ aY t : ℝ}
    (hcE1 : 1 ≤ cE) (hcR1 : 1 ≤ cR) (haY : 2 * cE + cR ≤ aY) (ht : 1 ≤ t)
    (hU0 : 0 ≤ U) (o : Observation d) (lo' hi' : Fin d → ℤ) (J : ℕ) {ρ L : ℝ} (hρ1 : 1 ≤ ρ)
    (hL0 : 0 ≤ L) (hL' : ∀ i, (hi' i : ℝ) - lo' i ≤ L)
    (hN : IsNetworkField U c1 E.rateBound (E.field x) (E.weights x))
    (hSM : IsSpeedMass c1 s.k (E.field x) (E.weights x) (E.mass x))
    (hE'mass : E'.mass = E.mass)
    (hcJ : ∀ y : Contact d n, (fieldWalk E'.rateBound (E'.field x) (E.mass x) t).lexpectLifetimes
      q y (fun l => ENNReal.ofReal (rangeSize y l ^ (J + 1))) ≤ ENNReal.ofReal (cJ * t ^ (J + 1)))
    (hR : ∀ (z : Fin d → ℤ) (h : ℝ), WeightBound (E.weights x) kR z h →
      ∑' y, ENNReal.ofReal (E.mass x y) *
          (fieldWalk E'.rateBound (E'.field x) (E.mass x) t).lexpectLifetimes q y
            ({l | z ∈ WalkPath.visited Prod.fst y l}.indicator 1) ≤
        ENNReal.ofReal (cR * t * h ^ cR)) :
    ∑ y ∈ Finset.Icc lo' hi' ×ˢ (Finset.univ : Finset (FacePlace d n)),
        ENNReal.ofReal ((E'.walk t x).mass y) * (E'.walk t x).lexpectLifetimes q y
          (fun l => ((visitedFinset y l).card : ℝ≥0∞) * ∑ z ∈ rangeNbhd KN y l,
            weighted E kE (2 * cE) (o.cost E.rateBound U t (E.field x) (E.mass x)) x z) ≤
      ENNReal.ofReal ρ * (ENNReal.ofReal (cR * t) * (((2 * KN + 1) ^ d : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal ((((2 * kbar + 1) ^ d : ℕ) : ℝ) ^ aY) *
          (((2 * kE + 1) ^ d : ℕ) : ℝ≥0∞)) *
        (((growBox lo' hi' (KN + ⌈ρ⌉₊ + kbar)).sup fun z =>
          ENNReal.ofReal (E.weights x z) ^ aY) * E.totalCost U t o x) +
      ENNReal.ofReal (cJ * t ^ (J + 1)) * ∑' z, farWeight lo' KN J ρ L z *
        ((∑ y ∈ Finset.Icc lo' hi' ×ˢ (Finset.univ : Finset (FacePlace d n)),
          ENNReal.ofReal (E.mass x y)) *
          weighted E kE (2 * cE) (o.cost E.rateBound U t (E.field x) (E.mass x)) x z) := by
  classical
  have ht0 : 0 < t := by linarith
  set Nk : ℕ := (2 * kE + 1) ^ d with hNk
  set NK : ℕ := (2 * KN + 1) ^ d with hNK
  set Nbar : ℕ := (2 * kbar + 1) ^ d with hNbar
  set Y : Finset (Contact d n) := Finset.Icc lo' hi' ×ˢ Finset.univ with hY
  set G1 : (Fin d → ℤ) → Sample d S → ℝ≥0∞ := fun j x =>
    weighted E kE (2 * cE) (o.cost E.rateBound U t (E.field x) (E.mass x)) x j with hG1
  change ∑ y ∈ Y, ENNReal.ofReal ((E'.walk t x).mass y) * (E'.walk t x).lexpectLifetimes q y
    (fun l => ((visitedFinset y l).card : ℝ≥0∞) * ∑ z ∈ rangeNbhd KN y l, G1 z x) ≤ _
  set Z : Sample d S → ℝ≥0∞ := E.totalCost U t o with hZdef
  set Ag : Finset (Fin d → ℤ) := growBox lo' hi' (KN + ⌈ρ⌉₊) with hAg
  set Ab : Finset (Fin d → ℤ) := growBox lo' hi' (KN + ⌈ρ⌉₊ + kbar) with hAb
  set Ymax : Sample d S → ℝ≥0∞ := fun x => Ab.sup fun z => ENNReal.ofReal (E.weights x z) ^ aY
    with hYmax
  set Mm : Sample d S → ℝ≥0∞ := fun x => ∑ y ∈ Y, ENNReal.ofReal (E.mass x y) with hMm
  set w : (Fin d → ℤ) → ℝ≥0∞ := farWeight lo' KN J ρ L with hwdef
  set cst : ℝ≥0∞ := ENNReal.ofReal ρ * (ENNReal.ofReal (cR * t) * (NK : ℝ≥0∞) *
    ENNReal.ofReal ((Nbar : ℝ) ^ aY) * (Nk : ℝ≥0∞)) with hcst
  change _ ≤ cst * (Ymax x * Z x) + ENNReal.ofReal (cJ * t ^ (J + 1)) *
    ∑' z, w z * (Mm x * G1 z x)
  have hY1 : ∀ y ∈ Y, y.1 ∈ Finset.Icc lo' hi' := fun y hy => (Finset.mem_product.1 hy).1
  have hH := hN.one_le_H
  have haY0 : 0 ≤ aY := by linarith
  have hmx : ∀ y, (E'.walk t x).mass y = E.mass x y := fun y => by
    change E'.mass x y = _
    rw [hE'mass]
  have hwalk : E'.walk t x = fieldWalk E'.rateBound (E'.field x) (E.mass x) t := by
    rw [WalkEnv.walk, hE'mass]
  have hfar : ∀ y ∈ Y, (E'.walk t x).lexpectLifetimes q y
      (fun l => ENNReal.ofReal (rangeSize y l ^ (J + 1))) ≤
      ENNReal.ofReal (cJ * t ^ (J + 1)) := fun y _ => by
    rw [hwalk]
    exact hcJ y
  set Nz : (Fin d → ℤ) → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (cR * t) * ENNReal.ofReal (wsum E kR x z) ^ cR with hNz
  have hnear : ∀ z, ∑ y ∈ Y, ENNReal.ofReal ((E'.walk t x).mass y) *
      (E'.walk t x).lexpectLifetimes q y
        ({l | z ∈ WalkPath.visited Prod.fst y l}.indicator 1) ≤ Nz z := fun z => by
    refine (ENNReal.sum_le_tsum Y).trans ?_
    have h := hR z (wsum E kR x z) (weightBound_wsum hH kR z)
    have hw0 : 0 ≤ wsum E kR x z := zero_le_one.trans (one_le_wsum hH _ _)
    have h2 : Nz z = ENNReal.ofReal (cR * t * wsum E kR x z ^ cR) := by
      rw [ENNReal.ofReal_mul (mul_nonneg (by linarith) ht0.le),
        ← ENNReal.ofReal_rpow_of_nonneg hw0 (by linarith)]
    rw [h2, hwalk]
    exact h
  have hsum := sum_lexpect_card_mul_sum_le (E'.walk t x) q (fun z => G1 z x) Y hY1 KN J hρ1
    hL0 hL' hfar hnear
  refine hsum.trans (add_le_add ?_ (le_of_eq ?_))
  swap
  · simp only [hmx, ← hwdef]
    rw [mul_assoc, ← ENNReal.tsum_mul_left]
    exact congrArg _ (tsum_congr fun z => by ring)
  rw [hcst, mul_assoc (ENNReal.ofReal ρ)]
  refine mul_le_mul_right ?_ _
  set Cz : (Fin d → ℤ) → ℝ≥0∞ := fun z => ∑ z' ∈ latticeBox kE z,
    ENNReal.ofReal (o.cost E.rateBound U t (E.field x) (E.mass x) z') with hCz
  have hm0 : ∀ y, 0 ≤ E.mass x y := fun y => (contactArea_pos d n).le.trans (hSM.area_le y)
  have hterm : ∀ z ∈ Ag, G1 z x * ∑ z' ∈ latticeBox KN z, Nz z' ≤
      ENNReal.ofReal (cR * t) * (NK : ℝ≥0∞) * ENNReal.ofReal ((Nbar : ℝ) ^ aY) * Ymax x *
        Cz z := by
    intro z hz
    set h := ENNReal.ofReal (wsum E kbar x z) with hh
    have hh1 : 1 ≤ h := by
      rw [hh, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (one_le_wsum hH kbar z)
    have h1 : G1 z x ≤ h ^ (2 * cE) * Cz z := by
      refine mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
        (wsum_le_wsum hH (self_mem_latticeBox 0 z) (by omega))) (by linarith)) (le_of_eq ?_)
      exact ENNReal.ofReal_sum_of_nonneg fun z' _ => cost_nonneg ht0.le hU0 hN hm0 o z'
    have h2 : ∑ z' ∈ latticeBox KN z, Nz z' ≤
        (NK : ℝ≥0∞) * (ENNReal.ofReal (cR * t) * h ^ cR) := by
      rw [hNK, ← card_latticeBox KN z, ← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun z' hz' => mul_le_mul_right ?_ _
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
        (wsum_le_wsum hH hz' (by omega))) (by linarith)
    have h3 : h ^ (2 * cE) * h ^ cR ≤ ENNReal.ofReal ((Nbar : ℝ) ^ aY) * Ymax x := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by linarith)]
      refine (ENNReal.rpow_le_rpow_of_exponent_le hh1 haY).trans ?_
      have h4 := wsum_rpow_le (E := E) hH kbar z (a := aY)
        haY0 (A := Ab) (by
          intro v hv
          refine mem_growBox.2 fun i => ?_
          have h5 := (mem_growBox.1 hz) i
          have h6 := abs_le.1 ((mem_latticeBox.1 hv) i)
          push_cast at h5 ⊢
          omega)
      rwa [card_latticeBox, ← hNbar, ← ENNReal.ofReal_natCast,
        ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) haY0] at h4
    calc G1 z x * ∑ z' ∈ latticeBox KN z, Nz z'
        ≤ (h ^ (2 * cE) * Cz z) * ((NK : ℝ≥0∞) * (ENNReal.ofReal (cR * t) * h ^ cR)) :=
          mul_le_mul' h1 h2
      _ = ENNReal.ofReal (cR * t) * (NK : ℝ≥0∞) * (h ^ (2 * cE) * h ^ cR) * Cz z := by ring
      _ ≤ ENNReal.ofReal (cR * t) * (NK : ℝ≥0∞) *
          (ENNReal.ofReal ((Nbar : ℝ) ^ aY) * Ymax x) * Cz z :=
          mul_le_mul_left (mul_le_mul_right h3 _) _
      _ = _ := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have h7 : ∑ z ∈ Ag, Cz z ≤ (Nk : ℝ≥0∞) * Z x := by
    refine (sum_sum_latticeBox_le kE Ag _).trans (le_of_eq ?_)
    rw [card_latticeBox, ← hNk]
    rfl
  refine (mul_le_mul_right h7 _).trans (le_of_eq ?_)
  ring

end HDHC.W8
