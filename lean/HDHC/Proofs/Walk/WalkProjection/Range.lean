module

public import HDHC.Proofs.Walk.WalkProjection.Pointwise
public import HDHC.Proofs.Walk.WalkProjection.Near
public import HDHC.Proofs.Walk.WalkProjection.Far
public import HDHC.Statements.Walk.WalkRange

/-!
# The first factor of the projection on a walk record

The sum over the starts of the mass times the mean of `|𝓡| Σ_{z ∈ N(𝓡)} G(z)`, where `G` carries the
costs of the observation, is at most `t² B` up to a loss. Paths with range below `t^{1+δ}` use the
averaged hitting bound of (5.5), the others a high moment of the range. -/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.W8

theorem exists_lintegral_range (hLM : LossMoments.Stmt) (hWR : WalkRange.Stmt) (d : ℕ)
    (s : WalkConst) (b : ℝ) (prof : ℝ → ℝ → ℝ) (q : ℕ) (hd : 1 ≤ d) (kE KN : ℕ) {cE : ℝ}
    (hcE1 : 1 ≤ cE) {δ' : ℝ} (hδ'0 : 0 < δ') (hδ'1 : δ' ≤ 1) :
    ∃ cm : ℝ, ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S]
      (E E' : WalkEnv d n S) (K U : ℝ), 1 ≤ K → 1 ≤ U → E.IsEnvironment s K U →
      E'.IsEnvironment s K U → E'.law = E.law → E'.mass = E.mass →
      (∀ x, E'.weights x = E.weights x) → ∀ (t B : ℝ) (o : Observation d)
      (lo hi : Fin d → ℤ), IsVarianceSetting E K U b t B prof o lo hi →
      ∀ lo' hi' : Fin d → ℤ, (∀ i, ((hi' i : ℝ) - lo' i + 1) ≤ (2 * K * t) ^ b) →
      ∫⁻ x, ∑ y ∈ Finset.Icc lo' hi' ×ˢ (Finset.univ : Finset (FacePlace d n)),
          ENNReal.ofReal ((E'.walk t x).mass y) * (E'.walk t x).lexpectLifetimes q y
            (fun l => ((visitedFinset y l).card : ℝ≥0∞) * ∑ z ∈ rangeNbhd KN y l,
              weighted E kE (2 * cE) (o.cost E.rateBound U t (E.field x) (E.mass x)) x z)
          ∂E.law ≤ lossFactor K t cm (2 + 3 * δ') * ENNReal.ofReal B := by
  classical
  set c1 : ℝ := max s.c 1 with hc1
  have hc11 : 1 ≤ c1 := le_max_right _ _
  obtain ⟨hWRm, hWRh⟩ := hWR d q hd
  obtain ⟨cR, kR, hcR1, hR⟩ := hWRh c1 s.k hc11
  set kbar : ℕ := kR + KN + kE with hkbar
  set b0 : ℝ := max b 0 with hb0
  have hb00 : 0 ≤ b0 := le_max_right _ _
  set e : ℕ := ⌈(2 * d + 3 * d * b0) / δ'⌉₊ with he
  have heδ : 2 * d + 3 * d * b0 ≤ δ' * e := by
    have h1 := Nat.le_ceil ((2 * d + 3 * d * b0) / δ')
    rw [← he, div_le_iff₀ hδ'0] at h1
    linarith
  obtain ⟨cJ, hcJ⟩ := hWRm (e + 2 * d + 1)
  set aY : ℝ := max (2 * cE + cR) 1 with haY
  obtain ⟨cn, hnear⟩ := exists_lintegral_near hLM d s b prof hd kE KN kbar cR hcR1 aY
    (le_max_right _ _) hδ'0 hδ'1
  obtain ⟨cf, hfar⟩ := exists_lintegral_far d s b prof kE KN hc11 hcE1 cJ hδ'0 e heδ
  refine ⟨max cn cf + 1, ?_⟩
  intro n S _ _ E E' K U hK hU hE hE'env hE'law hE'mass hE'w t B o lo hi hV lo' hi' hside
  have ht : 1 ≤ t := hU.trans hV.level_le
  have ht0 : 0 < t := by linarith
  have hK0 : (0 : ℝ) < 2 * K := by linarith
  have hU0 : 0 ≤ U := by linarith
  have hM := isMeasurableEnv hE
  set ρ : ℝ := t ^ (1 + δ') with hρ
  have hρ1 : 1 ≤ ρ := Real.one_le_rpow ht (by linarith)
  set L : ℝ := (2 * K * t) ^ b0 with hLdef
  have h2Kt : 1 ≤ 2 * K * t := by
    have h1 : 2 * K ≤ 2 * K * t := le_mul_of_one_le_right hK0.le ht
    linarith
  have hL1 : 1 ≤ L := Real.one_le_rpow h2Kt hb00
  have hsideL : ∀ i, (hi' i : ℝ) - lo' i + 1 ≤ L := fun i =>
    (hside i).trans (Real.rpow_le_rpow_of_exponent_le h2Kt (le_max_left _ _))
  have hL' : ∀ i, (hi' i : ℝ) - lo' i ≤ L := fun i => by linarith [hsideL i]
  have hreg : ∀ᵐ x ∂E.law,
      IsNetworkField U c1 E.rateBound (E.field x) (E.weights x) ∧
      IsSpeedMass c1 s.k (E.field x) (E.weights x) (E.mass x) ∧
      IsNetworkField U c1 E'.rateBound (E'.field x) (E.weights x) ∧
      IsSpeedMass c1 s.k (E'.field x) (E.weights x) (E.mass x) := by
    have h1 := hE'env.isNetworkField
    have h2 := hE'env.isSpeedMass
    rw [hE'law] at h1 h2
    filter_upwards [hE.isNetworkField, hE.isSpeedMass, h1, h2] with x a1 a2 a3 a4
    rw [hE'w] at a3 a4
    rw [hE'mass] at a4
    exact ⟨isNetworkField_mono a1 (le_max_left _ _) (by positivity),
      isSpeedMass_mono a2 (le_max_left _ _) (by positivity) a1.one_le_H,
      isNetworkField_mono a3 (le_max_left _ _) (by positivity),
      isSpeedMass_mono a4 (le_max_left _ _) (by positivity) a3.one_le_H⟩
  set cst : ℝ≥0∞ := ENNReal.ofReal ρ * (ENNReal.ofReal (cR * t) *
    (((2 * KN + 1) ^ d : ℕ) : ℝ≥0∞) *
    ENNReal.ofReal ((((2 * kbar + 1) ^ d : ℕ) : ℝ) ^ aY) *
    (((2 * kE + 1) ^ d : ℕ) : ℝ≥0∞)) with hcst
  set Yf : Sample d S → ℝ≥0∞ := fun x =>
    ((growBox lo' hi' (KN + ⌈ρ⌉₊ + kbar)).sup fun z =>
      ENNReal.ofReal (E.weights x z) ^ aY) * E.totalCost U t o x with hYf
  set Ff : Sample d S → ℝ≥0∞ := fun x => ∑' z, farWeight lo' KN (e + 2 * d) ρ L z *
    ((∑ y ∈ Finset.Icc lo' hi' ×ˢ (Finset.univ : Finset (FacePlace d n)),
      ENNReal.ofReal (E.mass x y)) *
      weighted E kE (2 * cE) (o.cost E.rateBound U t (E.field x) (E.mass x)) x z) with hFf
  have hpt : ∀ᵐ x ∂E.law, ∑ y ∈ Finset.Icc lo' hi' ×ˢ (Finset.univ : Finset (FacePlace d n)),
      ENNReal.ofReal ((E'.walk t x).mass y) * (E'.walk t x).lexpectLifetimes q y
        (fun l => ((visitedFinset y l).card : ℝ≥0∞) * ∑ z ∈ rangeNbhd KN y l,
          weighted E kE (2 * cE) (o.cost E.rateBound U t (E.field x) (E.mass x)) x z) ≤
      cst * Yf x + ENNReal.ofReal (cJ * t ^ (e + 2 * d + 1)) * Ff x := by
    filter_upwards [hreg] with x hx
    obtain ⟨hN, hSM, hN', hSM'⟩ := hx
    refine range_pointwise E E' x s q kE KN kR kbar hkbar (c1 := c1) hcE1 hcR1 (le_max_left _ _)
      ht hU0 o lo' hi' (e + 2 * d) hρ1 (le_trans zero_le_one hL1) hL' hN hSM hE'mass
      (fun y => hcJ n s.k U E'.rateBound c1 c1 (E'.field x) (E.weights x) (E.mass x) hN' hSM' t
        ht y)
      fun z h hz => hR n U E'.rateBound (E'.field x) (E.weights x) (E.mass x) hN' hSM' t ht z h hz
  refine (lintegral_mono_ae hpt).trans ?_
  have hYm : Measurable Yf := by
    have h2 : ∀ A : Finset (Fin d → ℤ), Measurable fun x => A.sup fun z =>
        ENNReal.ofReal (E.weights x z) ^ aY := fun A => by
      induction A using Finset.induction with
      | empty => simp
      | insert a A ha ih =>
        simp only [Finset.sup_insert]
        exact (((hM.weights a).ennreal_ofReal).pow_const _).sup ih
    exact (h2 _).mul (hM.totalCost U t o)
  have hcstt : cst ≠ ∞ := by
    rw [hcst]
    finiteness
  rw [lintegral_add_left (hYm.const_mul _), lintegral_const_mul' _ _ hcstt,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h1 := hnear n S E K U hK hU hE t B o lo hi hV lo' hi' hsideL
  have h2 := hfar n S E K U hK hU hE t B o lo hi hV
    (hreg.mono fun x hx => ⟨hx.1, hx.2.1⟩) lo' hi' hsideL
  have h5 : lossFactor K t cn (2 + 3 * δ') ≤ lossFactor K t (max cn cf) (2 + 3 * δ') :=
    lossFactor_mono hK ht (le_max_left cn cf) le_rfl
  have h6 : lossFactor K t cf 2 ≤ lossFactor K t (max cn cf) (2 + 3 * δ') :=
    lossFactor_mono hK ht (le_max_right cn cf) (by linarith)
  refine (add_le_add (h1.trans (mul_le_mul_left h5 _)) (h2.trans (mul_le_mul_left h6 _))).trans ?_
  rw [← add_mul]
  refine mul_le_mul_left ?_ _
  have h4 : (2 : ℝ≥0∞) ≤ lossFactor K t 1 0 := by
    rw [lossFactor, Real.rpow_one, Real.rpow_zero, mul_one, ← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [← two_mul]
  refine (mul_le_mul_left h4 _).trans (le_of_eq ?_)
  rw [lossFactor_mul hK ht]
  congr 1 <;> ring

end HDHC.W8
