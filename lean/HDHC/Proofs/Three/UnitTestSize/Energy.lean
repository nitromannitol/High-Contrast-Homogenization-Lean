module

public import HDHC.Proofs.Walk.Closing
public import HDHC.Proofs.Walk.FluxVariance.Tail

/-!
# The size of a flux observation in one sample

Helpers for `UnitTestSize.Stmt`: `|F|² ≤ (2 / t) B 𝗆`, where `B` is the energy and the mass norm of
the adjoint solution and `𝗆` sums over the starts `p · (y - x₀)` squared times the probability to
reach the data.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.H7

open W8

variable {d n : ℕ} {S : Type} [MeasurableSpace S]

/-- The paths that visit a terminal within one cell of the data. -/
def visitSet (B : Finset (Fin d → ℤ)) (y : Contact d n) :
    Set (List (WalkStep (Fin d → ℤ) (Contact d n))) :=
  {l | ∃ v ∈ WalkPath.positions y l, ∃ z ∈ B, ∀ i, |v.1 i - z i| ≤ 1}

/-- The energy and the mass norm of the adjoint solution of a flux observation. -/
noncomputable def energyTerm (E : WalkEnv d n S) (U t : ℝ) (a c : (Fin d → ℤ) → Vec d)
    (x : Sample d S) : ℝ≥0∞ :=
  (∑' z, ENNReal.ofReal
      (cellE (E.field x) z (E.adjoint U t (.flux a c) x - slopeData a z))) +
    ENNReal.ofReal (1 / t) * massNormSq (E.mass x) (E.adjoint U t (.flux a c) x)

/-- The sum over the starts of the squared slope times the probability to reach the data. -/
noncomputable def massTerm (E : WalkEnv d n S) (t : ℝ) (p x₀ : Vec d)
    (B : Finset (Fin d → ℤ)) (x : Sample d S) : ℝ≥0∞ :=
  ∑' y, ENNReal.ofReal (E.mass x y * vecDot p (y.point - x₀) ^ 2) *
    (E.transpose.walk t x).prob y (visitSet B y)

/-- The second moment of the mark, summed over the starts with the mass, is bounded by the energy
of the adjoint solution; the mark vanishes on the paths that do not come near the data. -/
theorem mark_sq_le {E : WalkEnv d n S} {s : WalkConst} {U t : ℝ} (hd : 1 ≤ d) (hU : 0 ≤ U)
    (ht : 1 ≤ t) {a c : (Fin d → ℤ) → Vec d} {B : Finset (Fin d → ℤ)}
    (hac : ∀ z ∉ B, a z = 0 ∧ c z = 0) {x : Sample d S} (hx : W8.GoodSample E s U x) :
    (∑' y, ENNReal.ofReal (E.mass x y) * (E.transpose.walk t x).lexpect y
        (fun l => ENNReal.ofReal (E.fluxMark U t a c x y l ^ 2)) ≤
      ENNReal.ofReal (2 * t) * energyTerm E U t a c x) ∧
    (∀ y l, (E.transpose.walk t x).pathWeight y l ≠ 0 → E.fluxMark U t a c x y l ≠ 0 →
      l ∈ visitSet B y) ∧
    (E.transpose.walk t x).IsAdmissible ∧
    (∀ y, E.adjoint U t (.flux a c) x y =
      (E.transpose.walk t x).expect y (E.fluxMark U t a c x y)) := by
  classical
  have ht0 : 0 < t := by linarith
  have ha : ∀ z ∉ B, a z = 0 := fun z hz => (hac z hz).1
  have hc : ∀ z ∉ B, c z = 0 := fun z hz => (hac z hz).2
  set W := E.transpose.walk t x with hWdef
  set Z : Contact d n → List (WalkStep (Fin d → ℤ) (Contact d n)) → ℝ :=
    E.fluxMark U t a c x with hZ
  set w : Contact d n → ℝ := E.adjoint U t (.flux a c) x with hw
  have hfacts := W8.mark_facts (A := E.field x) (H := E.weights x) (m := E.mass x) (U := U)
    (κ := E.rateBound) (k := s.k) hd ht hU hx.field hx.mass hx.transposed ha hc W rfl Z
    (fun _ _ => rfl) w (fun _ => rfl)
  obtain ⟨hadm, -, hexp, -, -, hnear⟩ := hfacts
  have hnet : W.net = globalNet (fun z => (E.field x z)ᵀ) := rfl
  have htime : W.time = t := rfl
  have hmass : W.mass = E.mass x := rfl
  have hsrc : ∀ v, W.markSource (slopeData a) (currentData U c) v =
      (Observation.flux a c).source U (E.field x) (E.mass x) v := fun v =>
    markSource_eq_source (fun z => (hx.field.regular z).isNetwork) W hnet hadm.regular ha hc
      U _ v
  have hmean : W.markMean (slopeData a) (currentData U c) = w := by
    funext v
    have h1 : w v = t * W.resolvent
        (fun u => (Observation.flux a c).source U (E.field x) (E.mass x) u / E.mass x u) v := rfl
    rw [h1, KilledWalk.markMean, htime, hmass]
    simp only [hsrc]
  refine ⟨?_, fun y l hl hz => ?_, hadm, hexp⟩
  · have hmk := WalkMark.proof (Fin d → ℤ) (Contact d n) W hadm (slopeData a) (currentData U c)
      (W8.finite_slope_rates W.net hnet ha) (W8.finite_currentData hc U)
    have h1 := hmk.2.1
    rw [htime, hmass, hmean] at h1
    have h4 : ∀ z, W.net.cellEnergy z (fun v => w v - slopeData a z v) =
        ENNReal.ofReal (cellE (E.field x) z (w - slopeData a z)) := fun z =>
      W8.cellEnergy_transposed hd (fun z => (hx.transposed.regular z).isNetwork) W.net hnet z _
    have h5 : energyTerm E U t a c x =
        (∑' z, W.net.cellEnergy z (fun v => w v - slopeData a z v)) +
          ENNReal.ofReal (1 / t) * massNormSq (E.mass x) w := by
      rw [energyTerm, tsum_congr h4]
    rw [h5, ← h1]
    exact le_self_add
  · obtain ⟨v, hv, z, hzB, hvz⟩ := hnear y l hl hz
    exact ⟨v, hv, z, hzB, hvz⟩

theorem sq_observe_le {E : WalkEnv d n S} {s : WalkConst} {U t : ℝ} (hd : 1 ≤ d) (hU : 0 ≤ U)
    (ht : 1 ≤ t) {a c : (Fin d → ℤ) → Vec d} {B : Finset (Fin d → ℤ)}
    (hac : ∀ z ∉ B, a z = 0 ∧ c z = 0) {x : Sample d S} (hx : W8.GoodSample E s U x)
    (p x₀ : Vec d) :
    ‖E.observe U p t (.flux a c) x‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * t⁻¹) * (energyTerm E U t a c x * massTerm E t p x₀ B x) := by
  classical
  have ht0 : 0 < t := by linarith
  have ha : ∀ z ∉ B, a z = 0 := fun z hz => (hac z hz).1
  have hc : ∀ z ∉ B, c z = 0 := fun z hz => (hac z hz).2
  set W := E.transpose.walk t x with hWdef
  set Z : Contact d n → List (WalkStep (Fin d → ℤ) (Contact d n)) → ℝ :=
    E.fluxMark U t a c x with hZ
  set w : Contact d n → ℝ := E.adjoint U t (.flux a c) x with hw
  obtain ⟨hsecond, hnear, hadm, hexp⟩ := mark_sq_le hd hU ht hac hx
  have hmass : W.mass = E.mass x := rfl
  have hm0 : ∀ y, 0 ≤ E.mass x y := hx.mass_nonneg
  -- the mean of the mark
  have hwP : ∀ y, ‖w y‖ₑ ≤
      (W.lexpect y (fun l => ENNReal.ofReal (Z y l ^ 2))) ^ (1 / 2 : ℝ) *
        (W.prob y (visitSet B y)) ^ (1 / 2 : ℝ) := by
    intro y
    have h1 : ‖w y‖ₑ ^ 2 ≤ W.lexpect y (fun l => ENNReal.ofReal (Z y l ^ 2)) *
        W.prob y (visitSet B y) := by
      rw [show w y = W.expect y (Z y) from hexp y]
      refine W8.sq_enorm_expect_le W hadm y _ _ fun l hl hz => ?_
      rw [ite_eq_left (hnear y l hl hz)]
    have h2 : ∀ u : ℝ≥0∞, (u ^ 2) ^ (1 / 2 : ℝ) = u := fun u => by
      rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
      norm_num
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), ← h2 ‖w y‖ₑ]
    exact ENNReal.rpow_le_rpow h1 (by norm_num)
  -- the observation as a pairing with the slope about `x₀`
  have hsupp : (Observation.flux a c).SupportedIn (B : Set (Fin d → ℤ)) := fun z hz =>
    hac z (by simpa using hz)
  have hadj := AdjointObservation.proof d n s.k U E.rateBound (max s.c 1) (max s.c 1) t
    (E.field x) (E.weights x) (E.mass x) hd ht hx.field hx.mass
  have hval : E.observe U p t (.flux a c) x =
      t⁻¹ * ∑' y, E.mass x y * w y * vecDot p y.point :=
    hadj.2.1 a c B p B.finite_toSet hsupp
  obtain ⟨hgfin, hg0⟩ := flux_source_facts (A := E.field x)
    (fun z => (hx.field.regular z).isNetwork) ha hc U (E.mass x)
  obtain ⟨hsm, hsm0⟩ := tsum_mass_mul_resolvent W hadm hgfin hg0
  have hres : ∀ y, w y = t * W.resolvent
      (fun u => (Observation.flux a c).source U (E.field x) (E.mass x) u / W.mass u) y :=
    fun _ => rfl
  have hmw : Summable (fun y => E.mass x y * w y) ∧ ∑' y, E.mass x y * w y = 0 := by
    have h1 : (fun y => E.mass x y * w y) = fun y => t * (W.mass y * W.resolvent
        (fun u => (Observation.flux a c).source U (E.field x) (E.mass x) u / W.mass u) y) := by
      funext y
      rw [hres, hmass]
      ring
    rw [h1]
    exact ⟨hsm.mul_left t, by rw [tsum_mul_left, hsm0, mul_zero]⟩
  have hsum1 : Summable fun y => E.mass x y * w y * vecDot p y.point := by
    have h1 := hadj.1 ((Observation.flux a c).source U (E.field x) (E.mass x)) 1 hgfin
    have h2 : Summable fun y : Contact d n => E.mass x y * (1 + ‖y.point‖) ^ 1 * |w y| := by
      refine ⟨_, (ENNReal.summable_toReal h1.ne).hasSum.congr fun F =>
        Finset.sum_congr rfl fun y _ => ?_⟩
      exact ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (hm0 y) (by positivity))
        (abs_nonneg _))
    refine Summable.of_norm_bounded (h2.mul_left (∑ i, |p i|)) fun y => ?_
    have h3 : |vecDot p y.point| ≤ (∑ i, |p i|) * ‖y.point‖ := by
      rw [vecDot, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm y.point i) (abs_nonneg _)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hm0 y), pow_one]
    have h4 : |vecDot p y.point| ≤ (∑ i, |p i|) * (1 + ‖y.point‖) :=
      h3.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg (hm0 y) (abs_nonneg (w y)))
    exact h5.trans_eq (by ring)
  have hsum2 : ∑' y, E.mass x y * w y * vecDot p y.point =
      ∑' y, E.mass x y * w y * vecDot p (y.point - x₀) := by
    have h1 : ∀ y : Contact d n, E.mass x y * w y * vecDot p (y.point - x₀) =
        E.mass x y * w y * vecDot p y.point - vecDot p x₀ * (E.mass x y * w y) := by
      intro y
      have : vecDot p (y.point - x₀) = vecDot p y.point - vecDot p x₀ := by
        simp only [vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [this]
      ring
    rw [tsum_congr h1, hsum1.tsum_sub (hmw.1.mul_left _), tsum_mul_left, hmw.2, mul_zero,
      sub_zero]
  -- Cauchy-Schwarz over the starts
  set f : Contact d n → ℝ := fun y => vecDot p (y.point - x₀) with hf
  set Sm : ℝ≥0∞ := ∑' y, ENNReal.ofReal (E.mass x y) *
    ((W.lexpect y (fun l => ENNReal.ofReal (Z y l ^ 2))) ^ (1 / 2 : ℝ) *
      (ENNReal.ofReal |f y| * (W.prob y (visitSet B y)) ^ (1 / 2 : ℝ))) with hSm
  have hF : ‖E.observe U p t (.flux a c) x‖ₑ ≤ ENNReal.ofReal t⁻¹ * Sm := by
    rw [hval, hsum2, enorm_mul, Real.enorm_eq_ofReal (inv_nonneg.2 ht0.le)]
    refine mul_le_mul' le_rfl (enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun y => ?_))
    rw [enorm_mul, enorm_mul, Real.enorm_eq_ofReal (hm0 y), Real.enorm_eq_ofReal_abs (f y),
      mul_assoc]
    refine mul_le_mul' le_rfl ?_
    rw [mul_comm ‖w y‖ₑ, mul_left_comm (_ ^ (1 / 2 : ℝ))]
    exact mul_le_mul' le_rfl (hwP y)
  have hCS : Sm ^ 2 ≤ (∑' y, ENNReal.ofReal (E.mass x y) *
      W.lexpect y (fun l => ENNReal.ofReal (Z y l ^ 2))) * massTerm E t p x₀ B x := by
    have h2 : ∀ u : ℝ≥0∞, (u ^ (1 / 2 : ℝ)) ^ 2 = u := fun u => by
      rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
      norm_num
    refine (W8.tsum_mul_sq_le _ _ _).trans (le_of_eq ?_)
    congr 1
    · exact tsum_congr fun y => by rw [h2]
    · refine tsum_congr fun y => ?_
      rw [mul_pow, h2, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, ← mul_assoc,
        ← ENNReal.ofReal_mul (hm0 y)]
  calc ‖E.observe U p t (.flux a c) x‖ₑ ^ 2
      ≤ (ENNReal.ofReal t⁻¹ * Sm) ^ 2 := pow_le_pow_left' hF 2
    _ ≤ ENNReal.ofReal t⁻¹ ^ 2 *
        ((ENNReal.ofReal (2 * t) * energyTerm E U t a c x) * massTerm E t p x₀ B x) := by
        rw [mul_pow]
        exact mul_le_mul' le_rfl (hCS.trans (mul_le_mul' hsecond le_rfl))
    _ = ENNReal.ofReal (2 * t⁻¹) * (energyTerm E U t a c x * massTerm E t p x₀ B x) := by
        have h1 : ENNReal.ofReal t⁻¹ ^ 2 * ENNReal.ofReal (2 * t) =
            ENNReal.ofReal (2 * t⁻¹) := by
          rw [← ENNReal.ofReal_pow (inv_nonneg.2 ht0.le), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
        rw [← h1]
        ring

end HDHC.H7
