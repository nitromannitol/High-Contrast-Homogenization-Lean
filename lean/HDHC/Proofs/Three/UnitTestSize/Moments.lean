module

public import HDHC.Proofs.Compact.RandomIntegral
public import HDHC.Proofs.Three.UnitTestSize.Starts
public import HDHC.Proofs.Walk.Displacement.Transport
public import HDHC.Proofs.Walk.FluxVariance.Mass

/-!
# Moments for the size of a unit test

Helpers for `UnitTestSize.Stmt`: the moments of the mass, the interpolation between a small first
moment and a high moment, and the transport of the exit probability to the cell `0` by stationarity.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.H7

open W8

variable {d n : ℕ} {S : Type} [MeasurableSpace S]

/-- The moment `q` of the mass of one cell. -/
theorem lqNorm_faceSum_le (d : ℕ) (s : WalkConst) {q : ℝ} (hq : 1 ≤ q) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (n : ℕ) (S : Type) [MeasurableSpace S] (E : WalkEnv d n S) (K U : ℝ),
      1 ≤ K → E.IsEnvironment s K U → ∀ z : Fin d → ℤ,
      lqNorm q (fun x => ENNReal.ofReal (faceSum z (E.mass x))) E.law ≤
        ENNReal.ofReal ((2 * K) ^ c) := by
  obtain ⟨c, hc0, hc⟩ := lintegral_faceSum_mass_rpow d s hq
  refine ⟨c, hc0, fun n S _ E K U hK hE z => ?_⟩
  have hq0 : 0 < q := by linarith
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  refine (ENNReal.rpow_le_rpow (hc n S E K U hK hE z) (one_div_nonneg.2 hq0.le)).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (by linarith) _) (one_div_nonneg.2 hq0.le),
    ← Real.rpow_mul (by linarith)]
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le h2K ?_)
  rw [mul_one_div, div_le_iff₀ hq0]
  nlinarith

/-- The moment `q` of a variable with a small first moment, below a variable with a high
moment. -/
theorem lqNorm_le_of_lintegral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z Y : Ω → ℝ≥0∞}
    {q : ℝ} (hq : 1 ≤ q) (hZ : AEMeasurable Z μ) (hZY : ∀ᵐ x ∂μ, Z x ≤ Y x) {α β : ℝ≥0∞}
    (hα : ∫⁻ x, Z x ∂μ ≤ α) (hβ : lqNorm (2 * q - 1) Y μ ≤ β) :
    lqNorm q Z μ ≤ α ^ (1 / (2 * q)) * β ^ ((2 * q - 1) / (2 * q)) := by
  have hq0 : 0 < q := by linarith
  have hr : 0 < 2 * q - 1 := by linarith
  set f : Ω → ℝ≥0∞ := fun x => Z x ^ (1 / 2 : ℝ) with hf
  set g : Ω → ℝ≥0∞ := fun x => Z x ^ (q - 1 / 2) with hg
  have h1 : (∫⁻ x, Z x ^ q ∂μ) ^ 2 ≤ (∫⁻ x, Z x ∂μ) * ∫⁻ x, Z x ^ (2 * q - 1) ∂μ := by
    have h2 : ∀ x, Z x ^ q = f x * g x := fun x => by
      rw [hf, hg]
      simp only
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by linarith)]
      congr 1
      ring
    have h3 : ∀ x, f x ^ 2 = Z x := fun x => by
      rw [hf]
      simp only
      rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
      norm_num
    have h4 : ∀ x, g x ^ 2 = Z x ^ (2 * q - 1) := fun x => by
      rw [hg]
      simp only
      rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
      congr 1
      ring
    have h5 := lintegral_mul_sq_le (μ := μ) (f := f) (g := g) (hZ.pow_const _) (hZ.pow_const _)
    simpa only [← h2, h3, h4] using h5
  have h6 : ∫⁻ x, Z x ^ (2 * q - 1) ∂μ ≤ β ^ (2 * q - 1) := by
    have h7 := ENNReal.rpow_le_rpow hβ hr.le
    rw [lqNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one] at h7
    exact (lintegral_mono_ae (hZY.mono fun x hx => ENNReal.rpow_le_rpow hx hr.le)).trans h7
  have h8 : (∫⁻ x, Z x ^ q ∂μ) ^ (2 : ℝ) ≤ α * β ^ (2 * q - 1) := by
    rw [ENNReal.rpow_two]
    exact h1.trans (mul_le_mul' hα h6)
  have h9 := ENNReal.rpow_le_rpow h8 (by positivity : (0 : ℝ) ≤ 1 / (2 * q))
  rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul] at h9
  have e1 : 2 * (1 / (2 * q)) = 1 / q := by field_simp
  have e2 : (2 * q - 1) * (1 / (2 * q)) = (2 * q - 1) / (2 * q) := by ring
  rwa [e1, e2] at h9

theorem measurable_prob {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}
    (hE : E.IsEnvironment s K U) (t : ℝ) (y : Contact d n)
    (A : Set (List (WalkStep (Fin d → ℤ) (Contact d n)))) :
    Measurable fun x => (E.walk t x).prob y A := by
  have hM := isMeasurableEnv hE
  exact (WalkMeasurable.proof (Fin d → ℤ) (Contact d n) (Sample d S) (fun x => E.walk t x)
    (hM.rate t) hM.mass measurable_const measurable_const).2.2.1 y _ fun _ => measurable_const

theorem positions_shiftPath (a : Fin d → ℤ) (y : Contact d n)
    (l : List (WalkStep (Fin d → ℤ) (Contact d n))) :
    WalkPath.positions (shiftContact a y) (WalkW7.shiftPathEquiv a l) =
      (WalkPath.positions y l).map (shiftContact a) := by
  have h : WalkW7.shiftPathEquiv (n := n) a l = l.map (WalkW7.shiftStepEquiv a) := rfl
  rw [h, WalkPath.positions, WalkPath.positions, List.map_cons, List.map_map, List.map_map]
  rfl

theorem mem_exitSet_shift (M : Mat d) (a : Fin d → ℤ) (y : Contact d n)
    (l : List (WalkStep (Fin d → ℤ) (Contact d n))) :
    WalkW7.shiftPathEquiv a l ∈ exitSet M (shiftContact a y) ↔ l ∈ exitSet M y := by
  have h : ∀ v : Contact d n, (shiftContact a v).point ∈
      ellipsoid (shiftContact a y).point M ↔ v.point ∈ ellipsoid y.point M := by
    intro v
    rw [WalkW7.point_shiftContact, WalkW7.point_shiftContact]
    constructor
    · rintro ⟨w, hw, h⟩
      exact ⟨w, hw, add_right_cancel (h.trans (add_right_comm _ _ _))⟩
    · rintro ⟨w, hw, h⟩
      exact ⟨w, hw, by rw [h, add_right_comm]⟩
  unfold exitSet
  change (∃ v ∈ WalkPath.positions (shiftContact a y) (WalkW7.shiftPathEquiv a l), _) ↔
    ∃ v ∈ WalkPath.positions y l, _
  rw [positions_shiftPath]
  constructor
  · rintro ⟨v', hv', hn⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hv'
    exact ⟨v, hv, fun hm => hn ((h v).2 hm)⟩
  · rintro ⟨v, hv, hn⟩
    exact ⟨_, List.mem_map_of_mem hv, fun hm => hn ((h v).1 hm)⟩

/-- The exit probabilities of the starts of one cell, with the mass, have the same mean as those of
the cell `0`. -/
theorem lintegral_exit_cell {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}
    (hE : E.IsEnvironment s K U) (t : ℝ) (M : Mat d) (w : Fin d → ℤ) :
    ∫⁻ x, ∑ q : FacePlace d n, ENNReal.ofReal (E.mass x (w, q)) *
        (E.walk t x).prob (w, q) (exitSet M (w, q)) ∂E.law =
      ∑ q : FacePlace d n, ∫⁻ x, ENNReal.ofReal (E.mass x (0, q)) *
        (E.walk t x).prob (0, q) (exitSet M (0, q)) ∂E.law := by
  classical
  have hmeas : ∀ y : Contact d n, Measurable fun x => ENNReal.ofReal (E.mass x y) *
      (E.walk t x).prob y (exitSet M y) := fun y =>
    (hE.measurable_mass y).ennreal_ofReal.mul (measurable_prob hE t y _)
  have hshift : ∀ (q : FacePlace d n) (x : Sample d S),
      ENNReal.ofReal (E.mass x (w, q)) * (E.walk t x).prob (w, q) (exitSet M (w, q)) =
        ENNReal.ofReal (E.mass (shiftSample w x) (0, q)) *
          (E.walk t (shiftSample w x)).prob (0, q) (exitSet M (0, q)) := by
    intro q x
    have h0 : shiftContact w ((0, q) : Contact d n) = (w, q) :=
      Prod.ext (zero_add w) rfl
    have h1 := WalkW7.lexpect_shiftSample hE.mass_shift t w x ((0, q) : Contact d n)
      (fun l => if l ∈ exitSet M (w, q) then 1 else 0)
    rw [h0] at h1
    have h2 : (fun l => if WalkW7.shiftPathEquiv w l ∈ exitSet M ((w, q) : Contact d n)
          then (1 : ℝ≥0∞) else 0) =
        fun l => if l ∈ exitSet M ((0, q) : Contact d n) then 1 else 0 := by
      funext l
      have h3 := mem_exitSet_shift M w ((0, q) : Contact d n) l
      rw [h0] at h3
      simp only [h3]
    rw [h2] at h1
    rw [hE.mass_shift, h0]
    exact congrArg _ h1.symm
  rw [lintegral_finsetSum _ fun q _ => hmeas (w, q)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [lintegral_congr (hshift q)]
  exact WalkW7.lintegral_comp_shift hE w (hmeas (0, q))

end HDHC.H7
