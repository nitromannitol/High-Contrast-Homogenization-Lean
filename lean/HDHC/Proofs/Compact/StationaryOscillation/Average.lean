module

public import HDHC.Proofs.Compact.StationaryOscillation.Bounds
public import HDHC.Proofs.Compact.StationaryOscillation.Region

/-!
# The stationary average at a point

Helper for `StationaryOscillation.Stmt`: the second moment of a stationary quantity at a point from
its sum over the translates of a box, on the good event, and its bound by the box sum of the
differences on the exceptional event.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.CompactK10

open CompactK2 MeanPotential IsotropicT1

variable {d n : ℕ} {S : Type*} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}

theorem cellIndex_add_intVec (y : Vec d) (k : Fin d → ℤ) :
    cellIndex (y + intVec k) = cellIndex y + k := by
  funext i
  change ⌊y i + (k i : ℝ) + 1 / 2⌋ = ⌊y i + 1 / 2⌋ + k i
  rw [add_right_comm, Int.floor_add_intCast]

theorem measurable_boxDiff {v : Sample d S → Contact d n → ℝ}
    (hv : ∀ y, Measurable fun x => v x y) (J : ℕ) (w : Fin d → ℤ) :
    Measurable fun x => boxDiff (areaVal v x) J w :=
  Finset.measurable_sum _ fun _ _ => Finset.measurable_sum _ fun _ _ =>
    continuous_abs.measurable.comp
      ((measurable_areaVal hv _).sub (measurable_areaVal hv _))

/-- The average over the translates of a box. -/
theorem point_average (hE : E.IsEnvironment s K U) {v : Sample d S → Contact d n → ℝ}
    (hv : ∀ y, Measurable fun x => v x y) {Φ : Sample d S → Vec d → ℝ≥0∞} (y : Vec d)
    (hΦ : Measurable fun x => Φ x y) {R J : ℕ} {cZ : ℝ} (hcZ : 0 ≤ cZ)
    (hshift : ∀ k : Fin d → ℤ, ∀ᵐ x ∂E.law, Φ (shiftSample k x) y = Φ x (y + intVec k))
    (hdom : ∀ x (y' : Vec d), Φ x y' ≤
      ENNReal.ofReal ((cZ * boxDiff (areaVal v x) J (cellIndex y')) ^ 2))
    {Nb : ℝ≥0∞} (hNb : ∀ w, lqNorm 3 (fun x => ENNReal.ofReal (boxDiff (areaVal v x) J w))
      E.law ≤ Nb)
    {bad : Set (Sample d S)} {L : ℝ≥0∞} (hL : L ≠ ∞) {H : Sample d S → ℝ≥0∞}
    (hgood : ∀ᵐ x ∂E.law, x ∉ bad →
      ∑ k ∈ latticeBox R (0 : Fin d → ℤ), Φ x (y + intVec k) ≤ L * H x)
    {I : ℝ≥0∞} (hH : ∫⁻ x, H x ∂E.law ≤ I * (latticeBox R (0 : Fin d → ℤ)).card) :
    ∫⁻ x, Φ x y ∂E.law ≤
      L * I + E.law bad ^ (1 / 3 : ℝ) * (ENNReal.ofReal cZ * Nb) ^ 2 := by
  set Q := latticeBox R (0 : Fin d → ℤ) with hQdef
  have hQ : Q.Nonempty := ⟨0, Finset.mem_Icc.2 ⟨fun i => by simp, fun i => by simp⟩⟩
  set Z : (Fin d → ℤ) → Sample d S → ℝ≥0∞ := fun k x =>
    ENNReal.ofReal ((cZ * boxDiff (areaVal v x) J (cellIndex y + k)) ^ 2) with hZdef
  have hZ : ∀ k, Measurable (Z k) := fun k =>
    (((measurable_boxDiff hv J _).const_mul cZ).pow_const 2).ennreal_ofReal
  have h1 : ∀ k ∈ Q, ∀ᵐ x ∂E.law, Φ (shiftSample k x) y ≤ Z k x := by
    intro k _
    filter_upwards [hshift k] with x hx
    rw [hx, hZdef]
    refine (hdom x _).trans_eq ?_
    rw [cellIndex_add_intVec]
  have h2 : ∀ k ∈ Q, lqNorm (3 / 2) (Z k) E.law ≤ (ENNReal.ofReal cZ * Nb) ^ 2 := by
    intro k _
    have h3 := lqNorm_ofReal_sq E.law cZ hcZ (measurable_boxDiff hv J (cellIndex y + k))
      (fun x => boxDiff_nonneg _ _ _)
    rw [hZdef]
    refine h3.trans_le ?_
    exact pow_le_pow_left' (mul_le_mul_right (hNb _) _) 2
  have h4 : ∀ᵐ x ∂E.law, x ∉ bad → ∑ k ∈ Q, Φ (shiftSample k x) y ≤ L * H x := by
    have h5 : ∀ᵐ x ∂E.law, ∀ k ∈ Q, Φ (shiftSample k x) y = Φ x (y + intVec k) :=
      (Filter.eventually_all_finset Q).2 fun k _ => hshift k
    filter_upwards [hgood, h5] with x hx h6 hb
    rw [Finset.sum_congr rfl h6]
    exact hx hb
  refine (stationary_average hE hQ (G := fun x => Φ x y) hΦ hZ h1 h2 h4).trans
    (add_le_add ?_ le_rfl)
  rw [lintegral_const_mul' _ _ hL]
  refine ENNReal.div_le_of_le_mul ?_
  rw [mul_assoc]
  exact mul_le_mul_right hH _

end HDHC.CompactK10
