module

public import HDHC.Proofs.Walk.WalkProjection.Moments
public import HDHC.Proofs.Walk.Displacement.Transport
public import HDHC.Proofs.Walk.Closing

/-!
# The data of the variance of mass averages

Helpers for node (6.4). The loss profile of the total cost of a mass observation, the mean of `F_m`,
its moments, and the mean square of the displacement weighted with the mass. -/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.W8

/-- The total cost of a mass observation has a loss profile with `B = t Σ r²`. -/
theorem exists_mass_profile (d : ℕ) (s : WalkConst) (hd : 1 ≤ d) :
    ∃ prof : ℝ → ℝ → ℝ, ∀ (n : ℕ) (S : Type) [MeasurableSpace S] (E : WalkEnv d n S) (K U : ℝ),
      1 ≤ K → E.IsEnvironment s K U → ∀ (t : ℝ), 1 ≤ t → ∀ (r : (Fin d → ℤ) → ℝ)
      (T : Finset (Fin d → ℤ)), (∀ z ∉ T, r z = 0) →
      HasLossProfile prof K t (E.totalCost U t (Observation.mass r))
        (ENNReal.ofReal (t * ∑ z ∈ T, r z ^ 2)) E.law := by
  classical
  set c1 : ℝ := max s.c 1 with hc1
  have hc11 : 1 ≤ c1 := le_max_right _ _
  have h1c : ∀ q : ℝ, 1 ≤ c1 * max q 1 := fun q =>
    one_le_mul_of_one_le_of_one_le hc11 (le_max_right _ _)
  have h := fun q : ℝ => lintegral_wsum_rpow d s.k s (h1c q)
  choose cw hcw using h
  refine ⟨fun q _ => (⌈2 * c1⌉₊ : ℝ) + cw q / q, ?_⟩
  intro n S _ E K U hK hE t ht r T hr q δ hq hδ
  have hK0 : (0 : ℝ) < 2 * K := by linarith
  have ht0 : 0 < t := by linarith
  have hq0 : 0 < q := by linarith
  have hM := isMeasurableEnv hE
  set f : (Fin d → ℤ) → Sample d S → ℝ≥0∞ := fun z x =>
    ENNReal.ofReal (wsum E s.k x z) ^ c1 with hf
  have hfm : ∀ z, Measurable (f z) := fun z =>
    ((measurable_wsum hM s.k z).ennreal_ofReal).pow_const _
  set a : (Fin d → ℤ) → ℝ≥0∞ := fun z => ENNReal.ofReal (2 * c1 * (t * r z ^ 2)) with ha
  have hbound : ∀ᵐ x ∂E.law, E.totalCost U t (Observation.mass r) x ≤ ∑ z ∈ T, a z * f z x := by
    filter_upwards [hE.isNetworkField, hE.isSpeedMass] with x a1 a2
    have hN := isNetworkField_mono a1 (le_max_left s.c 1) (by positivity)
    have hSM := isSpeedMass_mono a2 (le_max_left s.c 1) (by positivity) a1.one_le_H
    have hrfin : r.support.Finite := T.finite_toSet.subset fun z hz => by
      by_contra h
      exact hz (hr z h)
    have h1 := ((AdjointObservation.proof d n s.k U E.rateBound c1 c1 t (E.field x)
      (E.weights x) (E.mass x) hd ht hN hSM).2.2 r hrfin).2
    refine h1.trans ?_
    have h2 : ∑' z, (1 + faceSum z (E.mass x)) * r z ^ 2 =
        ∑ z ∈ T, (1 + faceSum z (E.mass x)) * r z ^ 2 :=
      tsum_eq_sum fun z hz => by rw [hr z hz]; ring
    have hm0 : ∀ z, 0 ≤ faceSum z (E.mass x) := fun z => Finset.sum_nonneg fun _ _ =>
      (contactArea_pos d n).le.trans (hSM.area_le _)
    rw [h2, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun z _ =>
      mul_nonneg ht0.le (mul_nonneg (by linarith [hm0 z]) (sq_nonneg _))]
    refine Finset.sum_le_sum fun z _ => ?_
    have hh : 1 ≤ wsum E s.k x z := one_le_wsum a1.one_le_H _ _
    have hp : 1 ≤ wsum E s.k x z ^ c1 := Real.one_le_rpow hh (by linarith)
    have h3 : faceSum z (E.mass x) ≤ c1 * wsum E s.k x z ^ c1 :=
      hSM.mass_le z _ (weightBound_wsum a1.one_le_H _ _)
    rw [ha, hf]
    simp only []
    rw [ENNReal.ofReal_rpow_of_nonneg (by linarith) (by linarith),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : 1 + faceSum z (E.mass x) ≤ 2 * c1 * wsum E s.k x z ^ c1 := by
      have h5 : 1 ≤ c1 * wsum E s.k x z ^ c1 := one_le_mul_of_one_le_of_one_le hc11 hp
      linarith
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (sq_nonneg (r z)))
      ht0.le).trans (le_of_eq ?_)
    ring
  have hf1 : ∀ z, (∫⁻ x, (a z * f z x) ^ q ∂E.law) ^ (1 / q) ≤
      a z * ENNReal.ofReal ((2 * K) ^ (cw q / q)) := fun z => by
    have h1 : ∫⁻ x, (a z * f z x) ^ q ∂E.law = a z ^ q * ∫⁻ x, f z x ^ q ∂E.law := by
      rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top)]
      exact lintegral_congr fun x => ENNReal.mul_rpow_of_nonneg _ _ hq0.le
    have h2 : ∫⁻ x, f z x ^ q ∂E.law ≤ ENNReal.ofReal ((2 * K) ^ cw q) := by
      refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) (hcw q n S E K U hK hE z)
      rw [hf]
      simp only []
      rw [← ENNReal.rpow_mul, max_eq_left hq]
    rw [h1, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
    refine mul_le_mul_right ((ENNReal.rpow_le_rpow h2 (by positivity)).trans (le_of_eq ?_)) _
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hK0 _), ← Real.rpow_mul hK0.le,
      mul_one_div]
  have h1 : lqNorm q (E.totalCost U t (Observation.mass r)) E.law ≤
      ∑ z ∈ T, a z * ENNReal.ofReal ((2 * K) ^ (cw q / q)) := by
    refine le_trans (ENNReal.rpow_le_rpow (lintegral_mono_ae (hbound.mono fun x hx =>
      ENNReal.rpow_le_rpow hx hq0.le)) (by positivity)) ?_
    refine (lintegral_sum_rpow_le hq T (fun z x => a z * f z x)
      fun z => (hfm z).const_mul _).trans (Finset.sum_le_sum fun z _ => hf1 z)
  refine h1.trans ?_
  have h2 : ∑ z ∈ T, a z * ENNReal.ofReal ((2 * K) ^ (cw q / q)) =
      ENNReal.ofReal (2 * c1) * ENNReal.ofReal ((2 * K) ^ (cw q / q)) *
        ENNReal.ofReal (t * ∑ z ∈ T, r z ^ 2) := by
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun z _ => mul_nonneg ht0.le (sq_nonneg _),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [ha]
    simp only []
    rw [ENNReal.ofReal_mul (by positivity)]
    ring
  rw [h2]
  refine mul_le_mul_left ?_ _
  have h3 : ENNReal.ofReal (2 * c1) ≤ ENNReal.ofReal ((2 * K) ^ (⌈2 * c1⌉₊ : ℝ)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : (⌈2 * c1⌉₊ : ℝ) ≤ (2 : ℝ) ^ ⌈2 * c1⌉₊ := by exact_mod_cast Nat.lt_two_pow_self.le
    rw [Real.rpow_natCast]
    exact (Nat.le_ceil _).trans (h4.trans (pow_le_pow_left₀ (by norm_num) (by linarith) _))
  refine (mul_le_mul_left h3 _).trans ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hK0.le _), ← Real.rpow_add hK0, lossFactor]
  refine ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (Real.rpow_nonneg hK0.le _)
    (Real.one_le_rpow ht hδ.le))

variable {d n : ℕ} {S : Type*} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst}
  {K U : ℝ}

theorem faceSum_shift {p : Vec d} {t : ℝ} (hE : E.IsEnvironment s K U)
    (hφ : IsStationaryFun E.law (E.corr p t)) (z : Fin d → ℤ) (k : ℕ) :
    ∀ᵐ x ∂E.law, faceSum 0 (fun y => E.mass (shiftSample z x) y *
        E.corr p t (shiftSample z x) y ^ k) =
      faceSum z (fun y => E.mass x y * E.corr p t x y ^ k) := by
  filter_upwards [hφ z] with x hx
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : shiftContact z ((0, a) : Contact d n) = (z, a) := by
    simp [shiftContact]
  dsimp only
  rw [hx, hE.mass_shift, h1]

/-- The mean of the mass average on one cell vanishes. -/
theorem integral_faceSum_eq_zero {p : Vec d} {t : ℝ} (hE : E.IsEnvironment s K U)
    (hφ : IsStationaryFun E.law (E.corr p t))
    (hint : Integrable (fun x => faceSum 0 fun y => E.mass x y * E.corr p t x y) E.law)
    (h0 : E.meanVal (E.corr p t) = 0) (z : Fin d → ℤ) :
    Integrable (fun x => faceSum z fun y => E.mass x y * E.corr p t x y) E.law ∧
      ∫ x, faceSum z (fun y => E.mass x y * E.corr p t x y) ∂E.law = 0 := by
  have hmp := WalkW7.measurePreserving_shift hE z
  have h1 := faceSum_shift hE hφ z 1
  simp only [pow_one] at h1
  have h2 : (fun x => faceSum z fun y => E.mass x y * E.corr p t x y) =ᵐ[E.law]
      fun x => (fun x' => faceSum 0 fun y => E.mass x' y * E.corr p t x' y) (shiftSample z x) :=
    h1.mono fun x hx => hx.symm
  refine ⟨(hmp.integrable_comp_of_integrable hint).congr h2.symm, ?_⟩
  have hm : AEStronglyMeasurable (fun x => faceSum 0 fun y => E.mass x y * E.corr p t x y)
      (E.law.map (shiftSample z)) := by
    rw [hmp.map_eq]
    exact hint.aestronglyMeasurable
  rw [integral_congr_ae h2, ← integral_map hmp.measurable.aemeasurable hm, hmp.map_eq]
  exact h0

/-- The sum over `P_z` of the mass times the mean square of the displacement is `2 t e_t`. -/
theorem sum_mass_displacement {d n : ℕ} {S : Type} [MeasurableSpace S] [StandardBorelSpace S]
    {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ} (hd : 1 ≤ d) (hK : 1 ≤ K) (hU : 1 ≤ U)
    (hE : E.IsEnvironment s K U) (hM : IsMeasurableEnv E) (p : Vec d) {t : ℝ} (ht : 1 ≤ t)
    (z : Fin d → ℤ) :
    ∑ a : FacePlace d n, ∫⁻ x, ENNReal.ofReal (E.mass x (z, a)) *
        (E.walk t x).lresolvent (fun y => ENNReal.ofReal
          ((vecDot p y.point - vecDot p (Contact.point (z, a))) ^ 2)) (z, a) ∂E.law =
      ENNReal.ofReal (2 * t) * E.slopeEnergy p t := by
  rw [← Displacement.proof d s hd n S E K U hK hU hE p t ht E (Set.mem_insert _ _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hmp := WalkW7.measurePreserving_shift hE z
  set F : Sample d S → ℝ≥0∞ := fun x => ENNReal.ofReal (E.mass x (0, a)) *
    (E.walk t x).lresolvent (fun y => ENNReal.ofReal
      ((vecDot p y.point - vecDot p (Contact.point (0, a))) ^ 2)) (0, a) with hF
  have h1 : shiftContact z ((0, a) : Contact d n) = (z, a) := by
    simp [shiftContact]
  have h2 : ∀ x, F (shiftSample z x) = ENNReal.ofReal (E.mass x (z, a)) *
      (E.walk t x).lresolvent (fun y => ENNReal.ofReal
        ((vecDot p y.point - vecDot p (Contact.point (z, a))) ^ 2)) (z, a) := fun x => by
    have h3 := WalkW7.lresolvent_shiftSample (E := E) hE.mass_shift t z x (0, a)
      (fun y => ENNReal.ofReal
        ((vecDot p y.point - vecDot p (Contact.point (z, a))) ^ 2))
    rw [h1] at h3
    rw [← h3, hF]
    simp only []
    rw [hE.mass_shift, h1]
    congr 2
    funext y
    congr 2
    have hpt : ∀ w : Contact d n, (shiftContact z w).point = w.point + intVec z := fun w => by
      funext i
      simp only [Contact.point, shiftContact, Pi.add_apply, intVec, Int.cast_add]
      ring
    have h4 : (Contact.point ((z, a) : Contact d n)) =
        Contact.point ((0, a) : Contact d n) + intVec z := by rw [← h1, hpt]
    have hadd : ∀ u v : Vec d, vecDot p (u + v) = vecDot p u + vecDot p v := fun u v => by
      simp [vecDot, mul_add, Finset.sum_add_distrib]
    rw [hpt, h4, hadd, hadd]
    ring
  have hF0 : Measurable F := by
    refine ((hM.mass _).ennreal_ofReal).mul ?_
    exact (WalkMeasurable.proof (Fin d → ℤ) (Contact d n) (Sample d S)
      (fun x => E.walk t x) (hM.rate t) hM.mass measurable_const measurable_const).2.2.1 (0, a)
      (fun _ l => ENNReal.ofReal
        ((vecDot p (Contact.point (WalkPath.endpoint ((0, a) : Contact d n) l)) -
          vecDot p (Contact.point ((0, a) : Contact d n))) ^ 2)) fun _ => measurable_const
  rw [← lintegral_congr h2]
  exact hmp.lintegral_comp hF0

end HDHC.W8
