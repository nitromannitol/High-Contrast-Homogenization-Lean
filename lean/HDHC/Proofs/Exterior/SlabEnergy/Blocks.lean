module

public import HDHC.Proofs.Exterior.SlabEnergy.Shifts
public import HDHC.Proofs.Compact.RandomIntegral
import HDHC.Proofs.Exterior.SlabBoxes
import HDHC.Proofs.Compact.MomentAmplification.Independence

/-!
# The averaged local energies of a class

For Proposition E41: the sum `∑_a ∑_{z ∈ S_y} J_{y + k_a}(z)` of the local energies of the cells of
the class of `y` over the shifts. It depends on the array only near `y`, and its moments and its
mean follow from those of `∑_{z ∈ 𝖡_1(y)} J_y(z)` by stationarity.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC.ExtF

variable {n : ℕ} {S : Type} [MeasurableSpace S] (D : ThinData n S)

/-- The sum of the local energies over the shifts. -/
noncomputable def shiftSum (J : Vec 4 → Sample 4 S → (Fin 4 → ℤ) → ℝ≥0∞) (y : Vec 4)
    (s : Finset (Fin 4 → ℤ)) (x : Sample 4 S) : ℝ≥0∞ :=
  ∑ a ∈ Finset.Icc 1 (shiftCount D), ∑ z ∈ s, J (y + intVec (slabShift D a)) x z

theorem measurable_shiftSum {J : Vec 4 → Sample 4 S → (Fin 4 → ℤ) → ℝ≥0∞}
    (hJm : ∀ y z, Measurable fun x => J y x z) (y : Vec 4) (s : Finset (Fin 4 → ℤ)) :
    Measurable (shiftSum D J y s) :=
  Finset.measurable_sum _ fun _ _ => Finset.measurable_sum _ fun _ _ => hJm _ _

/-- The sum depends on the array only in the boxes `7` around the shifted centers. -/
theorem shiftSum_congr {J : Vec 4 → Sample 4 S → (Fin 4 → ℤ) → ℝ≥0∞}
    (hJloc : ∀ y x x', (∀ z ∈ D.box 7 y, x z = x' z) → ∀ z, J y x z = J y x' z)
    (y : Vec 4) (s : Finset (Fin 4 → ℤ)) {x x' : Sample 4 S}
    (h : ∀ z ∈ ⋃ a ∈ Finset.Icc 1 (shiftCount D), D.box 7 (y + intVec (slabShift D a)),
      x z = x' z) : shiftSum D J y s x = shiftSum D J y s x' := by
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun z _ => ?_
  exact hJloc _ x x' (fun w hw => h w (Set.mem_biUnion ha hw)) z

/-- Functions that depend on the array on sets which are pairwise not near are independent. -/
theorem iIndepFun_of_local {P : Measure (Sample 4 S)} [IsProbabilityMeasure P]
    (h : IsRangeDependent (latticeNear 4 2) P) {ι : Type*} (Z : ι → Set (Fin 4 → ℤ))
    (hfar : ∀ i j, i ≠ j → ∀ a ∈ Z i, ∀ b ∈ Z j, ¬latticeNear 4 2 a b)
    (f : ι → Sample 4 S → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    (hloc : ∀ i x x', (∀ z ∈ Z i, x z = x' z) → f i x = f i x') : iIndepFun f P := by
  classical
  have : Nonempty (Sample 4 S) := nonempty_of_isProbabilityMeasure P
  obtain ⟨x₀⟩ := this
  set ext : ∀ i, (Z i → S) → Sample 4 S := fun i w z => if hz : z ∈ Z i then w ⟨z, hz⟩ else x₀ z
    with hext
  have hextm : ∀ i, Measurable (ext i) := by
    intro i
    refine Measurable.of_eval fun z => ?_
    by_cases hz : z ∈ Z i
    · simp only [hext, dite_eq_left hz]; exact measurable_pi_apply _
    · simp only [hext, dite_eq_right hz]; exact measurable_const
  have h1 := (CompactK2.iIndepFun_restrictTo (S := fun _ => S) h Z hfar).comp
    (fun i w => f i (ext i w)) fun i => (hf i).comp (hextm i)
  have h2 : (fun i => (fun w => f i (ext i w)) ∘ restrictTo (S := fun _ => S) (Z i)) = f := by
    funext i x
    refine hloc i _ _ fun z hz => ?_
    simp only [hext, dite_eq_left hz]
    rfl
  rwa [h2] at h1

theorem stationary_shift {T : Type} {J : Vec 4 → Sample 4 T → (Fin 4 → ℤ) → ℝ≥0∞}
    (hJs : ∀ (y : Vec 4) (k : Fin 4 → ℤ) x z,
      J (y + intVec k) x (z + k) = J y (shiftSample k x) z)
    (y : Vec 4) (k : Fin 4 → ℤ) (x : Sample 4 T) (z : Fin 4 → ℤ) :
    J (y + intVec k) x z = J y (shiftSample k x) (z - k) := by
  rw [← hJs, sub_add_cancel]

variable {J : Vec 4 → Sample 4 S → (Fin 4 → ℤ) → ℝ≥0∞}

/-- The norm of the sum is at most `g` times that of the box of `y`. -/
theorem lqNorm_shiftSum_le (ho : ∀ i j, vecDot (D.e i) (D.e j) = if i = j then 1 else 0)
    (hJm : ∀ y z, Measurable fun x => J y x z)
    (hJs : ∀ (y : Vec 4) (k : Fin 4 → ℤ) x z,
      J (y + intVec k) x (z + k) = J y (shiftSample k x) z)
    {P : Measure (Sample 4 S)} (hstat : ∀ a, MeasurePreserving (shiftSample a) P P)
    {p : ℝ} (hp : 1 ≤ p) {y : Vec 4} {s : Finset (Fin 4 → ℤ)} {L : ℝ≥0∞}
    (hbox : lqNorm p (fun x => ∑' z : D.box 1 y, J y x z) P ≤ L)
    (hs : ∀ a ≤ shiftCount D, ∀ z ∈ s, z - slabShift D a ∈ D.box 1 y) :
    lqNorm p (shiftSum D J y s) P ≤ shiftCount D * L := by
  classical
  have hp0 : (0 : ℝ) ≤ p := by linarith
  set T := (ThinData.finite_box D ho 1 y).toFinset with hT
  have htsum : ∀ x, ∑' z : D.box 1 y, J y x z = ∑ z ∈ T, J y x z := by
    intro x
    have hc : D.box 1 y = (T : Set (Fin 4 → ℤ)) := (Set.Finite.coe_toFinset _).symm
    exact (tsum_congr_set_coe (J y x) hc).trans (Finset.tsum_subtype T (J y x))
  have hTm : Measurable fun x => ∑ z ∈ T, J y x z :=
    Finset.measurable_sum _ fun _ _ => hJm _ _
  have hone : ∀ a ∈ Finset.Icc 1 (shiftCount D),
      lqNorm p (fun x => ∑ z ∈ s, J (y + intVec (slabShift D a)) x z) P ≤ L := by
    intro a ha
    have hle : ∀ x, ∑ z ∈ s, J (y + intVec (slabShift D a)) x z ≤
        ∑ w ∈ T, J y (shiftSample (slabShift D a) x) w := by
      intro x
      simp_rw [stationary_shift hJs]
      rw [← Finset.sum_image (s := s) (g := fun z => z - slabShift D a)
        (f := fun w => J y (shiftSample (slabShift D a) x) w) fun _ _ _ _ h => sub_left_inj.1 h]
      refine Finset.sum_le_sum_of_subset fun w hw => ?_
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
      rw [hT, Set.Finite.mem_toFinset]
      exact hs a (Finset.mem_Icc.1 ha).2 z hz
    refine (lqNorm_mono hp0 hle).trans (le_trans (le_of_eq ?_) hbox)
    simp_rw [htsum]
    unfold lqNorm
    rw [(hstat (slabShift D a)).lintegral_comp (hTm.pow_const p)]
  refine (lqNorm_finset_sum_le hp _ fun a _ =>
    (Finset.measurable_sum _ fun _ _ => hJm _ _).aemeasurable).trans ?_
  refine (Finset.sum_le_sum hone).trans_eq ?_
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

/-- Each cell of the box of `y` is met by boundedly many shifts. -/
theorem sum_shifts_le {ι : Type*} [AddCommGroup ι] [DecidableEq ι] (A : Finset ℕ) (k : ℕ → ι)
    (s T : Finset ι) (h : ι → ℝ≥0∞) (N : ℝ≥0∞) (hsT : ∀ a ∈ A, ∀ z ∈ s, z - k a ∈ T)
    (hN : ∀ w ∈ T, ((A.filter fun a => w + k a ∈ s).card : ℝ≥0∞) ≤ N) :
    ∑ a ∈ A, ∑ z ∈ s, h (z - k a) ≤ N * ∑ w ∈ T, h w := by
  have h1 : ∀ a ∈ A, ∑ z ∈ s, h (z - k a) = ∑ w ∈ T, if w + k a ∈ s then h w else 0 := by
    intro a ha
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun z => z - k a) (fun w => w + k a) ?_ ?_ ?_ ?_ ?_
    · intro z hz
      rw [Finset.mem_filter, sub_add_cancel]
      exact ⟨hsT a ha z hz, hz⟩
    · intro w hw; exact (Finset.mem_filter.1 hw).2
    · intro z _; exact sub_add_cancel _ _
    · intro w _; exact add_sub_cancel_right _ _
    · intro z _; rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun w hw => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul' (hN w hw) le_rfl

/-- The mean of the sum: every cell of `𝖡_1(y)` is counted at most `2W + 3` times. -/
theorem lintegral_shiftSum_le (ho : ∀ i j, vecDot (D.e i) (D.e j) = if i = j then 1 else 0)
    (hJm : ∀ y z, Measurable fun x => J y x z)
    (hJs : ∀ (y : Vec 4) (k : Fin 4 → ℤ) x z,
      J (y + intVec k) x (z + k) = J y (shiftSample k x) z)
    {P : Measure (Sample 4 S)} (hstat : ∀ a, MeasurePreserving (shiftSample a) P P)
    {y : Vec 4} {s : Finset (Fin 4 → ℤ)} {L : ℝ≥0∞} {W : ℝ} (hW : 0 ≤ W)
    (hbox : lqNorm 1 (fun x => ∑' z : D.box 1 y, J y x z) P ≤ L)
    (hs : ∀ z ∈ s, NearCenter D W y z)
    (hsbox : ∀ a ≤ shiftCount D, ∀ z ∈ s, z - slabShift D a ∈ D.box 1 y) :
    ∫⁻ x, shiftSum D J y s x ∂P ≤ ENNReal.ofReal (2 * W + 3) * L := by
  classical
  set T := (ThinData.finite_box D ho 1 y).toFinset with hT
  have htsum : ∀ x, ∑' z : D.box 1 y, J y x z = ∑ z ∈ T, J y x z := by
    intro x
    have hc : D.box 1 y = (T : Set (Fin 4 → ℤ)) := (Set.Finite.coe_toFinset _).symm
    exact (tsum_congr_set_coe (J y x) hc).trans (Finset.tsum_subtype T (J y x))
  have hmove : ∀ a z, ∫⁻ x, J (y + intVec (slabShift D a)) x z ∂P =
      ∫⁻ x, J y x (z - slabShift D a) ∂P := by
    intro a z
    simp_rw [stationary_shift hJs]
    exact (hstat (slabShift D a)).lintegral_comp (hJm y _)
  have h1 : ∫⁻ x, shiftSum D J y s x ∂P =
      ∫⁻ x, ∑ a ∈ Finset.Icc 1 (shiftCount D), ∑ z ∈ s, J y x (z - slabShift D a) ∂P := by
    unfold shiftSum
    rw [lintegral_finsetSum _ fun a _ => Finset.measurable_sum _ fun _ _ => hJm _ _,
      lintegral_finsetSum _ fun a _ => Finset.measurable_sum _ fun _ _ => hJm _ _]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [lintegral_finsetSum _ fun _ _ => hJm _ _, lintegral_finsetSum _ fun _ _ => hJm _ _]
    exact Finset.sum_congr rfl fun z _ => hmove a z
  have h2 : ∀ x, ∑ a ∈ Finset.Icc 1 (shiftCount D), ∑ z ∈ s, J y x (z - slabShift D a) ≤
      ENNReal.ofReal (2 * W + 3) * ∑ w ∈ T, J y x w := by
    intro x
    refine sum_shifts_le _ (slabShift D) s T (J y x) _ (fun a ha z hz => ?_) fun w _ => ?_
    · rw [hT, Set.Finite.mem_toFinset]
      exact hsbox a (Finset.mem_Icc.1 ha).2 z hz
    · rw [← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal (card_shifts_le D ho hW y w _ fun a ha => ?_)
      exact hs _ (Finset.mem_filter.1 ha).2
  have h3 : ∫⁻ x, ∑ w ∈ T, J y x w ∂P ≤ L := by
    refine le_trans (le_of_eq ?_) hbox
    simp_rw [htsum]
    unfold lqNorm
    simp only [ENNReal.rpow_one, div_one]
  rw [h1]
  refine (lintegral_mono h2).trans ?_
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun _ _ => hJm _ _)]
  exact mul_le_mul' le_rfl h3

end HDHC.ExtF

end
