module

public import HDHC.Proofs.Compact.LocalMinimizer
public import HDHC.Proofs.Compact.StationaryOscillation.Moments

/-!
# Shifts, measurability and energies of the smoothed step function

Helper for `StationaryOscillation.Stmt`: for a voltage `v` with `v - p · x` stationary, the
functions `b - P_L b` and `∇P_L b` are stationary, and the loaded energy of a region has the
expected mean.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.CompactK10

open CompactK2 MeanPotential IsotropicT1

variable {d n : ℕ} {S : Type*} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}

/-- `b - P_L b` in a sample. -/
noncomputable def resid (χ : Vec d → ℝ) (L : Mat d) (v : Sample d S → Contact d n → ℝ)
    (x : Sample d S) (y : Vec d) : ℝ :=
  cellStep (v x) y - kernelMean χ L (cellStep (v x)) y

/-! ## Measurability -/

theorem measurable_cellStep_comp {α : Type*} [MeasurableSpace α]
    {v : Sample d S → Contact d n → ℝ} (hv : ∀ y, Measurable fun x => v x y)
    {f : α → Sample d S} {g : α → Vec d} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => cellStep (v (f a)) (g a) := by
  have h1 : Measurable fun q : Sample d S × (Fin d → ℤ) => areaVal v q.1 q.2 :=
    measurable_from_prod_countable_left fun u => measurable_areaVal hv u
  have h2 : Measurable (cellIndex (d := d)) :=
    Measurable.of_eval fun i =>
      Int.measurable_floor.comp ((measurable_pi_apply i).add_const _)
  exact h1.comp (hf.prodMk (h2.comp hg))

theorem measurable_smoothed {χ : Vec d → ℝ} (hχ : IsBump χ) (L : Mat d)
    {v : Sample d S → Contact d n → ℝ} (hv : ∀ y, Measurable fun x => v x y) (y : Vec d) :
    Measurable fun x => kernelMean χ L (cellStep (v x)) y := by
  have h1 : Measurable fun q : Sample d S × Vec d =>
      meanKernel χ L q.2 * cellStep (v q.1) (y - q.2) := by
    refine Measurable.mul ?_ ?_
    · exact (contDiff_meanKernel hχ.contDiff L).continuous.measurable.comp measurable_snd
    · exact measurable_cellStep_comp hv measurable_fst (measurable_const.sub measurable_snd)
  have h2 : StronglyMeasurable fun x : Sample d S =>
      ∫ t : Vec d, meanKernel χ L t * cellStep (v x) (y - t) :=
    StronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Vec d)))
      (f := fun q : Sample d S × Vec d => meanKernel χ L q.2 * cellStep (v q.1) (y - q.2))
      h1.stronglyMeasurable
  have h3 : (fun x => kernelMean χ L (cellStep (v x)) y) =
      fun x => ∫ t : Vec d, meanKernel χ L t * cellStep (v x) (y - t) := by
    funext x
    rw [kernelMean_eq_integral]
    rfl
  rw [h3]
  exact h2.measurable

theorem measurable_fderiv_smoothed {χ : Vec d → ℝ} (hχ : IsBump χ) {L : Mat d} (hL : L.PosDef)
    {v : Sample d S → Contact d n → ℝ} (hv : ∀ y, Measurable fun x => v x y) (y e : Vec d) :
    Measurable fun x => fderiv ℝ (kernelMean χ L (cellStep (v x))) y e := by
  set h : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hh
  have h1 : ∀ x, Filter.Tendsto (fun k => (h k)⁻¹ *
      (kernelMean χ L (cellStep (v x)) (y + h k • e) - kernelMean χ L (cellStep (v x)) y))
      Filter.atTop (nhds (fderiv ℝ (kernelMean χ L (cellStep (v x))) y e)) := by
    intro x
    have h2 : HasFDerivAt (kernelMean χ L (cellStep (v x)))
        (fderiv ℝ (kernelMean χ L (cellStep (v x))) y) y :=
      (((MeanPotential.contDiff_kernelMean hχ hL (locallyIntegrable_cellStep (v x))).differentiable
        (by simp)) y).hasFDerivAt
    have h3 := h2.lim e (c := fun k => (h k)⁻¹) (l := Filter.atTop) (by
      have h4 : (fun k => ‖(h k)⁻¹‖) = fun k : ℕ => (k : ℝ) + 1 := by
        funext k
        simp only [hh, one_div, inv_inv]
        exact Real.norm_of_nonneg (by positivity)
      rw [h4]
      exact Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa only [inv_inv, smul_eq_mul] using h3
  refine measurable_of_tendsto_metrizable (fun k => ?_) (tendsto_pi_nhds.2 h1)
  exact ((measurable_smoothed hχ L hv _).sub (measurable_smoothed hχ L hv _)).const_mul _

theorem measurable_gradSq {χ : Vec d → ℝ} (hχ : IsBump χ) {L : Mat d} (hL : L.PosDef) (A : Mat d)
    {v : Sample d S → Contact d n → ℝ} (hv : ∀ y, Measurable fun x => v x y) (y : Vec d) :
    Measurable fun x => vecNormSq (A *ᵥ vecGrad (kernelMean χ L (cellStep (v x))) y) := by
  unfold vecNormSq vecDot mulVec dotProduct vecGrad
  refine Finset.measurable_sum _ fun i _ => ?_
  have h : Measurable fun x => ∑ j, A i j *
      fderiv ℝ (kernelMean χ L (cellStep (v x))) y (Pi.single j 1) :=
    Finset.measurable_sum _ fun j _ => (measurable_fderiv_smoothed hχ hL hv _ _).const_mul _
  exact h.mul h

/-- Joint measurability along a segment. -/
theorem measurable_gradSq_segment {χ : Vec d → ℝ} (hχ : IsBump χ) {L : Mat d} (hL : L.PosDef)
    (A : Mat d) {v : Sample d S → Contact d n → ℝ} (hv : ∀ y, Measurable fun x => v x y)
    (z : Vec d) : Measurable (Function.uncurry fun (r : ℝ) (x : Sample d S) =>
      vecNormSq (A *ᵥ vecGrad (kernelMean χ L (cellStep (v x))) (r • z))) := by
  refine (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (fun x => ?_) fun r => (measurable_gradSq hχ hL A hv _).stronglyMeasurable).measurable
  have hF := MeanPotential.contDiff_kernelMean hχ hL (locallyIntegrable_cellStep (v x))
  have h5 : ∀ i, Continuous fun r : ℝ => vecGrad (kernelMean χ L (cellStep (v x))) (r • z) i :=
    fun i => ((hF.continuous_fderiv (by simp)).comp (continuous_id.smul continuous_const)).clm_apply
      continuous_const
  have h7 : Continuous fun r : ℝ => A *ᵥ vecGrad (kernelMean χ L (cellStep (v x))) (r • z) :=
    (Matrix.mulVecLin A).continuous_of_finiteDimensional.comp (continuous_pi h5)
  change Continuous fun r : ℝ => ∑ i, (A *ᵥ vecGrad (kernelMean χ L (cellStep (v x))) (r • z)) i *
    (A *ᵥ vecGrad (kernelMean χ L (cellStep (v x))) (r • z)) i
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp h7).mul ((continuous_apply i).comp h7)

/-! ## Shifts -/

theorem contact_point_shift (a : Fin d → ℤ) (y : Contact d n) :
    (shiftContact a y).point = y.point + intVec a := by
  unfold Contact.point shiftContact
  have h : intVec (y.1 + a) = intVec y.1 + intVec a := by
    funext i
    simp [intVec]
  rw [h]
  abel

theorem ae_shift_voltage {v : Sample d S → Contact d n → ℝ} {p : Vec d}
    (hv : IsStationaryFun E.law fun x y => v x y - vecDot p y.point) (a : Fin d → ℤ) :
    ∀ᵐ x ∂E.law, ∀ y : Contact d n,
      v (shiftSample a x) y = v x (y.1 + a, y.2) - vecDot p (intVec a) := by
  filter_upwards [hv a] with x hx y
  have h := hx y
  have h1 : vecDot p (shiftContact a y).point =
      vecDot p y.point + vecDot p (intVec a) := by
    rw [contact_point_shift]
    unfold vecDot
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply, mul_add]
  rw [h1] at h
  change v (shiftSample a x) y = v x (shiftContact a y) - vecDot p (intVec a)
  linarith

theorem hasStationaryDiff_of_affine {v : Sample d S → Contact d n → ℝ} {p : Vec d}
    (hv : IsStationaryFun E.law fun x y => v x y - vecDot p y.point) :
    HasStationaryDiff E.law v := by
  intro a
  filter_upwards [ae_shift_voltage hv a] with x hx y y'
  rw [hx y, hx y']
  change v x (y.1 + a, y.2) - _ - (v x (y'.1 + a, y'.2) - _) =
    v x (y.1 + a, y.2) - v x (y'.1 + a, y'.2)
  ring

theorem ae_shift (hd : 1 ≤ d) {χ : Vec d → ℝ} (hχ : IsBump χ) {L : Mat d} (hL : L.PosDef)
    {v : Sample d S → Contact d n → ℝ} {p : Vec d}
    (hv : IsStationaryFun E.law fun x y => v x y - vecDot p y.point) (a : Fin d → ℤ) :
    ∀ᵐ x ∂E.law, (∀ y, resid χ L v (shiftSample a x) y = resid χ L v x (y + intVec a)) ∧
      (∀ y, vecGrad (kernelMean χ L (cellStep (v (shiftSample a x)))) y =
        vecGrad (kernelMean χ L (cellStep (v x))) (y + intVec a)) ∧
      areaVal v (shiftSample a x) 0 = areaVal v x a - vecDot p (intVec a) := by
  filter_upwards [ae_shift_voltage hv a] with x hx
  have h1 := kernelMean_shift hd hχ hL (v := v x) (w := v (shiftSample a x)) hx
  have h2 := cellStep_shift hd (v := v x) (w := v (shiftSample a x)) hx
  refine ⟨fun y => ?_, h1.2, ?_⟩
  · unfold resid
    rw [h1.1, h2]
    ring
  · have h3 := h2 0
    have h4 : cellIndex (0 : Vec d) = 0 := by
      funext i
      change ⌊(0 : ℝ) + 1 / 2⌋ = 0
      rw [zero_add, Int.floor_eq_zero_iff]
      exact ⟨by norm_num, by norm_num⟩
    have h5 : cellIndex (intVec a) = a := by
      funext i
      change ⌊(a i : ℝ) + 1 / 2⌋ = a i
      rw [Int.floor_eq_iff]
      constructor <;> linarith
    rw [zero_add] at h3
    unfold cellStep at h3
    rwa [h4, h5] at h3

/-! ## Boxes -/

theorem cellIndex_intVec (a : Fin d → ℤ) : cellIndex (intVec a) = a := by
  funext i
  change ⌊(a i : ℝ) + 1 / 2⌋ = a i
  rw [Int.floor_eq_iff]
  constructor <;> linarith

theorem cellIndex_mem_latticeBox {y y' : Vec d} {σ : ℝ} {J : ℕ} (h : ∀ i, |y' i - y i| ≤ σ)
    (hJ : σ + 1 ≤ J) : cellIndex y' ∈ latticeBox J (cellIndex y) := by
  have key : ∀ i, |cellIndex y' i - cellIndex y i| ≤ (J : ℤ) := by
    intro i
    have h1 : ((cellIndex y i : ℝ)) ≤ y i + 1 / 2 := Int.floor_le (y i + 1 / 2)
    have h2 : y i + 1 / 2 < (cellIndex y i : ℝ) + 1 := Int.lt_floor_add_one (y i + 1 / 2)
    have h3 : ((cellIndex y' i : ℝ)) ≤ y' i + 1 / 2 := Int.floor_le (y' i + 1 / 2)
    have h4 : y' i + 1 / 2 < (cellIndex y' i : ℝ) + 1 := Int.lt_floor_add_one (y' i + 1 / 2)
    have h5 := abs_le.1 (h i)
    have h6 : |((cellIndex y' i - cellIndex y i : ℤ) : ℝ)| ≤ (J : ℝ) := by
      push_cast
      rw [abs_le]
      constructor <;> linarith [h5.1, h5.2]
    exact_mod_cast h6
  refine Finset.mem_Icc.2 ⟨fun i => ?_, fun i => ?_⟩
  · have h1 := (abs_le.1 (key i)).1
    change cellIndex y i - (J : ℤ) ≤ cellIndex y' i
    omega
  · have h1 := (abs_le.1 (key i)).2
    change cellIndex y' i ≤ cellIndex y i + (J : ℤ)
    omega

/-- A sum over a set of cells is at most the sum over all cells of a region that contains it. -/
theorem sum_le_tsum_cells {α : Type*} [DecidableEq α] (Q : Finset α) {β : Type*} {T : Set β}
    (e : α → β) (he : Function.Injective e) (hT : ∀ k ∈ Q, e k ∈ T) (F : β → ℝ≥0∞) :
    ∑ k ∈ Q, F (e k) ≤ ∑' u : T, F u := by
  set e' : {k // k ∈ Q} → T := fun k => ⟨e k.1, hT k.1 k.2⟩ with he'
  have h1 : Function.Injective e' := fun a b hab =>
    Subtype.ext (he (congrArg (Subtype.val : T → β) hab))
  have h2 := ENNReal.tsum_comp_le_tsum_of_injective h1 fun u : T => F u
  rw [tsum_fintype] at h2
  refine le_trans ?_ h2
  rw [← Finset.sum_coe_sort Q]

/-! ## The loaded energy -/

/-- A terminal is a place on a face and a side. -/
def placeSideEquiv (d n : ℕ) : FacePlace d n × Bool ≃ Terminal d n where
  toFun p := ⟨p.1.1, p.2, p.1.2⟩
  invFun a := (⟨a.dir, a.idx⟩, a.positive)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The mean of the loaded energy without loads of the cells of a box. -/
theorem lintegral_loadedEnergy_le (hE : E.IsEnvironment s K U) {t : ℝ} (ht : 1 ≤ t)
    {v f : Sample d S → Contact d n → ℝ} (hv : ∀ y, Measurable fun x => v x y)
    (hf : ∀ y, Measurable fun x => f x y) (hvd : HasStationaryDiff E.law v)
    (hfs : IsStationaryFun E.law f) {𝓔 : ℝ≥0∞}
    (h𝓔 : E.meanEnergy v + ENNReal.ofReal t * E.meanSq f ≤ 𝓔) (O : Set (Vec d)) (M : ℕ)
    (c : Fin d → ℤ) (hO : cellsMeeting O ⊆ ↑(latticeBox M c)) :
    ∫⁻ x, loadedEnergy U t (E.field x) (E.mass x) (v x) (f x) 0 0 O ∂E.law ≤
      2 * (latticeBox (M + 1) c).card * 𝓔 := by
  set g : Sample d S → Contact d n → ℝ≥0∞ := fun x y =>
    ENNReal.ofReal (E.mass x y * f x y ^ 2) with hg
  set En : (Fin d → ℤ) → Sample d S → ℝ≥0∞ := fun u x =>
    ENNReal.ofReal (cellE (E.field x) u (v x)) with hEn
  set Fc : (Fin d → ℤ) → Sample d S → ℝ≥0∞ := fun u x =>
    ENNReal.ofReal (faceSum u fun y => E.mass x y * f x y ^ 2) with hFc
  have hEm : ∀ u, Measurable (En u) := fun u => (W9.measurable_cellE hE hv u).ennreal_ofReal
  have hFm : ∀ u, Measurable (Fc u) := fun u => (W9.measurable_faceMass hE hf u).ennreal_ofReal
  have hpt : ∀ᵐ x ∂E.law, loadedEnergy U t (E.field x) (E.mass x) (v x) (f x) 0 0 O ≤
      ∑ u ∈ latticeBox M c, En u x +
        ENNReal.ofReal t * (2 * ∑ u ∈ latticeBox (M + 1) c, Fc u x) := by
    filter_upwards [hE.isNetworkField, hE.isSpeedMass] with x hx hm
    have hm0 : ∀ y, 0 ≤ E.mass x y := fun y => (contactArea_pos d n).le.trans (hm.area_le y)
    have hmf : ∀ y, 0 ≤ E.mass x y * f x y ^ 2 := fun y => mul_nonneg (hm0 y) (sq_nonneg _)
    set F : (Fin d → ℤ) → ℝ≥0∞ := fun u =>
      En u x + ENNReal.ofReal t * ∑ a : Terminal d n, g x (glue u a) with hF
    have h1 : loadedEnergy U t (E.field x) (E.mass x) (v x) (f x) 0 0 O =
        ∑' u : cellsMeeting O, F u := by
      unfold loadedEnergy
      refine tsum_congr fun u => ?_
      have h2 : unitPrice U (E.field x u.1)ᵀ ((0 : (Fin d → ℤ) → Terminal d n → ℝ) u.1)
          ((0 : (Fin d → ℤ) → Terminal d n → ℝ) u.1) = 0 := by
        unfold unitPrice
        simp only [Pi.zero_apply, smul_zero]
        exact LocalMin.price_zero_zero _
      have h3 : 0 ≤ cellE (E.field x) u.1 (v x) :=
        W9.cellE_nonneg (hx.regular u.1).isNetwork _
      have h4 : 0 ≤ t * ∑ a : Terminal d n, E.mass x (glue u.1 a) * f x (glue u.1 a) ^ 2 :=
        mul_nonneg (by linarith) (Finset.sum_nonneg fun a _ => hmf _)
      rw [h2, add_zero, ENNReal.ofReal_add h3 h4, ENNReal.ofReal_mul (by linarith : 0 ≤ t),
        ENNReal.ofReal_sum_of_nonneg fun a _ => hmf _]
    have h5 : ∑' u : cellsMeeting O, F u ≤ ∑ u ∈ latticeBox M c, F u := by
      refine (ENNReal.tsum_mono_subtype F hO).trans_eq ?_
      exact Finset.tsum_subtype (latticeBox M c) F
    rw [h1]
    refine h5.trans ?_
    rw [hF]
    simp only
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    refine add_le_add le_rfl (mul_le_mul_right ?_ _)
    have h6 : ∀ u ∈ latticeBox M c, ∑ a : Terminal d n, g x (glue u a) ≤
        ∑ a : Terminal d n, g x (glue u a) := fun _ _ => le_rfl
    have h7 : ∀ u : Fin d → ℤ, ∑ a : Terminal d n, g x (glue u a) =
        ∑ q : FacePlace d n, g x (u, q) +
          ∑ q : FacePlace d n, g x (u - Pi.single q.1 1, q) := by
      intro u
      rw [← (placeSideEquiv d n).sum_comp, Fintype.sum_prod_type_right, Fintype.sum_bool]
      rfl
    have h8 : ∀ u, Fc u x = ∑ q : FacePlace d n, g x (u, q) := fun u =>
      ENNReal.ofReal_sum_of_nonneg fun q _ => hmf _
    simp only [h7, h8]
    rw [Finset.sum_add_distrib, two_mul]
    have hsub : latticeBox M c ⊆ latticeBox (M + 1) c := by
      intro u hu
      have h9 := Finset.mem_Icc.1 hu
      refine Finset.mem_Icc.2 ⟨fun i => ?_, fun i => ?_⟩
      · have h10 := h9.1 i
        simp only at h10 ⊢
        omega
      · have h10 := h9.2 i
        simp only at h10 ⊢
        omega
    refine add_le_add (Finset.sum_le_sum_of_subset hsub) ?_
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun q _ => ?_
    set e : Fin d → ℤ := Pi.single q.1 1 with he
    have hinj : Set.InjOn (fun u : Fin d → ℤ => u - e) (latticeBox M c) := fun a _ b _ h =>
      sub_left_injective h
    rw [← Finset.sum_image (f := fun u => g x (u, q)) hinj]
    refine Finset.sum_le_sum_of_subset fun w hw => ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hw
    have h9 := Finset.mem_Icc.1 hu
    have h11 : ∀ i, 0 ≤ e i ∧ e i ≤ 1 := by
      intro i
      rw [he, Pi.single_apply]
      split_ifs <;> omega
    refine Finset.mem_Icc.2 ⟨fun i => ?_, fun i => ?_⟩
    · have h10 := h9.1 i
      have h12 := h11 i
      simp only [Pi.sub_apply] at h10 ⊢
      omega
    · have h10 := h9.2 i
      have h12 := h11 i
      simp only [Pi.sub_apply] at h10 ⊢
      omega
  have hme : ∀ u, ∫⁻ x, En u x ∂E.law = E.meanEnergy v := fun u =>
    W9.lintegral_cellE_comp hE hv hvd u ENNReal.measurable_ofReal
  have hms : ∀ u, ∫⁻ x, Fc u x ∂E.law = E.meanSq f := fun u =>
    W9.lintegral_faceMass_comp hE hf hfs u ENNReal.measurable_ofReal
  refine (lintegral_mono_ae hpt).trans ?_
  have hEs : Measurable fun x => ∑ u ∈ latticeBox M c, En u x :=
    Finset.measurable_sum _ fun u _ => hEm u
  have hFs : Measurable fun x => ∑ u ∈ latticeBox (M + 1) c, Fc u x :=
    Finset.measurable_sum _ fun u _ => hFm u
  rw [lintegral_add_left hEs, lintegral_const_mul _ (hFs.const_mul _),
    lintegral_const_mul _ hFs, lintegral_finsetSum _ fun u _ => hEm u,
    lintegral_finsetSum _ fun u _ => hFm u]
  simp only [hme, hms, Finset.sum_const, nsmul_eq_mul]
  set N1 : ℝ≥0∞ := ((latticeBox (M + 1) c).card : ℝ≥0∞) with hN1
  have hcard : ((latticeBox M c).card : ℝ≥0∞) ≤ N1 := by
    refine Nat.cast_le.2 (Finset.card_le_card fun u hu => ?_)
    have h9 := Finset.mem_Icc.1 hu
    refine Finset.mem_Icc.2 ⟨fun i => ?_, fun i => ?_⟩
    · have h10 := h9.1 i
      simp only at h10 ⊢
      omega
    · have h10 := h9.2 i
      simp only at h10 ⊢
      omega
  have h1 : (latticeBox M c).card * E.meanEnergy v ≤ 2 * N1 * E.meanEnergy v :=
    mul_le_mul_left (hcard.trans (le_mul_of_one_le_left' one_le_two)) _
  have h3 : ENNReal.ofReal t * (2 * (N1 * E.meanSq f)) = 2 * N1 * (ENNReal.ofReal t *
      E.meanSq f) := by ring
  rw [h3]
  refine (add_le_add h1 le_rfl).trans ?_
  rw [← mul_add]
  exact mul_le_mul_right h𝓔 _

end HDHC.CompactK10
