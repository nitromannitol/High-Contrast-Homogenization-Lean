module

public import HDHC.Proofs.Exterior.PlatePrice.MassSum
public import HDHC.Proofs.Exterior.EquilibriumCharge
public import HDHC.Proofs.Exterior.SlabBoxes
public import HDHC.Proofs.Exterior.FrameBoxCount
public import HDHC.Proofs.Walk.AdjointObservation.Points
public import HDHC.Proofs.Walk.EnvironmentTranspose.Field

/-!
# The boxes, their terminals, and a rough bound for the price of the plates

For the lemma on the price of the plates: the inclusions between the boxes `𝖡₁(y)` and `𝖡₂(y)` and,
at every level `U`, the bound of the energy of the equilibrium function by the weights of the cells
of `𝖡₂(y)`. It serves for small `U`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.ExtE

variable {n : ℕ} {S : Type} [MeasurableSpace S] {D : ThinData n S} {q : ThinConst}

/-- The unit of length of the boxes in the direction `e i`. -/
noncomputable def rad (D : ThinData n S) (i : Fin 4) : ℝ :=
  D.F.U ^ (if i = 0 then 9 / 10 else 9 / 20 : ℝ)

theorem one_le_rad (hU : 1 ≤ D.F.U) (i : Fin 4) : 1 ≤ rad D i :=
  Real.one_le_rpow hU (by split_ifs <;> norm_num)

theorem mem_box_rad (j : ℝ) (y : Vec 4) (z : Fin 4 → ℤ) :
    z ∈ D.box j y ↔ ∀ i, |vecDot (D.e i) (intVec z - y)| ≤ 4 * j * rad D i := by
  refine ⟨fun h i => ?_, fun h => ⟨?_, fun i hi => ?_⟩⟩
  · unfold rad
    split_ifs with hi
    · exact hi ▸ h.1
    · exact h.2 i hi
  · simpa [rad] using h 0
  · simpa [rad, hi] using h i

theorem abs_vecDot_tri (f a b c : Vec 4) :
    |vecDot f (a - c)| ≤ |vecDot f (a - b)| + |vecDot f (b - c)| := by
  have h : vecDot f (a - c) = vecDot f (a - b) + vecDot f (b - c) := by
    unfold vecDot
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
  rw [h]
  exact abs_add_le _ _

/-- A point of the cell at the origin has coefficients at most one. -/
theorem abs_vecDot_point_le (he : ∀ i j, vecDot (D.e i) (D.e j) = if i = j then 1 else 0)
    (a : Terminal 4 n) (i : Fin 4) : |vecDot (D.e i) a.point| ≤ 1 :=
  (ExtF.abs_frame_le_two_mul he i (r := 1 / 2) (by norm_num)
    (AdjointObservation.abs_point_le a)).trans_eq (by norm_num)

/-- A regular cell map in the orientation of the observation, from one in the other. -/
theorem env_field (x : Sample 4 S) :
    D.env.field x = D.F.field x ∨ D.env.field x = fun z => (D.F.field x z)ᵀ := by
  unfold ThinData.env Level.sideEnv
  cases D.side
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem ae_regular (hS : IsThinSetting q D) : ∀ᵐ x ∂D.V.law, 1 ≤ D.F.U ∧
    (∀ z, 1 ≤ D.V.weight (x z)) ∧ (∀ z, IsRegularCellMap D.F.U q.s.c (D.V.weight (x z))
      (D.F.field x z)) ∧
    ∀ z, IsRegularCellMap D.F.U q.s.c (D.V.weight (x z)) (D.env.field x z) := by
  filter_upwards [hS.level.massLevel.environment.isNetworkField] with x hx
  have h : ∀ z, IsRegularCellMap D.F.U q.s.c (D.V.weight (x z)) (D.F.field x z) := hx.regular
  refine ⟨hx.one_le_U, hx.one_le_H, h, fun z => ?_⟩
  rcases env_field (D := D) x with h' | h' <;> rw [h']
  · exact h z
  · exact (h z).transpose

theorem sum_subtype_eq {α : Type*} {B : Set α} (hB : B.Finite) (f : α → ℝ) :
    ∑' z : B, f z = ∑ z ∈ hB.toFinset, f z := by
  rw [tsum_subtype B f, tsum_eq_sum (s := hB.toFinset) fun z hz =>
    Set.indicator_of_notMem (by simpa using hz) f]
  exact Finset.sum_congr rfl fun z hz => Set.indicator_of_mem (by simpa using hz) f

/-- A terminal of a cell outside `𝖡₂(y)` is at distance at least one from the cells of
`N₁(𝖡₁(y))`. -/
theorem one_le_dist (hU : 1 ≤ D.F.U)
    (he : ∀ i j, vecDot (D.e i) (D.e j) = if i = j then 1 else 0) (y : Vec 4)
    {z z' : Fin 4 → ℤ} (hz : z ∈ latticeNbhd 1 (D.box 1 y)) (hz' : z' ∉ D.box 2 y)
    (a : Terminal 4 n) {p : Vec 4} (hp : ‖p - intVec z‖ ≤ 1 / 2) :
    1 ≤ dist (intVec z' + a.point) p := by
  obtain ⟨z0, hz0, h01⟩ := hz
  rw [mem_box_rad] at hz0
  rw [mem_box_rad, not_forall] at hz'
  obtain ⟨i, hi⟩ := hz'
  have hfar : ∃ k, 2 ≤ |z' k - z k| := by
    by_contra hcon
    push Not at hcon
    have h1 : |vecDot (D.e i) (intVec z' - intVec z)| ≤ 2 := by
      refine (ExtF.abs_frame_le_two_mul he i (r := 1) zero_le_one fun k => ?_).trans_eq
        (by norm_num)
      have : |z' k - z k| ≤ 1 := Int.le_of_lt_add_one (hcon k)
      simpa [intVec] using (mod_cast this : |(z' k : ℝ) - z k| ≤ 1)
    have h2 : |vecDot (D.e i) (intVec z - intVec z0)| ≤ 2 := by
      refine (ExtF.abs_frame_le_two_mul he i (r := 1) zero_le_one fun k => ?_).trans_eq
        (by norm_num)
      have : |z k - z0 k| ≤ 1 := by simpa using h01 k
      simpa [intVec] using (mod_cast this : |(z k : ℝ) - z0 k| ≤ 1)
    have h3 := abs_vecDot_tri (D.e i) (intVec z') (intVec z) y
    have h4 := abs_vecDot_tri (D.e i) (intVec z) (intVec z0) y
    have h5 := hz0 i
    have h6 := one_le_rad hU i
    exact hi (by linarith)
  obtain ⟨k, hk⟩ := hfar
  have h1 : (2 : ℝ) ≤ |(z' k : ℝ) - z k| := mod_cast hk
  have h2 := AdjointObservation.abs_point_le a k
  have h3 : |p k - z k| ≤ 1 / 2 := by
    simpa [intVec] using (norm_le_pi_norm (p - intVec z) k).trans hp
  have h4 : 1 ≤ |(z' k + a.point k) - p k| := by
    have e : (z' k : ℝ) - z k = ((z' k + a.point k) - p k) + (p k - z k) + -a.point k := by ring
    have := abs_add_three ((z' k + a.point k) - p k) (p k - z k) (-a.point k)
    rw [← e, abs_neg] at this
    linarith
  refine h4.trans ?_
  have := norm_le_pi_norm ((intVec z' + a.point) - p) k
  rwa [← dist_eq_norm, Real.norm_eq_abs] at this

/-- At every level, the energy of the equilibrium function is at most twice the sum of the constants
of the cells of `𝖡₂(y)`. -/
theorem energy_le_weights (hS : IsThinSetting q D) (y : Vec 4) (hfin : (D.box 2 y).Finite) :
    ∀ᵐ x ∂D.V.law, ∀ 𝔥, IsEquilibrium (D.env.field x) (D.box 1 y) (D.box 2 y) 𝔥 →
      (globalNet fun z => (D.env.field x z)ᵀ).energySum 𝔥 ≤
        ENNReal.ofReal (2 * max 1 q.s.c) *
          ∑ z ∈ hfin.toFinset, ENNReal.ofReal (D.V.weight (x z)) ^ max 1 q.s.c := by
  filter_upwards [ae_regular hS] with x ⟨hU, hH, _, hreg⟩ 𝔥 h
  have he := hS.orthonormal
  set C := max 1 q.s.c with hC
  have hC0 : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  set T : Set (Vec 4) := ⋃ z ∈ latticeNbhd 1 (D.box 1 y), {p | ‖p - intVec z‖ ≤ 1 / 2} with hT
  set ξ : Contact 4 n → ℝ := fun w => max (1 - Metric.infDist w.point T) 0 with hξ
  have hTne : T.Nonempty := by
    set z : Fin 4 → ℤ := fun k => round (y k) with hz
    have hz1 : z ∈ D.box 1 y := by
      rw [mem_box_rad]
      intro i
      refine (ExtF.abs_frame_le_two_mul he i (r := 1 / 2) (by norm_num) fun k => ?_).trans ?_
      · rw [Pi.sub_apply, abs_sub_comm]
        exact abs_sub_round (y k)
      · linarith [one_le_rad hU i]
    refine ⟨intVec z, Set.mem_iUnion₂.2 ⟨z, ⟨z, hz1, fun _ => by simp⟩, ?_⟩⟩
    simp
  have h1 : ∀ w ∈ contactsOf n (latticeNbhd 1 (D.box 1 y)), ξ w = 1 := by
    rintro w ⟨z, hz, a, rfl⟩
    have : (glue z a).point ∈ T := by
      refine Set.mem_iUnion₂.2 ⟨z, hz, ?_⟩
      rw [Set.mem_ofPred_eq, glue_point, add_sub_cancel_left,
        pi_norm_le_iff_of_nonneg (by norm_num)]
      exact AdjointObservation.abs_point_le a
    simp [hξ, Metric.infDist_zero_of_mem this]
  have h0 : ∀ w ∉ innerContacts n (D.box 2 y), ξ w = 0 := by
    intro w hw
    simp only [innerContacts, Set.mem_ofPred_eq, not_forall] at hw
    obtain ⟨z', a, rfl, hz'⟩ := hw
    have : 1 ≤ Metric.infDist (glue z' a).point T := by
      refine (Metric.le_infDist hTne).2 fun p hp => ?_
      obtain ⟨z, hz, hp⟩ := Set.mem_iUnion₂.1 hp
      rw [glue_point]
      exact one_le_dist hU he y hz hz' a hp
    exact max_eq_right (by linarith)
  have h12 : contactsOf n (latticeNbhd 1 (D.box 1 y)) ⊆ innerContacts n (D.box 2 y) := by
    intro w hw
    by_contra hc
    exact zero_ne_one ((h0 w hc).symm.trans (h1 w hw))
  have hA := fun z => (hreg z).isNetwork
  have hb := ExtF.IsEquilibrium.energy_le_price (by norm_num) hA (fun z => (hreg z).isIrreducible)
    hfin h12 h ξ (fun _ => 0) h1 h0 (fun _ _ => by simp [IsZeroTotal])
    (fun _ _ => by simp [glueSum])
  have hprice : ∀ z, price (D.env.field x z) (cellVolt ξ z) 0 ≤ C * D.V.weight (x z) ^ C := by
    intro z
    have hlip : HasLipBound (cellVolt ξ z) 1 := by
      intro a b
      rw [one_mul]
      refine (abs_max_sub_max_le_abs _ _ (0 : ℝ)).trans ?_
      rw [sub_sub_sub_cancel_left, abs_sub_comm, ← Real.dist_eq]
      refine ((Metric.lipschitz_infDist_pt T).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul, glue_point, glue_point, dist_add_left, dist_eq_norm,
        pi_norm_le_iff_of_nonneg (show 0 ≤ eucDist a.point b.point from Real.sqrt_nonneg _)]
      intro k
      rw [Real.norm_eq_abs]
      refine Real.abs_le_sqrt ?_
      rw [sq]
      exact Finset.single_le_sum (f := fun k => (a.point - b.point) k * (a.point - b.point) k)
        (fun _ _ => mul_self_nonneg _) (Finset.mem_univ k)
    refine ((hreg z).bounds.voltage _ 1 zero_le_one hlip).trans ?_
    rw [one_pow, mul_one]
    exact mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow_of_exponent_le (hH z) (le_max_right _ _))
      (Real.rpow_nonneg (zero_le_one.trans (hH z)) _) hC0
  rw [ExtF.IsEquilibrium.energySum_eq hA hfin h]
  rw [sum_subtype_eq hfin (fun z => cellE (D.env.field x) z 𝔥),
    sum_subtype_eq hfin (fun z => price (D.env.field x z) (cellVolt ξ z) 0)] at hb
  rw [sum_subtype_eq hfin (fun z => cellE (D.env.field x) z 𝔥)]
  have hsum : ∑ z ∈ hfin.toFinset, cellE (D.env.field x) z 𝔥 ≤
      (2 * C) * ∑ z ∈ hfin.toFinset, D.V.weight (x z) ^ C := by
    refine hb.trans ?_
    rw [mul_assoc, Finset.mul_sum (a := C)]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hprice z) zero_le_two
  refine (ENNReal.ofReal_le_ofReal hsum).trans_eq ?_
  rw [ENNReal.ofReal_mul (mul_nonneg zero_le_two hC0),
    ENNReal.ofReal_sum_of_nonneg fun z _ => Real.rpow_nonneg (zero_le_one.trans (hH z)) _]
  exact congrArg _ (Finset.sum_congr rfl fun z _ =>
    (ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans (hH z)) hC0).symm)

/-- The norm of the sum of the constants of the cells of a finite set. -/
theorem lqNorm_weight_sum_le (hS : IsThinSetting q D) {C r : ℝ} (hC : 1 ≤ C) (hr : 1 ≤ r)
    (B : Finset (Fin 4 → ℤ)) :
    lqNorm r (fun x => ∑ z ∈ B, ENNReal.ofReal (D.V.weight (x z)) ^ C) D.V.law ≤
      B.card * ENNReal.ofReal ((2 * D.K) ^ max (q.s.cH (C * r)) 0) := by
  have hE := hS.level.massLevel.environment
  refine (lqNorm_finset_sum_le hr B fun z _ => ?_).trans ?_
  · exact ((hE.measurable_weight.comp (measurable_pi_apply z)).ennreal_ofReal.pow_const _).aemeasurable
  · refine (Finset.sum_le_sum fun z _ => ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    exact lqNorm_weight_rpow_le hE hS.one_lt hC hr z

end HDHC.ExtE
