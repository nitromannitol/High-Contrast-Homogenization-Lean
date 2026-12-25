module

public import HDHC.Proofs.Exterior.FarSumBasic

/-!
# The cells of the data and the bounds for one cell far from them

The data live on cells near the centre. Far from these cells the local cost is small compared with
the total cost, and the energy of the resolvent is small compared with the weights.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.ExtE

namespace FarSum

/-- The data live on cells near the centre. -/
theorem exists_data_cells (hT : ThinScales.Stmt) (q : ThinConst) (hq : q.IsValid) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (D : ThinData n S),
        IsThinSetting q D → ∃ B : Finset (Fin 4 → ℤ),
          (∀ z ∈ B, ‖intVec z - D.x₀‖ ≤ (2 * D.K) ^ C * D.F.U ^ 3) ∧
          (∀ z ∉ B, D.slopes z = 0 ∧ D.loads z = 0) ∧
          ∀ x : Contact 4 n, x.1 ∉ B → D.datum x = 0 := by
  classical
  obtain ⟨CT, hCT0, hsc⟩ := hT q hq
  obtain ⟨CL, hCL0, hlev⟩ := CompactK12.exists_level_bounds LevelDecay.proof 4 q.𝔟 q.c
    (by norm_num) hq.one_le_c
  refine ⟨CT + CL + 3, by positivity, fun n S _ _ D h => ?_⟩
  have hU : 1 ≤ D.F.U := h.level.massLevel.level.one_le
  have hU0 : 0 < D.F.U := by linarith
  have hK := h.one_lt
  set κ : ℝ := 2 * D.K with hκ
  have hκ2 : 2 ≤ κ := by rw [hκ]; linarith
  have hκ1 : 1 ≤ κ := by linarith
  have hκ0 : 0 < κ := by linarith
  have hsc' := hsc n S D h
  have hsupp : ∀ z, sampleWeight D.χ (D.l • D.W.A) D.x₀ z ≠ 0 → intVec z ∈ D.region (κ ^ CT) :=
    hsc'.2.2.2.2.1
  have ht : 0 < D.t := (Real.rpow_pos_of_pos hU0 _).trans_le h.le_time
  have htU : D.t ≤ 4 * D.F.U ^ 4 := by
    have h1 : D.F.U ^ (2 + Exterior.alp) ≤ D.F.U ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast D.F.U 4]
      exact Real.rpow_le_rpow_of_exponent_le hU (by norm_num [Exterior.alp])
    have h2 : 0 ≤ D.F.U ^ 4 := by positivity
    linarith [h.time_le]
  have hlv := (hlev n S D.V D.K h.mesh hK h.level.massLevel.cellEnv D.F
    h.level.massLevel.level).2.1
  -- the points of a region are near the centre
  have hreg : ∀ r : ℝ, 0 ≤ r → ∀ y ∈ D.region r, ‖y - D.x₀‖ ≤ κ ^ CL * r * (2 * D.F.U ^ 2) := by
    rintro r hr y ⟨v, hv, rfl⟩
    have hb : 0 ≤ κ ^ CL * r * (2 * D.F.U ^ 2) := by positivity
    have h1 : vecNormSq (((r * D.timeLength) • D.F.A) *ᵥ v) ≤
        (κ ^ CL * r * (2 * D.F.U ^ 2)) ^ 2 := by
      rw [smul_mulVec]
      have e : ∀ (c : ℝ) (u : Vec 4), vecNormSq (c • u) = c ^ 2 * vecNormSq u := by
        intro c u
        unfold vecNormSq vecDot
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [e, mul_pow]
      have h2 : D.timeLength ^ 2 = D.t / D.F.U :=
        Real.sq_sqrt (div_nonneg ht.le hU0.le)
      have h3 : vecNormSq (D.F.A *ᵥ v) ≤ κ ^ CL * D.F.U :=
        (hlv v).trans (mul_le_of_le_one_right (by positivity) hv.le)
      have h4 : κ ^ CL ≤ (κ ^ CL) ^ 2 := by
        rw [sq]
        exact le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hκ1 hCL0)
      calc r ^ 2 * D.timeLength ^ 2 * vecNormSq (D.F.A *ᵥ v)
          ≤ r ^ 2 * D.timeLength ^ 2 * (κ ^ CL * D.F.U) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = r ^ 2 * D.t * κ ^ CL := by rw [h2]; field_simp
        _ ≤ r ^ 2 * (4 * D.F.U ^ 4) * (κ ^ CL) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left htU (sq_nonneg _)) h4 (by positivity)
              (by positivity)
        _ = (κ ^ CL * r * (2 * D.F.U ^ 2)) ^ 2 := by ring
    rw [add_sub_cancel_left]
    refine (pi_norm_le_iff_of_nonneg hb).2 fun i => ?_
    rw [Real.norm_eq_abs]
    refine abs_le_of_sq_le_sq (le_trans ?_ h1) hb
    unfold vecNormSq vecDot
    rw [sq]
    exact Finset.single_le_sum
      (f := fun i => (((r * D.timeLength) • D.F.A) *ᵥ v) i *
        (((r * D.timeLength) • D.F.A) *ᵥ v) i)
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)
  set R : ℝ := κ ^ (CT + CL + 3) * D.F.U ^ 3 with hR
  have hR0 : 0 ≤ R := by positivity
  obtain ⟨A, hA, -⟩ := X10.exists_ballFinset D.x₀ hR0
  refine ⟨A.filter fun z => ‖intVec z - D.x₀‖ ≤ R, fun z hz => (Finset.mem_filter.1 hz).2,
    fun z hz => ?_, fun x hx => ?_⟩
  all_goals
    have e1 : κ ^ (CT + CL + 3) = κ ^ CT * κ ^ CL * κ ^ 3 := by
      rw [Real.rpow_add hκ0, Real.rpow_add hκ0, ← Real.rpow_natCast κ 3]
      norm_num
    have hCT1 : 1 ≤ κ ^ CT := Real.one_le_rpow hκ1 hCT0
    have hCL1 : 1 ≤ κ ^ CL := Real.one_le_rpow hκ1 hCL0
    have h8 : 8 ≤ κ ^ 3 := by
      have := pow_le_pow_left₀ zero_le_two hκ2 3
      norm_num at this
      exact this
  · have hfar : ¬ ‖intVec z - D.x₀‖ ≤ R := fun h' =>
      hz (Finset.mem_filter.2 ⟨hA z h', h'⟩)
    have h0 : sampleWeight D.χ (D.l • D.W.A) D.x₀ z = 0 := by
      by_contra hc
      refine hfar ((hreg _ (by positivity) _ (hsupp z hc)).trans ?_)
      rw [hR, e1]
      have h2 : D.F.U ^ 2 ≤ D.F.U ^ 3 := pow_le_pow_right₀ hU (by norm_num)
      calc κ ^ CL * κ ^ CT * (2 * D.F.U ^ 2)
          ≤ κ ^ CL * κ ^ CT * (κ ^ 3 * D.F.U ^ 3) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (by linarith) h2 (by positivity) (by positivity)) (by positivity)
        _ = κ ^ CT * κ ^ CL * κ ^ 3 * D.F.U ^ 3 := by ring
    simp [ThinData.slopes, ThinData.loads, h0]
  · unfold ThinData.datum
    split_ifs with hp
    swap
    · rfl
    exfalso
    refine hx (Finset.mem_filter.2 ?_)
    suffices h' : ‖intVec x.1 - D.x₀‖ ≤ R from ⟨hA _ h', h'⟩
    have h1 := hreg _ (by positivity) _ hp
    have h2 : ‖x.point - intVec x.1‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i =>
        (norm_le_pi_norm (x.point - intVec x.1) i).trans (Change.norm_point_sub_le x)
    have h3 : ‖intVec x.1 - D.x₀‖ ≤ 1 + ‖x.point - D.x₀‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub (intVec x.1) x.point D.x₀
      rw [norm_sub_rev (intVec x.1) x.point] at this
      linarith
    have h4 : D.F.U ^ (2 * Exterior.tau) ≤ D.F.U := by
      conv_rhs => rw [← Real.rpow_one D.F.U]
      exact Real.rpow_le_rpow_of_exponent_le hU (by norm_num [Exterior.tau, Exterior.alp])
    have h5 : κ ^ CL * (2 * D.F.U ^ (2 * Exterior.tau)) * (2 * D.F.U ^ 2) ≤
        4 * κ ^ CL * D.F.U ^ 3 := by
      have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 4 * κ ^ CL * D.F.U ^ 2)
      nlinarith only [this]
    have h6 : 1 ≤ κ ^ CL * D.F.U ^ 3 := one_le_mul_of_one_le_of_one_le hCL1 (one_le_pow₀ hU)
    have h7 : 5 * (κ ^ CL * D.F.U ^ 3) ≤ R := by
      rw [hR, e1]
      have h8' : 5 ≤ κ ^ CT * κ ^ 3 := by
        have := mul_le_mul hCT1 h8 (by norm_num) (by positivity)
        linarith
      calc 5 * (κ ^ CL * D.F.U ^ 3) ≤ κ ^ CT * κ ^ 3 * (κ ^ CL * D.F.U ^ 3) :=
            mul_le_mul_of_nonneg_right h8' (by positivity)
        _ = κ ^ CT * κ ^ CL * κ ^ 3 * D.F.U ^ 3 := by ring
    linarith

/-- The local cost of a cell far from the data, from the total cost. -/
theorem cost_le_far {d n J : ℕ} {U κ₀ t cA : ℝ} {A : (Fin d → ℤ) → CellMap d n}
    {m : Contact d n → ℝ} {a c' : (Fin d → ℤ) → Vec d} {B : Finset (Fin d → ℤ)} (hU : 0 ≤ U)
    (ht : 0 ≤ t) (hm0 : ∀ y, 0 ≤ m y) (hreg : ∀ z, IsNetwork (A z)) (z' : Fin d → ℤ) {r : ℝ}
    (hr2 : 2 ≤ r)
    (hfar : ∑' z : farCells (↑B : Set (Fin d → ℤ)) r,
        ENNReal.ofReal (cellE A z ((Observation.flux a c').adjoint κ₀ U t A m) +
          t⁻¹ * faceSum z fun x => m x * (Observation.flux a c').adjoint κ₀ U t A m x ^ 2) ≤
      ENNReal.ofReal (cA * t * (t / r) ^ J) * (Observation.flux a c').adjointEnergy κ₀ U t A m)
    (hac : ∀ z ∉ B, a z = 0 ∧ c' z = 0) (hz' : ∀ v ∈ B, r ≤ latticeSize (z' - v)) :
    ENNReal.ofReal ((Observation.flux a c').cost κ₀ U t A m z') ≤
      ENNReal.ofReal (cA * t * (t / r) ^ J) *
        ∑' z, ENNReal.ofReal ((Observation.flux a c').cost κ₀ U t A m z) := by
  set o := Observation.flux a c' with ho
  set u := o.adjoint κ₀ U t A m with hu
  have hE : ∀ z, 0 ≤ energy (A z) (cellVolt u z - cellFlatVolt (o.slope z)) := fun z =>
    (hreg z).energy_nonneg _
  have hF : ∀ z, 0 ≤ faceSum z (fun x => m x * u x ^ 2) := fun z =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (hm0 _) (sq_nonneg _)
  have hsq : ∀ v : Vec d, 0 ≤ vecNormSq v := fun v => vecNormSq_nonneg v
  have hdc : ∀ z, 0 ≤ o.dataCost U t z := fun z =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun e _ =>
      add_nonneg (hsq _) (mul_nonneg (inv_nonneg.2 hU) (hsq _))
  have htot : o.adjointEnergy κ₀ U t A m ≤ ∑' z, ENNReal.ofReal (o.cost κ₀ U t A m z) := by
    unfold Observation.adjointEnergy massNormSq
    rw [← hu, ← CompactK12.tsum_ofReal_faceSum (fun x => mul_nonneg (hm0 x) (sq_nonneg (u x))),
      ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun z => ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 ht),
      ← ENNReal.ofReal_add (hE z) (mul_nonneg (inv_nonneg.2 ht) (hF z))]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold Observation.cost
    rw [← hu]
    linarith [hdc z]
  have hself : z' ∉ B := by
    intro hB
    have h1 := hz' z' hB
    have h2 : latticeSize (z' - z') = 0 := by simp [latticeSize]
    rw [h2, Nat.cast_zero] at h1
    linarith
  have hnb : ∀ (i : Fin d) (v : ℤ), -1 ≤ v → v ≤ 1 → z' + Pi.single i v ∉ B := by
    intro i v hv hv' hB
    have h1 := hz' _ hB
    have h2 : latticeSize (z' - (z' + Pi.single i v)) ≤ 1 := by
      refine Finset.sup_le fun j _ => ?_
      simp only [Pi.sub_apply, Pi.add_apply, Pi.single_apply]
      split_ifs <;> omega
    have h3 : (latticeSize (z' - (z' + Pi.single i v)) : ℝ) ≤ 1 := by exact_mod_cast h2
    linarith
  have h0 : cellFlatVolt (n := n) (0 : Vec d) = 0 := by
    funext x
    simp [cellFlatVolt, vecDot]
  have hdata : o.dataCost U t z' = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun b _ => ?_
    have h2 := hnb i (if b then 1 else -1) (by split_ifs <;> omega) (by split_ifs <;> omega)
    simp [(hac z' hself).1, (hac z' hself).2, (hac _ h2).1, (hac _ h2).2, vecNormSq, vecDot]
  have hslope : o.slope z' = 0 := (hac z' hself).1
  have hcost : o.cost κ₀ U t A m z' =
      cellE A z' u + t⁻¹ * faceSum z' (fun x => m x * u x ^ 2) := by
    rw [Observation.cost, hdata, hslope, h0, sub_zero, add_zero, ← hu]
    rfl
  have hmem : z' ∈ farCells (↑B : Set (Fin d → ℤ)) r := fun v hv => hz' v hv
  rw [hcost]
  refine le_trans ?_ (hfar.trans (mul_le_mul_right htot _))
  exact ENNReal.le_tsum (f := fun z : farCells (↑B : Set (Fin d → ℤ)) r =>
    ENNReal.ofReal (cellE A z u + t⁻¹ * faceSum z fun x => m x * u x ^ 2)) ⟨z', hmem⟩

/-- The energy and the mass of the resolvent on a cell far from the data. -/
theorem energy_le_far {n k J : ℕ} {U c₁ κ₀ t cr b : ℝ} {A : (Fin 4 → ℤ) → CellMap 4 n}
    {H : (Fin 4 → ℤ) → ℝ} {m : Contact 4 n → ℝ} (hc : 1 ≤ c₁) (ht : 1 ≤ t)
    (hA : IsNetworkField U c₁ κ₀ A H) (hm : IsSpeedMass c₁ k A H m) {f : Contact 4 n → ℝ}
    {B : Finset (Fin 4 → ℤ)} (hb : 0 ≤ b) (hfb : ∀ y, |f y| ≤ b)
    (hf : ∀ x : Contact 4 n, x.1 ∉ B → f x = 0) (hcr : 0 ≤ cr)
    (hrange : ∀ x, (fieldWalk κ₀ A m t).lexpectLifetimes 1 x (fun l =>
      ENNReal.ofReal ((1 + (WalkPath.visited Prod.fst x l).ncard +
        Metric.diam (WalkPath.visited Prod.fst x l)) ^ J)) ≤ ENNReal.ofReal (cr * t ^ J))
    (z' : Fin 4 → ℤ) {r : ℝ} (hr : 0 < r)
    (hfar : ∀ z'' ∈ latticeBox 404 z', ∀ v ∈ B, r ≤ latticeSize (z'' - v)) :
    cellE A z' ((fieldWalk κ₀ A m t).resolvent f) +
        t⁻¹ * faceSum z' (fun x => m x * (fieldWalk κ₀ A m t).resolvent f x ^ 2) ≤
      2 * (b * (cr * t ^ J / r ^ J)) ^ 2 * c₁ *
        ∑ z'' ∈ latticeBox 404 z', ∑ y ∈ latticeBox k z'', H y ^ c₁ := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hc0 : 0 ≤ c₁ := zero_le_one.trans hc
  have hW : (fieldWalk κ₀ A m t).IsAdmissible :=
    W3.isAdmissible_fieldWalk (by norm_num) hA ht0 hm.area_le
  have hm0 : ∀ x, 0 ≤ m x := fun x =>
    (AdjointObservation.contactArea_pos 4 n).le.trans (hm.area_le x)
  set u := (fieldWalk κ₀ A m t).resolvent f with hu
  set M : ℝ := b * (cr * t ^ J / r ^ J) with hM
  have hself : z' ∈ latticeBox 404 z' := W3.mem_latticeBox.2 fun i => by omega
  have huM : ∀ y : Contact 4 n, y.1 ∈ latticeBox 404 z' → |u y| ≤ M := fun y hy =>
    FieldDecay.abs_resolvent_far (x := y) hW hb hfb hf (J := J) (cr := cr) (t := t) (r := r) hr hcr
      ht0.le (hfar y.1 hy) (hrange y)
  have hF : ∀ z, 0 ≤ faceSum z (fun x => m x * u x ^ 2) := fun z =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (hm0 _) (sq_nonneg _)
  have hbox : ∀ z'' ∈ latticeBox 404 z', faceSum z'' (fun x => m x * u x ^ 2) ≤
      M ^ 2 * c₁ * ∑ y ∈ latticeBox k z'', H y ^ c₁ := by
    intro z'' hz''
    have h1 : faceSum z'' (fun x => m x * u x ^ 2) ≤ faceSum z'' m * M ^ 2 := by
      rw [faceSum, faceSum, Finset.sum_mul]
      refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hm0 _)
      have h2 := pow_le_pow_left₀ (abs_nonneg _) (huM (z'', a) hz'') 2
      rwa [sq_abs] at h2
    have h3 := Plain.faceSum_le_sum_weight hm hA.one_le_H z''
    rw [max_eq_left hc] at h3
    refine h1.trans ((mul_le_mul_of_nonneg_right h3 (sq_nonneg _)).trans_eq ?_)
    ring
  obtain ⟨hT, hplate, _⟩ := hm.plates_transpose
  have heq : ∀ x, hT z' x ≠ 0 → (globalNet A).op u x + t⁻¹ * m x * u x = 0 := by
    intro x hx
    have h1 : x.1 ∉ B := by
      intro hxB
      have hlt : ‖x.point - intVec z'‖ < 100 * (4 : ℕ) :=
        lt_of_not_ge fun hge => hx ((hplate z').zero x hge)
      have h2 : x.1 ∈ latticeBox (100 * 4) z' :=
        W3.mem_box_of_near (z := z') (z' := x.1) (a := W3.posTerm x) (by rwa [W3.glue_posTerm])
      have h3 : x.1 ∈ latticeBox 404 z' := by
        refine W3.mem_latticeBox.2 fun i => ?_
        have := (W3.mem_latticeBox.1 h2) i
        omega
      have h4 := hfar x.1 h3 x.1 hxB
      have h5 : latticeSize (x.1 - x.1) = 0 := by simp [latticeSize]
      rw [h5, Nat.cast_zero] at h4
      linarith
    have h2 := WalkW2.op_resolvent hW f x
      ((WalkW2.lresolvent_abs_le hW hfb x).trans_lt ENNReal.ofReal_lt_top)
    rw [hf x h1, mul_zero, one_div] at h2
    exact h2
  have hcell := (CellEnergyBound.proof 4 n k U κ₀ c₁ c₁ A H m (by norm_num) hA hm z' (hT z')
    (hplate z') u).2 t⁻¹ (inv_nonneg.2 ht0.le) heq
  change cellE A z' u ≤ 1 / 2 * ∑ z'' ∈ latticeBox 404 z',
    faceSum z'' (fun x => m x * u x ^ 2) at hcell
  have hzz : t⁻¹ * faceSum z' (fun x => m x * u x ^ 2) ≤
      ∑ z'' ∈ latticeBox 404 z', faceSum z'' (fun x => m x * u x ^ 2) :=
    (mul_le_of_le_one_left (hF z') (inv_le_one_of_one_le₀ ht)).trans
      (Finset.single_le_sum (f := fun z'' => faceSum z'' (fun x => m x * u x ^ 2))
        (fun z'' _ => hF z'') hself)
  have hsum := Finset.sum_le_sum hbox
  rw [← Finset.mul_sum] at hsum
  have h0 : 0 ≤ ∑ z'' ∈ latticeBox 404 z', faceSum z'' (fun x => m x * u x ^ 2) :=
    Finset.sum_nonneg fun z'' _ => hF z''
  have e : 2 * M ^ 2 * c₁ * ∑ z'' ∈ latticeBox 404 z', ∑ y ∈ latticeBox k z'', H y ^ c₁ =
      2 * (M ^ 2 * c₁ * ∑ z'' ∈ latticeBox 404 z', ∑ y ∈ latticeBox k z'', H y ^ c₁) := by ring
  rw [e]
  linarith

end FarSum

end HDHC.ExtE
