module

public import HDHC.Proofs.Compact.EllipsoidStartSet.Far
public import HDHC.Proofs.Compact.EllipsoidStartSet.Sample
public import HDHC.Proofs.Compact.LocalMinimum.Region
public import HDHC.Proofs.Exterior.FarCosts.Boxes
public import HDHC.Proofs.Exterior.FarSumCells
public import HDHC.Proofs.Exterior.FarSumEnv
public import HDHC.Statements.Compact.LocalMeasurement

/-!
# The costs of one cell far from the data, near the centre

A cell outside `U^τ/2` times the ellipsoid of the time, at distance at most `(2K)^C₀ U^5` from the
centre of the data, has nested boxes about it that miss the data. There the adjoint solution solves
the equation of the transposed network, so the local measurement applies from one box to the next.
After many boxes the massive energy of the small box, which carries the local costs, is smaller than
every negative power of the level times the total cost.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.ExtE

namespace FarCell

variable {d n : ℕ} {U κ₀ c₁ t : ℝ} {A : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ}
  {m : Contact d n → ℝ} {a c : (Fin d → ℤ) → Vec d}

/-- Off the data the local cost is the local energy and mass of the adjoint solution. -/
theorem cost_off_data {z : Fin d → ℤ} (h : ∀ z' ∈ latticeBox 1 z, a z' = 0 ∧ c z' = 0) :
    (Observation.flux a c).cost κ₀ U t A m z =
      cellE A z ((Observation.flux a c).adjoint κ₀ U t A m) +
        t⁻¹ * faceSum z fun x => m x * (Observation.flux a c).adjoint κ₀ U t A m x ^ 2 := by
  have hself : z ∈ latticeBox 1 z := W3.mem_latticeBox.2 fun i => by omega
  have hnb : ∀ (i : Fin d) (v : ℤ), -1 ≤ v → v ≤ 1 → z + Pi.single i v ∈ latticeBox 1 z := by
    intro i v hv hv'
    refine W3.mem_latticeBox.2 fun j => ?_
    simp only [Pi.add_apply, Pi.single_apply]
    split_ifs <;> omega
  have hdata : (Observation.flux a c).dataCost U t z = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun b _ => ?_
    have h2 := h _ (hnb i (if b then 1 else -1) (by split_ifs <;> omega) (by split_ifs <;> omega))
    simp [(h z hself).1, (h z hself).2, h2.1, h2.2, vecNormSq, vecDot]
  have hslope : (Observation.flux a c).slope z = 0 := (h z hself).1
  have h0 : cellFlatVolt (n := n) (0 : Vec d) = 0 := by
    funext x
    simp [cellFlatVolt, vecDot]
  unfold Observation.cost cellE
  rw [hslope, h0, sub_zero, hdata, add_zero]

/-- The local costs of the cells of the smallest of the nested boxes are at most `3 Λ^I` times the
total cost, if one step from a box to the next larger one gains the factor `Λ`. -/
theorem sum_cost_le_of_step (hd : 1 ≤ d) (ht : 1 ≤ t) (hU : 0 ≤ U) {k : ℕ}
    (hA : IsNetworkField U c₁ κ₀ A H) (hs : IsSpeedMass c₁ k A H m)
    (N : Finset (Fin d → ℤ)) (hN : ∀ z ∉ N, a z = 0 ∧ c z = 0)
    (Q : ℕ → Set (Vec d)) (I : ℕ) (Λ : ℝ≥0∞) (hfin : (cellsMeeting (Q I)).Finite)
    (hfree : ∀ i ≤ I, ∀ z'' ∈ cellsMeeting (Q i), ∀ z₂ ∈ latticeBox 1 z'', a z₂ = 0 ∧ c z₂ = 0)
    (hstep : ∀ i < I,
      (∀ z ∈ cellsMeeting (Q (i + 1)), ∀ y : Terminal d n,
        (globalNet fun z => (A z)ᵀ).op ((Observation.flux a c).adjoint κ₀ U t A m) (glue z y) +
          t⁻¹ * m (glue z y) * (Observation.flux a c).adjoint κ₀ U t A m (glue z y) = 0) →
      massiveEnergy t (fun z => (A z)ᵀ) m ((Observation.flux a c).adjoint κ₀ U t A m) (Q i) ≤
        Λ * massiveEnergy t (fun z => (A z)ᵀ) m ((Observation.flux a c).adjoint κ₀ U t A m)
          (Q (i + 1)))
    (W : Finset (Fin d → ℤ)) (hW : ∀ z ∈ W, z ∈ cellsMeeting (Q 0)) :
    ∑ z ∈ W, ENNReal.ofReal ((Observation.flux a c).cost κ₀ U t A m z) ≤
      3 * Λ ^ I * ∑' z, ENNReal.ofReal ((Observation.flux a c).cost κ₀ U t A m z) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  set w := (Observation.flux a c).adjoint κ₀ U t A m with hw
  have hm0 : ∀ x, 0 ≤ m x := fun x => (AdjointObservation.contactArea_pos d n).le.trans
    (hs.area_le x)
  set f : (Fin d → ℤ) → ℝ≥0∞ := fun z => ENNReal.ofReal
    (cellE (fun z => (A z)ᵀ) z w + t⁻¹ * ∑ y : Terminal d n, m (glue z y) * w (glue z y) ^ 2)
    with hf
  have h1 : ∑ z ∈ W, ENNReal.ofReal ((Observation.flux a c).cost κ₀ U t A m z) ≤
      massiveEnergy t (fun z => (A z)ᵀ) m w (Q 0) := by
    have h2 : ∀ z ∈ W, ENNReal.ofReal ((Observation.flux a c).cost κ₀ U t A m z) ≤
        (cellsMeeting (Q 0)).indicator f z := by
      intro z hz
      rw [Set.indicator_of_mem (hW z hz)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [cost_off_data (hfree 0 (Nat.zero_le _) z (hW z hz)), ← hw]
      have he : cellE A z w = cellE (fun z => (A z)ᵀ) z w :=
        (energy_transpose (A z) (cellVolt w z)).symm
      have hsum : faceSum z (fun x => m x * w x ^ 2) ≤
          ∑ y : Terminal d n, m (glue z y) * w (glue z y) ^ 2 :=
        C17b.faceSum_le_sum_glue z (fun x => m x * w x ^ 2)
          fun x => mul_nonneg (hm0 x) (sq_nonneg _)
      rw [he]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 ht0.le))
    refine (Finset.sum_le_sum h2).trans ?_
    refine (ENNReal.sum_le_tsum W).trans_eq ?_
    exact (tsum_subtype (cellsMeeting (Q 0)) f).symm
  have h3 : massiveEnergy t (fun z => (A z)ᵀ) m w (Q 0) ≤
      Λ ^ I * massiveEnergy t (fun z => (A z)ᵀ) m w (Q I) := by
    refine C17b.le_pow_mul_of_step (E := fun i => massiveEnergy t (fun z => (A z)ᵀ) m w (Q i))
      fun i hi => hstep i hi fun z hz y => ?_
    rw [C17b.adjoint_equation hd ht hA hs (C17b.finite_support_source N hN) (glue z y)]
    exact C17b.source_eq_zero z y fun z' hz' =>
      hfree (i + 1) hi z hz z' (W3.mem_latticeBox.2 fun j => by have := abs_le.1 (hz' j); omega)
  have h4 : massiveEnergy t (fun z => (A z)ᵀ) m w (Q I) ≤
      3 * ∑' z, ENNReal.ofReal ((Observation.flux a c).cost κ₀ U t A m z) :=
    C17b.massiveEnergy_le_three hd ht0 hU (fun z => (hA.regular z).isNetwork) hs.area_le hfin
      fun z hz => (hfree I le_rfl z hz z (W3.mem_latticeBox.2 fun i => by omega)).1
  refine h1.trans (h3.trans ((mul_le_mul_right h4 _).trans_eq ?_))
  ring

/-- A measurable exceptional set, off which a property of small exceptional measure holds. -/
theorem exists_bad {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → Prop} {b : ℝ≥0∞}
    (h : μ {x | ¬ P x} ≤ b) : ∃ E, MeasurableSet E ∧ (∀ x ∉ E, P x) ∧ μ E ≤ b :=
  ⟨toMeasurable μ {x | ¬ P x}, measurableSet_toMeasurable _ _,
    fun _ hx => by_contra fun hp => hx (subset_toMeasurable _ _ hp),
    (measure_toMeasurable _).trans_le h⟩

/-- The norm of the indicator of a set. -/
theorem lqNorm_indicator_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ} (hp : 0 < p)
    {E : Set Ω} (hE : MeasurableSet E) : lqNorm p (E.indicator 1) μ = μ E ^ (1 / p) := by
  unfold lqNorm
  congr 1
  rw [← lintegral_indicator_one hE]
  congr 1
  funext x
  by_cases hx : x ∈ E <;> simp [hx, hp]

/-- The radius of the level is within the range of the local measurement at the time `t`. -/
theorem thin_radius {S : Type} [MeasurableSpace S] {q : ThinConst} {D : ThinData n S}
    (h : IsThinSetting q D) :
    (2 * D.K) ^ (-(2 * max q.E 0)) *
      (D.F.U * D.F.radius Exterior.bet (1 / 4) q.E D.K ^ 2) ≤ D.t := by
  have hU : 1 ≤ D.F.U := h.level.massLevel.level.one_le
  have hU0 : 0 < D.F.U := by linarith
  have hκ1 : 1 ≤ 2 * D.K := by linarith [h.one_lt]
  have hκ0 : 0 < 2 * D.K := by linarith
  have hM0 : 0 < opNorm D.F.M := (Real.rpow_pos_of_pos hU0 _).trans h.norm_lt
  set E' : ℝ := max q.E 0 with hE'
  set b : ℝ := Exterior.bet + Exterior.the / 4 with hb
  have hr0 : 0 ≤ D.F.radius Exterior.bet (1 / 4) q.E D.K :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hκ0.le _) (Real.rpow_nonneg hU0.le _))
      (Real.rpow_nonneg hM0.le _)
  have hr : D.F.radius Exterior.bet (1 / 4) q.E D.K ≤ (2 * D.K) ^ E' * D.F.U ^ b := by
    have hM : opNorm D.F.M ^ (-(1 / 4) : ℝ) ≤ (D.F.U ^ (1 - Exterior.the)) ^ (-(1 / 4) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hU0 _) h.norm_lt.le (by norm_num)
    rw [← Real.rpow_mul hU0.le] at hM
    unfold Level.radius
    refine (mul_le_mul (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hκ1 (le_max_left q.E 0))
      (Real.rpow_nonneg hU0.le _)) hM (Real.rpow_nonneg hM0.le _)
      (mul_nonneg (Real.rpow_nonneg hκ0.le _) (Real.rpow_nonneg hU0.le _))).trans_eq ?_
    rw [mul_assoc, ← Real.rpow_add hU0, hb, hE']
    congr 2
    ring
  calc (2 * D.K) ^ (-(2 * E')) * (D.F.U * D.F.radius Exterior.bet (1 / 4) q.E D.K ^ 2)
      ≤ (2 * D.K) ^ (-(2 * E')) * (D.F.U * ((2 * D.K) ^ E' * D.F.U ^ b) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr 2) hU0.le)
          (Real.rpow_nonneg hκ0.le _)
    _ = ((2 * D.K) ^ (-(2 * E')) * (2 * D.K) ^ E' * (2 * D.K) ^ E') *
          (D.F.U ^ (1 : ℝ) * D.F.U ^ b * D.F.U ^ b) := by
        rw [Real.rpow_one]; ring
    _ = D.F.U ^ (1 + b + b) := by
        rw [← Real.rpow_add hκ0, ← Real.rpow_add hκ0,
          show -(2 * E') + E' + E' = 0 by ring, Real.rpow_zero, one_mul, ← Real.rpow_add hU0,
          ← Real.rpow_add hU0]
    _ ≤ D.F.U ^ (2 + Exterior.alp) := Real.rpow_le_rpow_of_exponent_le hU (by
        rw [hb]; norm_num [Exterior.bet, Exterior.eps, Exterior.the, Exterior.alp])
    _ ≤ D.t := h.le_time

/-- The factor of one step of the local measurement, for a time at most twice the cube of the
level. -/
theorem step_factor_le {κ U t C : ℝ} (hκ : 2 ≤ κ) (hU : 1 ≤ U) (ht : 0 ≤ t) (htU : t ≤ 2 * U ^ 3) :
    ENNReal.ofReal (κ ^ C * t ^ (Exterior.tau / 100)) * ENNReal.ofReal (U ^ (Exterior.tau / 4))⁻¹ ≤
      ENNReal.ofReal (κ ^ (C + 1) * U ^ (-(Exterior.tau / 5))) := by
  have hτ : 0 < Exterior.tau := by norm_num [Exterior.tau, Exterior.alp]
  have hτ1 : Exterior.tau / 100 ≤ 1 := by norm_num [Exterior.tau, Exterior.alp]
  have hU0 : 0 < U := by linarith
  have hκ0 : 0 < κ := by linarith
  have h1 : t ^ (Exterior.tau / 100) ≤ κ * U ^ (3 * (Exterior.tau / 100)) := by
    refine (Real.rpow_le_rpow ht htU (by positivity)).trans ?_
    rw [Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_natCast U 3, ← Real.rpow_mul hU0.le,
      Nat.cast_ofNat]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hU0.le _)
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two hτ1).trans ?_
    rwa [Real.rpow_one]
  rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hκ0.le _) (Real.rpow_nonneg ht _))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.rpow_neg hU0.le]
  calc κ ^ C * t ^ (Exterior.tau / 100) * U ^ (-(Exterior.tau / 4))
      ≤ κ ^ C * (κ * U ^ (3 * (Exterior.tau / 100))) * U ^ (-(Exterior.tau / 4)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hκ0.le _))
          (Real.rpow_nonneg hU0.le _)
    _ = κ ^ (C + 1) * U ^ (3 * (Exterior.tau / 100) + -(Exterior.tau / 4)) := by
        rw [Real.rpow_add_one hκ0.ne', Real.rpow_add hU0]; ring
    _ ≤ κ ^ (C + 1) * U ^ (-(Exterior.tau / 5)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hU (by linarith))
          (Real.rpow_nonneg hκ0.le _)

/-- The constants of the bound of one cell. -/
theorem cell_arith {κ U V L j A Mw Mw4 B P C : ℝ} {N : ℕ} (hκ : 2 ≤ κ) (hU : 1 ≤ U) (hV : 0 ≤ V)
    (hA : 0 ≤ A) (hMw : 0 ≤ Mw) (hMw4 : 0 ≤ Mw4) (hB : 0 ≤ B)
    (hL : L ≤ κ ^ A * U ^ (-(j + 1))) (hC : A + Mw + Mw4 + B + P + 4 * N ≤ C) :
    (3 * L * (N * κ ^ Mw) + N * κ ^ Mw4 * (κ ^ B * U ^ (-(j + 1)))) * (κ ^ P * U * V) ≤
      κ ^ C * U ^ (-j) * V := by
  have hU0 : 0 < U := by linarith
  have hκ0 : 0 < κ := by linarith
  have hκ1 : 1 ≤ κ := by linarith
  set T : ℝ := κ ^ (A + Mw + Mw4 + B) with hT
  set u : ℝ := U ^ (-(j + 1)) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg hU0.le _
  have huU : u * U = U ^ (-j) := by
    rw [hu, ← Real.rpow_add_one hU0.ne']; congr 1; ring
  have h1 : κ ^ A * κ ^ Mw ≤ T := by
    rw [← Real.rpow_add hκ0]
    exact Real.rpow_le_rpow_of_exponent_le hκ1 (by linarith)
  have h2 : κ ^ Mw4 * κ ^ B ≤ T := by
    rw [← Real.rpow_add hκ0]
    exact Real.rpow_le_rpow_of_exponent_le hκ1 (by linarith)
  have h3 : 3 * L * (N * κ ^ Mw) + N * κ ^ Mw4 * (κ ^ B * u) ≤ 4 * N * T * u := by
    have h4 : 3 * L * (N * κ ^ Mw) ≤ 3 * N * T * u := by
      calc 3 * L * (N * κ ^ Mw) ≤ 3 * (κ ^ A * u) * (N * κ ^ Mw) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by norm_num))
              (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hκ0.le _))
        _ = 3 * N * (κ ^ A * κ ^ Mw) * u := by ring
        _ ≤ 3 * N * T * u := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1 (by positivity)) hu0
    have h5 : N * κ ^ Mw4 * (κ ^ B * u) ≤ N * T * u := by
      calc N * κ ^ Mw4 * (κ ^ B * u) = N * (κ ^ Mw4 * κ ^ B) * u := by ring
        _ ≤ N * T * u := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)) hu0
    linarith
  have h6 : (4 * N : ℝ) ≤ κ ^ (4 * (N : ℝ)) := by
    have h7 : (4 * N : ℕ) ≤ 2 ^ (4 * N) := Nat.lt_two_pow_self.le
    calc (4 * N : ℝ) ≤ (2 : ℝ) ^ (4 * N) := by exact_mod_cast h7
      _ ≤ κ ^ (4 * N) := pow_le_pow_left₀ zero_le_two hκ _
      _ = κ ^ (4 * (N : ℝ)) := by
        rw [← Real.rpow_natCast κ (4 * N)]; push_cast; rfl
  have hPV : 0 ≤ κ ^ P * U * V :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hκ0.le _) hU0.le) hV
  refine (mul_le_mul_of_nonneg_right h3 hPV).trans ?_
  have e : 4 * N * T * u * (κ ^ P * U * V) = (4 * N * (T * κ ^ P)) * (u * U) * V := by ring
  rw [e, huU]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hU0.le _)) hV
  calc 4 * N * (T * κ ^ P) ≤ κ ^ (4 * (N : ℝ)) * (T * κ ^ P) :=
        mul_le_mul_of_nonneg_right h6
          (mul_nonneg (Real.rpow_nonneg hκ0.le _) (Real.rpow_nonneg hκ0.le _))
    _ = κ ^ (4 * (N : ℝ) + (A + Mw + Mw4 + B + P)) := by
        rw [hT, ← Real.rpow_add hκ0, ← Real.rpow_add hκ0]
    _ ≤ κ ^ C := Real.rpow_le_rpow_of_exponent_le hκ1 (by linarith)

end FarCell

open FarSum FarCell in
/-- The sum of the local costs about one cell far from the data, at distance at most
`(2K)^C₀ U^5` from the centre, is negligible in every `L^a`. -/
theorem exists_farCell_le (hT : ThinScales.Stmt) (hL : LocalMeasurement.Stmt) (q : ThinConst)
    (hq : q.IsValid) (ρ : ℕ) {w a j C₀ : ℝ} (_hw : 0 ≤ w) (ha : 1 ≤ a) (hj : 0 ≤ j) (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (D : ThinData n S),
        IsThinSetting q D → (2 * D.K) ^ C ≤ D.F.U →
        ∀ z : Fin 4 → ℤ, ‖intVec z - D.x₀‖ ≤ (2 * D.K) ^ C₀ * D.F.U ^ (5 : ℝ) →
          intVec z ∉ D.region (D.F.U ^ Exterior.tau / 2) →
          lqNorm a (fun x => D.nearCost ρ w x z) D.V.law ≤
            ENNReal.ofReal ((2 * D.K) ^ C * D.F.U ^ (-j) / D.testVol) := by
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = max q.s.c 1 := ⟨_, rfl⟩
  have hcs : q.s.c ≤ c₁ := hc₁ ▸ le_max_left _ _
  have hc₁0 : 0 ≤ c₁ := zero_le_one.trans (hc₁ ▸ le_max_right _ _)
  have hτ : 0 < Exterior.tau := by norm_num [Exterior.tau, Exterior.alp]
  have hshape : IsShape Exterior.bet (1 / 4) := by
    refine ⟨?_, ?_, le_rfl, by norm_num⟩ <;> norm_num [Exterior.bet, Exterior.eps]
  obtain ⟨G, hG0, hL'⟩ := hL 4 q.𝔟 q.E₀ Exterior.bet (1 / 4) q.m₀ (by norm_num) hq.compare
    hq.threshold hshape hq.two_le hq.compact q.c q.E hq.one_le_c hq.radius q.s (2 * max q.E 0)
    (Exterior.tau / 100) (mul_nonneg zero_le_two (le_max_right _ _)) (by positivity)
  obtain ⟨I, hI⟩ := exists_nat_ge (5 * (j + 1) / Exterior.tau)
  obtain ⟨CB, M, hCB0, hM0, hbox⟩ := exists_nestedBoxes hT q hq ρ I hG0 hC₀
  have ha0 : 0 < a := by linarith
  obtain ⟨CL, hCL0, hmeas⟩ := hL' M (4 * a * (j + 1)) hM0 (mul_pos (by linarith) (by linarith))
  obtain ⟨CD, -, hdata⟩ := exists_data_cells hT q hq
  obtain ⟨CT, -, hsc⟩ := hT q hq
  obtain ⟨prof, hprof⟩ := Plain.sum_cost q hq
  obtain ⟨w', hw'⟩ : ∃ w' : ℝ, w' = max w 1 := ⟨_, rfl⟩
  have hww : w ≤ w' := hw' ▸ le_max_left _ _
  have hw1 : 1 ≤ w' := hw' ▸ le_max_right _ _
  obtain ⟨Mw, hMw⟩ : ∃ Mw : ℝ, Mw = max (q.𝔟.moment (w' * (2 * a))) 0 := ⟨_, rfl⟩
  obtain ⟨Mw4, hMw4⟩ : ∃ Mw4 : ℝ, Mw4 = max (q.𝔟.moment (w' * (2 * (2 * a)))) 0 := ⟨_, rfl⟩
  obtain ⟨P0, hP0⟩ : ∃ P0 : ℝ, P0 = max (prof (2 * a) 1) 0 := ⟨_, rfl⟩
  have hMw0 : 0 ≤ Mw := hMw ▸ le_max_right _ _
  have hMw40 : 0 ≤ Mw4 := hMw4 ▸ le_max_right _ _
  have hP00 : 0 ≤ P0 := hP0 ▸ le_max_right _ _
  set Nρ : ℕ := (2 * ρ + 1) ^ 4 with hNρ
  set A : ℝ := (CL + 1) * I with hAdef
  set B : ℝ := CL / (4 * a) with hBdef
  have hA0 : 0 ≤ A := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have hB0 : 0 ≤ B := div_nonneg hCL0 (by linarith)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = CB + (A + Mw + Mw4 + B + P0 + 4 * Nρ) := ⟨_, rfl⟩
  have hrest : 0 ≤ A + Mw + Mw4 + B + P0 + 4 * (Nρ : ℝ) := by positivity
  refine ⟨C, by linarith, fun n S _ _ D h hCU z hz hzr => ?_⟩
  obtain ⟨hU, ht1, htU⟩ := thin_time h
  have hU0 : 0 < D.F.U := by linarith
  have hK := h.one_lt
  have hκ2 : 2 ≤ 2 * D.K := by linarith
  have hκ1 : 1 ≤ 2 * D.K := by linarith
  have hκ0 : 0 < 2 * D.K := by linarith
  have ht0 : 0 < D.t := zero_lt_one.trans_le ht1
  have hCB : (2 * D.K) ^ CB ≤ D.F.U :=
    (Real.rpow_le_rpow_of_exponent_le hκ1 (by linarith)).trans hCU
  have hUt : D.F.U ≤ D.t := by
    refine le_trans ?_ h.le_time
    conv_lhs => rw [← Real.rpow_one D.F.U]
    exact Real.rpow_le_rpow_of_exponent_le hU (by norm_num [Exterior.alp])
  have hV0 : 0 < D.testVol := (hsc n S D h).1
  have hV := h.level.massLevel.cellEnv
  -- the boxes, the data and the local measurement
  obtain ⟨O, av, y₁, r, hOa, hr0, hgap, hin, hfree⟩ := hbox n S D h hCB z hz hzr
  obtain ⟨N, -, hN, -⟩ := hdata n S D h
  obtain ⟨E, hEm, hgood, hEμ⟩ := exists_bad (hmeas n S D.V D.K h.mesh hK D.F D.m D.κ₀ D.t
    h.level.massLevel hUt (thin_radius h) D.x₀)
  obtain ⟨hmass, hrate⟩ : D.env.mass = D.m ∧ D.env.rateBound = D.κ₀ := by
    unfold ThinData.env
    cases D.side <;> exact ⟨rfl, rfl⟩
  have hae := ae_network_speed h hcs hc₁0
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ≥0∞,
      Λ = ENNReal.ofReal ((2 * D.K) ^ (CL + 1) * D.F.U ^ (-(Exterior.tau / 5))) := ⟨_, rfl⟩
  set Ds : Sample 4 S → ℝ≥0∞ := fun x => ∑' z, ENNReal.ofReal (D.cost x z) with hDs
  have hD0 : 1 ≤ D.F.U ^ (Exterior.tau / 4) := Real.one_le_rpow hU (by positivity)
  have hpt : ∀ᵐ x ∂D.V.law,
      ∑ z' ∈ latticeBox ρ z, ENNReal.ofReal (D.cost x z') ≤
        (3 * Λ ^ I + E.indicator 1 x) * Ds x := by
    filter_upwards [hae] with x hx
    obtain ⟨hxn, hxs⟩ := hx
    by_cases hxE : x ∈ E
    · refine (ENNReal.sum_le_tsum _).trans (le_mul_of_one_le_left' ?_)
      rw [Set.indicator_of_mem hxE]
      exact le_add_self
    rw [Set.indicator_of_notMem hxE, add_zero]
    have h𝓐 : (fun x z => (D.env.field x z)ᵀ) ∈ ({fun x => D.F.field x,
        fun x z => (D.F.field x z)ᵀ} : Set (Sample 4 S → (Fin 4 → ℤ) → CellMap 4 n)) := by
      unfold ThinData.env
      cases D.side
      · exact Or.inr rfl
      · left
        funext x z
        exact transpose_transpose _
    refine sum_cost_le_of_step (κ₀ := D.κ₀) (U := D.F.U) (t := D.t) (A := D.env.field x)
      (m := D.m x) (a := D.slopes) (c := D.loads) (by norm_num) ht1 hU0.le hxn hxs N hN
      (fun i => frameBox O y₁ (r i)) I Λ
      ((LocalMin.finite_cellsMeeting D.x₀ _).subset fun z' ⟨y, hy, hy'⟩ =>
        ⟨y, hy, (hfree I le_rfl).1 hy'⟩)
      (fun i hi => (hfree i hi).2) (fun i hi heq => ?_) (latticeBox ρ z) hin
    have hstep := hgood x hxE _ h𝓐 O av (r i) (r (i + 1)) y₁ (D.F.U ^ (Exterior.tau / 4)) _ hOa
      hD0 (hr0 i) (hgap i hi) (hfree (i + 1) hi).1 heq
    refine hstep.trans (mul_le_mul_left ?_ _)
    rw [hΛ]
    exact step_factor_le hκ2 hU ht0.le htU
  -- the norms
  set W : Sample 4 S → ℝ≥0∞ :=
    fun x => ∑ y ∈ latticeBox ρ z, ENNReal.ofReal (D.V.weight (x y) ^ w') with hW
  have hWm : Measurable W := Finset.measurable_sum _ fun y _ =>
    LocalMin.measurable_weight_at hV y w'
  have hIm : Measurable (E.indicator (1 : Sample 4 S → ℝ≥0∞)) := measurable_const.indicator hEm
  have hDsm : Measurable Ds := by
    have henv : D.env.IsEnvironment q.s D.K D.F.U :=
      CompactK12.isEnvironment_side h.level.massLevel D.side
    have hAm : ∀ z a b, Measurable fun x => D.env.field x z a b := fun z a b =>
      (W8.isMeasurableEnv henv).field z a b
    have hmm : ∀ y, Measurable fun x => D.m x y := fun y => by
      have := (W8.isMeasurableEnv henv).mass y
      rwa [hmass] at this
    exact Measurable.tsum fun z => (measurable_family_cost (A := fun x => D.env.field x) (m := D.m)
      hAm hmm D.κ₀ D.F.U D.t (Observation.flux D.slopes D.loads) z).ennreal_ofReal
  have h2a : 1 ≤ 2 * a := by linarith
  have h4a : 1 ≤ 2 * (2 * a) := by linarith
  set f : Sample 4 S → ℝ≥0∞ := fun x => 3 * Λ ^ I * W x + W x * E.indicator 1 x with hf
  have hfm : Measurable f := (hWm.const_mul _).add (hWm.mul hIm)
  have hle : ∀ᵐ x ∂D.V.law, D.nearCost ρ w x z ≤ f x * Ds x := by
    filter_upwards [hpt, hV.one_le_weight] with x hx h1
    have hbw := boxWeight_rpow_le D ρ x h1 _hw hww z
    refine (mul_le_mul' hbw hx).trans_eq ?_
    simp only [hf, hW]
    ring
  have hΛtop : 3 * Λ ^ I ≠ ∞ := by
    rw [hΛ]
    exact ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hW2 : lqNorm (2 * a) W D.V.law ≤ (Nρ : ℝ≥0∞) * ENNReal.ofReal ((2 * D.K) ^ Mw) := by
    rw [hMw]
    exact lqNorm_weightBox_le h hw1 h2a ρ z
  have hW4 : lqNorm (2 * (2 * a)) W D.V.law ≤
      (Nρ : ℝ≥0∞) * ENNReal.ofReal ((2 * D.K) ^ Mw4) := by
    rw [hMw4]
    exact lqNorm_weightBox_le h hw1 h4a ρ z
  have hI4 : lqNorm (2 * (2 * a)) (E.indicator 1) D.V.law ≤
      ENNReal.ofReal ((2 * D.K) ^ B * D.F.U ^ (-(j + 1))) := by
    have h0 : 0 < 2 * (2 * a) := by linarith
    have hexp : 0 ≤ 1 / (2 * (2 * a)) := by positivity
    rw [lqNorm_indicator_one h0 hEm]
    refine (ENNReal.rpow_le_rpow hEμ hexp).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg
      (mul_nonneg (Real.rpow_nonneg hκ0.le _) (Real.rpow_nonneg ht0.le _)) hexp]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.mul_rpow (Real.rpow_nonneg hκ0.le _) (Real.rpow_nonneg ht0.le _),
      ← Real.rpow_mul hκ0.le, ← Real.rpow_mul ht0.le]
    have e1 : CL * (1 / (2 * (2 * a))) = B := by rw [hBdef]; ring
    have e2 : -(4 * a * (j + 1)) * (1 / (2 * (2 * a))) = -(j + 1) := by
      field_simp
      ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hU0 hUt (by linarith)) (Real.rpow_nonneg hκ0.le _)
  have hfn : lqNorm (2 * a) f D.V.law ≤
      3 * Λ ^ I * ((Nρ : ℝ≥0∞) * ENNReal.ofReal ((2 * D.K) ^ Mw)) +
        (Nρ : ℝ≥0∞) * ENNReal.ofReal ((2 * D.K) ^ Mw4) *
          ENNReal.ofReal ((2 * D.K) ^ B * D.F.U ^ (-(j + 1))) := by
    refine (lqNorm_add_le h2a (hWm.const_mul _).aemeasurable (hWm.mul hIm).aemeasurable).trans ?_
    refine add_le_add ?_ ?_
    · rw [lqNorm_const_mul (by linarith) hΛtop]
      exact mul_le_mul_right hW2 _
    · exact (FarSum.lqNorm_mul_le (by linarith) hWm.aemeasurable hIm.aemeasurable).trans
        (mul_le_mul' hW4 hI4)
  have hDn : lqNorm (2 * a) Ds D.V.law ≤
      ENNReal.ofReal ((2 * D.K) ^ P0 * D.F.U * D.testVol⁻¹) := by
    rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hκ0.le _) hU0.le)]
    refine (hprof n S D h (2 * a) 1 h2a one_pos).trans (mul_le_mul_left ?_ _)
    unfold lossFactor
    rw [Real.rpow_one]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hκ1 (hP0 ▸ le_max_left _ _)) hU0.le)
  refine (LocalMin.lqNorm_mono_ae ha0.le hle).trans ?_
  refine (FarSum.lqNorm_mul_le ha0 hfm.aemeasurable hDsm.aemeasurable).trans
    ((mul_le_mul' hfn hDn).trans ?_)
  -- the constants
  have hΛr : Λ ^ I = ENNReal.ofReal (((2 * D.K) ^ (CL + 1) * D.F.U ^ (-(Exterior.tau / 5))) ^ I) := by
    rw [hΛ, ENNReal.ofReal_pow (mul_nonneg (Real.rpow_nonneg hκ0.le _)
      (Real.rpow_nonneg hU0.le _))]
  set l : ℝ := ((2 * D.K) ^ (CL + 1) * D.F.U ^ (-(Exterior.tau / 5))) ^ I with hl
  have hl0 : 0 ≤ l := pow_nonneg (mul_nonneg (Real.rpow_nonneg hκ0.le _)
    (Real.rpow_nonneg hU0.le _)) _
  have hlle : l ≤ (2 * D.K) ^ A * D.F.U ^ (-(j + 1)) := by
    rw [hl, mul_pow, ← Real.rpow_mul_natCast hκ0.le, ← Real.rpow_mul_natCast hU0.le, ← hAdef]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hU ?_)
      (Real.rpow_nonneg hκ0.le _)
    rw [div_le_iff₀ hτ] at hI
    linarith
  have hn1 : 0 ≤ (Nρ : ℝ) * (2 * D.K) ^ Mw :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hκ0.le _)
  have hn2 : 0 ≤ (Nρ : ℝ) * (2 * D.K) ^ Mw4 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hκ0.le _)
  have hn3 : 0 ≤ (2 * D.K) ^ B * D.F.U ^ (-(j + 1)) :=
    mul_nonneg (Real.rpow_nonneg hκ0.le _) (Real.rpow_nonneg hU0.le _)
  rw [hΛr, ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_natCast Nρ, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hl0), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul hn2,
    ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg (by norm_num) hl0) hn1) (mul_nonneg hn2 hn3),
    ← ENNReal.ofReal_mul (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hl0) hn1)
      (mul_nonneg hn2 hn3))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_eq_mul_inv]
  exact cell_arith hκ2 hU (inv_nonneg.2 hV0.le) hA0 hMw0 hMw40 hB0 hlle (by linarith)

end HDHC.ExtE
