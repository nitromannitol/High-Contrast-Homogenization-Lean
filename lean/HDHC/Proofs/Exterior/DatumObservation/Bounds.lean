module

public import HDHC.Defs.Exterior.ThinBox
public import HDHC.Statements.ThreeStart.AdjointFar
public import HDHC.Proofs.Exterior.DatumObservation.Annuli
public import HDHC.Proofs.Exterior.DatumObservation.Geometry
import HDHC.Proofs.Exterior.NearRadius
import HDHC.Proofs.Exterior.MaxWeightMoments.BallFinset
import HDHC.Proofs.Walk.ChangeEstimate.Flux

/-!
# The difference of the two observations: the bounds for one sample of a thin setting
-/

@[expose] public section

noncomputable section

open Matrix
open scoped ENNReal

namespace HDHC.ExtG

variable {n : ℕ} {S : Type} [MeasurableSpace S] (D : ThinData n S)

/-- The sum of the costs over all cells. -/
def costSum (x : Sample 4 S) : ℝ≥0∞ := ∑' z, ENNReal.ofReal (D.cost x z)

/-- The sum of the costs over the cells outside `x₀ + ½ U^τ 𝓑`. -/
def outerCostSum (x : Sample 4 S) : ℝ≥0∞ :=
  ∑' z : {z // intVec z ∉ D.region (D.F.U ^ Exterior.tau / 2)}, D.nearCost 0 0 x z

/-- The sum of the energies over all cells. -/
def energySum (x : Sample 4 S) : ℝ≥0∞ := ∑' z, ENNReal.ofReal (D.energy 0 x z)

/-- The speed mass, weighted with `(1 + |z - x₀|)^{-8}`. -/
def massSum (x : Sample 4 S) : ℝ≥0∞ :=
  ∑' z, ENNReal.ofReal ((rhoAt D.x₀ z ^ 8)⁻¹) * ENNReal.ofReal (faceSum z (D.m x))

theorem nearCost_zero (x : Sample 4 S) (z : Fin 4 → ℤ) :
    D.nearCost 0 0 x z = ENNReal.ofReal (D.cost x z) := by
  have h : latticeBox 0 z = {z} := by simp [latticeBox]
  rw [ThinData.nearCost, ENNReal.rpow_zero, one_mul, h, Finset.sum_singleton]

/-- The data lie within distance `U^3` of `x₀`. -/
theorem norm_data_le (hM : D.F.M.PosDef)
    (ho : ∀ i j, vecDot (D.e i) (D.e j) = if i = j then 1 else 0)
    (he : ∀ i, D.F.M *ᵥ D.e i = D.eig i • D.e i) (hU : 2 ≤ D.F.U) {κ κ' : ℝ} (hκ : 0 ≤ κ)
    (hκκ' : κ * κ' ≤ √D.F.U) (h2κ : 2 * κ ≤ D.F.U)
    (heig : ∀ i, i ≠ 0 → D.timeLength * √(D.eig i) ≤
      2 * D.F.U ^ ((1 + Exterior.alp + Exterior.kap) / 2))
    (hcoord : ∀ z : Fin 4 → ℤ, intVec z ∈ D.region κ →
      |D.coord z| ≤ κ * (κ' * D.F.U ^ (1 + Exterior.alp / 2)))
    {z : Fin 4 → ℤ} (hz : intVec z ∈ D.region κ) : ‖intVec z - D.x₀‖ ≤ D.F.U ^ 3 := by
  have hU0 : 0 < D.F.U := by linarith
  have hU1 : 1 ≤ D.F.U := by linarith
  have h1 : ∀ i, |vecDot (D.e i) (intVec z - D.x₀)| ≤ D.F.U ^ 2 := by
    intro i
    by_cases hi : i = 0
    · subst hi
      have h2 : D.F.U ^ (1 + Exterior.alp / 2) ≤ D.F.U ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hU1 (by norm_num [Exterior.alp])
      have h3 : √D.F.U * D.F.U ^ (3 / 2 : ℝ) = D.F.U ^ 2 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hU0, ← Real.rpow_natCast]
        norm_num
      refine (hcoord z hz).trans ?_
      rw [← mul_assoc, ← h3]
      exact mul_le_mul hκκ' h2 (Real.rpow_nonneg hU0.le _) (Real.sqrt_nonneg _)
    · have h2 : D.F.U ^ ((1 + Exterior.alp + Exterior.kap) / 2) ≤ D.F.U := by
        refine (Real.rpow_le_rpow_of_exponent_le hU1 ?_).trans_eq (Real.rpow_one _)
        norm_num [Exterior.alp, Exterior.kap]
      refine (ExtE.abs_frame_le_of_mem_region D hM.posSemidef ho he hκ hz i).trans ?_
      calc κ * (D.timeLength * √(D.eig i))
          ≤ κ * (2 * D.F.U) := mul_le_mul_of_nonneg_left
            ((heig i hi).trans (mul_le_mul_of_nonneg_left h2 zero_le_two)) hκ
        _ = 2 * κ * D.F.U := by ring
        _ ≤ D.F.U ^ 2 := by
          rw [sq]
          exact mul_le_mul_of_nonneg_right h2κ hU0.le
  refine (norm_le_of_frame ho (sq_nonneg _) h1).trans ?_
  rw [pow_succ _ 2, mul_comm]
  exact mul_le_mul_of_nonneg_left hU (sq_nonneg _)

/-- The datum has finite support. -/
theorem datum_support_finite (hM : D.F.M.PosDef)
    (ho : ∀ i j, vecDot (D.e i) (D.e j) = if i = j then 1 else 0)
    (he : ∀ i, D.F.M *ᵥ D.e i = D.eig i • D.e i) (hU : 0 ≤ D.F.U) :
    (Function.support (D.datum : Contact 4 n → ℝ)).Finite := by
  set r : ℝ := 2 * D.F.U ^ (2 * Exterior.tau) with hr
  have hr0 : 0 ≤ r := mul_nonneg zero_le_two (Real.rpow_nonneg hU _)
  have htl : 0 ≤ D.timeLength := Real.sqrt_nonneg _
  set M : ℝ := r * (D.timeLength * ∑ j, √(D.eig j)) with hMdef
  have hM0 : 0 ≤ M :=
    mul_nonneg hr0 (mul_nonneg htl (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _))
  obtain ⟨A, hA, -⟩ := X10.exists_ballFinset D.x₀ (R := 2 * M + 1) (by linarith)
  refine (A ×ˢ (Finset.univ : Finset (FacePlace 4 n))).finite_toSet.subset fun c hc => ?_
  have hc' : Contact.point c ∈ D.region r := by
    by_contra h
    exact hc (by rw [ThinData.datum, ite_eq_right h])
  have h1 : ∀ i, |vecDot (D.e i) (Contact.point c - D.x₀)| ≤ M := fun i =>
    (ExtE.abs_frame_le_of_mem_region D hM.posSemidef ho he hr0 hc' i).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun j => √(D.eig j)) (fun _ _ => Real.sqrt_nonneg _)
          (Finset.mem_univ i)) htl) hr0)
  have h2 := norm_le_of_frame ho hM0 h1
  have h3 := Change.norm_point_sub_le c
  have h4 := norm_sub_le_norm_sub_add_norm_sub (intVec c.1) (Contact.point c) D.x₀
  rw [norm_sub_rev] at h3
  exact Finset.mem_coe.2
    (Finset.mem_product.2 ⟨hA _ (by linarith), Finset.mem_univ _⟩)

/-- The two bounds for one sample: for the difference of the observations and for the observation
of the bounded datum. -/
theorem sample_bounds {k : ℕ} {c cA : ℝ} {H : (Fin 4 → ℤ) → ℝ} {x : Sample 4 S} (ht : 1 ≤ D.t)
    (htU : D.t ≤ 2 * D.F.U ^ 3) (hU : 2 ≤ D.F.U)
    (f : IsNetworkField D.F.U c D.κ₀ (D.env.field x) H)
    (s : IsSpeedMass c k (D.env.field x) H (D.m x)) (hcA : 0 ≤ cA) (hcAU : cA ≤ D.F.U ^ 10 / 2)
    (hfar : ∀ (a c' : (Fin 4 → ℤ) → Vec 4) (B : Set (Fin 4 → ℤ)), B.Finite →
      (Observation.flux a c').SupportedIn B → ∀ r : ℝ, cA ≤ r →
        ∑' z : farCells B r, ENNReal.ofReal (cellE (D.env.field x) z
              ((Observation.flux a c').adjoint D.κ₀ D.F.U D.t (D.env.field x) (D.m x)) +
            D.t⁻¹ * faceSum z fun y => D.m x y *
              (Observation.flux a c').adjoint D.κ₀ D.F.U D.t (D.env.field x) (D.m x) y ^ 2) ≤
          ENNReal.ofReal (cA * D.t * (D.t / r) ^ 20) *
            (Observation.flux a c').adjointEnergy D.κ₀ D.F.U D.t (D.env.field x) (D.m x))
    (B : Finset (Fin 4 → ℤ)) (ha : ∀ z ∉ B, D.slopes z = 0) (ha' : ∀ z ∉ B, D.loads z = 0)
    (hB : ∀ z ∈ B, ‖intVec z - D.x₀‖ ≤ D.F.U ^ 3)
    (hfin : (Function.support (D.datum : Contact 4 n → ℝ)).Finite)
    (hZ : ∀ y : Contact 4 n, intVec y.1 ∈ D.region (D.F.U ^ Exterior.tau / 2) →
      y.point ∈ D.region (2 * D.F.U ^ (2 * Exterior.tau))) :
    ENNReal.ofReal ((D.observed x - D.value x) ^ 2) ≤
        ENNReal.ofReal (64 * vecNormSq D.p * D.t⁻¹) *
          (ENNReal.ofReal (1024 * D.F.U ^ 100) * outerCostSum D x +
            ENNReal.ofReal (4 * cA * 4 ^ 30 * (D.F.U ^ 37)⁻¹) * costSum D x) * massSum D x ∧
      ENNReal.ofReal (D.value x ^ 2) ≤ costSum D x * energySum D x := by
  classical
  have hrate : D.env.rateBound = D.κ₀ := by
    unfold ThinData.env
    cases D.side <;> rfl
  have hmass : D.env.mass = D.m := by
    unfold ThinData.env
    cases D.side <;> rfl
  have hobs : D.observed x = Observation.fluxValue D.F.U (D.env.field x) D.slopes D.loads
      (affineVolt D.κ₀ D.t (D.env.field x) (D.m x) D.p) := by
    rw [← hrate, ← hmass]
    rfl
  have hval : D.value x = Observation.fluxValue D.F.U (D.env.field x) D.slopes D.loads
      ((fieldWalk D.κ₀ (D.env.field x) (D.m x) D.t).resolvent D.datum) := by
    rw [← hrate, ← hmass]
    rfl
  have ht0 : 0 < D.t := zero_lt_one.trans_le ht
  have hU0 : 0 < D.F.U := by linarith
  have hU1 : 1 ≤ D.F.U := by linarith
  have hm0 : ∀ y, 0 ≤ D.m x y := fun y => (contactArea_pos 4 n).le.trans (s.area_le y)
  have hnet : ∀ z, IsNetwork (D.env.field x z) := fun z => (f.regular z).isNetwork
  set w := (Observation.flux D.slopes D.loads).adjoint D.κ₀ D.F.U D.t (D.env.field x) (D.m x)
    with hw
  set g : (Fin 4 → ℤ) → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (D.t⁻¹ * faceSum z fun y => D.m x y * w y ^ 2) with hg
  have hgcost : ∀ z, g z ≤ ENNReal.ofReal (D.cost x z) := fun z =>
    ENNReal.ofReal_le_ofReal
      (Change.parts_le_cost hnet hm0 hU0.le ht0.le (Observation.flux D.slopes D.loads) z).2.1
  -- the adjoint energy is at most the sum of the costs
  have hE : (Observation.flux D.slopes D.loads).adjointEnergy D.κ₀ D.F.U D.t (D.env.field x)
      (D.m x) ≤ costSum D x := by
    have h1 : massNormSq (D.m x) w =
        ∑' z, ENNReal.ofReal (faceSum z fun y => D.m x y * w y ^ 2) :=
      tsum_contact_eq _ fun y => mul_nonneg (hm0 y) (sq_nonneg _)
    rw [Observation.adjointEnergy, ← hw, h1, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun z => ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 ht0.le),
      ← ENNReal.ofReal_add ((hnet z).energy_nonneg _) (mul_nonneg (inv_nonneg.2 ht0.le)
        (Change.faceSum_mul_sq_nonneg hm0 _ _))]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right
      (Change.dataCost_nonneg hU0.le ht0.le _ _))
  constructor
  · -- the difference
    set Z : Set (Fin 4 → ℤ) := {z | intVec z ∈ D.region (D.F.U ^ Exterior.tau / 2)} with hZdef
    have h1 := sq_affine_sub_le ht f s ha ha' hfin D.p D.x₀
      (R := D.region (2 * D.F.U ^ (2 * Exterior.tau)))
      (fun y hy => by rw [ThinData.datum, ite_eq_left hy])
      (fun y hy => by rw [ThinData.datum, ite_eq_right hy]) Z hZ
    rw [← hobs, ← hval] at h1
    refine h1.trans (mul_le_mul_left (mul_le_mul_right ?_ _) _)
    have h2 : ∀ z, ENNReal.ofReal (rhoAt D.x₀ z ^ 10) * (if z ∈ Z then 0 else g z) ≤
        ENNReal.ofReal (1024 * D.F.U ^ 100) *
            Zᶜ.indicator (fun z => ENNReal.ofReal (D.cost x z)) z +
          ENNReal.ofReal (rhoAt D.x₀ z ^ 10) *
            (if ‖intVec z - D.x₀‖ ≤ D.F.U ^ 10 then 0 else g z) := by
      intro z
      by_cases hz : z ∈ Z
      · rw [ite_eq_left hz, mul_zero]
        exact zero_le
      rw [ite_eq_right hz, Set.indicator_of_mem (Set.mem_compl hz)]
      by_cases hn : ‖intVec z - D.x₀‖ ≤ D.F.U ^ 10
      · refine le_add_right (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (hgcost z))
        have h3 : rhoAt D.x₀ z ≤ 2 * D.F.U ^ 10 := by
          have := one_le_pow₀ (n := 10) hU1
          rw [rhoAt]
          linarith
        refine (pow_le_pow_left₀ (zero_le_one.trans (one_le_rhoAt _ _)) h3 10).trans_eq ?_
        rw [mul_pow, ← pow_mul]
        norm_num
      · rw [ite_eq_right hn]
        exact le_add_self
    have h3 : ∑' z, Zᶜ.indicator (fun z => ENNReal.ofReal (D.cost x z)) z = outerCostSum D x := by
      rw [← tsum_subtype Zᶜ fun z => ENNReal.ofReal (D.cost x z)]
      exact tsum_congr fun z => (nearCost_zero D x _).symm
    have h4 := tsum_rhoAt_mul_far_le (x₀ := D.x₀) (B := (B : Set (Fin 4 → ℤ)))
      (R₀ := D.F.U ^ 10) (cA := cA) (t := D.t) (one_le_pow₀ hU1) hcA ht0.le
      (fun z hz => by
        have h5 : D.F.U ^ 3 ≤ D.F.U ^ 10 / 2 := by
          have h6 : (2 : ℝ) ≤ D.F.U ^ 7 := hU.trans (le_self_pow₀ hU1 (by norm_num))
          have h7 := mul_le_mul_of_nonneg_left h6 (pow_nonneg hU0.le 3)
          rw [← pow_add, show 3 + 7 = 10 from rfl] at h7
          linarith
        exact (hB z (Finset.mem_coe.1 hz)).trans h5) g
      ((Observation.flux D.slopes D.loads).adjointEnergy D.κ₀ D.F.U D.t (D.env.field x) (D.m x))
      (fun r hr => by
        refine le_trans (ENNReal.tsum_le_tsum fun z => ?_)
          (hfar D.slopes D.loads (B : Set (Fin 4 → ℤ)) B.finite_toSet
            (fun z hz => ⟨ha z hz, ha' z hz⟩) r (hcAU.trans hr))
        exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left ((hnet _).energy_nonneg _)))
    refine (ENNReal.tsum_le_tsum h2).trans ?_
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, h3]
    refine add_le_add le_rfl (h4.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) hE))
    have h5 : D.t * (2 * D.t) ^ 20 ≤ 2 * D.F.U ^ 3 * (4 * D.F.U ^ 3) ^ 20 :=
      mul_le_mul htU (pow_le_pow_left₀ (by positivity) (by linarith) 20) (by positivity)
        (by positivity)
    calc 2 * cA * 4 ^ 10 * D.t * (2 * D.t) ^ 20 * ((D.F.U ^ 10) ^ 10)⁻¹
        = 2 * cA * 4 ^ 10 * (D.t * (2 * D.t) ^ 20) * ((D.F.U ^ 10) ^ 10)⁻¹ := by ring
      _ ≤ 2 * cA * 4 ^ 10 * (2 * D.F.U ^ 3 * (4 * D.F.U ^ 3) ^ 20) *
          ((D.F.U ^ 10) ^ 10)⁻¹ := by gcongr
      _ = 4 * cA * 4 ^ 30 * (D.F.U ^ 37)⁻¹ := by
        have h6 := hU0.ne'
        rw [mul_pow, ← pow_mul, ← pow_mul]
        field_simp
        ring
  · -- the observation of the bounded datum
    have h1 := sq_datum_le ht f s ha ha' hfin
    rw [← hval] at h1
    refine h1.trans (mul_le_mul' (ENNReal.tsum_le_tsum hgcost) (ENNReal.tsum_le_tsum fun z => ?_))
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : (faceSum z fun y => D.m x y * D.datum y ^ 2) ≤
        faceSum z fun y => D.m x y * (D.volt x y ^ 2 + D.datum y ^ 2) :=
      Finset.sum_le_sum fun _ _ =>
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (hm0 _)
    have h3 : 0 ≤ cellE (D.env.field x) z (D.volt x) := (hnet z).energy_nonneg _
    rw [ThinData.energy, datumEnergy]
    refine (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 ht0.le)).trans (le_add_of_nonneg_left ?_)
    exact add_nonneg h3 (mul_nonneg (inv_nonneg.2 ht0.le) (sq_nonneg _))

end HDHC.ExtG
