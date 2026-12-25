module

public import HDHC.Statements.Exterior.PathRecord
public import HDHC.Statements.Exterior.PlainCosts
public import HDHC.Proofs.Exterior.PathRecord.Bounds
import HDHC.Proofs.Exterior.PlainCosts
public import HDHC.Defs.Walk.Stopping
import HDHC.Proofs.Exterior.GoodPhase
import HDHC.Proofs.Exterior.MaxWeightMoments
import HDHC.Proofs.Exterior.SampleRegularity
import HDHC.Proofs.Exterior.ThinScales
import HDHC.Proofs.Closing.Walk
import HDHC.Proofs.Compact.EarlierDecay.Matrices
import HDHC.Proofs.Walk.Closing
import HDHC.Proofs.Walk.AffineResolvent.Expect
import HDHC.Proofs.ThreeStart.AdjointFar.Reverse
import HDHC.Proofs.Walk.EnvironmentTranspose.Field

/-!
# Reading one path

The procedure reads one lifetime of the reversed primed walk, started at a random face of a cell of
`x₀ + 2 U^{2τ} 𝓑` and cut at the distance `U^15` from `x₀`; `Y` is the mark of that path, normalized
by the number of starting cells. The sums of the costs without weights, `PlainCosts`, enter
`PathRecord.proof_of` as a hypothesis.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal NNReal

namespace HDHC.ExtG

noncomputable section

attribute [local instance] PathReader.mΞ PathReader.sΞ

variable {n : ℕ} {S : Type} [MeasurableSpace S] {D : ThinData n S} {C : ThinCut D}

/-! ## Three auxiliary facts -/

/-- A property that holds for every second variable in a set of full measure holds almost surely
for the product, in the other order. -/
theorem ae_prod_of_ae_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} [SFinite μ] [SFinite ν] {p : α → β → Prop}
    (hm : MeasurableSet {z : α × β | p z.1 z.2}) (h : ∀ᵐ b ∂ν, ∀ᵐ a ∂μ, p a b) :
    ∀ᵐ z ∂μ.prod ν, p z.1 z.2 := by
  have h1 : ∀ᵐ z ∂ν.prod μ, p z.2 z.1 :=
    (Measure.ae_prod_iff_ae_ae (p := fun z : β × α => p z.2 z.1)
      (hm.preimage measurable_swap)).2 h
  exact (Measure.measurePreserving_swap (μ := μ) (ν := ν)).quasiMeasurePreserving.ae h1

theorem mem_positions_of_mem_exitCut (Dx : Set (Contact 4 n))
    (l : List (WalkStep (Fin 4 → ℤ) (Contact 4 n))) :
    ∀ x y, y ∈ WalkPath.positions x (WalkPath.exitCut Dx x l) → y ∈ WalkPath.positions x l := by
  classical
  induction l with
  | nil => exact fun x y h => h
  | cons s l ih =>
    intro x y h
    have h1 : WalkPath.exitCut Dx x (s :: l) =
        if x ∈ Dx then s :: WalkPath.exitCut Dx s.2 l else [] := rfl
    rw [h1] at h
    simp only [WalkPath.positions, List.map_cons, List.mem_cons]
    split_ifs at h with hx
    · simp only [WalkPath.positions, List.map_cons, List.mem_cons] at h
      rcases h with h | h
      · exact Or.inl h
      have h2 := ih s.2 y (by simpa only [WalkPath.positions, List.mem_cons] using h)
      simpa only [WalkPath.positions, List.mem_cons] using Or.inr h2
    · simp only [WalkPath.positions, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at h
      exact Or.inl h

theorem card_latticeBox (k : ℕ) (z : Fin 4 → ℤ) : (latticeBox k z).card = (2 * k + 1) ^ 4 := by
  rw [latticeBox, Pi.card_Icc]
  have h : ∀ i, (Finset.Icc (z i - k) (z i + k)).card = 2 * k + 1 := fun i => by
    rw [Int.card_Icc]
    omega
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ## Constants -/

theorem mul_rpow_le_rpow_add {b M e A : ℝ} (hb : 2 ≤ b) (hM : 0 ≤ M) (h : M + e ≤ A) :
    M * b ^ e ≤ b ^ A := by
  have hb0 : 0 < b := by linarith
  have h1 : M ≤ b ^ M := by
    have h2 : M ≤ (2 : ℝ) ^ M := by
      rcases le_total M 1 with h3 | h3
      · exact h3.trans (Real.one_le_rpow (by norm_num) hM)
      · have := one_add_mul_self_le_rpow_one_add (by norm_num : (-1 : ℝ) ≤ 1) h3
        rw [one_add_one_eq_two] at this
        linarith
    exact h2.trans (Real.rpow_le_rpow (by norm_num) hb hM)
  calc M * b ^ e ≤ b ^ M * b ^ e :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hb0.le _)
    _ = b ^ (M + e) := (Real.rpow_add hb0 _ _).symm
    _ ≤ b ^ A := Real.rpow_le_rpow_of_exponent_le (by linarith) h

/-! ## The estimates -/

/-- The sum of the costs, weighted with the largest weight of the starting cells. -/
theorem lintegral_topWeight_cost_le (hs1 : 1 < D.K) (hU1 : 1 ≤ D.F.U) {k k' : ℕ} {w B δ c : ℝ}
    (hgood : IsGoodCut k w B δ C) {Z : Finset (Fin 4 → ℤ)}
    (hZx : ∀ z ∈ Z, ‖intVec z - D.x₀‖ ≤ D.F.U ^ 5) (hkU : (k' : ℝ) ≤ D.F.U) (h2U : 2 ≤ D.F.U)
    (hcw : c ≤ w) (hc0 : 0 ≤ c) (hB : 0 ≤ B) (hδ : 0 < δ) (htest : 0 < D.testVol)
    (hcostm : ∀ z, Measurable fun x => D.cost x z)
    (hmw : Measurable D.maxWeight) {prof1 prof2 : ℝ → ℝ → ℝ}
    (hmax : HasLossProfile prof1 D.K D.F.U (fun x => D.maxWeight x ^ c) 1 D.V.law)
    (hplain : HasLossProfile prof2 D.K D.F.U (fun x => ∑' z, ENNReal.ofReal (D.cost x z))
      (ENNReal.ofReal D.testVol⁻¹) D.V.law) :
    ∫⁻ X, topWeight C k' Z X ^ c * ∑' z, ENNReal.ofReal (C.cost X z) ∂C.law ≤
      ENNReal.ofReal ((B * (2 * D.K) ^ (prof1 2 (δ / 2) + prof2 2 (δ / 2)) + (2 * D.K) ^ B) *
        D.F.U ^ δ * D.testVol⁻¹) := by
  have h2K0 : (0 : ℝ) < 2 * D.K := by linarith
  have hU0 : 0 < D.F.U := by linarith
  have hrestrict : Measurable C.restrict := measurable_pi_iff.2 fun z => measurable_pi_apply z.1
  set π : ℝ := prof1 2 (δ / 2) + prof2 2 (δ / 2) with hπ
  obtain ⟨sr, hsm, hsle, hsint⟩ := hgood.costs
  have hsumm : Measurable fun x => ∑' z, ENNReal.ofReal (D.cost x z) :=
    Measurable.tsum fun z => (hcostm z).ennreal_ofReal
  have hsm' : Measurable fun x => ∑' z, sr z x := Measurable.tsum hsm
  set f : Sample 4 S → ℝ≥0∞ := fun x => D.maxWeight x ^ c *
    (ENNReal.ofReal B * ∑' z, ENNReal.ofReal (D.cost x z) + ∑' z, sr z x) with hf
  have h1 : ∫⁻ X, topWeight C k' Z X ^ c * ∑' z, ENNReal.ofReal (C.cost X z) ∂C.law ≤
      ∫⁻ x, f x ∂D.V.law := by
    refine (lintegral_map_le _ hrestrict.aemeasurable).trans (lintegral_mono_ae ?_)
    filter_upwards [hsle] with x hx
    refine mul_le_mul' (ENNReal.rpow_le_rpow ?_ hc0) ?_
    · refine Finset.sup_le fun z hz => localWeight_le_maxWeight x ?_
      have h2 := hZx z hz
      have h3 : D.F.U ^ 5 + D.F.U ≤ D.F.U ^ 16 := by
        have h4 : D.F.U ≤ D.F.U ^ 5 := le_self_pow₀ hU1 (by norm_num)
        have h5 : 2 * D.F.U ^ 5 ≤ D.F.U ^ 6 := by
          rw [pow_succ D.F.U 5, mul_comm (D.F.U ^ 5)]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h6 : D.F.U ^ 6 ≤ D.F.U ^ 16 := pow_le_pow_right₀ hU1 (by norm_num)
        linarith
      linarith
    · rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
      refine ENNReal.tsum_le_tsum fun z => ?_
      rw [← ENNReal.ofReal_mul hB]
      exact hx z
  have h2 : ∫⁻ x, D.maxWeight x ^ c * ∑' z, ENNReal.ofReal (D.cost x z) ∂D.V.law ≤
      ENNReal.ofReal ((2 * D.K) ^ π * D.F.U ^ δ) * ENNReal.ofReal D.testVol⁻¹ := by
    have h3 := lintegral_mul_le_loss (Q := D.V.law) (y₁ := 1) (y₂ := D.testVol⁻¹)
      (p₁ := prof1) (p₂ := prof2) (hmw.pow_const c).aemeasurable hsumm.aemeasurable hs1 hU1 hδ
      (by rw [ENNReal.ofReal_one]; exact hmax) hplain
    rwa [ENNReal.ofReal_one, one_mul] at h3
  have h4 : ∫⁻ x, D.maxWeight x ^ c * ∑' z, sr z x ∂D.V.law ≤
      ENNReal.ofReal ((2 * D.K) ^ B * D.F.U ^ δ) * ENNReal.ofReal D.testVol⁻¹ := by
    refine le_trans (lintegral_mono fun x => ?_) (hsint.trans (mul_le_mul_right
      (ENNReal.ofReal_le_ofReal ?_) _))
    · exact mul_le_mul_left
        (ENNReal.rpow_le_rpow_of_exponent_le (le_max_left _ _) hcw) _
    · rw [div_eq_mul_inv]
      refine mul_le_of_le_one_left (inv_nonneg.2 htest.le) ?_
      exact Real.rpow_le_one_of_one_le_of_nonpos hU1 (by norm_num)
  have h5 : ∫⁻ x, f x ∂D.V.law ≤
      ENNReal.ofReal ((B * (2 * D.K) ^ π + (2 * D.K) ^ B) * D.F.U ^ δ * D.testVol⁻¹) := by
    have hsplit : ∀ x, f x = ENNReal.ofReal B *
        (D.maxWeight x ^ c * ∑' z, ENNReal.ofReal (D.cost x z)) +
        D.maxWeight x ^ c * ∑' z, sr z x := fun x => by
      simp only [hf]
      ring
    have hm1 : Measurable fun x => D.maxWeight x ^ c * ∑' z, ENNReal.ofReal (D.cost x z) :=
      (hmw.pow_const c).mul hsumm
    rw [lintegral_congr hsplit, lintegral_add_left (hm1.const_mul _),
      lintegral_const_mul _ hm1]
    refine (add_le_add (mul_le_mul_right h2 _) h4).trans (le_of_eq ?_)
    have hp1 : 0 ≤ (2 * D.K) ^ π := Real.rpow_nonneg h2K0.le _
    have hp2 : 0 ≤ (2 * D.K) ^ B := Real.rpow_nonneg h2K0.le _
    have hp3 : 0 ≤ D.F.U ^ δ := Real.rpow_nonneg hU0.le _
    have hp4 : 0 ≤ D.testVol⁻¹ := inv_nonneg.2 htest.le
    rw [← ENNReal.ofReal_mul (mul_nonneg hp1 hp3), ← ENNReal.ofReal_mul (mul_nonneg hp2 hp3),
      ← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_add
        (mul_nonneg hB (mul_nonneg (mul_nonneg hp1 hp3) hp4))
        (mul_nonneg (mul_nonneg hp2 hp3) hp4)]
    congr 1
    ring
  exact h1.trans h5

/-- The queried cells are near `x₀`. -/
theorem ae_queried_near [Countable (D.CutIndex C.lam C.r₀)] [SFinite C.law] {c : ℝ} {k' : ℕ}
    {Z : Finset (Fin 4 → ℤ)} (Rd : PathReader C Z {x | ‖intVec x.1 - D.x₀‖ ≤ D.F.U ^ 15} k')
    (hOK : ∀ᵐ X ∂C.law, ArrayOK C X c k')
    (hZx : ∀ z ∈ Z, ‖intVec z - D.x₀‖ ≤ D.F.U ^ 5) (hU1 : 1 ≤ D.F.U)
    (hkU : 2 * (k' : ℝ) + 20 ≤ D.F.U) :
    ∀ᵐ p ∂Rd.ν.prod C.law, ∀ z, ∀ z' ∈ (Rd.P.recordMap p).queried, C.near z z' →
      z.1 ∈ D.ball (2 * D.F.U ^ 15) := by
  have := Rd.prob
  have hrec : Measurable Rd.P.recordMap := RecordW1.measurable_recordMap Rd.P
  have hk0 : (0 : ℝ) ≤ k' := Nat.cast_nonneg _
  set Bad : Set (D.CutIndex C.lam C.r₀) :=
    {z' | ∃ z : D.CutIndex C.lam C.r₀, C.near z z' ∧ z.1 ∉ D.ball (2 * D.F.U ^ 15)} with hBad
  have hmeas : MeasurableSet {p : Rd.Ξ × C.Input |
      ∀ z' ∈ Bad, z' ∉ (Rd.P.recordMap p).queried} := by
    have : {p : Rd.Ξ × C.Input | ∀ z' ∈ Bad, z' ∉ (Rd.P.recordMap p).queried} =
        ⋂ z' ∈ Bad, (Rd.P.recordMap ⁻¹' {w | z' ∈ w.queried})ᶜ := by
      ext p
      simp
    rw [this]
    exact MeasurableSet.biInter (Set.to_countable _) fun z' _ =>
      ((RecordW1.measurableSet_mem_queried z').preimage hrec).compl
  have hae : ∀ᵐ p ∂Rd.ν.prod C.law, ∀ z' ∈ Bad, z' ∉ (Rd.P.recordMap p).queried := by
    refine ae_prod_of_ae_ae (p := fun ξ X => ∀ z' ∈ Bad, z' ∉ (Rd.P.record ξ X).queried)
      hmeas ?_
    filter_upwards [hOK] with X hX
    filter_upwards [Rd.reads X hX.admissible] with ξ hξ
    obtain ⟨-, x, hx, -, hq'⟩ := hξ
    rintro z' ⟨z, hnear, hfar⟩ hz'
    refine hfar ?_
    change ‖intVec z.1 - D.x₀‖ ≤ 2 * D.F.U ^ 15
    have h1 : ‖intVec z.1 - intVec z'.1‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
      have h2 := hnear i
      have h3 : |z.1 i - z'.1 i| ≤ 1 := by
        push_cast at h2
        omega
      rw [Pi.sub_apply, Real.norm_eq_abs]
      simp only [intVec]
      exact_mod_cast h3
    have h4 : D.F.U ≤ D.F.U ^ 15 := le_self_pow₀ hU1 (by norm_num)
    have h5 : ‖intVec z'.1 - D.x₀‖ ≤ D.F.U ^ 15 + (k' + 1) := by
      rw [hq'] at hz'
      rcases hz' with hz' | hz'
      · have h6 := norm_intVec_sub_le_of_mem_latticeBox
          ((mem_cellsNear C).1 (Finset.mem_coe.1 hz'))
        have h7 := hZx x.1 hx
        have h8 : D.F.U ^ 5 ≤ D.F.U ^ 15 := pow_le_pow_right₀ hU1 (by norm_num)
        have h9 := norm_sub_le_norm_sub_add_norm_sub (intVec z'.1) (intVec x.1) D.x₀
        linarith
      · obtain ⟨y, ⟨-, hy⟩, hz'⟩ := Set.mem_iUnion₂.1 hz'
        have h6 := norm_intVec_sub_le_of_mem_latticeBox
          ((mem_cellsNear C).1 (Finset.mem_coe.1 hz'))
        have h9 := norm_sub_le_norm_sub_add_norm_sub (intVec z'.1) (intVec y.1) D.x₀
        have h10 : ‖intVec y.1 - D.x₀‖ ≤ D.F.U ^ 15 := hy
        push_cast at h6
        linarith
    have h11 := norm_sub_le_norm_sub_add_norm_sub (intVec z.1) (intVec z'.1) D.x₀
    linarith
  filter_upwards [hae] with p hp z z' hz' hnear
  by_contra hfar
  exact hp z' ⟨z, hnear, hfar⟩ hz'

/-- The walk from a starting cell rarely goes to the distance `U^15` from `x₀`. -/
theorem lexpect_exit_le {X : C.Input} {x : Contact 4 n} {cj : ℝ} {j : ℕ} (hU1 : 1 ≤ D.F.U)
    (h2U : 2 ≤ D.F.U) (ht0 : 0 < D.t) (hx : ‖intVec x.1 - D.x₀‖ ≤ D.F.U ^ 5)
    (h1 : (pathWalk C X).lexpectLifetimes 1 x (fun l => ENNReal.ofReal
      ((1 + (WalkPath.visited Prod.fst x l).ncard +
        Metric.diam (WalkPath.visited Prod.fst x l)) ^ j)) ≤ ENNReal.ofReal (cj * D.t ^ j)) :
    (pathWalk C X).lexpect x (Set.indicator
      {l | ∃ y ∈ WalkPath.positions x l, y ∉ {x | ‖intVec x.1 - D.x₀‖ ≤ D.F.U ^ 15}} 1) ≤
      ENNReal.ofReal (max cj 0 * (D.t / (D.F.U ^ 15 / 2)) ^ j) := by
  set Dx : Set (Contact 4 n) := {x | ‖intVec x.1 - D.x₀‖ ≤ D.F.U ^ 15} with hDx
  set cj' : ℝ := max cj 0 with hcj'
  set p : ℝ := cj' * (D.t / (D.F.U ^ 15 / 2)) ^ j with hp
  have hcj0 : 0 ≤ cj' := le_max_right _ _
  have hr : 0 < D.F.U ^ 15 / 2 := by
    have : 0 < D.F.U := by linarith
    positivity
  rw [WalkW7.lexpectLifetimes_one] at h1
  have h2 : ENNReal.ofReal ((D.F.U ^ 15 / 2) ^ j) * (pathWalk C X).lexpect x
      (Set.indicator {l | ∃ y ∈ WalkPath.positions x l, y ∉ Dx} 1) ≤
      ENNReal.ofReal (cj' * D.t ^ j) := by
    refine le_trans ?_ (h1.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ht0.le _))))
    rw [KilledWalk.lexpect, KilledWalk.lexpect, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun l => ?_
    rw [mul_left_comm]
    refine mul_le_mul_right ?_ _
    by_cases hl : l ∈ {l | ∃ y ∈ WalkPath.positions x l, y ∉ Dx}
    swap
    · rw [Set.indicator_of_notMem hl, mul_zero]
      exact zero_le
    rw [Set.indicator_of_mem hl, Pi.one_apply, mul_one]
    obtain ⟨y, hy, hyD⟩ := hl
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr.le ?_ j)
    have hfin : (WalkPath.visited Prod.fst x l).Finite := by
      refine ((WalkPath.positions x l).finite_toSet.image Prod.fst).subset ?_
      rintro u ⟨v, hv, rfl⟩
      exact ⟨v, hv, rfl⟩
    have h3 : dist x.1 y.1 ≤ Metric.diam (WalkPath.visited Prod.fst x l) :=
      Metric.dist_le_diam_of_mem hfin.isBounded ⟨x, List.mem_cons_self, rfl⟩ ⟨y, hy, rfl⟩
    have h4 : ‖intVec y.1 - intVec x.1‖ ≤ dist x.1 y.1 := by
      refine (pi_norm_le_iff_of_nonneg dist_nonneg).2 fun i => ?_
      refine le_trans (le_of_eq ?_) (dist_le_pi_dist x.1 y.1 i)
      rw [Pi.sub_apply, Real.norm_eq_abs, Int.dist_eq, abs_sub_comm]
      rfl
    have h5 : D.F.U ^ 15 < ‖intVec y.1 - D.x₀‖ := not_le.1 hyD
    have h6 := hx
    have h7 := norm_sub_le_norm_sub_add_norm_sub (intVec y.1) (intVec x.1) D.x₀
    have h8 : 2 * D.F.U ^ 5 ≤ D.F.U ^ 15 := by
      have h9 : 2 * D.F.U ^ 5 ≤ D.F.U ^ 6 := by
        rw [pow_succ D.F.U 5, mul_comm (D.F.U ^ 5)]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact h9.trans (pow_le_pow_right₀ hU1 (by norm_num))
    have h10 : (0 : ℝ) ≤ (WalkPath.visited Prod.fst x l).ncard := Nat.cast_nonneg _
    linarith
  have hrj : 0 < (D.F.U ^ 15 / 2) ^ j := pow_pos hr _
  have h11 : ENNReal.ofReal p =
      ENNReal.ofReal (cj' * D.t ^ j) / ENNReal.ofReal ((D.F.U ^ 15 / 2) ^ j) := by
    rw [← ENNReal.ofReal_div_of_pos hrj, hp, div_pow, mul_div_assoc]
  rw [h11, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hrj).ne')
    (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h2

/-- A cell is rarely near a query. -/
theorem measure_near_queried_le {c cR w M Q : ℝ} {k k' kR : ℕ} {Z : Finset (Fin 4 → ℤ)}
    {Dx : Set (Contact 4 n)} (Rd : PathReader C Z Dx k') {X : C.Input} (hX : ArrayOK C X c k')
    (hZne : Z.Nonempty) (hk : k' + 2 + kR ≤ k) (hcR : 1 ≤ cR) (hcRw : cR ≤ w)
    (hrange : ∀ (u : Fin 4 → ℤ) (h : ℝ), WeightBound (C.weights X) kR u h →
      ∑' x, ENNReal.ofReal (C.mass X x) * (pathWalk C X).lexpectLifetimes 1 x
        (Set.indicator {l | u ∈ WalkPath.visited Prod.fst x l} 1) ≤
        ENNReal.ofReal (cR * D.t * h ^ cR))
    (ht0 : 0 < D.t) (hU0 : 0 < D.F.U) (hQ : 0 ≤ Q)
    (htZ : D.t * (Z.card : ℝ)⁻¹ ≤ Q * D.F.U ^ (-(1 / 2) : ℝ))
    (hM : (((2 * (k' + 2) + 1) ^ 4 : ℕ) : ℝ) * cR * Q ≤ M) (z : D.CutIndex C.lam C.r₀) :
    Rd.ν {ξ | ∃ z' ∈ (Rd.P.record ξ X).queried, C.slab z' = C.slab z ∧ C.near z z'} ≤
      ENNReal.ofReal (M * D.F.U ^ (-(1 / 2) : ℝ)) * C.localWeight k X z.1 ^ w := by
  classical
  have hrec : Measurable Rd.P.recordMap := RecordW1.measurable_recordMap Rd.P
  set nbox : ℕ := (2 * (k' + 2) + 1) ^ 4 with hnbox
  have hM0 : 0 ≤ M := le_trans (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hQ) hM
  set Box : Finset (Fin 4 → ℤ) := latticeBox (k' + 2) z.1 with hBox
  set G : Contact 4 n → List (List (WalkStep (Fin 4 → ℤ) (Contact 4 n))) → ℝ≥0∞ :=
    fun x L => if ∃ u ∈ Box, u ∈ WalkPath.visited Prod.fst x L.flatten then 1 else 0 with hG
  set F : Rd.Ξ → ℝ≥0∞ := fun ξ => (Rd.start (Rd.P.record ξ X)).elim 0
    fun a => G a.2 (Rd.path (Rd.P.record ξ X)) with hF
  have hFm : Measurable F := by
    have h1 : Measurable fun ξ => Rd.P.record ξ X :=
      hrec.comp (measurable_id.prodMk measurable_const)
    have h2 := measurable_reader_fun Rd (α := Unit)
      (fun a L _ => (a.elim 0 fun a => G a.2 L).toReal) (fun _ _ => measurable_const) h1
      (measurable_const (a := ()))
    have h3 : F = fun ξ => ENNReal.ofReal
        ((Rd.start (Rd.P.record ξ X)).elim 0
          fun a => G a.2 (Rd.path (Rd.P.record ξ X))).toReal := by
      funext ξ
      rw [ENNReal.ofReal_toReal]
      cases Rd.start (Rd.P.record ξ X) with
      | none => exact ENNReal.zero_ne_top
      | some a =>
        simp only [Option.elim_some, hG]
        split_ifs <;> simp
    rw [h3]
    exact h2.ennreal_ofReal
  have h1 : Rd.ν {ξ | ∃ z' ∈ (Rd.P.record ξ X).queried, C.slab z' = C.slab z ∧ C.near z z'} ≤
      ∫⁻ ξ, F ξ ∂Rd.ν := by
    have h2 : Rd.ν {ξ | ∃ z' ∈ (Rd.P.record ξ X).queried, C.slab z' = C.slab z ∧ C.near z z'} ≤
        Rd.ν {ξ | 1 ≤ F ξ} := by
      refine measure_mono_ae ?_
      filter_upwards [Rd.reads X hX.admissible] with ξ hξ
      obtain ⟨-, x, -, hstart, hq'⟩ := hξ
      rintro ⟨z', hz', -, hnear⟩
      have hbox : ∀ (u : Fin 4 → ℤ), z'.1 ∈ latticeBox (k' + 1) u → u ∈ Box := by
        intro u hu
        rw [hBox, mem_latticeBox_iff]
        intro i
        have h3 := (mem_latticeBox_iff.1 hu) i
        have h4 := hnear i
        push_cast at h3 h4 ⊢
        rw [abs_lt] at h4
        omega
      have hex : ∃ u ∈ Box, u ∈ WalkPath.visited Prod.fst x
          (Rd.path (Rd.P.record ξ X)).flatten := by
        rw [hq'] at hz'
        rcases hz' with hz' | hz'
        · refine ⟨x.1, hbox x.1 ?_, x, List.mem_cons_self, rfl⟩
          have h5 := (mem_cellsNear C).1 (Finset.mem_coe.1 hz')
          rw [mem_latticeBox_iff] at h5 ⊢
          intro i
          have h6 := h5 i
          push_cast
          omega
        · obtain ⟨y, ⟨hy, -⟩, hz'⟩ := Set.mem_iUnion₂.1 hz'
          exact ⟨y.1, hbox y.1 ((mem_cellsNear C).1 (Finset.mem_coe.1 hz')), y, hy, rfl⟩
      simp only [hF, hstart, Option.elim_some, hG]
      rw [ite_eq_left hex]
    refine h2.trans ?_
    have h7 := mul_meas_ge_le_lintegral₀ (μ := Rd.ν) hFm.aemeasurable 1
    rwa [one_mul] at h7
  set h : ℝ := (C.localWeight k X z.1).toReal with hh
  have hh1 : 1 ≤ h := one_le_toReal_localWeight k X z.1
  have hrange' : ∀ u ∈ Box, ∑' x, ENNReal.ofReal (C.mass X x) * (pathWalk C X).lexpect x
      (Set.indicator {l | u ∈ WalkPath.visited Prod.fst x l} 1) ≤
      ENNReal.ofReal (cR * D.t * h ^ cR) := by
    intro u hu
    have hwb : WeightBound (C.weights X) kR u h := by
      intro z'' hz''
      refine weights_le_toReal ?_ le_rfl (localWeight_ne_top k X z.1)
      rw [mem_latticeBox_iff]
      intro i
      have h2 := (mem_latticeBox_iff.1 hz'') i
      have h3 := (mem_latticeBox_iff.1 hu) i
      push_cast at h3
      omega
    have h4 := hrange u h hwb
    refine le_of_eq_of_le (tsum_congr fun x => ?_) h4
    rw [WalkW7.lexpectLifetimes_one]
  have h3 : ∫⁻ ξ, F ξ ∂Rd.ν ≤ ENNReal.ofReal ((Z.card : ℝ)⁻¹) *
      ∑ u ∈ Box, ENNReal.ofReal (cR * D.t * h ^ cR) := by
    have h4 := Rd.transfer X hX.admissible G
    change ∫⁻ ξ, F ξ ∂Rd.ν = _ at h4
    have hZc0 : (0 : ℝ) < Z.card := by exact_mod_cast Finset.card_pos.2 hZne
    have h5 : ∀ x, startWeight C Z X x * (pathWalk C X).lexpect x
        (fun l => G x [WalkPath.exitCut Dx x l]) ≤ ENNReal.ofReal ((Z.card : ℝ)⁻¹) *
        ∑ u ∈ Box, ENNReal.ofReal (C.mass X x) * (pathWalk C X).lexpect x
          (Set.indicator {l | u ∈ WalkPath.visited Prod.fst x l} 1) := by
      intro x
      have hsw : startWeight C Z X x ≤
          ENNReal.ofReal ((Z.card : ℝ)⁻¹) * ENNReal.ofReal (C.mass X x) := by
        rw [startWeight]
        split_ifs
        · rw [ENNReal.ofReal_inv_of_pos hZc0, ENNReal.ofReal_natCast]
          refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
          exact div_le_self (hX.mass_pos x).le (one_le_faceSum hX x.1)
        · exact zero_le
      have hle : (pathWalk C X).lexpect x (fun l => G x [WalkPath.exitCut Dx x l]) ≤
          ∑ u ∈ Box, (pathWalk C X).lexpect x
            (Set.indicator {l | u ∈ WalkPath.visited Prod.fst x l} 1) := by
        simp only [KilledWalk.lexpect]
        rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        refine ENNReal.tsum_le_tsum fun l => ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_right ?_ _
        simp only [hG, List.flatten_cons, List.flatten_nil, List.append_nil]
        split_ifs with hex
        swap
        · exact zero_le
        obtain ⟨u, hu, y, hy, hyu⟩ := hex
        have hy' : u ∈ WalkPath.visited Prod.fst x l :=
          ⟨y, mem_positions_of_mem_exitCut Dx l x y hy, hyu⟩
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => zero_le) hu)
        rw [Set.indicator_of_mem (show l ∈ {l | u ∈ WalkPath.visited Prod.fst x l} from hy'),
          Pi.one_apply]
      rw [← Finset.mul_sum, ← mul_assoc]
      exact mul_le_mul' hsw hle
    rw [h4]
    refine (ENNReal.tsum_le_tsum h5).trans ?_
    rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    exact mul_le_mul_right (Finset.sum_le_sum hrange') _
  refine h1.trans (h3.trans ?_)
  have hZc0 : (0 : ℝ) < Z.card := by exact_mod_cast Finset.card_pos.2 hZne
  have hh0 : 0 ≤ h := by linarith
  have hw0 : 0 ≤ w := by linarith
  have hlw : C.localWeight k X z.1 ^ w = ENNReal.ofReal (h ^ w) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg hh0 hw0, hh,
      ENNReal.ofReal_toReal (localWeight_ne_top k X z.1)]
  have hy0 : 0 ≤ cR * D.t * h ^ cR :=
    mul_nonneg (mul_nonneg (by linarith) ht0.le) (Real.rpow_nonneg hh0 _)
  have hcard : Box.card = nbox := by rw [hBox, card_latticeBox]
  rw [Finset.sum_const, hcard, nsmul_eq_mul, hlw, ← ENNReal.ofReal_natCast nbox,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (inv_nonneg.2 hZc0.le),
    ← ENNReal.ofReal_mul (mul_nonneg hM0 (Real.rpow_nonneg hU0.le _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpw : h ^ cR ≤ h ^ w := Real.rpow_le_rpow_of_exponent_le hh1 hcRw
  have hcR0 : 0 ≤ (nbox : ℝ) * cR := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  calc (Z.card : ℝ)⁻¹ * ((nbox : ℝ) * (cR * D.t * h ^ cR))
      = (nbox : ℝ) * cR * (D.t * (Z.card : ℝ)⁻¹) * h ^ cR := by ring
    _ ≤ (nbox : ℝ) * cR * (Q * D.F.U ^ (-(1 / 2) : ℝ)) * h ^ w :=
        mul_le_mul (mul_le_mul_of_nonneg_left htZ hcR0) hpw (Real.rpow_nonneg hh0 _)
          (mul_nonneg hcR0 (mul_nonneg hQ (Real.rpow_nonneg hU0.le _)))
    _ = ((nbox : ℝ) * cR * Q) * D.F.U ^ (-(1 / 2) : ℝ) * h ^ w := by ring
    _ ≤ M * D.F.U ^ (-(1 / 2) : ℝ) * h ^ w :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM
          (Real.rpow_nonneg hU0.le _)) (Real.rpow_nonneg hh0 _)

/-- The starting cells are near `x₀`. -/
theorem norm_startCell_le {κF R : ℝ} {z : Fin 4 → ℤ} (s : FacePlace 4 n)
    (h2K0 : 0 < 2 * D.K) (hU1 : 1 ≤ D.F.U) (h16 : 16 ≤ D.F.U) (ht0 : 0 < D.t)
    (ht3 : D.t ≤ 2 * D.F.U ^ 3) (hκ : (2 * D.K) ^ κF ≤ D.F.U) (hR0 : 0 < R)
    (hR : R = 2 * D.F.U ^ (2 * Exterior.tau))
    (hup : ∀ u : Vec 4, vecNormSq (shapeMap D *ᵥ u) ≤ (2 * D.K) ^ κF * D.t * vecNormSq u)
    (hsz : Contact.point (z, s) ∈ D.region R) : ‖intVec z - D.x₀‖ ≤ D.F.U ^ 5 := by
  have hU0 : 0 < D.F.U := by linarith
  have htau1 : 2 * Exterior.tau ≤ 1 := by norm_num [Exterior.tau, Exterior.alp]
  have hRU : R ≤ 2 * D.F.U := by
    rw [hR]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    conv_rhs => rw [← Real.rpow_one D.F.U]
    exact Real.rpow_le_rpow_of_exponent_le hU1 htau1
  have hΛ0 : 0 ≤ (2 * D.K) ^ κF * D.t := mul_nonneg (Real.rpow_nonneg h2K0.le _) ht0.le
  have h1 := norm_sub_le_of_mem_region D (by linarith : (0 : ℝ) < R) hΛ0 hup hsz
  have hΛ : √((2 * D.K) ^ κF * D.t) ≤ 2 * D.F.U ^ 2 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h2 : (2 * D.K) ^ κF ≤ D.F.U := hκ
    calc (2 * D.K) ^ κF * D.t ≤ D.F.U * (2 * D.F.U ^ 3) :=
          mul_le_mul h2 ht3 ht0.le hU0.le
      _ ≤ (2 * D.F.U ^ 2) ^ 2 := by
          have : 0 ≤ D.F.U ^ 4 := by positivity
          nlinarith
  have h3 := norm_cell_le D s h1 (by linarith : (0 : ℝ) ≤ R)
  have h4 : R * √((2 * D.K) ^ κF * D.t) ≤ (2 * D.F.U) * (2 * D.F.U ^ 2) :=
    mul_le_mul hRU hΛ (Real.sqrt_nonneg _) (by linarith)
  have h5 : 16 * D.F.U ^ 3 ≤ D.F.U ^ 2 * D.F.U ^ 3 :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have h6 : 1 ≤ D.F.U ^ 3 := one_le_pow₀ hU1
  nlinarith

/-- The number of starting cells and the constants of the second moment. -/
theorem start_constant_le {Z : Finset (Fin 4 → ℤ)} {R c B δ π CT A2 : ℝ}
    (h2K : 2 ≤ 2 * D.K) (hU1 : 1 ≤ D.F.U) (hc0 : 0 ≤ c) (hB : 0 ≤ B) (hδ : 0 < δ)
    (htest : 0 < D.testVol) (hvol : 0 < D.vol)
    (hZvol : (Z.card : ℝ) ≤ 16 * (R + 1) ^ 4 * D.vol)
    (hR : R = 2 * D.F.U ^ (2 * Exterior.tau))
    (hvt : D.vol ≤ (2 * D.K) ^ CT * D.F.U ^ (2 * Exterior.alp + 4 * Exterior.eta) * D.testVol)
    (hA2 : 10368 * c * (B + 1) + (CT + |π| + B) ≤ A2) :
    8 * D.F.U ^ (4 * Exterior.tau) * Z.card * c *
        ((B * (2 * D.K) ^ π + (2 * D.K) ^ B) * D.F.U ^ δ * D.testVol⁻¹) ≤
      (2 * D.K) ^ A2 * (D.F.U ^ (2 * δ) * D.F.U ^ (3 * Exterior.alp)) := by
  have h2K0 : (0 : ℝ) < 2 * D.K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * D.K := by linarith
  have hU0 : 0 < D.F.U := by linarith
  have halp : (0 : ℝ) ≤ Exterior.alp := by norm_num [Exterior.alp]
  have htau : (0 : ℝ) ≤ Exterior.tau := by norm_num [Exterior.tau, Exterior.alp]
  have hUτ : 1 ≤ D.F.U ^ (2 * Exterior.tau) := Real.one_le_rpow hU1 (by linarith)
  set M0 : ℝ := 10368 * c * (B + 1) with hM0
  have hM00 : 0 ≤ M0 := by
    have : 0 ≤ B + 1 := by linarith
    positivity
  -- the number of starting cells
  have hZc : (Z.card : ℝ) ≤ 1296 * D.F.U ^ (8 * Exterior.tau) * D.vol := by
    have h6 : (R + 1) ^ 4 ≤ (3 * D.F.U ^ (2 * Exterior.tau)) ^ 4 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 4
    have h7 : (D.F.U ^ (2 * Exterior.tau)) ^ 4 = D.F.U ^ (8 * Exterior.tau) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hU0.le]
      push_cast
      ring_nf
    rw [mul_pow, h7] at h6
    refine hZvol.trans ?_
    have h8 := mul_le_mul_of_nonneg_right h6 hvol.le
    nlinarith
  have hπabs : (2 * D.K) ^ π ≤ (2 * D.K) ^ (|π| + B) :=
    Real.rpow_le_rpow_of_exponent_le h2K1 (by linarith [le_abs_self π])
  have hBabs : (2 * D.K) ^ B ≤ (2 * D.K) ^ (|π| + B) :=
    Real.rpow_le_rpow_of_exponent_le h2K1 (by linarith [abs_nonneg π])
  have hsum : B * (2 * D.K) ^ π + (2 * D.K) ^ B ≤ (B + 1) * (2 * D.K) ^ (|π| + B) := by
    have := mul_le_mul_of_nonneg_left hπabs hB
    linarith
  set P : ℝ := (2 * D.K) ^ (|π| + B) with hPdef
  have hP0 : 0 ≤ P := Real.rpow_nonneg h2K0.le _
  set Q : ℝ := (2 * D.K) ^ CT with hQdef
  have hQ0 : 0 ≤ Q := Real.rpow_nonneg h2K0.le _
  set u4 : ℝ := D.F.U ^ (4 * Exterior.tau) with hu4
  set u8 : ℝ := D.F.U ^ (8 * Exterior.tau) with hu8
  set v : ℝ := D.F.U ^ (2 * Exterior.alp + 4 * Exterior.eta) with hv
  set d : ℝ := D.F.U ^ δ with hd
  have hu40 : 0 ≤ u4 := Real.rpow_nonneg hU0.le _
  have hu80 : 0 ≤ u8 := Real.rpow_nonneg hU0.le _
  have hv0 : 0 ≤ v := Real.rpow_nonneg hU0.le _
  have hd0 : 0 ≤ d := Real.rpow_nonneg hU0.le _
  have hZt : (Z.card : ℝ) ≤ 1296 * u8 * (Q * v * D.testVol) :=
    hZc.trans (mul_le_mul_of_nonneg_left hvt (by positivity))
  have hexp : u4 * u8 * v * d ≤ D.F.U ^ (2 * δ) * D.F.U ^ (3 * Exterior.alp) := by
    rw [hu4, hu8, hv, hd, ← Real.rpow_add hU0, ← Real.rpow_add hU0, ← Real.rpow_add hU0,
      ← Real.rpow_add hU0]
    refine Real.rpow_le_rpow_of_exponent_le hU1 ?_
    have : 12 * Exterior.tau + 4 * Exterior.eta ≤ Exterior.alp := by
      norm_num [Exterior.tau, Exterior.alp, Exterior.eta]
    linarith
  have hconst : M0 * (2 * D.K) ^ (CT + |π| + B) ≤ (2 * D.K) ^ A2 :=
    mul_rpow_le_rpow_add h2K hM00 hA2
  have hQP : (2 * D.K) ^ (CT + |π| + B) = Q * P := by
    rw [hQdef, hPdef, ← Real.rpow_add h2K0, add_assoc]
  calc 8 * u4 * Z.card * c * ((B * (2 * D.K) ^ π + (2 * D.K) ^ B) * d * D.testVol⁻¹)
      ≤ (8 * u4 * (1296 * u8 * (Q * v * D.testVol)) * c) *
          ((B + 1) * P * d * D.testVol⁻¹) := by
        have hi : 0 ≤ D.testVol⁻¹ := inv_nonneg.2 htest.le
        refine mul_le_mul ?_ ?_ ?_ ?_
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hZt (by positivity)) hc0
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum hd0) hi
        · have h9 : 0 ≤ B * (2 * D.K) ^ π + (2 * D.K) ^ B :=
            add_nonneg (mul_nonneg hB (Real.rpow_nonneg h2K0.le _))
              (Real.rpow_nonneg h2K0.le _)
          exact mul_nonneg (mul_nonneg h9 hd0) hi
        · have := htest.le
          positivity
    _ = (M0 * (Q * P)) * (u4 * u8 * v * d) := by
        rw [hM0]
        have := htest.ne'
        field_simp
        ring
    _ ≤ (2 * D.K) ^ A2 * (D.F.U ^ (2 * δ) * D.F.U ^ (3 * Exterior.alp)) := by
        rw [← hQP]
        refine mul_le_mul hconst hexp ?_ (Real.rpow_nonneg h2K0.le _)
        exact mul_nonneg (mul_nonneg (mul_nonneg hu40 hu80) hv0) hd0

end

end HDHC.ExtG

namespace HDHC

open ExtG

theorem PathRecord.proof_of (hP : PlainCosts.Stmt) : PathRecord.Stmt := by
  intro q hq c k' hc
  have hc0 : 0 ≤ c := by linarith
  obtain ⟨κF, hκF, hform⟩ := K13.exists_level_form_bounds LimitVoltage.proof 4 q.𝔟 q.c
    (by norm_num) hq.one_le_c
  obtain ⟨CT, hCT, hscale⟩ := ThinScales.proof q hq
  obtain ⟨prof1, hmax⟩ := MaxWeightMoments.proof q hq c hc0
  obtain ⟨prof2, hplain⟩ := hP q hq k'
  have hW1 := (WalkRange.proof 4 1 (by norm_num)).1
  obtain ⟨cR, kR, hcR, hrange⟩ := (WalkRange.proof 4 1 (by norm_num)).2 c k' hc
  refine ⟨k' + 2 + kR, max c cR, le_trans hc0 (le_max_left _ _), ?_⟩
  intro r₀ r₁ k w B δ _ hk hw hB hδ
  set j : ℕ := ⌈δ⌉₊ + 1 with hj
  obtain ⟨cj, hcj⟩ := hW1 j
  set π : ℝ := prof1 2 (δ / 2) + prof2 2 (δ / 2) with hπ
  set M0 : ℝ := 10368 * c * (B + 1) with hM0
  set A2 : ℝ := M0 + (CT + |π| + B) with hA2
  set cj' : ℝ := max cj 0 with hcj'
  set A3 : ℝ := cj' * 4 ^ j + A2 with hA3
  set nbox : ℕ := (2 * (k' + 2) + 1) ^ 4 with hnbox
  set A4 : ℝ := nbox * cR + CT with hA4
  have hM00 : 0 ≤ M0 := by
    have : 0 ≤ B + 1 := by linarith
    positivity
  have hA20 : 0 ≤ A2 := by
    have := abs_nonneg π
    linarith
  have hcj0 : 0 ≤ cj' := le_max_right _ _
  have hA30 : 0 ≤ A3 := add_nonneg (mul_nonneg hcj0 (by positivity)) hA20
  have hA40 : 0 ≤ A4 := by
    have : 0 ≤ cR := by linarith
    positivity
  set A : ℝ := 2 * k' + 20 + 2 * κF + A2 + A3 + A4 with hA
  have hk0 : (0 : ℝ) ≤ k' := Nat.cast_nonneg _
  refine ⟨A, by linarith, ?_⟩
  intro n S _ _ D hs hUA C _ _ hcut hgood
  -- the sizes
  have hK : 1 < D.K := hs.one_lt
  have h2K : (2 : ℝ) ≤ 2 * D.K := by linarith
  have h2K0 : (0 : ℝ) < 2 * D.K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * D.K := by linarith
  have hpow : ∀ a : ℝ, a ≤ A → (2 * D.K) ^ a ≤ D.F.U := fun a ha =>
    (Real.rpow_le_rpow_of_exponent_le h2K1 ha).trans hUA
  have hAU : A ≤ D.F.U := by
    have h1 := mul_rpow_le_rpow_add (b := 2 * D.K) (M := A) (e := 0) (A := A) h2K
      (by linarith) (by linarith)
    rw [Real.rpow_zero, mul_one] at h1
    exact h1.trans hUA
  have h16 : 16 ≤ D.F.U := by linarith
  have hkU : 2 * (k' : ℝ) + 20 ≤ D.F.U := by linarith
  have hU1 : 1 ≤ D.F.U := by linarith
  have hU0 : 0 < D.F.U := by linarith
  have halp : (0 : ℝ) ≤ Exterior.alp := by norm_num [Exterior.alp]
  have htau : (0 : ℝ) ≤ Exterior.tau := by norm_num [Exterior.tau, Exterior.alp]
  have htau1 : 2 * Exterior.tau ≤ 1 := by norm_num [Exterior.tau, Exterior.alp]
  have htl : D.F.U ^ (2 + Exterior.alp) ≤ D.t := hs.le_time
  have htu : D.t ≤ 2 * D.F.U ^ (2 + Exterior.alp) := hs.time_le
  have ht1 : 1 ≤ D.t := le_trans (Real.one_le_rpow hU1 (by linarith)) htl
  have ht0 : 0 < D.t := by linarith
  have ht3 : D.t ≤ 2 * D.F.U ^ 3 := by
    refine htu.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hU1 ?_
    have : Exterior.alp ≤ 1 := by norm_num [Exterior.alp]
    push_cast
    linarith
  obtain ⟨htest, hvol, hvt, htv, -, -, -, -, -, hdatum, -⟩ := hscale n S D hs
  -- the shape and the starting cells
  obtain ⟨hshape, hup⟩ := shape_bounds hs (hform n S D.V D.K hs.mesh hK
    hs.level.massLevel.cellEnv D.F hs.level.massLevel.level)
    (hpow _ (by linarith)) h16 hvol
  set R : ℝ := 2 * D.F.U ^ (2 * Exterior.tau) with hR
  have hUτ : 1 ≤ D.F.U ^ (2 * Exterior.tau) := Real.one_le_rpow hU1 (by linarith)
  have hR2 : 2 ≤ R := by linarith
  obtain ⟨Z, hZ, hZne, hvolZ, hZvol⟩ := exists_startCells hshape hR2
  have hZd : ∀ x : Contact 4 n, D.datum x ≠ 0 → x.1 ∈ Z := by
    intro x hx
    unfold ThinData.datum at hx
    split_ifs at hx with h
    · exact (hZ x.1).2 ⟨x.2, h⟩
    · exact absurd rfl hx
  have hZx : ∀ z ∈ Z, ‖intVec z - D.x₀‖ ≤ D.F.U ^ 5 := by
    intro z hz
    obtain ⟨s, hsz⟩ := (hZ z).1 hz
    exact norm_startCell_le s h2K0 hU1 h16 ht0 ht3 (hpow _ (by linarith)) (by linarith) hR hup hsz
  -- the reader and the mark
  set Dx : Set (Contact 4 n) := {x | ‖intVec x.1 - D.x₀‖ ≤ D.F.U ^ 15} with hDx
  have hFm : ∀ a b, Measurable fun s => D.F.net s a b := hs.level.massLevel.level.measurable_net
  have hGm : ∀ a b, Measurable fun s => D.G.net s a b := hs.level.level_one.measurable_net
  have hVprob : IsProbabilityMeasure D.V.law := hs.level.massLevel.cellEnv.isProbabilityMeasure
  have hrestrict : Measurable C.restrict :=
    measurable_pi_iff.2 fun z => measurable_pi_apply z.1
  have hlawprob : IsProbabilityMeasure C.law :=
    (Measure.isProbabilityMeasure_map_iff hrestrict.aemeasurable).2 hVprob
  have : Nonempty (Sample 4 S) := nonempty_of_isProbabilityMeasure D.V.law
  set a₀ : S := (Classical.choice this) 0 with ha₀
  obtain ⟨Rd⟩ := exists_pathReader C hcut hFm hGm Z hZne Dx
  let := Rd.mΞ
  have := Rd.sΞ
  have := Rd.prob
  have hYm : Measurable (readerY Rd a₀) := measurable_readerY Rd hcut a₀
  have hOK : ∀ᵐ X ∂C.law, ArrayOK C X c k' := by
    filter_upwards [hcut.networkField, hcut.isSpeedMass] with X h1 h2
    exact ⟨h1, h2, ht0⟩
  have hrec : Measurable Rd.P.recordMap := RecordW1.measurable_recordMap Rd.P
  -- the bounds for one array
  set M : C.Input → ℝ := fun X => 8 * D.F.U ^ (4 * Exterior.tau) * Z.card *
    (c * (topWeight C k' Z X).toReal ^ c) with hMdef
  have harr : ∀ X, ArrayOK C X c k' → _ := fun X h =>
    array_bounds hs h hc0 Z hZne hZd Dx hdatum (M := M X) rfl
  set N8 : ℝ := 8 * D.F.U ^ (4 * Exterior.tau) * Z.card * c with hN8
  set H : C.Input → ℝ≥0∞ := fun X => ENNReal.ofReal N8 *
    (topWeight C k' Z X ^ c * ∑' z, ENNReal.ofReal (C.cost X z)) with hH
  have hN80 : 0 ≤ N8 := by
    have := Real.rpow_nonneg hU0.le (4 * Exterior.tau)
    positivity
  have hMH : ∀ X e, 0 ≤ e → ENNReal.ofReal e ≤ ∑' z, ENNReal.ofReal (C.cost X z) → 0 ≤ M X →
      ENNReal.ofReal (M X * e) ≤ H X := by
    intro X e he0 he _
    have h1 : M X * e = N8 * ((topWeight C k' Z X).toReal ^ c * e) := by
      simp only [hMdef, hN8]
      ring
    have h2 : ENNReal.ofReal ((topWeight C k' Z X).toReal ^ c) = topWeight C k' Z X ^ c := by
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hc0,
        ENNReal.ofReal_toReal (topWeight_ne_top k' Z X)]
    rw [h1, ENNReal.ofReal_mul hN80,
      ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _), h2]
    exact mul_le_mul_right (mul_le_mul_right he _) _
  -- the integral of the bound
  set E : ℝ := (2 * D.K) ^ A2 * (D.F.U ^ (2 * δ) * D.F.U ^ (3 * Exterior.alp)) with hE
  have hE0 : 0 ≤ E := mul_nonneg (Real.rpow_nonneg h2K0.le _)
    (mul_nonneg (Real.rpow_nonneg hU0.le _) (Real.rpow_nonneg hU0.le _))
  have hHint : ∫⁻ X, H X ∂C.law ≤ ENNReal.ofReal E := by
    have h5 := lintegral_topWeight_cost_le (k' := k') (Z := Z) hK hU1 hgood hZx (by linarith)
      (by linarith) ((le_max_left _ _).trans hw) hc0 hB hδ htest
      (SampleRegularity.proof q hq n S D hs).2.2.1
      (ThinData.measurable_maxWeight hs.level.massLevel.cellEnv.measurable_weight)
      (hmax n S D hs) (hplain n S D hs).1
    rw [← hπ] at h5
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right h5 _).trans ?_
    rw [← ENNReal.ofReal_mul hN80]
    refine ENNReal.ofReal_le_ofReal ?_
    exact start_constant_le h2K hU1 hc0 hB hδ htest hvol hZvol hR hvt le_rfl
  refine ⟨Rd.Ξ, Rd.mΞ, Rd.sΞ, Rd.ν, Rd.P, readerY Rd a₀, Rd.prob, ?_, hYm, ?_, ?_, ?_, ?_⟩
  · -- the procedure stops
    refine ae_prod_of_ae_ae (p := fun ξ X => Rd.P.Stops ξ X)
      (RecordW1.measurableSet_stops Rd.P) ?_
    filter_upwards [hOK] with X hX
    filter_upwards [Rd.reads X hX.admissible] with ξ hξ
    exact hξ.1
  · exact ae_queried_near Rd hOK hZx hU1 hkU
  · -- the second moment
    have hm : Measurable fun p : Rd.Ξ × C.Input =>
        ENNReal.ofReal (readerY Rd a₀ (Rd.P.recordMap p) ^ 2) :=
      ((hYm.comp hrec).pow_const 2).ennreal_ofReal
    rw [lintegral_prod_symm' _ hm]
    have h1 : ∫⁻ X, ∫⁻ ξ, ENNReal.ofReal (readerY Rd a₀ (Rd.P.record ξ X) ^ 2) ∂Rd.ν ∂C.law ≤
        ∫⁻ X, H X ∂C.law := by
      refine lintegral_mono_ae ?_
      filter_upwards [hOK] with X hX
      obtain ⟨hMX, e, he0, he, hsecond, -⟩ := harr X hX
      rw [lintegral_readerY Rd hcut a₀ X hX.admissible (fun v => ENNReal.ofReal (v ^ 2))
        (by simp)]
      exact hsecond.trans (hMH X e he0 he hMX)
    refine h1.trans (hHint.trans ?_)
    rw [lossFactor, ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h2K0.le _)
      (Real.rpow_nonneg hU0.le _))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hE, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg hU0.le _)) (Real.rpow_nonneg hU0.le _)
    exact Real.rpow_le_rpow_of_exponent_le h2K1 (by linarith)
  · -- the mean
    set p : ℝ := cj' * (D.t / (D.F.U ^ 15 / 2)) ^ j with hp
    have hr : 0 < D.F.U ^ 15 / 2 := by positivity
    have hp0 : 0 ≤ p := mul_nonneg hcj0 (pow_nonneg (div_nonneg ht0.le hr.le) _)
    have hexit : ∀ X, ArrayOK C X c k' → ∀ x : Contact 4 n, x.1 ∈ Z → (pathWalk C X).lexpect x
        (Set.indicator {l | ∃ y ∈ WalkPath.positions x l, y ∉ Dx} 1) ≤ ENNReal.ofReal p :=
      fun X hX x hx => lexpect_exit_le hU1 (by linarith) ht0 (hZx x.1 hx)
        (hcj n k' D.F.U C.κ₁ c c (fun z => (C.field X z)ᵀ) (C.weights X) (C.mass X)
          hX.net.transpose (T4.speedMass_reverse hX.mass) D.t ht1 x)
    have h1 : ∫⁻ X, ENNReal.ofReal ((C.value X -
        ∫ ξ, readerY Rd a₀ (Rd.P.record ξ X) ∂Rd.ν) ^ 2) ∂C.law ≤
        ∫⁻ X, ENNReal.ofReal p * H X ∂C.law := by
      refine lintegral_mono_ae ?_
      filter_upwards [hOK] with X hX
      obtain ⟨hMX, e, he0, he, hsecond, herr⟩ := harr X hX
      rw [integral_readerY Rd hcut a₀ X hX.admissible hZne
        (hsecond.trans_lt ENNReal.ofReal_lt_top)]
      refine (ENNReal.ofReal_le_ofReal (herr p hp0 (hexit X hX))).trans ?_
      rw [mul_comm, ENNReal.ofReal_mul hp0]
      exact mul_le_mul_right (hMH X e he0 he hMX) _
    refine h1.trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right hHint _).trans ?_
    rw [← ENNReal.ofReal_mul hp0]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : D.t / (D.F.U ^ 15 / 2) ≤ 4 * D.F.U ^ (-12 : ℝ) := by
      have h3 : D.F.U ^ (-12 : ℝ) = (D.F.U ^ 12)⁻¹ := by
        rw [Real.rpow_neg hU0.le, ← Real.rpow_natCast]
        norm_num
      rw [h3, ← div_eq_mul_inv, div_le_div_iff₀ hr (by positivity)]
      have h4 : D.t * D.F.U ^ 12 ≤ 2 * D.F.U ^ 3 * D.F.U ^ 12 :=
        mul_le_mul_of_nonneg_right ht3 (by positivity)
      have h5 : 2 * D.F.U ^ 3 * D.F.U ^ 12 = 4 * (D.F.U ^ 15 / 2) := by ring
      linarith
    have h6 : p ≤ cj' * 4 ^ j * D.F.U ^ (-12 * (j : ℝ)) := by
      have h7 : (4 * D.F.U ^ (-12 : ℝ)) ^ j = 4 ^ j * D.F.U ^ (-12 * (j : ℝ)) := by
        rw [mul_pow, ← Real.rpow_natCast (D.F.U ^ (-12 : ℝ)), ← Real.rpow_mul hU0.le]
      rw [hp, mul_assoc, ← h7]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg ht0.le hr.le) h2 j) hcj0
    have hδj : δ + 1 ≤ j := by
      rw [hj]
      push_cast
      linarith [Nat.le_ceil δ]
    have hexp : D.F.U ^ (-12 * (j : ℝ)) * (D.F.U ^ (2 * δ) * D.F.U ^ (3 * Exterior.alp)) ≤
        D.F.U ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hU0, ← Real.rpow_add hU0]
      refine Real.rpow_le_rpow_of_exponent_le hU1 ?_
      have : Exterior.alp ≤ 1 := by norm_num [Exterior.alp]
      linarith
    have hconst : cj' * 4 ^ j * (2 * D.K) ^ A2 ≤ (2 * D.K) ^ A :=
      mul_rpow_le_rpow_add h2K (mul_nonneg hcj0 (by positivity)) (by linarith)
    calc p * E ≤ (cj' * 4 ^ j * D.F.U ^ (-12 * (j : ℝ))) * E := mul_le_mul_of_nonneg_right h6 hE0
      _ = (cj' * 4 ^ j * (2 * D.K) ^ A2) *
          (D.F.U ^ (-12 * (j : ℝ)) * (D.F.U ^ (2 * δ) * D.F.U ^ (3 * Exterior.alp))) := by
          rw [hE]
          ring
      _ ≤ (2 * D.K) ^ A * D.F.U ^ (-1 : ℝ) := by
          refine mul_le_mul hconst hexp ?_ (Real.rpow_nonneg h2K0.le _)
          exact mul_nonneg (Real.rpow_nonneg hU0.le _)
            (mul_nonneg (Real.rpow_nonneg hU0.le _) (Real.rpow_nonneg hU0.le _))
  · -- a cell is rarely near a query
    intro z
    filter_upwards [hOK] with X hX
    have htZ : D.t * (Z.card : ℝ)⁻¹ ≤ (2 * D.K) ^ CT * D.F.U ^ (-(1 / 2) : ℝ) := by
      have hZc0 : (0 : ℝ) < Z.card := by exact_mod_cast Finset.card_pos.2 hZne
      rw [← div_eq_mul_inv, div_le_iff₀ hZc0]
      refine htv.trans (mul_le_mul (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg h2K0.le _))
        hvolZ hvol.le (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hU0.le _)))
      refine Real.rpow_le_rpow_of_exponent_le hU1 ?_
      have : Exterior.the ≤ 2 * Exterior.alp := by norm_num [Exterior.the, Exterior.alp]
      linarith
    refine measure_near_queried_le Rd hX hZne hk hcR ((le_max_right _ _).trans hw) (fun u h hwb =>
      hrange n D.F.U C.κ₁ (fun z => (C.field X z)ᵀ) (C.weights X) (C.mass X)
        hX.net.transpose (T4.speedMass_reverse hX.mass) D.t ht1 u h hwb) ht0 hU0
      (Real.rpow_nonneg h2K0.le _) htZ ?_ z
    exact mul_rpow_le_rpow_add h2K (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by linarith)

theorem PathRecord.proof : PathRecord.Stmt := PathRecord.proof_of PlainCosts.proof

end HDHC
