module

public import HDHC.Proofs.Closing.Walk
public import HDHC.Proofs.Compact.FlatPriceMoments.Moments
public import HDHC.Proofs.Compact.LowerLevelFields.Cost
public import HDHC.Proofs.Compact.LowerLevelMeans.LevelBounds
public import HDHC.Proofs.Compact.LowerLevelMeans.Patches
public import HDHC.Proofs.Exterior.LocalEnergy
public import HDHC.Proofs.Exterior.MaxWeightMoments.BallFinset
public import HDHC.Proofs.Walk.AdjointSolution.Energy
public import HDHC.Proofs.Walk.Closing
public import HDHC.Proofs.Walk.GlobalNetwork
public import HDHC.Proofs.Walk.GlobalNetwork.Glue
public import HDHC.Proofs.Walk.ObservationDifference.Summation
public import HDHC.Proofs.Walk.WalkProjection.Samples
public import HDHC.Statements.Exterior.PlainCosts

/-!
# The sums of the costs and energies without weights

The first part is the bound for the total cost of an observation after the correction of its load.
The second part is the energy inequality for the solution with the truncated datum, together with
the count of the cells near the datum and the moments of the weights.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.ExtE

namespace Plain

/-- The resolvent commutes with the division by a number. -/
theorem resolvent_div {ι V : Type*} (W : KilledWalk ι V) (f : V → ℝ) (t : ℝ) (x : V) :
    W.resolvent (fun y => f y / t) x = W.resolvent f x / t := by
  unfold KilledWalk.resolvent KilledWalk.expect
  rw [← tsum_div_const]
  exact tsum_congr fun l => (mul_div_assoc _ _ _).symm

/-- The energy inequality for the resolvent of a function of finite support. -/
theorem energy_resolvent_le {ι V : Type} [Countable ι] [Countable V] (W : KilledWalk ι V)
    (hW : W.IsAdmissible) {f : V → ℝ} (hf : f.support.Finite) :
    W.net.energySum (W.resolvent f) +
        ENNReal.ofReal (1 / W.time) * massNormSq W.mass (W.resolvent f) ≤
      ENNReal.ofReal (1 / W.time) * massNormSq W.mass f := by
  have ht := hW.time_pos
  have h1t : 0 < 1 / W.time := one_div_pos.2 ht
  have hm : ∀ x, 0 ≤ W.mass x := fun x => (hW.mass_pos x).le
  set g : V → ℝ := fun x => W.mass x * f x / W.time with hg
  have hgf : g.support.Finite := hf.subset fun x hx h => hx (by simp [hg, h])
  obtain ⟨-, -, -, hN, -, hid⟩ := AdjointSolution.proof ι V W hW g hgf
  have hw : (fun x => W.time * W.resolvent (fun y => g y / W.mass y) x) = W.resolvent f := by
    funext x
    have e : (fun y => g y / W.mass y) = fun y => f y / W.time := by
      funext y
      have := (hW.mass_pos y).ne'
      simp only [hg]
      field_simp
    rw [e, resolvent_div]
    field_simp
  rw [hw] at hN hid
  set u := W.resolvent f with hu
  have hfsum : Summable fun x => W.mass x * f x ^ 2 :=
    summable_of_hasFiniteSupport (hf.subset fun x hx h => hx (by simp [h]))
  have hF : massNormSq W.mass f = ENNReal.ofReal (∑' x, W.mass x * f x ^ 2) :=
    (ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg (hm x) (sq_nonneg _)) hfsum).symm
  obtain ⟨husum, hU⟩ := AdjointSolution.massNormSq_eq_ofReal hm hN
  set a := ∑' x, W.mass x * u x ^ 2 with ha
  set b := ∑' x, W.mass x * f x ^ 2 with hb
  have ha0 : 0 ≤ a := tsum_nonneg fun x => mul_nonneg (hm x) (sq_nonneg _)
  have hb0 : 0 ≤ b := tsum_nonneg fun x => mul_nonneg (hm x) (sq_nonneg _)
  have hsumg : Summable fun x => g x * u x :=
    summable_of_hasFiniteSupport (hgf.subset fun x hx h => hx (by simp [h]))
  have hX : ∑' x, g x * u x ≤ 1 / W.time * ((b + a) / 2) := by
    have hle : ∀ x, g x * u x ≤
        1 / W.time * ((W.mass x * f x ^ 2 + W.mass x * u x ^ 2) / 2) := by
      intro x
      have e : g x * u x = 1 / W.time * (W.mass x * f x * u x) := by
        simp only [hg]
        ring
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ h1t.le
      nlinarith [mul_nonneg (hm x) (sq_nonneg (f x - u x))]
    refine (hsumg.tsum_le_tsum hle (((hfsum.add husum).div_const 2).mul_left _)).trans_eq ?_
    rw [tsum_mul_left, tsum_div_const, hfsum.tsum_add husum]
  have hle : W.net.energySum u + ENNReal.ofReal (1 / W.time) * ENNReal.ofReal a ≤
      ENNReal.ofReal (1 / W.time * ((b + a) / 2)) := by
    rw [← hU, hid]
    exact ENNReal.ofReal_le_ofReal hX
  have hEtop : W.net.energySum u ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans hle)
  obtain ⟨E, hE0, hE⟩ : ∃ E : ℝ, 0 ≤ E ∧ W.net.energySum u = ENNReal.ofReal E :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hEtop).symm⟩
  have hr : 0 ≤ 1 / W.time * ((b + a) / 2) := mul_nonneg h1t.le (by linarith)
  rw [hE, ← ENNReal.ofReal_mul h1t.le, ← ENNReal.ofReal_add hE0 (mul_nonneg h1t.le ha0),
    ENNReal.ofReal_le_ofReal_iff hr] at hle
  rw [hE, hU, hF, ← ENNReal.ofReal_mul h1t.le, ← ENNReal.ofReal_mul h1t.le,
    ← ENNReal.ofReal_add hE0 (mul_nonneg h1t.le ha0)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : a ≤ (b + a) / 2 := le_of_mul_le_mul_left (by linarith) h1t
  exact hle.trans (mul_le_mul_of_nonneg_left (by linarith) h1t.le)

/-- The mass of a cell is bounded by a sum of powers of the weights near it. -/
theorem faceSum_le_sum_weight {d n k : ℕ} {c : ℝ} {A : (Fin d → ℤ) → CellMap d n}
    {H : (Fin d → ℤ) → ℝ} {m : Contact d n → ℝ} (hm : IsSpeedMass c k A H m) (hH : ∀ z, 1 ≤ H z)
    (z : Fin d → ℤ) :
    faceSum z m ≤ max c 1 * ∑ z' ∈ latticeBox k z, H z' ^ max c 1 := by
  have hne : (latticeBox k z).Nonempty :=
    ⟨z, Finset.mem_Icc.2 ⟨fun i => by simp, fun i => by simp⟩⟩
  obtain ⟨z', hz', hmax⟩ := Finset.exists_mem_eq_sup' hne H
  have hwb : WeightBound H k z (H z') := fun y hy => hmax ▸ Finset.le_sup' H hy
  have h1 : 1 ≤ H z' := hH z'
  have h0 : ∀ y, 0 ≤ H y ^ max c 1 := fun y => Real.rpow_nonneg (by linarith [hH y]) _
  have hC : 0 ≤ max c 1 := zero_le_one.trans (le_max_right _ _)
  refine (hm.mass_le z _ hwb).trans (le_trans (b := max c 1 * H z' ^ max c 1) ?_
    (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun y => H y ^ max c 1)
      (fun y _ => h0 y) hz') hC))
  rcases le_or_gt 0 c with hc | hc
  · exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le h1 (le_max_left _ _))
      (Real.rpow_nonneg (by linarith) _) hC
  · exact (mul_nonpos_of_nonpos_of_nonneg hc.le (Real.rpow_nonneg (by linarith) _)).trans
      (mul_nonneg hC (h0 _))

/-- The cells near the terminals of an ellipsoid, and their number. -/
theorem exists_datum_cells {n : ℕ} (k : ℕ) (x₀ : Vec 4) {L : Mat 4} (hL : L.PosDef)
    (hr : HasRadiusGE L 1) {a : ℝ} (ha : 0 < a) :
    ∃ Z : Finset (Fin 4 → ℤ),
      (∀ z, (∃ x : Contact 4 n, x.1 ∈ latticeBox k z ∧ x.point ∈ ellipsoid x₀ (a • L)) → z ∈ Z) ∧
      (Z.card : ℝ) ≤
        (a + 2 * (k + 1) + 4) ^ 4 * (L.det * (volume (eucBall 4)).toReal) := by
  classical
  set b : ℝ := a + 2 * (k + 1) with hb
  have hb0 : 0 < b := by positivity
  set R : ℝ := ∑ i, ∑ j, |(b • L) i j| with hR
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  obtain ⟨B, hB, -⟩ := X10.exists_ballFinset x₀ hR0
  refine ⟨B.filter fun z => intVec z ∈ ellipsoid x₀ (b • L), fun z hz => ?_, ?_⟩
  · obtain ⟨x, hx, hxe⟩ := hz
    have hq : vecNormSq (intVec z - x.point) ≤ (2 * ((k : ℝ) + 1)) ^ 2 := by
      have h1 : ∀ i, |(intVec z - x.point) i| ≤ (k : ℝ) + 1 := by
        intro i
        have h2 := (norm_le_pi_norm (x.point - intVec x.1) i).trans
          (Change.norm_point_sub_le x)
        rw [Pi.sub_apply, Real.norm_eq_abs] at h2
        have h3 : |(intVec z i : ℝ) - intVec x.1 i| ≤ k := by
          obtain ⟨h4, h5⟩ := Finset.mem_Icc.1 hx
          have h6 : z i - k ≤ x.1 i := h4 i
          have h7 : x.1 i ≤ z i + k := h5 i
          have h8 : |z i - x.1 i| ≤ (k : ℤ) := abs_le.2 ⟨by omega, by omega⟩
          unfold intVec
          exact_mod_cast h8
        have e : (intVec z - x.point) i =
            ((intVec z i : ℝ) - intVec x.1 i) - (x.point i - intVec x.1 i) := by
          rw [Pi.sub_apply]
          ring
        rw [e]
        exact (abs_sub _ _).trans (add_le_add h3 h2)
      refine (vecNormSq_le_of_abs_le h1).trans (le_of_eq ?_)
      push_cast
      ring
    have hmem := mem_ellipsoid_add hL hr ha (by positivity : (0 : ℝ) ≤ 2 * ((k : ℝ) + 1)) hxe hq
    refine Finset.mem_filter.2 ⟨hB z ?_, hmem⟩
    obtain ⟨w, hw, e⟩ := hmem
    rw [e, add_sub_cancel_left]
    refine (pi_norm_le_iff_of_nonneg hR0).2 fun i => ?_
    rw [Real.norm_eq_abs]
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j, |(b • L) i j|)
      (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i))
    refine (Finset.abs_sum_le_sum_abs (fun j => (b • L) i j * w j) Finset.univ).trans
      (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (CompactK12.abs_le_of_vecNormSq_lt_one hw j)
  · have h := CompactK12.card_cells_le hL hr hb0 x₀
      (B.filter fun z => intVec z ∈ ellipsoid x₀ (b • L)) fun z hz => (Finset.mem_filter.1 hz).2
    have hV : volume (eucBall 4) ≠ ∞ := volume_eucBall_lt_top.ne
    rw [← ENNReal.ofReal_toReal hV, ← ENNReal.ofReal_mul hL.det_pos.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
        (mul_nonneg hL.det_pos.le ENNReal.toReal_nonneg))] at h
    simpa only [Nat.cast_ofNat] using h

/-- The truncated datum is at most `D_f`. -/
theorem abs_datum_le {n : ℕ} {S : Type} [MeasurableSpace S] {q : ThinConst} {D : ThinData n S}
    (h : IsThinSetting q D) (x : Contact 4 n) : |D.datum x| ≤ D.datumBound := by
  have hU : 1 ≤ D.F.U := h.level.massLevel.level.one_le
  have hU0 : 0 < D.F.U := by linarith
  have ht : 0 < D.t := (Real.rpow_pos_of_pos hU0 _).trans_le h.le_time
  have hr : 0 ≤ 2 * D.F.U ^ (2 * Exterior.tau) := by positivity
  have hD : 0 ≤ D.datumBound := mul_nonneg hr (Real.sqrt_nonneg _)
  unfold ThinData.datum
  split_ifs with hx
  swap
  · simpa using hD
  obtain ⟨w, hw, e⟩ := hx
  have hAt : D.F.Aᵀ = D.F.A := CompactK12.transpose_levelA D.F
  set r : ℝ := 2 * D.F.U ^ (2 * Exterior.tau) * D.timeLength with hr'
  have hr0 : 0 ≤ r := mul_nonneg hr (Real.sqrt_nonneg _)
  have e1 : vecDot D.p (x.point - D.x₀) = r * vecDot (D.F.A *ᵥ D.p) w := by
    have e2 : x.point - D.x₀ = r • (D.F.A *ᵥ w) := by
      rw [e, add_sub_cancel_left, smul_mulVec]
    have e3 : vecDot D.p (D.F.A *ᵥ w) = vecDot (D.F.A *ᵥ D.p) w := by
      change D.p ⬝ᵥ (D.F.A *ᵥ w) = (D.F.A *ᵥ D.p) ⬝ᵥ w
      rw [dotProduct_mulVec, ← mulVec_transpose, hAt]
    rw [e2, ← e3]
    simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h1 : (vecDot (D.F.A *ᵥ D.p) w) ^ 2 ≤ D.F.U := by
    have h2 : (vecDot (D.F.A *ᵥ D.p) w) ^ 2 ≤
        vecNormSq (D.F.A *ᵥ D.p) * vecNormSq w := by
      unfold vecNormSq vecDot
      refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (D.F.A *ᵥ D.p) w).trans_eq ?_
      simp only [sq]
    refine h2.trans ?_
    calc vecNormSq (D.F.A *ᵥ D.p) * vecNormSq w ≤ D.F.U * 1 :=
          mul_le_mul h.slope_le hw.le (vecNormSq_nonneg _) hU0.le
      _ = D.F.U := mul_one _
  have h3 : |vecDot (D.F.A *ᵥ D.p) w| ≤ √D.F.U := Real.abs_le_sqrt h1
  have h4 : D.timeLength * √D.F.U = √D.t := by
    unfold ThinData.timeLength
    rw [← Real.sqrt_mul (div_nonneg ht.le hU0.le), div_mul_cancel₀ _ hU0.ne']
  rw [e1, abs_mul, abs_of_nonneg hr0]
  refine (mul_le_mul_of_nonneg_left h3 hr0).trans_eq ?_
  unfold ThinData.datumBound
  rw [hr', mul_assoc, h4]

/-- A loss in the time is a loss in the level. -/
theorem lossProfile_of_time {Ω : Type*} [MeasurableSpace Ω] {prof : ℝ → ℝ → ℝ} {K U t : ℝ}
    {Z : Ω → ℝ≥0∞} {Y : ℝ≥0∞} {Q : Measure Ω} (hK : 1 < K) (hU : 1 ≤ U) (ht : 0 ≤ t)
    (htU : t ≤ 2 * U ^ (3 : ℝ)) (h : HasLossProfile prof K t Z Y Q) :
    HasLossProfile (fun q δ => prof q (δ / 4) + δ) K U Z Y Q := by
  intro q δ hq hδ
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hU0 : 0 < U := by linarith
  refine (h q (δ / 4) hq (by linarith)).trans (mul_le_mul_left ?_ _)
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : t ^ (δ / 4) ≤ (2 * K) ^ δ * U ^ δ := by
    refine (Real.rpow_le_rpow ht htU (by linarith)).trans ?_
    rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg hU0.le _), ← Real.rpow_mul hU0.le]
    refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le hU (by linarith))
      (Real.rpow_nonneg hU0.le _) (Real.rpow_nonneg h2K0.le _)
    exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans
      (Real.rpow_le_rpow zero_le_two (by linarith) hδ.le)
  rw [Real.rpow_add h2K0, mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg h2K0.le _)

/-- The first part: the sum of the local costs is `V₀⁻¹`-tame. -/
theorem sum_cost (q : ThinConst) (hq : q.IsValid) : ∃ prof : ℝ → ℝ → ℝ,
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (D : ThinData n S),
      IsThinSetting q D →
        HasLossProfile prof D.K D.F.U (fun x => ∑' z, ENNReal.ofReal (D.cost x z))
          (ENNReal.ofReal D.testVol⁻¹) D.V.law := by
  have hshape : IsShape Exterior.bet (1 / 4) := by
    refine ⟨?_, ?_, le_rfl, by norm_num⟩ <;> norm_num [Exterior.bet, Exterior.eps]
  obtain ⟨prof, h1⟩ := CompactK12.exists_totalCost_profile LowerLevelLoads.proof LevelDecay.proof
    4 q.𝔟 q.E₀ Exterior.bet (1 / 4) q.m₀ (by norm_num) hq.compare hq.threshold hshape hq.two_le
    hq.compact q.c q.E hq.one_le_c hq.radius q.s 1 2 (by norm_num)
  refine ⟨fun a δ => prof a (δ / 4) + δ, fun n S _ _ D h => ?_⟩
  have hU : 1 ≤ D.F.U := h.level.massLevel.level.one_le
  have hU0 : 0 < D.F.U := by linarith
  have hK := h.one_lt
  have hUt : D.F.U ≤ D.t := by
    refine le_trans ?_ h.le_time
    conv_lhs => rw [← Real.rpow_one D.F.U]
    exact Real.rpow_le_rpow_of_exponent_le hU (by norm_num [Exterior.alp])
  have ht0 : 0 ≤ D.t := hU0.le.trans hUt
  have hside : D.W.form (D.b₁.1, CompactK12.sideSign D.side • D.b₁.2) ≤ 1 := by
    have h2 := h.form_le
    cases hs : D.side <;> rw [hs] at h2
    · simpa [CompactK12.sideSign, Level.sideForm] using h2
    · simpa [CompactK12.sideSign, Level.sideForm] using h2
  have hlen : (2 * D.K) ^ (-(2 : ℝ)) *
      (D.F.U * D.W.radius Exterior.bet (1 / 4) q.E D.K ^ 2) ≤ D.t := by
    have hrad := (CompactK12.posDef_and_radius (by norm_num) hq.threshold hshape hq.one_le_c
      hq.radius h.mesh hK h.level.massLevel.cellEnv h.lower h.radius_le).1
    have h2 : D.W.radius Exterior.bet (1 / 4) q.E D.K ≤ 2 * D.F.U ^ (1 / 2 + Exterior.sig) :=
      h.radius_le.trans h.length_le
    have h3 := pow_le_pow_left₀ (zero_le_one.trans hrad) h2 2
    have h4 : (2 * D.K) ^ (-(2 : ℝ)) ≤ 1 / 4 := by
      rw [Real.rpow_neg (by linarith), Real.rpow_two, one_div]
      exact inv_anti₀ (by norm_num) (by nlinarith)
    have e : D.F.U * (2 * D.F.U ^ (1 / 2 + Exterior.sig)) ^ 2 =
        4 * D.F.U ^ (2 + 2 * Exterior.sig) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hU0.le,
        show (2 : ℝ) + 2 * Exterior.sig = 1 + (1 / 2 + Exterior.sig) * ((2 : ℕ) : ℝ) by
          push_cast
          ring, Real.rpow_add hU0, Real.rpow_one]
      ring
    calc (2 * D.K) ^ (-(2 : ℝ)) * (D.F.U * D.W.radius Exterior.bet (1 / 4) q.E D.K ^ 2)
        ≤ 1 / 4 * (4 * D.F.U ^ (2 + 2 * Exterior.sig)) := by
          refine mul_le_mul h4 (e ▸ mul_le_mul_of_nonneg_left h3 hU0.le)
            (mul_nonneg hU0.le (sq_nonneg _)) (by norm_num)
      _ = D.F.U ^ (2 + 2 * Exterior.sig) := by ring
      _ ≤ D.F.U ^ (2 + Exterior.alp) :=
          Real.rpow_le_rpow_of_exponent_le hU (by norm_num [Exterior.sig, Exterior.alp])
      _ ≤ D.t := h.le_time
  have hmain := h1 n S D.V D.K h.mesh hK D.F D.W h.lower D.m D.κ₀ h.level.massLevel
    ⟨D.W, h.lower, h.reduction, rfl⟩ D.l D.χ D.x₀ h.radius_le h.kernel D.side D.b₁ hside D.t hUt
    hlen
  have htU : D.t ≤ 2 * D.F.U ^ (3 : ℝ) :=
    h.time_le.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hU (by norm_num [Exterior.alp])) zero_le_two)
  have e : (fun x => ∑' z, ENNReal.ofReal (D.cost x z)) =
      (D.F.sideEnv D.V D.m D.κ₀ D.side).totalCost D.F.U D.t
        (testFlux (sampleWeight D.χ (D.l • D.W.A) D.x₀) D.b₁) := by
    funext x
    unfold WalkEnv.totalCost ThinData.cost ThinData.env
    cases D.side <;> rfl
  rw [e]
  exact lossProfile_of_time hK hU ht0 htU hmain

/-- The second part: the sum of the energies is `U^{12τ} V_t`-tame. -/
theorem sum_energy (q : ThinConst) (hq : q.IsValid) (k : ℕ) : ∃ prof : ℝ → ℝ → ℝ,
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (D : ThinData n S),
      IsThinSetting q D →
        HasLossProfile prof D.K D.F.U (fun x => ∑' z, ENNReal.ofReal (D.energy k x z))
          (ENNReal.ofReal (D.F.U ^ (12 * Exterior.tau) * D.vol)) D.V.law := by
  obtain ⟨C, hC0, hbounds⟩ :=
    CompactK12.exists_level_bounds LevelDecay.proof 4 q.𝔟 q.c (by norm_num) hq.one_le_c
  set C₁ : ℝ := max q.s.c 1 with hC₁
  have hC₁1 : 1 ≤ C₁ := le_max_right _ _
  set N₀ : ℝ := max (4 * (2 * C₁ + 1) * (16 * (2 * (k + 1) + 5) ^ 4 *
    (volume (eucBall 4)).toReal) * (2 * q.s.k + 1) ^ 4) 1 with hN₀
  have hN₀1 : 1 ≤ N₀ := le_max_right _ _
  refine ⟨fun a _ => N₀ + 2 * C + max (q.𝔟.moment (C₁ * a)) 0, fun n S _ _ D h => ?_⟩
  intro p δ hp hδ
  classical
  have hp0 : 0 < p := by linarith
  have hU : 1 ≤ D.F.U := h.level.massLevel.level.one_le
  have hU0 : 0 < D.F.U := by linarith
  have hK := h.one_lt
  have h2K : (1 : ℝ) ≤ 2 * D.K := by linarith
  have h2K0 : (0 : ℝ) < 2 * D.K := by linarith
  have hV := h.level.massLevel.cellEnv
  have hUt : D.F.U ≤ D.t := by
    refine le_trans ?_ h.le_time
    conv_lhs => rw [← Real.rpow_one D.F.U]
    exact Real.rpow_le_rpow_of_exponent_le hU (by norm_num [Exterior.alp])
  have ht0 : 0 < D.t := hU0.trans_le hUt
  -- the radius of the region of the datum
  set ρ : ℝ := √((2 * D.K) ^ C) with hρ
  have hρ1 : 1 ≤ ρ := Real.one_le_sqrt.2 (Real.one_le_rpow h2K hC0)
  have hρ2 : ρ ^ 2 = (2 * D.K) ^ C := Real.sq_sqrt (Real.rpow_nonneg h2K0.le _)
  have hn1 : 1 ≤ D.timeLength :=
    Real.one_le_sqrt.2 ((one_le_div hU0).2 hUt)
  have hρn : 0 < ρ * D.timeLength := mul_pos (by linarith) (by linarith)
  set L : Mat 4 := (ρ * D.timeLength) • D.F.A with hLdef
  have hL : L.PosDef := (CompactK12.posDef_levelA h.level.massLevel.level).smul hρn
  have hrad : HasRadiusGE L 1 := by
    intro w
    have h1 := (hbounds n S D.V D.K h.mesh hK hV D.F h.level.massLevel.level).1 w
    have e : vecNormSq (L *ᵥ w) =
        D.timeLength ^ 2 * ((2 * D.K) ^ C * vecNormSq (D.F.A *ᵥ w)) := by
      rw [← hρ2, hLdef, smul_mulVec]
      simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [one_pow, one_mul, e]
    exact h1.trans (le_mul_of_one_le_left ((vecNormSq_nonneg _).trans h1) (one_le_pow₀ hn1))
  set r : ℝ := 2 * D.F.U ^ (2 * Exterior.tau) with hr
  have hr1 : 1 ≤ r := by
    have h1 : 1 ≤ D.F.U ^ (2 * Exterior.tau) :=
      Real.one_le_rpow hU (by norm_num [Exterior.tau, Exterior.alp])
    linarith
  have hr0 : 0 < r := by linarith
  obtain ⟨Z, hZ, hcard⟩ := exists_datum_cells (n := n) k D.x₀ hL hrad
    (div_pos hr0 (by linarith : 0 < ρ))
  have hregion : D.region r = ellipsoid D.x₀ ((r / ρ) • L) := by
    unfold ThinData.region
    rw [hLdef, smul_smul]
    congr 2
    have := (by linarith : 0 < ρ).ne'
    field_simp
  have hsupp : ∀ x : Contact 4 n, D.datum x ≠ 0 → x.point ∈ ellipsoid D.x₀ ((r / ρ) • L) := by
    intro x hx
    rw [← hregion]
    by_contra hc
    exact hx (ite_eq_right hc)
  have hmemZ : ∀ z, (∃ x : Contact 4 n, x.1 ∈ latticeBox k z ∧ D.datum x ≠ 0) → z ∈ Z :=
    fun z ⟨x, hx, hf⟩ => hZ z ⟨x, hx, hsupp x hf⟩
  have hself : ∀ z : Fin 4 → ℤ, z ∈ latticeBox k z :=
    fun z => Finset.mem_Icc.2 ⟨fun i => by simp, fun i => by simp⟩
  have hfin : (Function.support D.datum).Finite :=
    (Z ×ˢ (Finset.univ : Finset (FacePlace 4 n))).finite_toSet.subset fun x hx =>
      Finset.mem_product.2 ⟨hmemZ x.1 ⟨x, hself _, hx⟩, Finset.mem_univ _⟩
  -- the number of cells
  have hvol : D.vol = D.timeLength ^ 4 * D.F.A.det := by
    unfold ThinData.vol
    rw [det_smul, Fintype.card_fin]
  have hvol0 : 0 ≤ D.vol := by
    rw [hvol]
    exact mul_nonneg (by positivity)
      (CompactK12.posDef_levelA h.level.massLevel.level).det_pos.le
  have hZc : (Z.card : ℝ) ≤ 16 * (2 * (k + 1) + 5) ^ 4 * (volume (eucBall 4)).toReal *
      ((2 * D.K) ^ (2 * C) * (D.F.U ^ (8 * Exterior.tau) * D.vol)) := by
    have hdet : L.det = ρ ^ 4 * D.vol := by
      rw [hLdef, det_smul, Fintype.card_fin, mul_pow, hvol, mul_assoc]
    have h1 : (r / ρ + 2 * (k + 1) + 4) * ρ ≤ r * (2 * (k + 1) + 5) * ρ := by
      have e : (r / ρ + 2 * (k + 1) + 4) * ρ = r + (2 * (k + 1) + 4) * ρ := by
        have := (by linarith : 0 < ρ).ne'
        field_simp
        ring
      rw [e]
      have h2 : r ≤ r * ρ := le_mul_of_one_le_right hr0.le hρ1
      have h3 : (2 * ((k : ℝ) + 1) + 4) * ρ ≤ r * ((2 * (k + 1) + 4) * ρ) :=
        le_mul_of_one_le_left (mul_nonneg (by positivity) (by linarith)) hr1
      nlinarith [h2, h3]
    have h4 : (r / ρ + 2 * (k + 1) + 4) ^ 4 * ρ ^ 4 ≤ (r * (2 * (k + 1) + 5) * ρ) ^ 4 := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (mul_nonneg ?_ (by linarith)) h1 4
      have : 0 ≤ r / ρ := div_nonneg hr0.le (by linarith)
      positivity
    have e1 : (r * (2 * (k + 1) + 5) * ρ) ^ 4 =
        16 * (2 * (k + 1) + 5) ^ 4 * ((2 * D.K) ^ (2 * C) * D.F.U ^ (8 * Exterior.tau)) := by
      have e2 : ρ ^ 4 = (2 * D.K) ^ (2 * C) := by
        rw [show ρ ^ 4 = (ρ ^ 2) ^ 2 by ring, hρ2, ← Real.rpow_mul_natCast h2K0.le]
        congr 1
        push_cast
        ring
      have e3 : r ^ 4 = 16 * D.F.U ^ (8 * Exterior.tau) := by
        rw [hr, mul_pow, ← Real.rpow_mul_natCast hU0.le]
        congr 1
        · norm_num
        · congr 1
          push_cast
          ring
      rw [mul_pow, mul_pow, e2, e3]
      ring
    refine hcard.trans ?_
    rw [hdet]
    have h5 := mul_le_mul_of_nonneg_right (h4.trans_eq e1)
      (mul_nonneg hvol0 (ENNReal.toReal_nonneg (a := volume (eucBall 4))))
    refine le_trans (le_of_eq (by ring)) (h5.trans_eq (by ring))
  -- the energy of one sample
  set D2 : ℝ := D.datumBound ^ 2 with hD2
  have hD20 : 0 ≤ D2 := sq_nonneg _
  have htD : D.t⁻¹ * D2 = 4 * D.F.U ^ (4 * Exterior.tau) := by
    have e : (D.F.U ^ (2 * Exterior.tau)) ^ 2 = D.F.U ^ (4 * Exterior.tau) := by
      rw [← Real.rpow_mul_natCast hU0.le]
      congr 1
      push_cast
      ring
    rw [hD2]
    unfold ThinData.datumBound
    rw [mul_pow, mul_pow, Real.sq_sqrt ht0.le, e]
    field_simp
    ring
  set w : (Fin 4 → ℤ) → Sample 4 S → ℝ≥0∞ :=
    fun z x => ENNReal.ofReal (D.V.weight (x z) ^ C₁) with hw
  set c₂ : ℝ≥0∞ := ENNReal.ofReal (4 * D.F.U ^ (4 * Exterior.tau) * (2 * C₁ + 1)) with hc₂
  have henv := CompactK12.isEnvironment_side h.level.massLevel D.side
  have hlaw : (D.F.sideEnv D.V D.m D.κ₀ D.side).law = D.V.law := CompactK12.sideEnv_law D.side
  have hpt : ∀ᵐ x ∂D.V.law, ∑' z, ENNReal.ofReal (D.energy k x z) ≤
      c₂ * ∑ z ∈ Z, ∑ z' ∈ latticeBox q.s.k z, w z' x := by
    have hnet := henv.isNetworkField
    have hsp := henv.isSpeedMass
    rw [hlaw] at hnet hsp
    filter_upwards [hnet, hsp] with x hxn hxs
    set Es := D.F.sideEnv D.V D.m D.κ₀ D.side with hEs
    have hmass : Es.mass x = D.m x := by rw [hEs]; cases D.side <;> rfl
    have hrate : Es.rateBound = D.κ₀ := by rw [hEs]; cases D.side <;> rfl
    have hwt : Es.weights x = fun z => D.V.weight (x z) := by rw [hEs]; cases D.side <;> rfl
    rw [hmass, hwt] at hxs
    rw [hwt, hrate] at hxn
    set A := Es.field x with hA
    set m := D.m x with hm
    set W := fieldWalk D.κ₀ A m D.t with hW
    have hW' : W.IsAdmissible :=
      W3.isAdmissible_fieldWalk (by norm_num) hxn ht0 hxs.area_le
    have hm0 : ∀ y, 0 ≤ m y := fun y =>
      (AdjointObservation.contactArea_pos 4 n).le.trans (hxs.area_le y)
    have hu : D.volt x = W.resolvent D.datum := by
      unfold ThinData.volt WalkEnv.walk ThinData.env
      rw [← hEs, hmass, hrate]
    set u := D.volt x with hudef
    set f := D.datum with hf
    have hcell : ∀ z, W.net.cellEnergy z u = ENNReal.ofReal (cellE A z u) := fun z =>
      W3.cellEnergy_globalNet z (hxn.regular z).isNetwork u
    have hsum : ∀ g : Contact 4 n → ℝ,
        ∑' z, ENNReal.ofReal (faceSum z fun y => m y * g y ^ 2) = massNormSq m g := fun g =>
      CompactK12.tsum_ofReal_faceSum fun y => mul_nonneg (hm0 y) (sq_nonneg _)
    have hen : ∑' z, ENNReal.ofReal (cellE A z u) +
        ENNReal.ofReal D.t⁻¹ * massNormSq m u ≤ ENNReal.ofReal D.t⁻¹ * massNormSq m f := by
      have h1 := energy_resolvent_le W hW' (f := f) hfin
      rw [← hu, one_div] at h1
      unfold RateNetwork.energySum at h1
      rw [tsum_congr hcell] at h1
      exact h1
    -- the three sums
    have hsize : ∑' z, ENNReal.ofReal (D.t⁻¹ * D.datumSize k z ^ 2) ≤
        ENNReal.ofReal (D.t⁻¹ * D2) * Z.card := by
      have h0 : ∀ z ∉ Z, ENNReal.ofReal (D.t⁻¹ * D.datumSize k z ^ 2) = 0 := by
        intro z hz
        have e : D.datumSize k z = 0 := ite_eq_right fun hc => hz (hmemZ z hc)
        rw [e, zero_pow two_ne_zero, mul_zero, ENNReal.ofReal_zero]
      rw [tsum_eq_sum h0, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun z _ => ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 ht0.le))
      unfold ThinData.datumSize
      split_ifs
      · exact le_rfl
      · rw [zero_pow two_ne_zero]
        exact hD20
    have hF : massNormSq m f ≤ ENNReal.ofReal D2 * ∑ z ∈ Z, ENNReal.ofReal (faceSum z m) := by
      rw [← hsum f]
      have h0 : ∀ z ∉ Z, ENNReal.ofReal (faceSum z fun y => m y * f y ^ 2) = 0 := by
        intro z hz
        have e : (faceSum z fun y => m y * f y ^ 2) = 0 := by
          refine Finset.sum_eq_zero fun s _ => ?_
          have h1 : f (z, s) = 0 := by
            by_contra hc
            exact hz (hmemZ z ⟨(z, s), hself _, hc⟩)
          simp only [h1, zero_pow two_ne_zero, mul_zero]
        rw [e, ENNReal.ofReal_zero]
      rw [tsum_eq_sum h0, Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [← ENNReal.ofReal_mul hD20]
      refine ENNReal.ofReal_le_ofReal ?_
      unfold faceSum
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [mul_comm D2]
      refine mul_le_mul_of_nonneg_left ?_ (hm0 _)
      rw [hD2, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_datum_le h _) 2
    have hsplit : ∀ z, ENNReal.ofReal (D.energy k x z) ≤
        ENNReal.ofReal (cellE A z u) + ENNReal.ofReal (D.t⁻¹ * D.datumSize k z ^ 2) +
          (ENNReal.ofReal D.t⁻¹ * ENNReal.ofReal (faceSum z fun y => m y * u y ^ 2) +
            ENNReal.ofReal D.t⁻¹ * ENNReal.ofReal (faceSum z fun y => m y * f y ^ 2)) := by
      intro z
      have e : D.energy k x z = cellE A z u + D.t⁻¹ * D.datumSize k z ^ 2 +
          (D.t⁻¹ * (faceSum z fun y => m y * u y ^ 2) +
            D.t⁻¹ * faceSum z fun y => m y * f y ^ 2) := by
        unfold ThinData.energy datumEnergy ThinData.env
        rw [← hEs, ← hA, ← hm, ← hudef, ← hf]
        have e1 : (faceSum z fun y => m y * (u y ^ 2 + f y ^ 2)) =
            (faceSum z fun y => m y * u y ^ 2) + faceSum z fun y => m y * f y ^ 2 := by
          unfold faceSum
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun s _ => by ring
        rw [e1, mul_add]
      rw [e, ← ENNReal.ofReal_mul (inv_nonneg.2 ht0.le),
        ← ENNReal.ofReal_mul (inv_nonneg.2 ht0.le)]
      exact ENNReal.ofReal_add_le.trans
        (add_le_add ENNReal.ofReal_add_le ENNReal.ofReal_add_le)
    have htot : ∑' z, ENNReal.ofReal (D.energy k x z) ≤
        ENNReal.ofReal (D.t⁻¹ * D2) *
          (2 * ∑ z ∈ Z, ENNReal.ofReal (faceSum z m) + Z.card) := by
      refine (ENNReal.tsum_le_tsum hsplit).trans ?_
      rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_left,
        ENNReal.tsum_mul_left, hsum u, hsum f]
      have h1 : ∑' z, ENNReal.ofReal (cellE A z u) + ∑' z, ENNReal.ofReal
          (D.t⁻¹ * D.datumSize k z ^ 2) + (ENNReal.ofReal D.t⁻¹ * massNormSq m u +
            ENNReal.ofReal D.t⁻¹ * massNormSq m f) =
          (∑' z, ENNReal.ofReal (cellE A z u) + ENNReal.ofReal D.t⁻¹ * massNormSq m u) +
            (ENNReal.ofReal D.t⁻¹ * massNormSq m f +
              ∑' z, ENNReal.ofReal (D.t⁻¹ * D.datumSize k z ^ 2)) := by
        ring
      rw [h1]
      refine (add_le_add hen (add_le_add le_rfl hsize)).trans ?_
      rw [← add_assoc, ← two_mul, mul_add]
      refine add_le_add ?_ le_rfl
      refine (mul_le_mul_right (mul_le_mul_right hF _) _).trans_eq ?_
      rw [ENNReal.ofReal_mul (inv_nonneg.2 ht0.le)]
      ring
    have hwz : ∀ z, 1 ≤ ∑ z' ∈ latticeBox q.s.k z, w z' x := by
      intro z
      have hz : z ∈ latticeBox q.s.k z :=
        Finset.mem_Icc.2 ⟨fun i => by simp, fun i => by simp⟩
      refine le_trans ?_ (Finset.single_le_sum (f := fun z' => w z' x)
        (fun _ _ => zero_le) hz)
      exact ENNReal.one_le_ofReal.2
        (Real.one_le_rpow (hxn.one_le_H z) (zero_le_one.trans hC₁1))
    have hfs : ∀ z, ENNReal.ofReal (faceSum z m) ≤
        ENNReal.ofReal C₁ * ∑ z' ∈ latticeBox q.s.k z, w z' x := by
      intro z
      have h0 : ∀ y, 0 ≤ D.V.weight (x y) ^ C₁ := fun y =>
        Real.rpow_nonneg (zero_le_one.trans (hxn.one_le_H y)) _
      refine (ENNReal.ofReal_le_ofReal (faceSum_le_sum_weight hxs hxn.one_le_H z)).trans_eq ?_
      rw [ENNReal.ofReal_mul (zero_le_one.trans hC₁1),
        ENNReal.ofReal_sum_of_nonneg fun y _ => h0 y]
    refine htot.trans ?_
    have h3 : 2 * ∑ z ∈ Z, ENNReal.ofReal (faceSum z m) + (Z.card : ℝ≥0∞) ≤
        ENNReal.ofReal (2 * C₁ + 1) * ∑ z ∈ Z, ∑ z' ∈ latticeBox q.s.k z, w z' x := by
      have h4 : (Z.card : ℝ≥0∞) ≤ ∑ z ∈ Z, ∑ z' ∈ latticeBox q.s.k z, w z' x := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum]
        exact Finset.sum_le_sum fun z _ => by simpa using hwz z
      have h5 : ∑ z ∈ Z, ENNReal.ofReal (faceSum z m) ≤
          ENNReal.ofReal C₁ * ∑ z ∈ Z, ∑ z' ∈ latticeBox q.s.k z, w z' x := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun z _ => hfs z
      rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_mul zero_le_two,
        ENNReal.ofReal_ofNat, ENNReal.ofReal_one, add_mul, one_mul, mul_assoc]
      exact add_le_add (mul_le_mul_right h5 _) h4
    refine (mul_le_mul_right h3 _).trans_eq ?_
    rw [htD, hc₂, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  -- the moments
  set M : ℝ := max (q.𝔟.moment (C₁ * p)) 0 with hM
  have hwm : ∀ z, Measurable (w z) := fun z => LocalMin.measurable_weight_at hV z C₁
  have hbox : ∀ z ∈ Z, lqNorm p (fun x => ∑ z' ∈ latticeBox q.s.k z, w z' x) D.V.law ≤
      (((2 * q.s.k + 1) ^ 4 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((2 * D.K) ^ M) := by
    intro z _
    refine (LocalMin.lqNorm_sum_le hp _ fun z' _ => hwm z').trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal ((2 * D.K) ^ M))
      fun z' _ => ?_).trans_eq ?_
    · exact LocalMin.lqNorm_weight_le hV hK.le hC₁1 hp z'
    · rw [W8.card_latticeBox, nsmul_eq_mul]
  have hall : lqNorm p (fun x => ∑ z ∈ Z, ∑ z' ∈ latticeBox q.s.k z, w z' x) D.V.law ≤
      (Z.card : ℝ≥0∞) *
        ((((2 * q.s.k + 1) ^ 4 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((2 * D.K) ^ M)) := by
    refine (LocalMin.lqNorm_sum_le hp Z fun z _ =>
      Finset.measurable_sum _ fun z' _ => hwm z').trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ hbox).trans_eq ?_
    rw [nsmul_eq_mul]
  refine (LocalMin.lqNorm_mono_ae hp0.le hpt).trans ?_
  rw [LocalMin.lqNorm_const_mul hp0 ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right hall _).trans ?_
  -- the constants
  unfold lossFactor
  dsimp only
  have hτ : D.F.U ^ (4 * Exterior.tau) * D.F.U ^ (8 * Exterior.tau) =
      D.F.U ^ (12 * Exterior.tau) := by
    rw [← Real.rpow_add hU0]
    congr 1
    ring
  set v := (volume (eucBall 4)).toReal with hv
  have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
  have hQ : 0 ≤ (2 * D.K) ^ (N₀ + 2 * C + max (q.𝔟.moment (C₁ * p)) 0) * D.F.U ^ δ :=
    mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hU0.le _)
  have hR : 0 ≤ 4 * D.F.U ^ (4 * Exterior.tau) * (2 * C₁ + 1) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hU0.le _)) (by linarith)
  rw [← ENNReal.ofReal_natCast Z.card, ← ENNReal.ofReal_natCast ((2 * q.s.k + 1) ^ 4),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul hR, ← ENNReal.ofReal_mul hQ]
  refine ENNReal.ofReal_le_ofReal ?_
  set P : ℝ := (2 * D.K) ^ M with hP
  have hP0 : 0 ≤ P := Real.rpow_nonneg h2K0.le _
  have hbig : 0 ≤ (2 * D.K) ^ (2 * C) * (D.F.U ^ (8 * Exterior.tau) * D.vol) :=
    mul_nonneg (Real.rpow_nonneg h2K0.le _) (mul_nonneg (Real.rpow_nonneg hU0.le _) hvol0)
  have h1 : 4 * D.F.U ^ (4 * Exterior.tau) * (2 * C₁ + 1) *
        ((Z.card : ℝ) * ((((2 * q.s.k + 1) ^ 4 : ℕ) : ℝ) * P)) ≤
      (4 * (2 * C₁ + 1) * (16 * (2 * (k + 1) + 5) ^ 4 * v) * (2 * q.s.k + 1) ^ 4) *
        ((2 * D.K) ^ (2 * C) * P * (D.F.U ^ (12 * Exterior.tau) * D.vol)) := by
    have h2 : 0 ≤ 4 * D.F.U ^ (4 * Exterior.tau) * (2 * C₁ + 1) := by positivity
    have h3 : 0 ≤ (((2 * q.s.k + 1) ^ 4 : ℕ) : ℝ) * P := mul_nonneg (Nat.cast_nonneg _) hP0
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hZc h3) h2).trans_eq ?_
    rw [← hτ]
    push_cast
    ring
  have h4 : 4 * (2 * C₁ + 1) * (16 * (2 * (k + 1) + 5) ^ 4 * v) * (2 * q.s.k + 1) ^ 4 ≤
      (2 * D.K) ^ N₀ :=
    (le_max_left _ _).trans (CompactK12.self_le_two_mul_rpow hK hN₀1)
  have hrest : 0 ≤ (2 * D.K) ^ (2 * C) * P * (D.F.U ^ (12 * Exterior.tau) * D.vol) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg h2K0.le _) hP0)
      (mul_nonneg (Real.rpow_nonneg hU0.le _) hvol0)
  refine h1.trans ((mul_le_mul_of_nonneg_right h4 hrest).trans ?_)
  have e : (2 * D.K) ^ N₀ * ((2 * D.K) ^ (2 * C) * P * (D.F.U ^ (12 * Exterior.tau) * D.vol)) =
      (2 * D.K) ^ (N₀ + 2 * C + M) * (D.F.U ^ (12 * Exterior.tau) * D.vol) := by
    rw [hP, Real.rpow_add h2K0, Real.rpow_add h2K0]
    ring
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.rpow_nonneg hU0.le _) hvol0)
  exact le_mul_of_one_le_right (Real.rpow_nonneg h2K0.le _) (Real.one_le_rpow hU hδ.le)

end Plain

end HDHC.ExtE

namespace HDHC

/-- The sum of the local costs is `V₀⁻¹`-tame, and the sum of the energies is `U^{12τ} V_t`-tame. -/
theorem PlainCosts.proof : PlainCosts.Stmt := by
  intro q hq k
  obtain ⟨p₁, h₁⟩ := ExtE.Plain.sum_cost q hq
  obtain ⟨p₂, h₂⟩ := ExtE.Plain.sum_energy q hq k
  refine ⟨fun a δ => max (p₁ a δ) (p₂ a δ), fun n S _ _ D h => ⟨?_, ?_⟩⟩
  · have hU : 0 ≤ D.F.U := zero_le_one.trans h.level.massLevel.level.one_le
    exact (h₁ n S D h).mono h.one_lt hU fun _ _ => le_max_left _ _
  · have hU : 0 ≤ D.F.U := zero_le_one.trans h.level.massLevel.level.one_le
    exact (h₂ n S D h).mono h.one_lt hU fun _ _ => le_max_right _ _

end HDHC
