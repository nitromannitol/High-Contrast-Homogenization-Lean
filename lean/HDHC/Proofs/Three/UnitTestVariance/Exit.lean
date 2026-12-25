module

public import HDHC.Defs.Three.Tests
public import HDHC.Proofs.Walk.Displacement.Transport
public import HDHC.Proofs.Walk.WalkProjection.Sum
public import HDHC.Proofs.Walk.MassVariance.Records

/-!
# The paths that reach the data and leave the ellipsoid of their start

Helpers for nodes AC18d(2) and AC19c. The mass of these paths, summed over all starts with a
polynomial weight, is small: near starts by the exit bound of the ellipsoid (translated to every
cell), far starts by the moments of the range of the walk.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.H5

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst} {K U t : ℝ}

/-- The path visits a terminal next to a cell of `Sp`. -/
def Reaches (Sp : Finset (Fin d → ℤ)) (y : Contact d n)
    (l : List (WalkStep (Fin d → ℤ) (Contact d n))) : Prop :=
  ∃ v ∈ WalkPath.positions y l, ∃ z ∈ Sp, ∀ i, |v.1 i - z i| ≤ 1

/-- The path leaves the ellipsoid `y + L B(0,1)` of its start. -/
def Leaves (L : Mat d) (y : Contact d n) (l : List (WalkStep (Fin d → ℤ) (Contact d n))) : Prop :=
  ∃ v ∈ WalkPath.positions y l, Contact.point v ∉ ellipsoid (Contact.point y) L

/-- The paths that reach the data and leave the ellipsoid. -/
def badPaths (Sp : Finset (Fin d → ℤ)) (L : Mat d) (y : Contact d n) :
    Set (List (WalkStep (Fin d → ℤ) (Contact d n))) := {l | Reaches Sp y l ∧ Leaves L y l}

/-- The mean of the mass at `y` times the probability of these paths. -/
noncomputable def badMass (E : WalkEnv d n S) (t : ℝ) (Sp : Finset (Fin d → ℤ)) (L : Mat d)
    (y : Contact d n) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (E.mass x y) * (E.walk t x).prob y (badPaths Sp L y) ∂E.law

theorem measurable_prob (hE : E.IsEnvironment s K U) (y : Contact d n)
    (A : Set (List (WalkStep (Fin d → ℤ) (Contact d n)))) :
    Measurable fun x => (E.walk t x).prob y A := by
  classical
  have hM := W8.isMeasurableEnv hE
  exact (WalkMeasurable.proof (Fin d → ℤ) (Contact d n) (Sample d S)
    (fun x => E.walk t x) (hM.rate t) hM.mass measurable_const measurable_const).2.2.1 y
    (fun _ l => if l ∈ A then 1 else 0) fun _ => measurable_const

theorem positions_shiftPath (a : Fin d → ℤ) (y : Contact d n)
    (l : List (WalkStep (Fin d → ℤ) (Contact d n))) :
    WalkPath.positions (shiftContact a y) (WalkW7.shiftPathEquiv a l) =
      (WalkPath.positions y l).map (shiftContact a) := by
  unfold WalkPath.positions
  rw [List.map_cons]
  refine congrArg _ ?_
  change (l.map (WalkW7.shiftStepEquiv a)).map Prod.snd = _
  rw [List.map_map, List.map_map]
  rfl

theorem mem_ellipsoid_add (c v a : Vec d) (L : Mat d) :
    v + a ∈ ellipsoid (c + a) L ↔ v ∈ ellipsoid c L := by
  refine exists_congr fun w => and_congr_right fun _ => ?_
  rw [add_right_comm c a (L *ᵥ w), add_left_inj]

theorem leaves_shiftPath (a : Fin d → ℤ) (L : Mat d) (y : Contact d n)
    (l : List (WalkStep (Fin d → ℤ) (Contact d n))) :
    Leaves L (shiftContact a y) (WalkW7.shiftPathEquiv a l) ↔ Leaves L y l := by
  unfold Leaves
  rw [positions_shiftPath]
  simp only [List.mem_map, exists_exists_and_eq_and, WalkW7.point_shiftContact,
    mem_ellipsoid_add]

/-- Stationarity: the exit from the ellipsoid does not depend on the cell of the start. -/
theorem lintegral_leaves_shift (hE : E.IsEnvironment s K U) (L : Mat d) (z : Fin d → ℤ)
    (a : FacePlace d n) :
    ∫⁻ x, ENNReal.ofReal (E.mass x (z, a)) *
        (E.walk t x).prob (z, a) {l | Leaves L (z, a) l} ∂E.law =
      ∫⁻ x, ENNReal.ofReal (E.mass x (0, a)) *
        (E.walk t x).prob (0, a) {l | Leaves L (0, a) l} ∂E.law := by
  classical
  have hM := W8.isMeasurableEnv hE
  have h0 : shiftContact z ((0, a) : Contact d n) = (z, a) := by simp [shiftContact]
  have hg : Measurable fun x => ENNReal.ofReal (E.mass x (0, a)) *
      (E.walk t x).prob (0, a) {l | Leaves L (0, a) l} :=
    (hM.mass _).ennreal_ofReal.mul (measurable_prob hE _ _)
  rw [← WalkW7.lintegral_comp_shift hE z hg]
  refine lintegral_congr fun x => ?_
  rw [hE.mass_shift, h0]
  congr 1
  have h1 := WalkW7.lexpect_shiftSample (E := E) hE.mass_shift t z x (0, a)
    (fun l => if l ∈ {l | Leaves L (z, a) l} then 1 else 0)
  rw [h0] at h1
  refine h1.symm.trans (congrArg _ (funext fun l => ?_))
  have h2 := leaves_shiftPath z L ((0, a) : Contact d n) l
  rw [h0] at h2
  simp only [Set.mem_ofPred_eq, h2]

theorem latticeSize_le_dist (v w : Fin d → ℤ) : (latticeSize (v - w) : ℝ) ≤ dist v w := by
  have h : latticeSize (v - w) ≤ ⌊dist v w⌋₊ := by
    refine Finset.sup_le fun i _ => Nat.le_floor ?_
    have h1 := dist_le_pi_dist v w i
    rw [Int.dist_eq] at h1
    rwa [Pi.sub_apply, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
  exact (Nat.cast_le.2 h).trans (Nat.floor_le dist_nonneg)

theorem latticeSize_add_le (v w : Fin d → ℤ) :
    latticeSize (v + w) ≤ latticeSize v + latticeSize w := by
  refine Finset.sup_le fun i hi => ?_
  refine (Int.natAbs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact Finset.le_sup (f := fun i => (v i).natAbs) hi
  · exact Finset.le_sup (f := fun i => (w i).natAbs) hi

/-- A path that reaches the data from a far start has a large range. -/
theorem half_le_diam_of_reaches {Sp : Finset (Fin d → ℤ)} {y : Contact d n}
    {l : List (WalkStep (Fin d → ℤ) (Contact d n))} {z₀ : Fin d → ℤ} {Rs : ℕ}
    (hSp : ∀ z ∈ Sp, latticeSize (z - z₀) ≤ Rs)
    (hfar : 2 * (Rs + 1) ≤ latticeSize (y.1 - z₀)) (h : Reaches Sp y l) :
    (latticeSize (y.1 - z₀) : ℝ) / 2 ≤
      Metric.diam (WalkPath.visited Prod.fst y l) := by
  obtain ⟨v, hv, z, hz, hvz⟩ := h
  have h1 : latticeSize (v.1 - z) ≤ 1 := Finset.sup_le fun i _ => by
    have := hvz i
    rw [Int.abs_eq_natAbs] at this
    rw [Pi.sub_apply]
    exact_mod_cast this
  have h2 : latticeSize (y.1 - z₀) ≤
      latticeSize (y.1 - v.1) + latticeSize (v.1 - z) + latticeSize (z - z₀) := by
    have e : y.1 - z₀ = (y.1 - v.1) + (v.1 - z) + (z - z₀) := by abel
    rw [e]
    exact (latticeSize_add_le _ _).trans (add_le_add (latticeSize_add_le _ _) le_rfl)
  have h3 := hSp z hz
  have h4 : latticeSize (y.1 - z₀) ≤ 2 * latticeSize (y.1 - v.1) := by omega
  have h5 := latticeSize_le_dist y.1 v.1
  have hfin : (WalkPath.visited Prod.fst y l).Finite := by
    refine ((WalkPath.positions y l).finite_toSet.image Prod.fst).subset ?_
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨v, hv, rfl⟩
  have h6 : dist y.1 v.1 ≤ Metric.diam (WalkPath.visited Prod.fst y l) :=
    Metric.dist_le_diam_of_mem hfin.isBounded ⟨y, List.mem_cons_self, rfl⟩ ⟨v, hv, rfl⟩
  have h7 : (latticeSize (y.1 - z₀) : ℝ) ≤ 2 * (latticeSize (y.1 - v.1) : ℝ) := by
    exact_mod_cast h4
  linarith

/-- Markov's inequality for the range: for a far start the mass of the paths that reach the data
is small. -/
theorem badMass_le_far {Sp : Finset (Fin d → ℤ)} {L : Mat d} {y : Contact d n}
    {z₀ : Fin d → ℤ} {Rs k : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hSp : ∀ z ∈ Sp, latticeSize (z - z₀) ≤ Rs)
    (hfar : 2 * (Rs + 1) ≤ latticeSize (y.1 - z₀))
    (hrange : ∀ᵐ x ∂E.law, (E.walk t x).lexpect y (fun l => ENNReal.ofReal
      ((1 + (WalkPath.visited Prod.fst y l).ncard +
        Metric.diam (WalkPath.visited Prod.fst y l)) ^ (2 * k))) ≤
      ENNReal.ofReal (c * t ^ (2 * k))) :
    badMass E t Sp L y ≤
      ENNReal.ofReal (c * ((2 * t / (latticeSize (y.1 - z₀) : ℝ)) ^ k) ^ 2) *
        ∫⁻ x, ENNReal.ofReal (E.mass x y) ∂E.law := by
  classical
  set N : ℝ := (latticeSize (y.1 - z₀) : ℝ) with hN
  have hN0 : 0 < N := by
    rw [hN]
    exact_mod_cast (by omega : 0 < latticeSize (y.1 - z₀))
  set q : ℝ := c * ((2 * t / N) ^ k) ^ 2 with hq
  have hq0 : 0 ≤ q := mul_nonneg hc (sq_nonneg _)
  have h1 : ∀ᵐ x ∂E.law, (E.walk t x).prob y (badPaths Sp L y) ≤ ENNReal.ofReal q := by
    filter_upwards [hrange] with x hx
    have h2 : (E.walk t x).prob y (badPaths Sp L y) * ENNReal.ofReal ((N / 2) ^ (2 * k)) ≤
        ENNReal.ofReal (c * t ^ (2 * k)) := by
      refine le_trans ?_ hx
      unfold KilledWalk.prob KilledWalk.lexpect
      rw [← ENNReal.tsum_mul_right]
      refine ENNReal.tsum_le_tsum fun l => ?_
      rw [mul_assoc]
      refine mul_le_mul_right ?_ _
      change (if l ∈ badPaths Sp L y then 1 else 0) * _ ≤ _
      split_ifs with h
      swap
      · simp
      rw [one_mul]
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ _)
      have h3 := half_le_diam_of_reaches hSp hfar h.1
      have h4 : (0 : ℝ) ≤ (WalkPath.visited Prod.fst y l).ncard := Nat.cast_nonneg _
      rw [hN]
      linarith
    have h5 : 0 < (N / 2) ^ (2 * k) := pow_pos (by positivity) _
    have h6 : c * t ^ (2 * k) = q * (N / 2) ^ (2 * k) := by
      rw [hq, ← pow_mul, mul_comm k 2, mul_assoc, ← mul_pow]
      congr 2
      field_simp
    rw [h6, ENNReal.ofReal_mul hq0] at h2
    exact (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.2 h5).ne' ENNReal.ofReal_ne_top).1 h2
  unfold badMass
  refine (lintegral_mono_ae (h1.mono fun x hx => mul_le_mul_right hx _)).trans ?_
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]

theorem weight_far_le {N D : ℝ} {m : ℕ} (hD : 1 ≤ D) (hN : D ≤ N) :
    (1 + N) ^ 2 * (N ^ (m + 2 * d + 2))⁻¹ ≤
      4 * 2 ^ (2 * d) * (D ^ m)⁻¹ * ((1 + N) ^ (2 * d))⁻¹ := by
  have hN1 : 1 ≤ N := hD.trans hN
  have hN0 : 0 < N := by linarith
  have hD0 : 0 < D := by linarith
  have h1 : (1 + N) ^ 2 ≤ 4 * N ^ 2 := by nlinarith
  have h2 : (1 + N) ^ (2 * d) ≤ 2 ^ (2 * d) * N ^ (2 * d) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have h3 : D ^ m ≤ N ^ m := pow_le_pow_left₀ hD0.le hN _
  rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos hN0 _)]
  have e : 4 * 2 ^ (2 * d) * (D ^ m)⁻¹ * ((1 + N) ^ (2 * d))⁻¹ * N ^ (m + 2 * d + 2) =
      (4 * N ^ 2) * (N ^ m / D ^ m) * (2 ^ (2 * d) * N ^ (2 * d) / (1 + N) ^ (2 * d)) := by
    rw [pow_add, pow_add]
    field_simp
  rw [e]
  have h4 : 1 ≤ N ^ m / D ^ m := (one_le_div (pow_pos hD0 _)).2 h3
  have h5 : 1 ≤ 2 ^ (2 * d) * N ^ (2 * d) / (1 + N) ^ (2 * d) :=
    (one_le_div (pow_pos (by linarith) _)).2 h2
  calc (1 + N) ^ 2 ≤ 4 * N ^ 2 := h1
    _ = 4 * N ^ 2 * 1 * 1 := by ring
    _ ≤ _ := by gcongr

/-- The mass of the bad paths from the cell `z`. -/
noncomputable def cellBad (E : WalkEnv d n S) (t : ℝ) (Sp : Finset (Fin d → ℤ)) (L : Mat d)
    (z : Fin d → ℤ) : ℝ≥0∞ := ∑ a : FacePlace d n, badMass E t Sp L (z, a)

/-- The sum over all cells of the square roots of the masses of the bad paths, with the weight
`(1 + |z - z₀|)²`. -/
theorem tsum_cellBad_le {Sp : Finset (Fin d → ℤ)} {L : Mat d} {z₀ : Fin d → ℤ}
    (hE : E.IsEnvironment s K U) {Rs D m : ℕ} {ε c M1 : ℝ} (hc : 0 ≤ c) (hM1 : 0 ≤ M1)
    (ht : 0 ≤ t) (hD : 1 ≤ D) (hRs : 2 * (Rs + 1) ≤ D)
    (hSp : ∀ z ∈ Sp, latticeSize (z - z₀) ≤ Rs)
    (hnear : ∑ a : FacePlace d n, ∫⁻ x, ENNReal.ofReal (E.mass x (0, a)) *
      (E.walk t x).prob (0, a) {l | Leaves L (0, a) l} ∂E.law ≤ ENNReal.ofReal ε)
    (hmass : ∀ z, ∑ a : FacePlace d n, ∫⁻ x, ENNReal.ofReal (E.mass x (z, a)) ∂E.law ≤
      ENNReal.ofReal M1)
    (hrange : ∀ᵐ x ∂E.law, ∀ y, (E.walk t x).lexpect y (fun l => ENNReal.ofReal
      ((1 + (WalkPath.visited Prod.fst y l).ncard +
        Metric.diam (WalkPath.visited Prod.fst y l)) ^ (2 * (m + 2 * d + 2)))) ≤
      ENNReal.ofReal (c * t ^ (2 * (m + 2 * d + 2)))) :
    ∑' z : Fin d → ℤ, ENNReal.ofReal ((1 + (latticeSize (z - z₀) : ℝ)) ^ 2) *
        cellBad E t Sp L z ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal ((2 * D + 1) ^ d * (1 + D) ^ 2 * √ε) +
      ENNReal.ofReal
          (√(c * M1) * (2 * t) ^ (m + 2 * d + 2) * (4 * 2 ^ (2 * d)) * ((D : ℝ) ^ m)⁻¹) *
        W8.latticeSum d := by
  classical
  set k : ℕ := m + 2 * d + 2 with hk
  set A : Finset (Fin d → ℤ) := Finset.Icc (fun i => z₀ i - D) fun i => z₀ i + D with hA
  have hmemA : ∀ z, z ∈ A ↔ latticeSize (z - z₀) ≤ D := fun z => by
    rw [hA, Finset.mem_Icc]
    constructor
    · intro h
      refine Finset.sup_le fun i _ => ?_
      have h1 : z₀ i - (D : ℤ) ≤ z i := h.1 i
      have h2 : z i ≤ z₀ i + (D : ℤ) := h.2 i
      rw [Pi.sub_apply]
      omega
    · intro h
      refine ⟨fun i => ?_, fun i => ?_⟩ <;>
      · have h1 : ((z - z₀) i).natAbs ≤ D :=
          (Finset.le_sup (f := fun i => ((z - z₀) i).natAbs) (Finset.mem_univ i)).trans h
        rw [Pi.sub_apply] at h1
        first
        | change z₀ i - (D : ℤ) ≤ z i
          omega
        | change z i ≤ z₀ i + (D : ℤ)
          omega
  have hcard : A.card = (2 * D + 1) ^ d := by
    rw [hA, Pi.card_Icc]
    have : ∀ i : Fin d, (Finset.Icc (z₀ i - (D : ℤ)) (z₀ i + D)).card = 2 * D + 1 := fun i => by
      rw [Int.card_Icc]
      omega
    simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  set vn : ℝ≥0∞ := ENNReal.ofReal ((1 + D) ^ 2 * √ε) with hvn
  set cf : ℝ := √(c * M1) * (2 * t) ^ k * (4 * 2 ^ (2 * d)) * ((D : ℝ) ^ m)⁻¹ with hcf
  have hcf0 : 0 ≤ cf := by positivity
  have hterm : ∀ z, ENNReal.ofReal ((1 + (latticeSize (z - z₀) : ℝ)) ^ 2) *
        cellBad E t Sp L z ^ (1 / 2 : ℝ) ≤
      (if z ∈ A then vn else 0) + ENNReal.ofReal cf *
        ENNReal.ofReal (((1 + (latticeSize (z - z₀) : ℝ)) ^ (2 * d))⁻¹) := by
    intro z
    set N : ℝ := (latticeSize (z - z₀) : ℝ) with hN
    have hN0 : 0 ≤ N := Nat.cast_nonneg _
    by_cases hz : z ∈ A
    · rw [ite_eq_left hz]
      refine le_add_right ?_
      have h1 : cellBad E t Sp L z ≤ ENNReal.ofReal ε := by
        refine le_trans (Finset.sum_le_sum fun a _ => ?_) hnear
        rw [← lintegral_leaves_shift hE L z a]
        refine lintegral_mono fun x => mul_le_mul_right ?_ _
        refine ENNReal.tsum_le_tsum fun l => mul_le_mul_right ?_ _
        change (if l ∈ badPaths Sp L (z, a) then 1 else 0) ≤
          (if l ∈ {l | Leaves L (z, a) l} then 1 else 0)
        by_cases h : l ∈ badPaths Sp L (z, a)
        · rw [ite_eq_left h, ite_eq_left (show l ∈ {l | Leaves L (z, a) l} from h.2)]
        · rw [ite_eq_right h]
          exact zero_le
      have h2 : N ≤ D := by
        rw [hN]
        exact_mod_cast (hmemA z).1 hz
      have h3 : cellBad E t Sp L z ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal √ε := by
        refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans (le_of_eq ?_)
        rcases le_or_gt 0 ε with h | h
        · rw [ENNReal.ofReal_rpow_of_nonneg h (by norm_num), Real.sqrt_eq_rpow]
        · rw [ENNReal.ofReal_of_nonpos h.le, Real.sqrt_eq_zero'.2 h.le, ENNReal.ofReal_zero,
            ENNReal.zero_rpow_of_pos (by norm_num)]
      rw [hvn, ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (by positivity) (by linarith) 2)) h3
    · rw [ite_eq_right hz, zero_add, ← ENNReal.ofReal_mul hcf0]
      have h1 : D < latticeSize (z - z₀) := not_le.1 fun h => hz ((hmemA z).2 h)
      have h2 : (D : ℝ) ≤ N := by
        rw [hN]
        exact_mod_cast h1.le
      have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
      have hNpos : 0 < N := by linarith
      have h3 : cellBad E t Sp L z ≤ ENNReal.ofReal (c * M1 * ((2 * t / N) ^ k) ^ 2) := by
        have h4 : ∀ a, badMass E t Sp L (z, a) ≤ ENNReal.ofReal (c * ((2 * t / N) ^ k) ^ 2) *
            ∫⁻ x, ENNReal.ofReal (E.mass x (z, a)) ∂E.law := fun a =>
          badMass_le_far (E := E) (L := L) (y := (z, a)) (z₀ := z₀) (k := k) hc hSp
            (hRs.trans h1.le) (hrange.mono fun x hx => hx _)
        refine (Finset.sum_le_sum fun a _ => h4 a).trans ?_
        rw [← Finset.mul_sum]
        refine (mul_le_mul_right (hmass z) _).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul (mul_nonneg hc (sq_nonneg _))]
        congr 1
        ring
      have h4 : cellBad E t Sp L z ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (√(c * M1) * (2 * t / N) ^ k) := by
        refine (ENNReal.rpow_le_rpow h3 (by norm_num)).trans (le_of_eq ?_)
        have h5 : 0 ≤ (2 * t / N) ^ k := pow_nonneg (div_nonneg (by linarith) hN0) _
        rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (mul_nonneg hc hM1) (sq_nonneg _))
          (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_mul (mul_nonneg hc hM1),
          Real.sqrt_sq h5]
      refine (mul_le_mul_right h4 _).trans ?_
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h5 := weight_far_le (d := d) (m := m) hD1 h2
      rw [← hk] at h5
      have h6 : (1 + N) ^ 2 * (√(c * M1) * (2 * t / N) ^ k) =
          √(c * M1) * (2 * t) ^ k * ((1 + N) ^ 2 * (N ^ k)⁻¹) := by
        rw [div_pow, div_eq_mul_inv]
        ring
      rw [h6, hcf]
      refine (mul_le_mul_of_nonneg_left h5 (mul_nonneg (Real.sqrt_nonneg _)
        (pow_nonneg (by linarith) _))).trans (le_of_eq ?_)
      ring
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
  have h2 : ∑' z : Fin d → ℤ, (if z ∈ A then vn else 0) = ((2 * D + 1) ^ d : ℕ) * vn := by
    rw [tsum_eq_sum (s := A) fun z hz => ite_eq_right hz, Finset.sum_congr rfl fun z hz =>
      ite_eq_left hz, Finset.sum_const, nsmul_eq_mul, hcard]
  have h3 : ∑' z : Fin d → ℤ,
        ENNReal.ofReal (((1 + (latticeSize (z - z₀) : ℝ)) ^ (2 * d))⁻¹) ≤ W8.latticeSum d := by
    refine le_trans (le_of_eq ?_) (W8.tsum_inv_latticeSize_le d)
    exact (Equiv.subRight z₀).tsum_eq fun z =>
      ENNReal.ofReal (((1 + (latticeSize z : ℝ)) ^ (2 * d))⁻¹)
  rw [h2]
  refine add_le_add (le_of_eq ?_) (mul_le_mul_right h3 _)
  rw [hvn, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  push_cast
  ring

end HDHC.H5
