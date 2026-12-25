module

public import HDHC.Proofs.Compact.SampleVarianceSplit
public import HDHC.Proofs.Exterior.FieldDecay
public import HDHC.Proofs.Walk.ObservationDifference.Summation
public import HDHC.Proofs.Walk.WalkProjection.Samples
public import HDHC.Proofs.Walk.WalkProjection.Sum
public import HDHC.Statements.Exterior.SampleDecay

/-!
# Decay in one sample

For almost every sample the weights grow at most linearly, because the sum of a high power of the
weights against a summable power of the distance has a finite mean. The data live on finitely many
cells, so the decay of one solution and of one adjoint solution applies to the field of the
environment and to the field of the cut.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.ExtE

namespace Decay

variable {d n : ℕ} {S : Type}

/-! ## The growth of the weights -/

/-- In almost every sample the weights grow at most linearly in the distance of the cell. -/
theorem ae_linear_growth [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}
    (hd : 1 ≤ d) (hE : E.IsEnvironment s K U) :
    ∀ᵐ x ∂E.law, ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∀ z, E.weights x z ≤ M₀ * (1 + (latticeSize z : ℝ)) := by
  have hf : ∀ z : Fin d → ℤ,
      Measurable fun x : Sample d S => ENNReal.ofReal (E.weights x z) ^ (2 * d) := fun z =>
    ((hE.measurable_weight.comp (measurable_pi_apply z)).ennreal_ofReal).pow_const _
  set c : (Fin d → ℤ) → ℝ≥0∞ :=
    fun z => ENNReal.ofReal (((1 + (latticeSize z : ℝ)) ^ (2 * d))⁻¹) with hc
  set C : ℝ≥0∞ := ENNReal.ofReal ((2 * K) ^ s.cH ((2 * d : ℕ) : ℝ)) with hC
  have hmom : ∀ z : Fin d → ℤ, ∫⁻ x, ENNReal.ofReal (E.weights x z) ^ (2 * d) ∂E.law ≤ C := by
    intro z
    have h1 := hE.moment ((2 * d : ℕ) : ℝ) (by exact_mod_cast (by omega : 1 ≤ 2 * d))
    simp only [ENNReal.rpow_natCast] at h1
    have hs : Measurable fun x : Sample d S => shiftSample z x :=
      measurable_pi_iff.2 fun y => measurable_pi_apply (y + z)
    have h2 := lintegral_map (μ := E.law) (hf 0) hs
    rw [hE.stationary z] at h2
    refine le_trans (le_of_eq ?_) h1
    refine Eq.trans ?_ h2.symm
    simp [WalkEnv.weights, shiftSample]
  have hmeas : Measurable fun x : Sample d S =>
      ∑' z, ENNReal.ofReal (E.weights x z) ^ (2 * d) * c z :=
    Measurable.tsum fun z => (hf z).mul_const _
  have hfin : ∫⁻ x, ∑' z, ENNReal.ofReal (E.weights x z) ^ (2 * d) * c z ∂E.law ≠ ⊤ := by
    rw [lintegral_tsum fun z => ((hf z).mul_const _).aemeasurable]
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (a := C) ENNReal.ofReal_ne_top
      (W8.latticeSum_ne_top d)) ?_
    calc ∑' z, ∫⁻ x, ENNReal.ofReal (E.weights x z) ^ (2 * d) * c z ∂E.law
        ≤ ∑' z, C * c z := ENNReal.tsum_le_tsum fun z => by
          rw [lintegral_mul_const _ (hf z)]
          exact mul_le_mul_left (hmom z) _
      _ = C * ∑' z, c z := ENNReal.tsum_mul_left
      _ ≤ C * W8.latticeSum d := mul_le_mul_right (W8.tsum_inv_latticeSize_le d) _
  filter_upwards [ae_lt_top hmeas hfin] with x hx
  set T := ∑' z, ENNReal.ofReal (E.weights x z) ^ (2 * d) * c z with hT
  refine ⟨max 1 T.toReal, le_max_left _ _, fun z => ?_⟩
  have h1 : ENNReal.ofReal (E.weights x z) ^ (2 * d) * c z ≤ T := by
    rw [hT]
    exact ENNReal.le_tsum (f := fun y => ENNReal.ofReal (E.weights x y) ^ (2 * d) * c y) z
  set P : ℝ := 1 + (latticeSize z : ℝ) with hP
  have hP0 : 0 < P := by positivity
  by_cases hq : E.weights x z ≤ P
  · exact hq.trans (le_mul_of_one_le_left hP0.le (le_max_left _ _))
  have hW : 0 ≤ E.weights x z := hP0.le.trans (not_le.1 hq).le
  have hq1 : 1 ≤ E.weights x z / P := (one_le_div hP0).2 (not_le.1 hq).le
  have h2 : (E.weights x z / P) ^ (2 * d) ≤ T.toReal := by
    have h3 : ENNReal.ofReal ((E.weights x z / P) ^ (2 * d)) ≤ T := by
      refine le_trans (le_of_eq ?_) h1
      simp only [hc]
      rw [← ENNReal.ofReal_pow hW, ← ENNReal.ofReal_mul (pow_nonneg hW _), div_pow,
        div_eq_mul_inv]
    exact (ENNReal.ofReal_le_iff_le_toReal hx.ne).1 h3
  have h4 : E.weights x z / P ≤ max 1 T.toReal :=
    ((le_self_pow₀ hq1 (by omega)).trans h2).trans (le_max_right _ _)
  exact (div_le_iff₀ hP0).1 h4

/-! ## Fast decay -/

/-- `f` is bounded above by every negative power of the distance of the cell. -/
def Rapid (f : (Fin d → ℤ) → ℝ) : Prop :=
  ∀ j : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ z, f z ≤ M / (1 + (latticeSize z : ℝ)) ^ j

theorem Rapid.add {f g : (Fin d → ℤ) → ℝ} (hf : Rapid f) (hg : Rapid g) :
    Rapid fun z => f z + g z := by
  intro j
  obtain ⟨M, hM0, hM⟩ := hf j
  obtain ⟨M', hM0', hM'⟩ := hg j
  refine ⟨M + M', add_nonneg hM0 hM0', fun z => ?_⟩
  rw [add_div]
  exact add_le_add (hM z) (hM' z)

/-- A change on finitely many cells does not matter. -/
theorem Rapid.of_eq_off {f g : (Fin d → ℤ) → ℝ} (hg : Rapid g) (B : Finset (Fin d → ℤ))
    (h : ∀ z ∉ B, f z = g z) : Rapid f := by
  intro j
  obtain ⟨M, _, hM⟩ := hg j
  obtain ⟨M', hM'⟩ := FieldDecay.exists_bound_of_far (f := f) (j := j)
    (R := B.sup latticeSize + 1) (M := M) fun z hz => by
      have hzB : z ∉ B := fun hz' => by
        have := Finset.le_sup (f := latticeSize) hz'
        omega
      rw [h z hzB]
      exact hM z
  exact ⟨max M' 0, le_max_right _ _, fun z =>
    (hM' z).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))⟩

/-- The local costs and the local energies of a network field with a speed mass, if the data live
on finitely many cells and the weights grow at most linearly. -/
theorem rapid_cost_energy {k e : ℕ} (hd : 2 ≤ d) {U c κ₀ t M₀ : ℝ}
    {A : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ} {m : Contact d n → ℝ} (ht : 1 ≤ t)
    (hA : IsNetworkField U c κ₀ A H) (hm : IsSpeedMass c k A H m)
    (hH : ∀ z, H z ≤ M₀ * (1 + (latticeSize z : ℝ)))
    {a c' : (Fin d → ℤ) → Vec d} {f₀ : Contact d n → ℝ} {s : (Fin d → ℤ) → ℝ}
    {B : Finset (Fin d → ℤ)} (hac : ∀ z ∉ B, a z = 0 ∧ c' z = 0)
    (hf : ∀ x : Contact d n, x.1 ∉ B → f₀ x = 0) (hs : ∀ z ∉ B.biUnion (latticeBox e), s z = 0) :
    Rapid (fun z => (Observation.flux a c').cost κ₀ U t A m z) ∧
      Rapid (fun z => datumEnergy t A m ((fieldWalk κ₀ A m t).resolvent f₀) f₀ s z) := by
  have hc1 : (1 : ℝ) ≤ max 1 c := le_max_left _ _
  have hA' : IsNetworkField U (max 1 c) κ₀ A H :=
    W8.isNetworkField_mono hA (le_max_right _ _) (zero_le_one.trans hc1)
  have hm' : IsSpeedMass (max 1 c) k A H m :=
    W8.isSpeedMass_mono hm (le_max_right _ _) (zero_le_one.trans hc1) hA.one_le_H
  have hD := exists_decay_of_field (hd := hd) (U := U) (κ₀ := κ₀) hc1 ht hA' hm' hH
    (a := a) (c' := c') (f₀ := f₀) (B := B) hac hf
  have hw : Rapid (fun z => cellE A z ((Observation.flux a c').adjoint κ₀ U t A m) +
      t⁻¹ * faceSum z (fun x => m x * (Observation.flux a c').adjoint κ₀ U t A m x ^ 2)) := by
    intro j
    obtain ⟨M, hM⟩ := hD j
    exact ⟨max M 0, le_max_right _ _, fun z =>
      (hM z).1.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  have hu : Rapid (fun z => cellE A z ((fieldWalk κ₀ A m t).resolvent f₀) +
      t⁻¹ * faceSum z (fun x => m x * (fieldWalk κ₀ A m t).resolvent f₀ x ^ 2)) := by
    intro j
    obtain ⟨M, hM⟩ := hD j
    exact ⟨max M 0, le_max_right _ _, fun z =>
      (hM z).2.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  constructor
  · refine hw.of_eq_off (B.biUnion (latticeBox 1)) fun z hz => ?_
    have h1 : ∀ z', z ∈ latticeBox 1 z' → z' ∉ B := fun z' h hz' =>
      hz (Finset.mem_biUnion.2 ⟨z', hz', h⟩)
    have hzB : z ∉ B := h1 z (W3.mem_latticeBox.2 fun i => by omega)
    have hnb : ∀ (i : Fin d) (v : ℤ), -1 ≤ v → v ≤ 1 → z + Pi.single i v ∉ B := by
      intro i v hv hv'
      refine h1 _ (W3.mem_latticeBox.2 fun j => ?_)
      simp only [Pi.add_apply, Pi.single_apply]
      split_ifs <;> omega
    have h0 : cellFlatVolt (n := n) (0 : Vec d) = 0 := by
      funext x
      simp [cellFlatVolt, vecDot]
    have hdata : (Observation.flux a c').dataCost U t z = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun b _ => ?_
      have h2 := hnb i (if b then 1 else -1) (by split_ifs <;> omega) (by split_ifs <;> omega)
      simp [(hac z hzB).1, (hac z hzB).2, (hac _ h2).1, (hac _ h2).2, vecNormSq, vecDot]
    have hslope : (Observation.flux a c').slope z = 0 := (hac z hzB).1
    rw [Observation.cost, hdata, hslope, h0, sub_zero, add_zero]
    rfl
  · refine hu.of_eq_off (B.biUnion (latticeBox e)) fun z hz => ?_
    have hzB : z ∉ B := fun h =>
      hz (Finset.mem_biUnion.2 ⟨z, h, W3.mem_latticeBox.2 fun i => by omega⟩)
    have h1 : faceSum z (fun x => m x * ((fieldWalk κ₀ A m t).resolvent f₀ x ^ 2 + f₀ x ^ 2)) =
        faceSum z (fun x => m x * (fieldWalk κ₀ A m t).resolvent f₀ x ^ 2) := by
      unfold faceSum
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only
      rw [hf (z, b) hzB]
      ring
    rw [datumEnergy, hs z hz, h1]
    ring

/-! ## The data of the thin setting -/

/-- The datum lives on finitely many cells. -/
theorem exists_datum_support [MeasurableSpace S] (D : ThinData n S) :
    ∃ Z : Finset (Fin 4 → ℤ), ∀ x : Contact 4 n, x.1 ∉ Z → D.datum x = 0 := by
  set L : Mat 4 := (2 * D.F.U ^ (2 * Exterior.tau) * D.timeLength) • D.F.A with hL
  refine ⟨Finset.Icc (fun i => ⌊D.x₀ i - (∑ j, |L i j| + 1)⌋)
    (fun i => ⌈D.x₀ i + (∑ j, |L i j| + 1)⌉), fun x hx => ?_⟩
  unfold ThinData.datum
  refine ite_eq_right fun hmem => hx ?_
  obtain ⟨w, hw, he⟩ := hmem
  rw [← hL] at he
  have hw1 : ∀ j, |w j| ≤ 1 := fun j => by
    have h2 : w j * w j ≤ vecNormSq w :=
      Finset.single_le_sum (f := fun i => w i * w i) (fun i _ => mul_self_nonneg _)
        (Finset.mem_univ j)
    exact abs_le_one_iff_mul_self_le_one.2 (h2.trans hw.le)
  have h3 : ∀ i, |(x.1 i : ℝ) - D.x₀ i| ≤ ∑ j, |L i j| + 1 := fun i => by
    have h4 : x.point i - D.x₀ i = (L *ᵥ w) i := by
      rw [he, Pi.add_apply]
      ring
    have h5 : |(L *ᵥ w) i| ≤ ∑ j, |L i j| :=
      (Finset.abs_sum_le_sum_abs (fun j => L i j * w j) Finset.univ).trans
        (Finset.sum_le_sum fun j _ => by
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hw1 j))
    have h6 : |x.point i - (x.1 i : ℝ)| ≤ 1 := by
      have := (norm_le_pi_norm (x.point - intVec x.1) i).trans (Change.norm_point_sub_le x)
      simpa [intVec] using this
    rw [← h4] at h5
    have h7 := abs_le.1 h5
    have h8 := abs_le.1 h6
    exact abs_le.2 ⟨by linarith only [h7.1, h8.2], by linarith only [h7.2, h8.1]⟩
  refine Finset.mem_Icc.2 ⟨fun i => ?_, fun i => ?_⟩
  all_goals have := abs_le.1 (h3 i)
  · exact Int.floor_le_iff.2 (by linarith only [this.1])
  · exact Int.le_ceil_iff.2 (by linarith only [this.2])

/-- The bound for the datum near a cell vanishes far from the cells of the datum. -/
theorem datumSize_eq_zero [MeasurableSpace S] (D : ThinData n S) {Z : Finset (Fin 4 → ℤ)}
    (hZ : ∀ x : Contact 4 n, x.1 ∉ Z → D.datum x = 0) (k : ℕ) (z : Fin 4 → ℤ)
    (hz : z ∉ Z.biUnion (latticeBox k)) : D.datumSize k z = 0 := by
  unfold ThinData.datumSize
  refine ite_eq_right fun ⟨x, hx, h0⟩ => h0 (hZ x fun hxZ => hz ?_)
  refine Finset.mem_biUnion.2 ⟨x.1, hxZ, W3.mem_latticeBox.2 fun i => ?_⟩
  have := W3.mem_latticeBox.1 hx i
  omega

/-! ## Sums near a cell with a power of the weights -/

/-- A sum over the box about a cell, with a power of the largest weight there, still decays fast. -/
theorem exists_near_bound [MeasurableSpace S] (D : ThinData n S) {f : (Fin 4 → ℤ) → ℝ}
    (hf : Rapid f) (ρ : ℕ) {w M₀ : ℝ} (hw : 0 ≤ w) (hM₀ : 1 ≤ M₀) {x : Sample 4 S}
    (hH : ∀ z, D.V.weight (x z) ≤ M₀ * (1 + (latticeSize z : ℝ))) (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z,
      D.boxWeight ρ x z ^ w * ∑ z' ∈ latticeBox ρ z, ENNReal.ofReal (f z') ≤
        ENNReal.ofReal (M / (1 + (latticeSize z : ℝ)) ^ j) := by
  set N : ℕ := ⌈w⌉₊ with hN
  obtain ⟨M, hM0, hM⟩ := hf (j + N)
  set H₁ : ℝ := M₀ * (1 + ρ) with hH₁
  have hρ : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _
  have hH₁1 : 1 ≤ H₁ := one_le_mul_of_one_le_of_one_le hM₀ (by linarith only [hρ])
  set V : ℝ := (2 * (ρ : ℝ) + 1) ^ 4 with hV
  set Q : ℝ := M * (1 + ρ) ^ (j + N) with hQ
  have hV0 : 0 ≤ V := by positivity
  have hQ0 : 0 ≤ Q := mul_nonneg hM0 (by positivity)
  refine ⟨H₁ ^ N * (V * Q),
    mul_nonneg (pow_nonneg (zero_le_one.trans hH₁1) _) (mul_nonneg hV0 hQ0), fun z => ?_⟩
  set P : ℝ := 1 + (latticeSize z : ℝ) with hP
  have hP0 : 0 < P := by positivity
  have hP1 : 1 ≤ P := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hsize : ∀ z' ∈ latticeBox ρ z,
      latticeSize z' ≤ latticeSize z + ρ ∧ latticeSize z ≤ latticeSize z' + ρ := by
    intro z' hz'
    constructor <;> refine Finset.sup_le fun i _ => ?_
    all_goals
      have h0 := W3.mem_latticeBox.1 hz' i
      have h1 : (z i).natAbs ≤ latticeSize z :=
        Finset.le_sup (f := fun i => (z i).natAbs) (Finset.mem_univ i)
      have h2 : (z' i).natAbs ≤ latticeSize z' :=
        Finset.le_sup (f := fun i => (z' i).natAbs) (Finset.mem_univ i)
      omega
  have hbw : D.boxWeight ρ x z ≤ ENNReal.ofReal (H₁ * P) := by
    have h1 : 1 ≤ H₁ * P := one_le_mul_of_one_le_of_one_le hH₁1 hP1
    refine max_le (ENNReal.one_le_ofReal.2 h1) (Finset.sup_le fun z' hz' => ?_)
    refine ENNReal.ofReal_le_ofReal ((hH z').trans ?_)
    have h2 : (latticeSize z' : ℝ) ≤ latticeSize z + ρ := by
      exact_mod_cast (hsize z' hz').1
    have h3 : 1 + (latticeSize z' : ℝ) ≤ (1 + ρ) * P := by
      have h4 : (0 : ℝ) ≤ ρ * latticeSize z := mul_nonneg hρ (Nat.cast_nonneg _)
      rw [hP]
      linear_combination h2 + h4
    rw [hH₁, mul_assoc]
    exact mul_le_mul_of_nonneg_left h3 (zero_le_one.trans hM₀)
  have hbwN : D.boxWeight ρ x z ^ w ≤ ENNReal.ofReal ((H₁ * P) ^ N) := by
    refine (ENNReal.rpow_le_rpow hbw hw).trans ?_
    rw [ENNReal.ofReal_pow (mul_nonneg (zero_le_one.trans hH₁1) hP0.le),
      ← ENNReal.rpow_natCast]
    exact ENNReal.rpow_le_rpow_of_exponent_le
      (ENNReal.one_le_ofReal.2 (one_le_mul_of_one_le_of_one_le hH₁1 hP1)) (Nat.le_ceil w)
  have hterm : ∀ z' ∈ latticeBox ρ z,
      ENNReal.ofReal (f z') ≤ ENNReal.ofReal (Q / P ^ (j + N)) := by
    intro z' hz'
    refine ENNReal.ofReal_le_ofReal ((hM z').trans ?_)
    have h2 : (latticeSize z : ℝ) ≤ latticeSize z' + ρ := by
      exact_mod_cast (hsize z' hz').2
    have h3 : P ≤ (1 + ρ) * (1 + (latticeSize z' : ℝ)) := by
      have h4 : (0 : ℝ) ≤ ρ * latticeSize z' := mul_nonneg hρ (Nat.cast_nonneg _)
      rw [hP]
      linear_combination h2 + h4
    rw [div_le_div_iff₀ (pow_pos (by positivity) _) (pow_pos hP0 _), hQ, mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hP0.le h3 _) hM0
  have hsum : ∑ z' ∈ latticeBox ρ z, ENNReal.ofReal (f z') ≤
      ENNReal.ofReal (V * (Q / P ^ (j + N))) := by
    refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans_eq ?_
    rw [nsmul_eq_mul, W3.card_latticeBox, ENNReal.ofReal_mul hV0, hV]
    congr 1
    rw [← ENNReal.ofReal_natCast]
    push_cast
    rfl
  refine (mul_le_mul' hbwN hsum).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (pow_nonneg (mul_nonneg (zero_le_one.trans hH₁1) hP0.le) _)]
  congr 1
  rw [mul_pow, pow_add P j N]
  field_simp

/-- A power of the distance from the origin gives the same power of the distance from `x₀`. -/
theorem div_latticeSize_le (x₀ : Vec d) {M : ℝ} (hM : 0 ≤ M) (z : Fin d → ℤ) (j : ℕ) :
    M / (1 + (latticeSize z : ℝ)) ^ j ≤
      M * (1 + ‖x₀‖) ^ j / (1 + ‖intVec z - x₀‖) ^ j := by
  have hz : ‖intVec z‖ ≤ latticeSize z := by
    refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).2 fun i => ?_
    have h1 : (z i).natAbs ≤ latticeSize z :=
      Finset.le_sup (f := fun i => (z i).natAbs) (Finset.mem_univ i)
    have h2 : |(z i : ℝ)| = ((z i).natAbs : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [Real.norm_eq_abs]
    change |(z i : ℝ)| ≤ _
    rw [h2]
    exact_mod_cast h1
  have h3 : 1 + ‖intVec z - x₀‖ ≤ (1 + ‖x₀‖) * (1 + (latticeSize z : ℝ)) := by
    have h4 := norm_sub_le (intVec z) x₀
    have h5 : 0 ≤ ‖x₀‖ * (latticeSize z : ℝ) := mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _)
    linear_combination h4 + hz + h5
  rw [div_le_div_iff₀ (pow_pos (by positivity) _) (pow_pos (by positivity) _), mul_assoc,
    ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h3 _) hM

end Decay

end HDHC.ExtE

namespace HDHC

open ExtE.Decay in
/-- E45d, first claim: the decay in one sample. -/
theorem SampleDecay.proof : SampleDecay.Stmt := by
  intro q _ c k' _ n S _ _ D h C hC ρ w j hw
  have hE : (D.F.walkEnv D.V D.m D.κ₀).IsEnvironment q.s D.K D.F.U :=
    h.level.massLevel.environment
  have hEs : D.env.IsEnvironment q.s D.K D.F.U :=
    CompactK12.isEnvironment_side h.level.massLevel D.side
  have henv : D.env.rateBound = D.κ₀ ∧ D.env.mass = D.m ∧ D.env.weight = D.V.weight := by
    unfold ThinData.env
    cases D.side <;> exact ⟨rfl, rfl, rfl⟩
  have hlaw : D.env.law = D.V.law := by
    unfold ThinData.env
    cases D.side <;> rfl
  have hR : Measurable C.restrict := measurable_pi_iff.2 fun z => measurable_pi_apply z.1
  have hcut : ∀ᵐ x ∂D.V.law,
      IsNetworkField D.F.U c C.κ₁ (C.field (C.restrict x)) (C.weights (C.restrict x)) ∧
        IsSpeedMass c k' (C.field (C.restrict x)) (C.weights (C.restrict x))
          (C.mass (C.restrict x)) :=
    ae_of_ae_map (p := fun X => IsNetworkField D.F.U c C.κ₁ (C.field X) (C.weights X) ∧
      IsSpeedMass c k' (C.field X) (C.weights X) (C.mass X)) hR.aemeasurable
      (hC.networkField.and hC.isSpeedMass)
  have hgrow : ∀ᵐ x ∂D.V.law, ∃ M₀ : ℝ, 1 ≤ M₀ ∧
      ∀ z, D.V.weight (x z) ≤ M₀ * (1 + (latticeSize z : ℝ)) :=
    ae_linear_growth (by norm_num) hE
  have hnet := hEs.isNetworkField
  have hspeed := hEs.isSpeedMass
  rw [hlaw] at hnet hspeed
  filter_upwards [hgrow, hnet, hspeed, hcut] with x hx hn hs hc'
  obtain ⟨M₀, hM₀, hH⟩ := hx
  have ht : 1 ≤ D.t :=
    (Real.one_le_rpow hn.one_le_U (by norm_num [Exterior.alp])).trans h.le_time
  obtain ⟨Z₁, hZ₁⟩ := CompactK12.exists_finset_sampleWeight h.kernel.support (D.l • D.W.A) D.x₀
  obtain ⟨Z₂, hZ₂⟩ := exists_datum_support D
  set B := Z₁ ∪ Z₂ with hB
  have hac : ∀ z ∉ B, D.slopes z = 0 ∧ D.loads z = 0 := fun z hz => by
    have := hZ₁ z fun h => hz (Finset.mem_union_left _ h)
    simp [ThinData.slopes, ThinData.loads, this]
  have hf : ∀ y : Contact 4 n, y.1 ∉ B → D.datum y = 0 := fun y hy =>
    hZ₂ y fun h => hy (Finset.mem_union_right _ h)
  have hds : ∀ z ∉ B.biUnion (latticeBox ρ), D.datumSize ρ z = 0 :=
    datumSize_eq_zero D hf ρ
  have hweq : ∀ z, D.env.weights x z = D.V.weight (x z) := fun z => by
    rw [WalkEnv.weights, henv.2.2]
  rw [henv.1] at hn
  rw [henv.2.1] at hs
  obtain ⟨h1, h2⟩ := rapid_cost_energy (e := ρ) (by norm_num : 2 ≤ 4) ht hn hs
    (M₀ := M₀) (fun z => (hweq z).trans_le (hH z)) hac hf hds
  have hHC : ∀ z, C.weights (C.restrict x) z ≤ M₀ * (1 + (latticeSize z : ℝ)) := by
    intro z
    unfold ThinCut.weights
    split_ifs
    · exact one_le_mul_of_one_le_of_one_le hM₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
    · exact hH z
  obtain ⟨h3, h4⟩ := rapid_cost_energy (e := ρ) (by norm_num : 2 ≤ 4) ht hc'.1 hc'.2 hHC
    hac hf hds
  have hvolt : D.volt x =
      (fieldWalk D.κ₀ (D.env.field x) (D.m x) D.t).resolvent D.datum := by
    rw [ThinData.volt, WalkEnv.walk, henv.1, henv.2.1]
  have h2' : Rapid (D.energy ρ x) := by
    have he : D.energy ρ x = fun z => datumEnergy D.t (D.env.field x) (D.m x)
        ((fieldWalk D.κ₀ (D.env.field x) (D.m x) D.t).resolvent D.datum) D.datum
        (D.datumSize ρ) z := by
      funext z
      rw [ThinData.energy, hvolt]
    rw [he]
    exact h2
  have h1' : Rapid (D.cost x) := h1
  obtain ⟨M₁, hM₁0, hM₁⟩ := exists_near_bound D h1' ρ hw hM₀ hH j
  obtain ⟨M₂, hM₂0, hM₂⟩ := exists_near_bound D h2' ρ hw hM₀ hH j
  obtain ⟨M₃, hM₃0, hM₃⟩ := (h3.add h4) j
  refine ⟨max ((M₁ + M₂) * (1 + ‖D.x₀‖) ^ j) (M₃ * (1 + ‖D.x₀‖) ^ j), fun z => ⟨?_, ?_⟩⟩
  · have hpos : (0 : ℝ) ≤ (1 + (latticeSize z : ℝ)) ^ j := by positivity
    refine (add_le_add (hM₁ z) (hM₂ z)).trans ?_
    rw [← ENNReal.ofReal_add (div_nonneg hM₁0 hpos) (div_nonneg hM₂0 hpos), ← add_div]
    exact ENNReal.ofReal_le_ofReal ((div_latticeSize_le D.x₀ (add_nonneg hM₁0 hM₂0) z j).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)))
  · exact (hM₃ z).trans ((div_latticeSize_le D.x₀ hM₃0 z j).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)))

end HDHC
