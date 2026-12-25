module

public import HDHC.Statements.Exterior.CutChange
import HDHC.Proofs.Compact.SampleVarianceSplit
import HDHC.Proofs.Exterior.CutChange.Adjoint
import HDHC.Proofs.Exterior.CutChange.Cost
import HDHC.Proofs.Exterior.CutChange.Value
import HDHC.Proofs.Exterior.CutRegularity
import HDHC.Proofs.Exterior.CutTransfer
import HDHC.Proofs.Exterior.CutTransfer.Gap
import HDHC.Proofs.Exterior.SampleDecay
import HDHC.Proofs.Exterior.SampleRegularity
import HDHC.Proofs.Exterior.ThinScales
import HDHC.Proofs.Walk.WalkProjection.Samples

/-!
# `CutChange`: the changes of the costs, the energies and the observation by the cut

Target `HDHC.CutChange.Stmt`.

For almost every sample the fields before and after the cut form a frame of `CutChange.Basic`: the
transfer across the gaps (`CutTransfer`) gives the bounds on the cells. The excess of the new costs
and energies over twice the old ones, and the change of the observation, are then sums over the
cells near the gaps of the old costs and energies, with a power of the weights and the factor `√U`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.ExtG

variable {d n : ℕ}

/-- A speed mass grows at most like a power of the distance if the weights grow linearly. -/
private theorem faceSum_growth {c : ℝ} {k : ℕ} {A : (Fin d → ℤ) → CellMap d n}
    {H : (Fin d → ℤ) → ℝ} {m : Contact d n → ℝ} (hm : IsSpeedMass c k A H m) (hc : 0 ≤ c)
    {M₀ : ℝ} (hM₀ : 1 ≤ M₀) (hH : ∀ z, H z ≤ M₀ * (1 + (latticeSize z : ℝ))) :
    ∃ (q : ℕ) (b : ℝ), ∀ z, faceSum z m ≤ b * (1 + (latticeSize z : ℝ)) ^ q := by
  refine ⟨⌈c⌉₊, c * (M₀ * (1 + k)) ^ ⌈c⌉₊, fun z => ?_⟩
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hz : (0 : ℝ) ≤ latticeSize z := Nat.cast_nonneg _
  have hw : WeightBound H k z (M₀ * (1 + k) * (1 + (latticeSize z : ℝ))) := fun z' hz' => by
    refine (hH z').trans ?_
    have h1 : latticeSize z' ≤ latticeSize z + k := by
      refine Finset.sup_le fun i _ => ?_
      have h0 := W3.mem_latticeBox.1 hz' i
      have h1 : (z i).natAbs ≤ latticeSize z :=
        Finset.le_sup (f := fun i => (z i).natAbs) (Finset.mem_univ i)
      omega
    have h2 : (latticeSize z' : ℝ) ≤ latticeSize z + k := by exact_mod_cast h1
    have h3 : 1 + (latticeSize z' : ℝ) ≤ (1 + k) * (1 + (latticeSize z : ℝ)) := by
      have h4 := mul_nonneg hk hz
      linear_combination h2 + h4
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h3 (zero_le_one.trans hM₀)
  have h1 : (1 : ℝ) ≤ M₀ * (1 + k) * (1 + (latticeSize z : ℝ)) :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hM₀ (le_add_of_nonneg_right hk))
      (le_add_of_nonneg_right hz)
  refine (hm.mass_le z _ hw).trans ?_
  have h2 : (M₀ * (1 + k) * (1 + (latticeSize z : ℝ))) ^ c ≤
      (M₀ * (1 + k) * (1 + (latticeSize z : ℝ))) ^ ⌈c⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil c)
  rw [mul_assoc c, ← mul_pow]
  exact mul_le_mul_of_nonneg_left h2 hc

/-! ## The largest weight near a cell -/

variable {S : Type} [MeasurableSpace S] (D : ThinData n S)

/-- `ThinData.boxWeight` as a real number. -/
private noncomputable def maxH (ρ : ℕ) (x : Sample 4 S) (z : Fin 4 → ℤ) : ℝ :=
  (D.boxWeight ρ x z).toReal

private theorem boxWeight_ne_top (ρ : ℕ) (x : Sample 4 S) (z : Fin 4 → ℤ) :
    D.boxWeight ρ x z ≠ ⊤ := by
  unfold ThinData.boxWeight
  exact (max_lt ENNReal.one_lt_top
    ((Finset.sup_lt_iff ENNReal.zero_lt_top).2 fun _ _ => ENNReal.ofReal_lt_top)).ne

private theorem one_le_maxH (ρ : ℕ) (x : Sample 4 S) (z : Fin 4 → ℤ) : 1 ≤ maxH D ρ x z := by
  have h := ENNReal.toReal_mono (boxWeight_ne_top D ρ x z)
    (le_max_left _ _ : 1 ≤ D.boxWeight ρ x z)
  simpa [maxH] using h

private theorem weight_le_maxH {ρ : ℕ} (x : Sample 4 S) {z z' : Fin 4 → ℤ}
    (h : z' ∈ latticeBox ρ z) : D.V.weight (x z') ≤ maxH D ρ x z :=
  (ENNReal.ofReal_le_iff_le_toReal (boxWeight_ne_top D ρ x z)).1
    (le_trans (Finset.le_sup (f := fun z' => ENNReal.ofReal (D.V.weight (x z'))) h)
      (le_max_right _ _))

private theorem ofReal_maxH_rpow_le {ρ ρ' : ℕ} (hρ : ρ ≤ ρ') {p B : ℝ} (hp : 0 ≤ p)
    (hpB : p ≤ B) (x : Sample 4 S) (z : Fin 4 → ℤ) :
    ENNReal.ofReal (maxH D ρ x z ^ p) ≤ D.boxWeight ρ' x z ^ B := by
  rw [← ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans (one_le_maxH D ρ x z)) hp, maxH,
    ENNReal.ofReal_toReal (boxWeight_ne_top D ρ x z)]
  have h1 : D.boxWeight ρ x z ≤ D.boxWeight ρ' x z :=
    max_le_max le_rfl (Finset.sup_mono (Interp.latticeBox_mono hρ z))
  exact (ENNReal.rpow_le_rpow h1 hp).trans
    (ENNReal.rpow_le_rpow_of_exponent_le (le_max_left _ _) hpB)

/-- A sum over the cells near the gaps with `√U`, a power of the weights and a smaller box is
bounded by the sum of `nearCost` or `nearEnergy`. -/
private theorem tsum_indicator_near_le {M M' : Set (Fin 4 → ℤ)} (hM : M ⊆ M') {ρ ρ' : ℕ}
    (hρ : ρ ≤ ρ') {p B : ℝ} (hp : 0 ≤ p) (hpB : p ≤ B) (x : Sample 4 S) (U : ℝ)
    (f g : (Fin 4 → ℤ) → ℝ) (hf : ∀ z, 0 ≤ f z) (hfg : ∀ z, f z ≤ g z) :
    ∑' z, M.indicator (fun z => ENNReal.ofReal
        (maxH D ρ x z ^ p * (√U * ∑ z' ∈ latticeBox ρ z, f z'))) z ≤
      ENNReal.ofReal √U * ∑' z, M'.indicator
        (fun z => D.boxWeight ρ' x z ^ B * ∑ z' ∈ latticeBox ρ' z, ENNReal.ofReal (g z')) z := by
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun z => ?_
  by_cases hz : z ∈ M
  swap
  · rw [Set.indicator_of_notMem hz]
    exact zero_le
  rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hM hz),
    ENNReal.ofReal_mul (Real.rpow_nonneg (zero_le_one.trans (one_le_maxH D ρ x z)) _),
    ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_sum_of_nonneg fun z' _ => hf z',
    mul_left_comm]
  refine mul_le_mul' le_rfl (mul_le_mul' (ofReal_maxH_rpow_le D hρ hp hpB x z) ?_)
  refine (Finset.sum_le_sum fun z' _ => ENNReal.ofReal_le_ofReal (hfg z')).trans ?_
  exact Finset.sum_le_sum_of_subset (Interp.latticeBox_mono hρ z)

private theorem datumSize_nonneg {Cb : ℝ} (hb : ∀ y : Contact 4 n, |D.datum y| ≤ Cb) (k : ℕ)
    (hbound : Cb = D.datumBound) (z : Fin 4 → ℤ) : 0 ≤ D.datumSize k z := by
  unfold ThinData.datumSize
  split_ifs with h
  · obtain ⟨y, -, -⟩ := h
    exact hbound ▸ (abs_nonneg _).trans (hb y)
  · exact le_rfl

private theorem datumSize_mono (hb : ∀ y : Contact 4 n, |D.datum y| ≤ D.datumBound) {k l : ℕ}
    (h : k ≤ l) (z : Fin 4 → ℤ) : D.datumSize k z ≤ D.datumSize l z := by
  have h0 := datumSize_nonneg D hb l rfl z
  unfold ThinData.datumSize at h0 ⊢
  split_ifs at h0 ⊢ with h1 h2
  · exact le_rfl
  · obtain ⟨y, hy, hy0⟩ := h1
    exact absurd ⟨y, Interp.latticeBox_mono h z hy, hy0⟩ h2
  · exact h0
  · exact le_rfl

/-! ## The sums over the cells near the gaps -/

/-- The bounds of `CutChange.Stmt` in one sample, for a frame whose costs, energies and
observations are those of the sample. -/
private theorem sample_bounds {Cf K B : ℝ} {ρF ρ k : ℕ} (F : Frame 4 n Cf ρF) (x : Sample 4 S)
    {𝓜 : Set (Fin 4 → ℤ)} (h𝓜 : F.M ⊆ 𝓜) (hρ : ρF ≤ ρ) (hK0 : 0 ≤ K) (hadj : F.AdjointBound K)
    (hU : F.U = D.F.U) (hh : F.h = maxH D ρF x) (hB2 : 2 ≤ B) (hBp : 2 * K + 2 * Cf ≤ B)
    (hBC : 2 * ((((2 * ρF + 1) ^ 4 : ℕ) : ℝ) * K ^ 2) +
      (2 * Cf * Frame.shift 4 Cf ρF + 2 * Cf + 1) ≤ B)
    (hBE : (((2 * ρF + 1) ^ 4 : ℕ) : ℝ) * (32 * Cf ^ 2) + 6 * Cf ≤ B)
    (hBV : 8 * Cf ^ 2 + 2 * ((((2 * ρF + 1) ^ 4 : ℕ) : ℝ) * K ^ 2) * Cf ≤ B)
    {cost' energy' : (Fin 4 → ℤ) → ℝ} {v' : ℝ} (edz : F.dz = D.cost x) (edz' : F.dz' = cost')
    (ee : F.e = D.energy k x) (ee' : F.e' = energy') (ev : F.val = D.value x) (ev' : F.val' = v')
    (hke : ∀ z, D.energy k x z ≤ D.energy ρ x z) :
    (∀ z, 0 ≤ D.cost x z) ∧
      ∑' z, ENNReal.ofReal (cost' z - B * D.cost x z) ≤
        ENNReal.ofReal (B * √D.F.U) * ∑' z, 𝓜.indicator (D.nearCost ρ B x) z ∧
      ∑' z, ENNReal.ofReal (energy' z - B * D.energy k x z) ≤
        ENNReal.ofReal (B * √D.F.U) * ∑' z, 𝓜.indicator (D.nearEnergy ρ B x) z ∧
      ENNReal.ofReal ((D.value x - v') ^ 2) ≤
        ENNReal.ofReal (B * √D.F.U) * ((∑' z, D.nearEnergy ρ B x z) *
          ∑' z, 𝓜.indicator (D.nearCost ρ B x) z) := by
  have hd0 : ∀ z, 0 ≤ D.cost x z := fun z => edz ▸ F.dz_nonneg z
  have he0 : ∀ z, 0 ≤ D.energy k x z := fun z => ee ▸ F.e_nonneg z
  have hCf0 : 0 ≤ Cf := zero_le_one.trans F.one_le_C
  have hB0 : 0 ≤ B := by linarith only [hB2]
  have hp0 : 0 ≤ 2 * K + 2 * Cf := by positivity
  have h2KP : 2 * K ≤ 2 * K + 2 * Cf := by linarith only [hCf0]
  have h2CP : 2 * Cf ≤ 2 * K + 2 * Cf := by linarith only [hK0]
  have h2CB : 2 * Cf ≤ B := h2CP.trans hBp
  have hCB : Cf ≤ B := by linarith only [h2CB, hCf0]
  have hU0 : 0 ≤ √D.F.U := Real.sqrt_nonneg _
  have hsqrt : ∀ {a : ℝ}, a ≤ B → ∀ T : ℝ≥0∞,
      ENNReal.ofReal a * (ENNReal.ofReal √D.F.U * T) ≤ ENNReal.ofReal (B * √D.F.U) * T := by
    intro a ha T
    rw [← mul_assoc, ENNReal.ofReal_mul hB0]
    exact mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal ha) le_rfl) le_rfl
  have hcs : F.costSum (2 * K + 2 * Cf) ≤
      ENNReal.ofReal √D.F.U * ∑' z, 𝓜.indicator (D.nearCost ρ B x) z := by
    unfold Frame.costSum Frame.gamD
    rw [hh, hU, edz]
    exact tsum_indicator_near_le D h𝓜 hρ hp0 hBp x D.F.U (D.cost x) (D.cost x) hd0 fun _ => le_rfl
  refine ⟨hd0, ?_, ?_, ?_⟩
  · have h1 : ∀ z, ENNReal.ofReal (cost' z - B * D.cost x z) ≤
        ENNReal.ofReal (F.dz' z - 2 * F.dz z) := fun z => by
      rw [edz, edz']
      exact ENNReal.ofReal_le_ofReal
        (sub_le_sub_left (mul_le_mul_of_nonneg_right hB2 (hd0 z)) _)
    refine (ENNReal.tsum_le_tsum h1).trans ?_
    refine (F.tsum_excess_cost_le (by norm_num) hadj h2KP h2CP).trans ?_
    exact (mul_le_mul' le_rfl hcs).trans (hsqrt hBC _)
  · have h1 : ∀ z, ENNReal.ofReal (energy' z - B * D.energy k x z) ≤
        ENNReal.ofReal (F.e' z - 2 * F.e z) := fun z => by
      rw [ee, ee']
      exact ENNReal.ofReal_le_ofReal
        (sub_le_sub_left (mul_le_mul_of_nonneg_right hB2 (he0 z)) _)
    refine (ENNReal.tsum_le_tsum h1).trans ?_
    refine (F.tsum_excess_energy_le (by norm_num)).trans ?_
    have h2 : (∑' z, F.M.indicator
          (fun z => ENNReal.ofReal (F.h z ^ (2 * Cf) * F.gam z)) z) ≤
        ENNReal.ofReal √D.F.U * ∑' z, 𝓜.indicator (D.nearEnergy ρ B x) z := by
      unfold Frame.gam
      rw [ee, hh, hU]
      exact tsum_indicator_near_le D h𝓜 hρ (by linarith only [hCf0]) h2CB x D.F.U
        (D.energy k x) (D.energy ρ x) he0 hke
    exact (mul_le_mul' le_rfl h2).trans (hsqrt hBE _)
  · rw [← ev, ← ev']
    refine (F.sq_val_sub_le (by norm_num) hadj h2KP h2CP).trans ?_
    have h1 : (∑' z, ENNReal.ofReal (F.h z ^ Cf * F.e z)) ≤
        ∑' z, D.nearEnergy ρ B x z := by
      refine ENNReal.tsum_le_tsum fun z => ?_
      rw [ee, hh, ENNReal.ofReal_mul
        (Real.rpow_nonneg (zero_le_one.trans (one_le_maxH D ρF x z)) _)]
      refine mul_le_mul' (ofReal_maxH_rpow_le D hρ hCf0 hCB x z) ?_
      refine (ENNReal.ofReal_le_ofReal (hke z)).trans ?_
      exact Finset.single_le_sum (f := fun z' => ENNReal.ofReal (D.energy ρ x z'))
        (fun _ _ => zero_le) (Interp.self_mem_latticeBox ρ z)
    refine (mul_le_mul' (mul_le_mul' le_rfl h1) hcs).trans ?_
    set cV : ℝ := 8 * Cf ^ 2 + 2 * ((((2 * ρF + 1) ^ 4 : ℕ) : ℝ) * K ^ 2) * Cf with hcV'
    set E := ∑' z, D.nearEnergy ρ B x z
    set T := ∑' z, 𝓜.indicator (D.nearCost ρ B x) z
    calc ENNReal.ofReal cV * E * (ENNReal.ofReal √D.F.U * T)
        = ENNReal.ofReal cV * (ENNReal.ofReal √D.F.U * (E * T)) := by ring
      _ ≤ ENNReal.ofReal (B * √D.F.U) * (E * T) := hsqrt hBV _

end HDHC.ExtG

namespace HDHC

open ExtG in
theorem CutChange.proof : CutChange.Stmt := by
  intro q hq c k' hc r₀ k h2r₀ hkr
  obtain ⟨R₁t, ρ₁, B₁, hB₁, hT⟩ := CutTransfer.proof q hq c k' hc
  obtain ⟨R₁g, ρg, Bg, hBg, hG⟩ := ExtG.exists_gap_bound q hq c k'
  obtain ⟨CT, -, hS⟩ := ThinScales.proof q hq
  set c₀ : ℝ := max 1 q.s.c with hc₀
  set Cf : ℝ := max (max B₁ Bg) (max c c₀) with hCf
  set ρF : ℕ := max (max ρ₁ ρg) (max k' (max q.s.k 2)) with hρF
  have hc₀1 : 1 ≤ c₀ := le_max_left _ _
  have hsc : q.s.c ≤ c₀ := le_max_right _ _
  have hB₁C : B₁ ≤ Cf := (le_max_left _ _).trans (le_max_left _ _)
  have hBgC : Bg ≤ Cf := (le_max_right _ _).trans (le_max_left _ _)
  have hcC : c ≤ Cf := (le_max_left _ _).trans (le_max_right _ _)
  have hc₀C : c₀ ≤ Cf := (le_max_right _ _).trans (le_max_right _ _)
  have hCf0 : 0 ≤ Cf := zero_le_one.trans (hc₀1.trans hc₀C)
  have hρ₁F : ρ₁ ≤ ρF := (le_max_left _ _).trans (le_max_left _ _)
  have hρgF : ρg ≤ ρF := (le_max_right _ _).trans (le_max_left _ _)
  have hk'F : k' ≤ ρF := (le_max_left _ _).trans (le_max_right _ _)
  have hskF : q.s.k ≤ ρF :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h2F : 2 ≤ ρF := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨K, hK1, hK⟩ := ExtG.Frame.adjoint_identity (d := 4) (by norm_num) Cf ρF
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  set V : ℝ := (((2 * ρF + 1) ^ 4 : ℕ) : ℝ) with hV
  set p : ℝ := 2 * K + 2 * Cf with hp
  set cC : ℝ := 2 * (V * K ^ 2) + (2 * Cf * ExtG.Frame.shift 4 Cf ρF + 2 * Cf + 1) with hcC'
  set cE : ℝ := V * (32 * Cf ^ 2) + 6 * Cf with hcE'
  set cV : ℝ := 8 * Cf ^ 2 + 2 * (V * K ^ 2) * Cf with hcV'
  set B : ℝ := 2 + cC + cE + cV + p with hB
  have hV0 : 0 ≤ V := Nat.cast_nonneg _
  have hsh : 0 ≤ ExtG.Frame.shift 4 Cf ρF := by unfold ExtG.Frame.shift; positivity
  have hcC0 : 0 ≤ cC := by positivity
  have hcE0 : 0 ≤ cE := by positivity
  have hcV0 : 0 ≤ cV := by positivity
  have hp0 : 0 ≤ p := by positivity
  have hB2 : 2 ≤ B := by linarith only [hB, hcC0, hcE0, hcV0, hp0]
  have hBC : cC ≤ B := by linarith only [hB, hcE0, hcV0, hp0]
  have hBE : cE ≤ B := by linarith only [hB, hcC0, hcV0, hp0]
  have hBV : cV ≤ B := by linarith only [hB, hcC0, hcE0, hp0]
  have hBp : p ≤ B := by linarith only [hB, hcC0, hcE0, hcV0]
  refine ⟨max R₁t (max R₁g (k' + 3)), fun r₁ hr₁ =>
    ⟨B, r₁ + ρF + k, by linarith only [hB2], ?_⟩⟩
  intro n S _ _ D h C hC0 hC1 hcut 𝓜
  set ρ : ℕ := r₁ + ρF + k with hρ
  have hρFρ : ρF ≤ ρ := by omega
  have hr₁t : R₁t ≤ r₁ := (le_max_left _ _).trans hr₁
  have hr₁g : R₁g ≤ r₁ := (le_max_left _ _).trans ((le_max_right _ _).trans hr₁)
  have hr₁k : k' + 3 ≤ r₁ := (le_max_right _ _).trans ((le_max_right _ _).trans hr₁)
  have hR : Measurable C.restrict := measurable_pi_iff.2 fun z => measurable_pi_apply z.1
  obtain ⟨-, -, hcostm, henm⟩ := CutRegularity.proof q hq c k' hc n S D h C hcut
  obtain ⟨-, -, hcost0m, hen0m⟩ := SampleRegularity.proof q hq n S D h
  have key : ∀ᵐ x ∂D.V.law,
      (∀ z, 0 ≤ D.cost x z) ∧
      ∑' z, ENNReal.ofReal (C.cost (C.restrict x) z - B * D.cost x z) ≤
        ENNReal.ofReal (B * √D.F.U) * ∑' z, 𝓜.indicator (D.nearCost ρ B x) z ∧
      ∑' z, ENNReal.ofReal (C.energy k (C.restrict x) z - B * D.energy k x z) ≤
        ENNReal.ofReal (B * √D.F.U) * ∑' z, 𝓜.indicator (D.nearEnergy ρ B x) z ∧
      ENNReal.ofReal ((D.value x - C.value (C.restrict x)) ^ 2) ≤
        ENNReal.ofReal (B * √D.F.U) * ((∑' z, D.nearEnergy ρ B x z) *
          ∑' z, 𝓜.indicator (D.nearCost ρ B x) z) := by
    have hEs : D.env.IsEnvironment q.s D.K D.F.U :=
      CompactK12.isEnvironment_side h.level.massLevel D.side
    have henv : D.env.rateBound = D.κ₀ ∧ D.env.mass = D.m ∧ D.env.weight = D.V.weight := by
      unfold ThinData.env
      cases D.side <;> exact ⟨rfl, rfl, rfl⟩
    have hlaw : D.env.law = D.V.law := by
      unfold ThinData.env
      cases D.side <;> rfl
    have hgrow : ∀ᵐ x ∂D.V.law, ∃ M₀ : ℝ, 1 ≤ M₀ ∧
        ∀ z, D.V.weight (x z) ≤ M₀ * (1 + (latticeSize z : ℝ)) :=
      ExtE.Decay.ae_linear_growth (by norm_num) h.level.massLevel.environment
    have hcutae : ∀ᵐ x ∂D.V.law,
        IsNetworkField D.F.U c C.κ₁ (C.field (C.restrict x)) (C.weights (C.restrict x)) ∧
          IsSpeedMass c k' (C.field (C.restrict x)) (C.weights (C.restrict x))
            (C.mass (C.restrict x)) :=
      ae_of_ae_map (p := fun X => IsNetworkField D.F.U c C.κ₁ (C.field X) (C.weights X) ∧
        IsSpeedMass c k' (C.field X) (C.weights X) (C.mass X)) hR.aemeasurable
        (hcut.networkField.and hcut.isSpeedMass)
    have hnet := hEs.isNetworkField
    have hspeed := hEs.isSpeedMass
    rw [hlaw] at hnet hspeed
    have hTx := hT n S D h C (hC0 ▸ h2r₀) (hC1 ▸ hr₁t) hcut
    have hGx := hG n S D h C (hC1 ▸ hr₁g) hcut
    obtain ⟨-, -, -, -, -, -, -, -, -, hdat, -⟩ := hS n S D h
    filter_upwards [hgrow, hnet, hspeed, hcutae, hTx, hGx, hcut.mass_eq] with
      x hx hn hs hc' x5 x6 x7
    obtain ⟨M₀, hM₀, hH⟩ := hx
    have ht : 1 ≤ D.t :=
      (Real.one_le_rpow hn.one_le_U (by norm_num [Exterior.alp])).trans h.le_time
    have hweq : D.env.weights x = fun z => D.V.weight (x z) := by
      funext z
      rw [WalkEnv.weights, henv.2.2]
    rw [henv.1, hweq] at hn
    rw [henv.2.1, hweq] at hs
    have hn' : IsNetworkField D.F.U c₀ D.κ₀ (D.env.field x) (fun z => D.V.weight (x z)) :=
      W8.isNetworkField_mono hn hsc (zero_le_one.trans hc₀1)
    have hs' : IsSpeedMass c₀ q.s.k (D.env.field x) (fun z => D.V.weight (x z)) (D.m x) :=
      W8.isSpeedMass_mono hs hsc (zero_le_one.trans hc₀1) hn.one_le_H
    have hHC : ∀ z, C.weights (C.restrict x) z ≤ M₀ * (1 + (latticeSize z : ℝ)) := by
      intro z
      unfold ThinCut.weights
      split_ifs
      · exact one_le_mul_of_one_le_of_one_le hM₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
      · exact hH z
    obtain ⟨Z₁, hZ₁⟩ := CompactK12.exists_finset_sampleWeight h.kernel.support (D.l • D.W.A) D.x₀
    obtain ⟨Z₂, hZ₂⟩ := ExtE.Decay.exists_datum_support D
    have hac : ∀ z ∉ (Z₁ : Set (Fin 4 → ℤ)), D.slopes z = 0 ∧ D.loads z = 0 := fun z hz => by
      have := hZ₁ z fun h => hz (Finset.mem_coe.2 h)
      simp [ThinData.slopes, ThinData.loads, this]
    have hfin : D.datum.support.Finite := by
      refine (Z₂.finite_toSet.prod (Set.finite_univ (α := FacePlace 4 n))).subset fun y hy => ?_
      exact ⟨Finset.mem_coe.2 (by_contra fun h => hy (hZ₂ y h)), Set.mem_univ _⟩
    -- the sets
    set O := latticeNbhd k' (D.gaps C.lam C.r₀) with hO
    set M := latticeNbhd (r₁ + ρ₁) (D.gaps C.lam C.r₀) with hM
    have hnb : ∀ {a b : ℕ}, a ≤ b → latticeNbhd a (D.gaps C.lam C.r₀) ⊆
        latticeNbhd b (D.gaps C.lam C.r₀) := fun {a b} hab z ⟨w, hw, hzw⟩ =>
      ⟨w, hw, fun i => (hzw i).trans (by exact_mod_cast hab)⟩
    have hM𝓜 : M ⊆ 𝓜 := hnb (by omega)
    have hoff : ∀ z ∉ M, z ∉ O ∧ z ∉ latticeNbhd 1 O ∧
        C.field (C.restrict x) z = D.env.field x z := by
      intro z hz
      refine ⟨fun h => hz (hnb (by omega) h), fun ⟨w, ⟨v, hv, hwv⟩, hzw⟩ => hz ?_, ?_⟩
      · refine hnb (show k' + 1 ≤ r₁ + ρ₁ by omega) ⟨v, hv, fun i => ?_⟩
        have h1 := abs_le.1 (hzw i)
        have h2 := abs_le.1 (hwv i)
        rw [abs_le]
        push_cast at h1 h2 ⊢
        constructor <;> omega
      · have h' : z ∉ latticeNbhd C.r₁ (D.gaps C.lam C.r₀) := fun h =>
          hz (hnb (by omega) h)
        have h0 : z ∉ D.gaps C.lam C.r₀ := fun h => h' ⟨z, h, fun i => by simp⟩
        rw [ThinCut.field, dite_eq_right h0, ite_eq_right h', ThinCut.restrict, WalkEnv.field]
    have hhC : ∀ {B₀ h : ℝ}, 0 ≤ B₀ → B₀ ≤ Cf → 1 ≤ h → B₀ * h ^ B₀ ≤ Cf * h ^ Cf :=
      fun {B₀ h} h0 hle h1 => mul_le_mul hle (Real.rpow_le_rpow_of_exponent_le h1 hle)
        (Real.rpow_nonneg (zero_le_one.trans h1) _) hCf0
    have hA0 : ∀ z v, 0 ≤ cellE (D.env.field x) z (v : Contact 4 n → ℝ) := fun z v =>
      (hn.regular z).isNetwork.energy_nonneg _
    have hA'0 : ∀ z v, 0 ≤ cellE (C.field (C.restrict x)) z (v : Contact 4 n → ℝ) := fun z v =>
      (hc'.1.regular z).isNetwork.energy_nonneg _
    have hm0 : ∀ y, 0 ≤ D.m x y := fun y => (contactArea_pos 4 n).le.trans (hs.area_le y)
    have hm'0 : ∀ y, 0 ≤ C.mass (C.restrict x) y := fun y =>
      (contactArea_pos 4 n).le.trans (hc'.2.area_le y)
    have hbox : ∀ {a : ℕ}, a ≤ ρF → ∀ (f : (Fin 4 → ℤ) → ℝ), (∀ z, 0 ≤ f z) → ∀ z,
        ∑ z' ∈ latticeBox a z, f z' ≤ ∑ z' ∈ latticeBox ρF z, f z' := fun ha f hf z =>
      Finset.sum_le_sum_of_subset_of_nonneg (Interp.latticeBox_mono ha z) fun z' _ _ => hf z'
    let F : ExtG.Frame 4 n Cf ρF :=
      { U := D.F.U
        t := D.t
        ht := ht
        c₁ := c₀
        c₂ := c
        hc₁ := hc₀1
        hc₁C := hc₀C
        hc₂ := hc
        hc₂C := hcC
        κ₁ := D.κ₀
        κ₂ := C.κ₁
        k₁ := q.s.k
        k₂ := k'
        hk₁ := hskF
        hk₂ := hk'F
        h2ρ := h2F
        A := D.env.field x
        A' := C.field (C.restrict x)
        H := fun z => D.V.weight (x z)
        H' := C.weights (C.restrict x)
        h := maxH D ρF x
        m := D.m x
        m' := C.mass (C.restrict x)
        net := hn'
        speed := hs'
        net' := hc'.1
        speed' := hc'.2
        one_le_h := one_le_maxH D ρF x
        H_le := fun z z' hz' => weight_le_maxH D x hz'
        H'_le := fun z z' hz' => by
          unfold ThinCut.weights
          split_ifs
          · exact one_le_maxH D ρF x z
          · exact weight_le_maxH D x hz'
        grow := faceSum_growth hs' (zero_le_one.trans hc₀1) hM₀ hH
        grow' := faceSum_growth hc'.2 (zero_le_one.trans hc) hM₀ hHC
        O := O
        M := M
        m_eq := fun z hz s => x7 z (fun z' hz' hg => hz ⟨z', hg, fun i => by
          have := Interp.mem_latticeBox.1 hz' i
          rw [abs_le]
          constructor <;> omega⟩) s
        off_M := hoff
        f₀ := D.datum
        hf₀ := hfin
        s := D.datumSize k
        s_nonneg := datumSize_nonneg D hdat k rfl
        abs_f₀ := fun z s => by
          unfold ThinData.datumSize
          split_ifs with h1
          · exact hdat _
          · rw [show D.datum (z, s) = 0 from by_contra fun h0 =>
              h1 ⟨(z, s), Interp.self_mem_latticeBox k z, h0⟩, abs_zero]
        a := D.slopes
        c := D.loads
        Bs := (Z₁ : Set (Fin 4 → ℤ))
        hBs := Z₁.finite_toSet
        ac_zero := hac
        cut := fun y b z => by
          obtain ⟨t1, t2, t3, t4, t5, t6⟩ := x5 y b z (maxH D ρF x z)
            fun z' hz' => weight_le_maxH D x (Interp.latticeBox_mono hρ₁F z hz')
          have h1 := one_le_maxH D ρF x z
          have hh := hhC (zero_le_one.trans hB₁) hB₁C h1
          have hh0 : 0 ≤ Cf * maxH D ρF x z ^ Cf :=
            mul_nonneg hCf0 (Real.rpow_nonneg (zero_le_one.trans h1) _)
          have e1 := hbox hρ₁F _ (fun z => hA0 z y) z
          have e2 := hbox hρ₁F _ (fun z => hA'0 z b) z
          have e3 := hbox hρ₁F _ (fun z => Change.faceSum_mul_sq_nonneg hm0 y z) z
          have e4 := hbox hρ₁F _ (fun z => Change.faceSum_mul_sq_nonneg hm'0 b z) z
          have s1 := Finset.sum_nonneg fun z' (_ : z' ∈ latticeBox ρF z) => hA0 z' y
          have s3 := Finset.sum_nonneg fun z' (_ : z' ∈ latticeBox ρF z) =>
            Change.faceSum_mul_sq_nonneg hm0 y z'
          have r1 := Real.sqrt_le_sqrt (mul_le_mul e1 e2
            (Finset.sum_nonneg fun z' _ => hA'0 z' b) s1)
          have r2 := Real.sqrt_le_sqrt (mul_le_mul e3 e4
            (Finset.sum_nonneg fun z' _ => Change.faceSum_mul_sq_nonneg hm'0 b z') s3)
          have hU4 : 0 ≤ D.F.U ^ (1 / 4 : ℝ) := Real.rpow_nonneg (zero_le_one.trans hn.one_le_U) _
          have p1 := mul_le_mul (mul_le_mul_of_nonneg_right hh hU4) r1 (Real.sqrt_nonneg _)
            (mul_nonneg hh0 hU4)
          refine ⟨t1.trans p1, t2.trans p1, ?_, t4.trans (mul_le_mul hh r2 (Real.sqrt_nonneg _) hh0),
            ?_, fun hz => t6 (hC1.symm ▸ hz)⟩
          · exact t3.trans (mul_le_mul (mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg _)) e1
              (Finset.sum_nonneg fun z' _ => hA0 z' y) (mul_nonneg hh0 (Real.sqrt_nonneg _)))
          · exact t5.trans (mul_le_mul hh e3
              (Finset.sum_nonneg fun z' _ => Change.faceSum_mul_sq_nonneg hm0 y z') hh0)
        gap := fun b z => by
          have h1 := one_le_maxH D ρF x z
          refine (x6 b z (maxH D ρF x z) fun z' hz' =>
            weight_le_maxH D x (Interp.latticeBox_mono hρgF z hz')).trans ?_
          have hU4 : 0 ≤ D.F.U ^ (1 / 4 : ℝ) := Real.rpow_nonneg (zero_le_one.trans hn.one_le_U) _
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right (hhC (zero_le_one.trans hBg) hBgC h1) hU4)
            (Real.sqrt_le_sqrt (hbox hρgF _ (fun z => hA'0 z b) z)) (Real.sqrt_nonneg _)
            (mul_nonneg (mul_nonneg hCf0 (Real.rpow_nonneg (zero_le_one.trans h1) _)) hU4) }
    have hvolt : D.volt x =
        (fieldWalk D.κ₀ (D.env.field x) (D.m x) D.t).resolvent D.datum := by
      rw [ThinData.volt, WalkEnv.walk, henv.1, henv.2.1]
    have eu : F.u = D.volt x := hvolt.symm
    have edz : F.dz = D.cost x := rfl
    have edz' : F.dz' = C.cost (C.restrict x) := rfl
    have ee : F.e = D.energy k x := by
      funext z
      rw [ExtG.Frame.e, eu]
      rfl
    have ee' : F.e' = C.energy k (C.restrict x) := rfl
    have ev : F.val = D.value x := by
      rw [ExtG.Frame.val, eu]
      rfl
    have ev' : F.val' = C.value (C.restrict x) := rfl
    exact sample_bounds D F x hM𝓜 hρFρ hK0 (hK n F) rfl rfl hB2 hBp hBC hBE hBV edz edz' ee ee' ev
      ev' fun z => by
        have h1 := datumSize_mono D hdat (show k ≤ ρ by omega) z
        have h2 := pow_le_pow_left₀ (datumSize_nonneg D hdat k rfl z) h1 2
        unfold ThinData.energy datumEnergy
        gcongr
  have hsplit : ∀ a b : ℝ, ENNReal.ofReal a ≤ ENNReal.ofReal b + ENNReal.ofReal (a - b) :=
    fun a b => (ENNReal.ofReal_le_ofReal (by linarith only)).trans ENNReal.ofReal_add_le
  refine ⟨⟨fun z x => ENNReal.ofReal (C.cost (C.restrict x) z - B * D.cost x z), fun z => ?_,
    ae_of_all _ fun x z => hsplit _ _, key.mono fun x hx => hx.2.1⟩,
    ⟨fun z x => ENNReal.ofReal (C.energy k (C.restrict x) z - B * D.energy k x z), fun z => ?_,
    ae_of_all _ fun x z => hsplit _ _, key.mono fun x hx => hx.2.2.1⟩,
    key.mono fun x hx => hx.2.2.2⟩
  · exact (((hcostm z).comp hR).sub ((hcost0m z).const_mul B)).ennreal_ofReal
  · exact (((henm k z).comp hR).sub ((hen0m k z).const_mul B)).ennreal_ofReal

end HDHC
