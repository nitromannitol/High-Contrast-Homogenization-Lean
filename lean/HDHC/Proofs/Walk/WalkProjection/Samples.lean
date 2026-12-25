module

public import HDHC.Defs.Walk.Variance
public import HDHC.Defs.Network.CellFacts
public import HDHC.Proofs.Walk.WalkMeasurable

/-!
# Samplewise facts about environments

General facts used by the statements of Section 6: monotonicity of the structure constants, supports
of the gluing sum, and measurability of the walk, the massive voltage, the adjoint solution, the
costs and the observations. -/

public section

open MeasureTheory Matrix
open scoped ENNReal NNReal

namespace HDHC.W8

variable {d n : ℕ}

/-! ## Monotonicity of the constants -/

theorem mul_rpow_le_mul_rpow {c c' h : ℝ} (hc : c ≤ c') (hc' : 0 ≤ c') (hh : 1 ≤ h) :
    c * h ^ c ≤ c' * h ^ c' := by
  have h0 : (0 : ℝ) ≤ h := by linarith
  rcases le_total 0 c with h1 | h1
  · exact mul_le_mul hc (Real.rpow_le_rpow_of_exponent_le hh hc) (Real.rpow_nonneg h0 _) hc'
  · exact (mul_nonpos_of_nonpos_of_nonneg h1 (Real.rpow_nonneg h0 _)).trans
      (mul_nonneg hc' (Real.rpow_nonneg h0 _))

theorem isNetworkField_mono {U c c' κ₀ : ℝ} {A : (Fin d → ℤ) → CellMap d n}
    {H : (Fin d → ℤ) → ℝ} (h : IsNetworkField U c κ₀ A H) (hc : c ≤ c') (hc' : 0 ≤ c') :
    IsNetworkField U c' κ₀ A H where
  one_le_U := h.one_le_U
  one_le_H := h.one_le_H
  regular z := ⟨(h.regular z).isNetwork, (h.regular z).isIrreducible,
    (h.regular z).bounds.mono (h.regular z).isNetwork (by linarith [h.one_le_U]) hc
      (mul_rpow_le_mul_rpow hc hc' (h.one_le_H z))⟩
  rate_le := h.rate_le

theorem mem_latticeBox {k : ℕ} {z z' : Fin d → ℤ} :
    z' ∈ latticeBox k z ↔ ∀ i, |z' i - z i| ≤ k := by
  simp only [latticeBox, Finset.mem_Icc, Pi.le_def, abs_le]
  constructor
  · rintro ⟨h1, h2⟩ i
    have := h1 i
    have := h2 i
    constructor <;> omega
  · intro h
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> · have := h i; omega

theorem self_mem_latticeBox (k : ℕ) (z : Fin d → ℤ) : z ∈ latticeBox k z :=
  mem_latticeBox.2 fun i => by simp

theorem card_latticeBox (k : ℕ) (z : Fin d → ℤ) : (latticeBox k z).card = (2 * k + 1) ^ d := by
  rw [latticeBox, Pi.card_Icc]
  have : ∀ i : Fin d, (Finset.Icc (z i - k) (z i + k)).card = 2 * k + 1 := fun i => by
    rw [Int.card_Icc]
    omega
  simp [this]

theorem isSpeedMass_mono {c c' : ℝ} {k : ℕ} {A : (Fin d → ℤ) → CellMap d n}
    {H : (Fin d → ℤ) → ℝ} {m : Contact d n → ℝ} (h : IsSpeedMass c k A H m) (hc : c ≤ c')
    (hc' : 0 ≤ c') (hH : ∀ z, 1 ≤ H z) : IsSpeedMass c' k A H m where
  area_le := h.area_le
  mass_le z h' hw := (h.mass_le z h' hw).trans
    (mul_rpow_le_mul_rpow hc hc' ((hH z).trans (hw z (self_mem_latticeBox k z))))
  plates := h.plates
  plates_transpose := h.plates_transpose

/-! ## The gluing sum -/

theorem mem_contactCells_of_glue {z : Fin d → ℤ} {a : Terminal d n} {y : Contact d n}
    (h : glue z a = y) : z ∈ contactCells y := by
  subst h
  unfold glue contactCells
  by_cases hp : a.positive <;> simp [hp]

theorem glueSum_eq (f : (Fin d → ℤ) → Terminal d n → ℝ) (y : Contact d n) :
    glueSum f y = ∑ z ∈ contactCells y, ∑ a, if glue z a = y then f z a else 0 := by
  unfold glueSum
  refine tsum_eq_sum fun z hz => Finset.sum_eq_zero fun a _ => ?_
  exact ite_eq_right fun h => hz (mem_contactCells_of_glue h)

/-! ## Measurability -/

variable {S : Type} [MeasurableSpace S] (E : WalkEnv d n S)

/-- The measurability data of an environment; it holds for an environment and its transpose. -/
structure IsMeasurableEnv : Prop where
  map : ∀ a b, Measurable fun y => E.map y a b
  weight : Measurable E.weight
  mass : ∀ y, Measurable fun x => E.mass x y

variable {E}

theorem isMeasurableEnv {s : WalkConst} {K U : ℝ} (hE : E.IsEnvironment s K U) :
    IsMeasurableEnv E := ⟨hE.measurable_map, hE.measurable_weight, hE.measurable_mass⟩

theorem IsMeasurableEnv.field (hE : IsMeasurableEnv E) (z : Fin d → ℤ) (a b : Terminal d n) :
    Measurable fun x : Sample d S => E.field x z a b :=
  (hE.map a b).comp (measurable_pi_apply z)

theorem IsMeasurableEnv.weights (hE : IsMeasurableEnv E) (z : Fin d → ℤ) :
    Measurable fun x : Sample d S => E.weights x z :=
  hE.weight.comp (measurable_pi_apply z)

theorem IsMeasurableEnv.cellVolt_mulVec (hE : IsMeasurableEnv E) {v : Sample d S → Contact d n → ℝ}
    (hv : ∀ y, Measurable fun x => v x y) (z : Fin d → ℤ) (a : Terminal d n) :
    Measurable fun x => (E.field x z *ᵥ cellVolt (v x) z) a := by
  simp only [mulVec, dotProduct, cellVolt]
  exact Finset.measurable_sum _ fun b _ => (hE.field z a b).mul (hv _)

theorem IsMeasurableEnv.cellE (hE : IsMeasurableEnv E) {v : Sample d S → Contact d n → ℝ}
    (hv : ∀ y, Measurable fun x => v x y) (z : Fin d → ℤ) :
    Measurable fun x => cellE (E.field x) z (v x) := by
  simp only [HDHC.cellE, energy, pairing_eq_dotProduct, dotProduct]
  exact Finset.measurable_sum _ fun a _ => (hv _).mul (hE.cellVolt_mulVec hv z a)

theorem IsMeasurableEnv.rate (hE : IsMeasurableEnv E) (t : ℝ) (c : Fin d → ℤ)
    (y y' : Contact d n) : Measurable fun x => (E.walk t x).net.rate c y y' := by
  classical
  change Measurable fun x => ∑ a, ∑ b, if glue c a = y ∧ glue c b = y' ∧ a ≠ b
    then (-E.field x c a b).toNNReal else 0
  refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => ?_
  by_cases h : glue c a = y ∧ glue c b = y' ∧ a ≠ b
  · have h' : Measurable fun x : Sample d S => (-1 * E.field x c a b).toNNReal :=
      ((hE.field c a b).const_mul (-1)).real_toNNReal
    simpa only [h, ne_eq, not_false_eq_true, and_self, ite_true, neg_one_mul] using h'
  · simp only [h, ite_false, measurable_const]

theorem IsMeasurableEnv.rate_transpose (hE : IsMeasurableEnv E) (t : ℝ) (c : Fin d → ℤ)
    (y y' : Contact d n) : Measurable fun x =>
      (fieldWalk E.rateBound (fun z => (E.field x z)ᵀ) (E.mass x) t).net.rate c y y' := by
  classical
  change Measurable fun x => ∑ a, ∑ b, if glue c a = y ∧ glue c b = y' ∧ a ≠ b
    then (-E.field x c b a).toNNReal else 0
  refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => ?_
  by_cases h : glue c a = y ∧ glue c b = y' ∧ a ≠ b
  · have h' : Measurable fun x : Sample d S => (-1 * E.field x c b a).toNNReal :=
      ((hE.field c b a).const_mul (-1)).real_toNNReal
    simpa only [h, ne_eq, not_false_eq_true, and_self, ite_true, neg_one_mul] using h'
  · simp only [h, ite_false, measurable_const]

theorem IsMeasurableEnv.volt (hE : IsMeasurableEnv E) (p : Vec d) (t : ℝ) (y : Contact d n) :
    Measurable fun x => E.volt p t x y :=
  (WalkMeasurable.proof (Fin d → ℤ) (Contact d n) (Sample d S) (fun x => E.walk t x)
    (hE.rate t) hE.mass measurable_const measurable_const).2.2.2 y _ fun _ => measurable_const

theorem IsMeasurableEnv.corr (hE : IsMeasurableEnv E) (p : Vec d) (t : ℝ) (y : Contact d n) :
    Measurable fun x => E.corr p t x y :=
  (hE.volt p t y).sub_const _

theorem IsMeasurableEnv.localEnergy (hE : IsMeasurableEnv E) (p : Vec d) (t : ℝ)
    (z : Fin d → ℤ) :
    Measurable fun x => localEnergy E.rateBound t (E.field x) (E.mass x) p z := by
  refine (hE.cellE (v := fun x => E.volt p t x) (hE.volt p t) z).add (Measurable.const_mul ?_ _)
  exact Finset.measurable_sum _ fun s _ => (hE.mass _).mul ((hE.corr p t _).pow_const 2)

theorem IsMeasurableEnv.source (hE : IsMeasurableEnv E) (U : ℝ) (o : Observation d)
    (y : Contact d n) : Measurable fun x => o.source U (E.field x) (E.mass x) y := by
  cases o with
  | mass r => exact (hE.mass y).mul_const _
  | flux a c =>
    simp only [Observation.source, glueSum_eq]
    refine Finset.measurable_sum _ fun z _ => Finset.measurable_sum _ fun b _ => ?_
    refine Measurable.ite (.const _) ?_ measurable_const
    simp only [Pi.add_apply, mulVec, dotProduct, transpose_apply]
    exact (Finset.measurable_sum _ fun b' _ => (hE.field z b' b).mul_const _).add_const _

theorem IsMeasurableEnv.adjoint (hE : IsMeasurableEnv E) (U t : ℝ) (o : Observation d)
    (y : Contact d n) : Measurable fun x => E.adjoint U t o x y := by
  refine Measurable.const_mul ?_ t
  exact (WalkMeasurable.proof (Fin d → ℤ) (Contact d n) (Sample d S)
    (fun x => fieldWalk E.rateBound (fun z => (E.field x z)ᵀ) (E.mass x) t)
    (hE.rate_transpose t) hE.mass measurable_const measurable_const).2.2.2 y
    (fun x l => o.source U (E.field x) (E.mass x) (WalkPath.endpoint y l) /
      E.mass x (WalkPath.endpoint y l))
    fun _ => (hE.source U o _).div (hE.mass _)

theorem IsMeasurableEnv.cost (hE : IsMeasurableEnv E) (U t : ℝ) (o : Observation d)
    (z : Fin d → ℤ) :
    Measurable fun x => o.cost E.rateBound U t (E.field x) (E.mass x) z := by
  refine (Measurable.add ?_ (Measurable.const_mul ?_ _)).add_const _
  · have h : ∀ y, Measurable fun x => E.adjoint U t o x y := hE.adjoint U t o
    simp only [energy, pairing_eq_dotProduct, dotProduct, mulVec, Pi.sub_apply, cellVolt]
    exact Finset.measurable_sum _ fun a _ => ((h _).sub_const _).mul
      (Finset.measurable_sum _ fun b _ => (hE.field z a b).mul ((h _).sub_const _))
  · exact Finset.measurable_sum _ fun s _ => (hE.mass _).mul ((hE.adjoint U t o _).pow_const 2)

theorem IsMeasurableEnv.totalCost (hE : IsMeasurableEnv E) (U t : ℝ) (o : Observation d) :
    Measurable (E.totalCost U t o) :=
  Measurable.tsum fun z => (hE.cost U t o z).ennreal_ofReal

/-- The observation as a finite sum over a box that contains the data. -/
theorem observe_eq_sum {U : ℝ} {p : Vec d} {t : ℝ} {o : Observation d} {B : Finset (Fin d → ℤ)}
    (ho : o.SupportedIn B) (x : Sample d S) :
    E.observe U p t o x = match o with
      | .mass r => ∑ z ∈ B, r z * faceSum z fun y => E.mass x y * E.corr p t x y
      | .flux a c => ∑ z ∈ B,
          ((E.field x z *ᵥ cellVolt (E.volt p t x) z) ⬝ᵥ cellFlatVolt (a z) +
            (√U)⁻¹ * (flatCurrent (c z) ⬝ᵥ cellVolt (E.volt p t x) z)) := by
  cases o with
  | mass r =>
    refine tsum_eq_sum fun z hz => ?_
    rw [ho z (by simpa using hz), zero_mul]
  | flux a c =>
    refine tsum_eq_sum fun z hz => ?_
    obtain ⟨h1, h2⟩ := ho z (by simpa using hz)
    have h3 : cellFlatVolt (n := n) (0 : Vec d) = 0 := by
      funext b; simp [cellFlatVolt, vecDot]
    have h4 : flatCurrent (n := n) (0 : Vec d) = 0 := by
      funext b; simp [flatCurrent, vecDot]
    rw [h1, h2, h3, h4, dotProduct_zero, zero_dotProduct, mul_zero, add_zero]

theorem IsMeasurableEnv.observe (hE : IsMeasurableEnv E) (U : ℝ) (p : Vec d) (t : ℝ)
    {o : Observation d} {B : Finset (Fin d → ℤ)} (ho : o.SupportedIn B) :
    Measurable (E.observe U p t o) := by
  have h := fun x => observe_eq_sum (E := E) (U := U) (p := p) (t := t) ho x
  rw [show E.observe U p t o = _ from funext h]
  cases o with
  | mass r =>
    exact Finset.measurable_sum _ fun z _ => Measurable.const_mul
      (Finset.measurable_sum _ fun s _ => (hE.mass _).mul (hE.corr p t _)) _
  | flux a c =>
    refine Finset.measurable_sum _ fun z _ => Measurable.add ?_ (Measurable.const_mul ?_ _)
    · simp only [dotProduct]
      exact Finset.measurable_sum _ fun b _ =>
        (hE.cellVolt_mulVec (hE.volt p t) z b).mul_const _
    · simp only [dotProduct]
      exact Finset.measurable_sum _ fun b _ => (hE.volt p t _).const_mul _

end HDHC.W8
