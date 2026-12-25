module

public import HDHC.Defs.RandomScale
public import HDHC.Proofs.Closing.High
public import HDHC.Proofs.Closing.Three
import HDHC.Bridge.Descendants
import HDHC.Defs.SanityField
import HDHC.Proofs.Foundation.CellWeightLocal.Weights
import HDHC.Proofs.Foundation.ResponseMeasurable

/-!
# The upper bounds for a scale `𝓢` with randomness of its own

Let `T` be the supremum of the `3^m` at which the bound in (P3) fails for the field, and `0` if
there is none. Almost surely `T ≤ 𝓢`, and `T` is a measurable function of the field. The law of the
field satisfies (P1)-(P3) with the scale `2 T`, the function `Ψ(·/2)` and the constant `2K`. So the
upper bounds hold with `2 max(C₀, 0)` in place of `C₀`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace HDHC.RandomScale

variable {d : ℕ}

/-- The fields for which the bound in (P3) fails at `3^m`. -/
private def failure (E₀ : BlockMat d) (γ : ℝ) (m : ℤ) : Set (CoeffSpace d) :=
  {a | ¬ ∀ Q : Cube d, IsTriadicDescendant (centeredCube d ((3 : ℝ) ^ m)) Q →
    BlockMatLoewnerLE (responseMatrix Q.toSet a.field)
      (blockScale (((3 : ℝ) ^ m / Q.side) ^ γ) E₀)}

/-- Twice the supremum of the `3^m` at which the bound in (P3) fails. -/
private noncomputable def failureScale (E₀ : BlockMat d) (γ : ℝ) (a : CoeffSpace d) : ℝ≥0∞ :=
  ⨆ m : ℤ, (failure E₀ γ m).indicator (fun _ => ENNReal.ofReal (2 * (3 : ℝ) ^ m)) a

private theorem measurableSet_loewner (B : BlockMat d) :
    MeasurableSet {M : BlockCoord d → BlockCoord d → ℝ | BlockMatLoewnerLE (blockMatOf M) B} := by
  have h : {M : BlockCoord d → BlockCoord d → ℝ | BlockMatLoewnerLE (blockMatOf M) B} =
      ⋂ b : BlockVec d, {M | blockForm (blockMatOf M) b ≤ blockForm B b} := by
    ext M
    simp [BlockMatLoewnerLE]
  rw [h]
  refine (isClosed_iInter fun b => isClosed_le ?_ continuous_const).measurableSet
  simp only [blockForm, blockVecDot, blockMatVecMul, blockMatOf, vecDot, matVecMul, Pi.add_apply]
  fun_prop

private theorem blockMatOf_entry (A : BlockMat d) : blockMatOf (blockMatEntry A) = A := by
  ext <;> rfl

private theorem measurableSet_failure [NeZero d] (E₀ : BlockMat d) (γ : ℝ) (m : ℤ) :
    MeasurableSet (failure E₀ γ m) := by
  have h : failure E₀ γ m = (⋂ Q ∈ {Q | IsTriadicDescendant (centeredCube d ((3 : ℝ) ^ m)) Q},
      {a : CoeffSpace d | BlockMatLoewnerLE (responseMatrix Q.toSet a.field)
        (blockScale (((3 : ℝ) ^ m / Q.side) ^ γ) E₀)})ᶜ := by
    ext a
    simp [failure]
  rw [h]
  refine (MeasurableSet.biInter (F2.countable_descendants _) fun Q hQ => ?_).compl
  have hside : 0 < Q.side := IsTriadicDescendant.side_pos hQ (by simp only [centeredCube]; positivity)
  have hm : Measurable fun a : CoeffSpace d => blockMatEntry (responseMatrix Q.toSet a.field) :=
    Measurable.of_eval fun α => Measurable.of_eval fun β =>
      (ResponseMeasurable.proof d Q hside α β).mono (coeffSigma_le _) le_rfl
  have := hm (measurableSet_loewner (blockScale (((3 : ℝ) ^ m / Q.side) ^ γ) E₀))
  simpa only [Set.preimage_ofPred_eq, blockMatOf_entry] using this

private theorem measurable_failureScale [NeZero d] (E₀ : BlockMat d) (γ : ℝ) :
    Measurable (failureScale E₀ γ) :=
  Measurable.iSup fun m => measurable_const.indicator (measurableSet_failure E₀ γ m)

/-- If the bound holds at every `3^m ≥ s`, the failure scale is at most `2 s`. -/
private theorem failureScale_le {E₀ : BlockMat d} {γ s : ℝ} {a : CoeffSpace d}
    (h : ∀ m : ℤ, s ≤ (3 : ℝ) ^ m → a ∉ failure E₀ γ m) :
    failureScale E₀ γ a ≤ ENNReal.ofReal (2 * s) := by
  refine iSup_le fun m => ?_
  by_cases ha : a ∈ failure E₀ γ m
  · rw [Set.indicator_of_mem ha]
    have : (3 : ℝ) ^ m < s := not_le.1 fun hs => h m hs ha
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [Set.indicator_of_notMem ha]
    exact zero_le

/-- Above a finite failure scale the bound holds. -/
private theorem notMem_failure {E₀ : BlockMat d} {γ : ℝ} {a : CoeffSpace d}
    (hfin : failureScale E₀ γ a ≠ ∞) {m : ℤ} (hm : (failureScale E₀ γ a).toReal ≤ (3 : ℝ) ^ m) :
    a ∉ failure E₀ γ m := by
  intro ha
  have h1 : ENNReal.ofReal (2 * (3 : ℝ) ^ m) ≤ failureScale E₀ γ a := by
    have := le_iSup (fun m : ℤ =>
      (failure E₀ γ m).indicator (fun _ => ENNReal.ofReal (2 * (3 : ℝ) ^ m)) a) m
    rwa [Set.indicator_of_mem ha] at this
  have h2 := (ENNReal.ofReal_le_iff_le_toReal hfin).1 h1
  have h3 : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  linarith

/-- The law of the field satisfies (P1)-(P3) with a scale that is a function of the field, with
`Ψ(·/2)` and `2K`. -/
theorem satisfiesP123 [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {field : Ω → CoeffSpace d} {E₀ : BlockMat d} {γ K : ℝ} {Ψ : ℝ → ℝ} {S : Ω → ℝ}
    (h : RandomScaleP123 ℙ field E₀ γ K Ψ S) :
    ∃ S' : CoeffSpace d → ℝ, SatisfiesP123 (ℙ.map field) E₀ γ (2 * K) (fun t => Ψ (t / 2)) S' := by
  have := h.isProbabilityMeasure
  have hK := h.one_lt_K
  have hle : ∀ᵐ ω ∂ℙ, failureScale E₀ γ (field ω) ≤ ENNReal.ofReal (2 * S ω) := by
    filter_upwards [h.bound] with ω hω
    exact failureScale_le fun m hm => not_not_intro (hω m hm)
  have hmeas := measurable_failureScale E₀ γ (d := d)
  refine ⟨fun a => (failureScale E₀ γ a).toReal,
    (Measure.isProbabilityMeasure_map_iff h.measurable_field.aemeasurable).2 this, h.stationary, h.unitRange,
    h.E₀_isSymm, h.E₀_posDef, h.γ_nonneg, h.γ_lt_one, by linarith, ⟨?_, ?_, ?_⟩,
    hmeas.ennreal_toReal, fun _ => ENNReal.toReal_nonneg, fun t ht => ?_, ?_⟩
  · intro s hs t ht hst
    have hs' : (0 : ℝ) ≤ s := hs
    have ht' : (0 : ℝ) ≤ t := ht
    exact h.isGauge.monotone (Set.mem_Ici.2 (by linarith)) (Set.mem_Ici.2 (by linarith))
      (by linarith)
  · exact fun t ht => h.isGauge.one_le _ (by linarith)
  · intro t ht
    have h1 : Ψ (t / 2) ≤ Ψ t := h.isGauge.monotone (Set.mem_Ici.2 (by linarith))
      (Set.mem_Ici.2 (by linarith)) (by linarith)
    calc t * Ψ (t / 2) ≤ t * Ψ t := by gcongr
      _ ≤ Ψ (K * t) := h.isGauge.growth t ht
      _ = Ψ (2 * K * t / 2) := by ring_nf
  · have hset : MeasurableSet {a : CoeffSpace d | t < (failureScale E₀ γ a).toReal} :=
      measurableSet_lt measurable_const hmeas.ennreal_toReal
    rw [map_measureReal_apply h.measurable_field hset]
    refine le_trans ?_ (h.tail (t / 2) (by linarith))
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hle] with ω hω hlt
    have hlt' : t < (failureScale E₀ γ (field ω)).toReal := hlt
    have := ENNReal.toReal_le_of_le_ofReal (by linarith [h.S_nonneg ω]) hω
    show t / 2 < S ω
    linarith
  · have hfin : ∀ᵐ a ∂ℙ.map field, failureScale E₀ γ a ≠ ∞ := by
      refine (ae_map_iff (p := fun a => failureScale E₀ γ a ≠ ∞) h.measurable_field.aemeasurable
        (measurableSet_eq_fun hmeas measurable_const).compl).2 ?_
      filter_upwards [hle] with ω hω
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hω
    filter_upwards [hfin] with a ha m hm
    exact not_not.1 (notMem_failure ha hm)

/-- The assumptions with a scale that is a function of the field are a special case. -/
theorem of_satisfiesP123 {P : Measure (CoeffSpace d)} {E₀ : BlockMat d} {γ K : ℝ} {Ψ : ℝ → ℝ}
    {S : CoeffSpace d → ℝ} (h : SatisfiesP123 P E₀ γ K Ψ S) :
    RandomScaleP123 P id E₀ γ K Ψ S where
  isProbabilityMeasure := h.isProbabilityMeasure
  measurable_field := measurable_id
  stationary := by simpa using h.stationary
  unitRange := by simpa using h.unitRange
  E₀_isSymm := h.coarse.E₀_isSymm
  E₀_posDef := h.coarse.E₀_posDef
  γ_nonneg := h.coarse.γ_nonneg
  γ_lt_one := h.coarse.γ_lt_one
  one_lt_K := h.coarse.one_lt_K
  isGauge := h.coarse.isGauge
  measurable_S := h.coarse.measurable_S
  S_nonneg := h.coarse.S_nonneg
  tail := h.coarse.tail
  bound := h.coarse.bound

/-- The bound on the constant after `K` is replaced by `2K`. -/
private theorem const_le {K C C₀ : ℝ} (hK : 1 < K) (hC : C ≤ (2 * (2 * K)) ^ C₀) :
    C ≤ (2 * K) ^ (2 * max C₀ 0) := by
  refine hC.trans ?_
  calc (2 * (2 * K)) ^ C₀ ≤ (2 * (2 * K)) ^ max C₀ 0 :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)
    _ ≤ ((2 * K) ^ (2 : ℝ)) ^ max C₀ 0 := by
        refine Real.rpow_le_rpow (by linarith) ?_ (le_max_right _ _)
        rw [Real.rpow_two]
        nlinarith
    _ = (2 * K) ^ (2 * max C₀ 0) := (Real.rpow_mul (by linarith) _ _).symm

/-- Theorem `r:1.1`, `d ≥ 4`, for a random field and a random scale on any probability space. -/
theorem upperBoundHigh (d : ℕ) (hd : 4 ≤ d) (γ : ℝ) (hγ : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ C₀ : ℝ, ∀ K : ℝ, 1 < K → ∃ C : ℝ, 0 < C ∧ C ≤ (2 * K) ^ C₀ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) (field : Ω → CoeffSpace d)
        (E₀ : BlockMat d) (Ψ : ℝ → ℝ) (S : Ω → ℝ), RandomScaleP123 ℙ field E₀ γ K Ψ S →
          (∀ L : ℕ, Odd L → HasFiniteResponse (ℙ.map field) (centeredCube d L).toSet ∧
            sampleContrast (ℙ.map field) L - 1 ≤ C * referenceContrast E₀ / L) ∧
          ∀ σ : ℝ, 0 < σ → σ ≤ 1 →
            sampleLength (ℙ.map field) σ ≤ ENNReal.ofReal (C * referenceContrast E₀ / σ) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C₀, h⟩ := UpperBoundHigh.proof d hd γ hγ hγ1
  refine ⟨2 * max C₀ 0, fun K hK => ?_⟩
  obtain ⟨C, hC, hC₀, hb⟩ := h (2 * K) (by linarith)
  refine ⟨C, hC, const_le hK hC₀, fun ℙ field E₀ Ψ S hS => ?_⟩
  obtain ⟨S', hS'⟩ := satisfiesP123 hS
  exact hb _ _ _ _ hS'

/-- Theorem `t:three`, `d = 3`, for a random field and a random scale on any probability space. -/
theorem upperBoundThree (ε : ℝ) (hε : 0 < ε) (γ : ℝ) (hγ : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ C₀ : ℝ, ∀ K : ℝ, 1 < K → ∃ C : ℝ, 0 < C ∧ C ≤ (2 * K) ^ C₀ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) (field : Ω → CoeffSpace 3)
        (E₀ : BlockMat 3) (Ψ : ℝ → ℝ) (S : Ω → ℝ), RandomScaleP123 ℙ field E₀ γ K Ψ S →
          (∀ L : ℕ, Odd L → HasFiniteResponse (ℙ.map field) (centeredCube 3 L).toSet ∧
            sampleContrast (ℙ.map field) L - 1 ≤ C * referenceContrast E₀ ^ (1 + ε) / L) ∧
          ∀ σ : ℝ, 0 < σ → σ ≤ 1 →
            sampleLength (ℙ.map field) σ ≤
              ENNReal.ofReal (C * referenceContrast E₀ ^ (1 + ε) / σ) := by
  obtain ⟨C₀, h⟩ := UpperBoundThree.proof ε hε γ hγ hγ1
  refine ⟨2 * max C₀ 0, fun K hK => ?_⟩
  obtain ⟨C, hC, hC₀, hb⟩ := h (2 * K) (by linarith)
  refine ⟨C, hC, const_le hK hC₀, fun ℙ field E₀ Ψ S hS => ?_⟩
  obtain ⟨S', hS'⟩ := satisfiesP123 hS
  exact hb _ _ _ _ hS'

/-- Theorem `t:plane`, `d = 2`, for a random field and a random scale on any probability space, from
the theorem for a scale that is a function of the field, which is proved in the package `plane`. -/
theorem upperBoundPlane_of (hplane : UpperBoundPlane.Stmt) (γ : ℝ) (hγ : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ p : ℝ, 1 ≤ p ∧ ∀ K : ℝ, 1 < K → ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) (field : Ω → CoeffSpace 2)
        (E₀ : BlockMat 2) (Ψ : ℝ → ℝ) (S : Ω → ℝ), RandomScaleP123 ℙ field E₀ γ K Ψ S →
          (∀ L : ℕ, Odd L → HasFiniteResponse (ℙ.map field) (centeredCube 2 L).toSet ∧
            sampleContrast (ℙ.map field) L - 1 ≤ C * referenceContrast E₀ ^ p / L) ∧
          ∀ σ : ℝ, 0 < σ → σ ≤ 1 →
            sampleLength (ℙ.map field) σ ≤ ENNReal.ofReal (C * referenceContrast E₀ ^ p / σ) := by
  obtain ⟨p, hp, h⟩ := hplane γ hγ hγ1
  refine ⟨p, hp, fun K hK => ?_⟩
  obtain ⟨C, hC, hb⟩ := h (2 * K) (by linarith)
  refine ⟨C, hC, fun ℙ field E₀ Ψ S hS => ?_⟩
  obtain ⟨S', hS'⟩ := satisfiesP123 hS
  exact hb _ _ _ _ hS'

end HDHC.RandomScale
