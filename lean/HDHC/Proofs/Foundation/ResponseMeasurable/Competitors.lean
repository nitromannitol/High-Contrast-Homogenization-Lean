module

public import HDHC.Bridge.Cubes
public import Homogenization.CoarseGraining.MuOperator.AEEOperator.CoeffOperatorData
public import Homogenization.Probability.RegCoeffField.SliceMeasurability

/-!
# `A(Q)[b]` is the infimum over countably many competitors, the same for every field

Helper for `HDHC.ResponseMeasurable.Stmt`. The competitors, seen as elements of `L²(Q)`, form a
separable set, and for every field the energy is continuous there. The `L²` form of the energy is
that of the library `Homogenization`.
-/

public section

open MeasureTheory Homogenization

namespace HDHC.F2

variable {d : ℕ}

private theorem isSolenoidal_zero (U : Set (Vec d)) :
    HDHC.IsSolenoidalZeroNormalTrace U (fun _ => 0) :=
  ⟨MemLp.zero', fun φ => by simp [HDHC.vecDot]⟩

/-- There are countably many square integrable pair fields `Y n` on the cube such that `A(Q)[b]`
is the infimum of their energies, whatever the field. -/
theorem exists_countable_competitors (Q : HDHC.Cube d) (hQ : 0 < Q.side) (b : HDHC.BlockVec d) :
    ∃ Y : ℕ → Vec d → HDHC.BlockVec d,
      (∀ n, AEStronglyMeasurable (Y n) (volume.restrict Q.toSet)) ∧
      ∀ a : HDHC.CoeffSpace d, HDHC.responseForm Q.toSet a.field b =
        ⨅ n, HDHC.volumeAverage Q.toSet (fun x => HDHC.pairEnergy (a.field x) (Y n x)) := by
  classical
  set U : Set (Vec d) := Q.toSet with hUdef
  have hfin : IsFiniteMeasure (volumeMeasureOn U) := ⟨by
    change (volume.restrict U) Set.univ < ⊤
    rw [Measure.restrict_apply_univ, lt_top_iff_ne_top]
    exact Q.volume_ne_top⟩
  have : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  -- the competitors
  let C := {c : HDHC.H10Function U × (Vec d → Vec d) // HDHC.IsSolenoidalZeroNormalTrace U c.2}
  let X : C → Homogenization.BlockState d := fun c =>
    ⟨fun x => b.1 + c.1.1.grad x, fun x => b.2 + c.1.2 x⟩
  have hX : ∀ c : C, Homogenization.IsBlockMuAdmissible U b (X c) := fun c =>
    isBlockMuAdmissible_iff.2 ⟨c.1.1, c.1.2, c.2, rfl, rfl⟩
  let T : C → HilbertBlockL2 U := fun c =>
    toHilbertBlockL2OfBlockField (U := U) (hX c).memBlockL2_eval
  have : Nonempty C :=
    ⟨⟨(HDHC.H10Function.ofLib (0 : Homogenization.H10Function U), fun _ => 0),
      isSolenoidal_zero U⟩⟩
  have : Nonempty (Set.range T) := (Set.range_nonempty T).to_subtype
  let ξ : ℕ → Set.range T := TopologicalSpace.denseSeq (Set.range T)
  have hξ : DenseRange ξ := TopologicalSpace.denseRange_denseSeq _
  choose c hc using fun n => (ξ n).2
  refine ⟨fun n x => ((X (c n)).potential x, (X (c n)).flux x), fun n => ?_, fun a => ?_⟩
  · have h := (hX (c n)).memBlockL2_eval
    have h1 : AEStronglyMeasurable (fun x => b.1 + (c n).1.1.grad x) (volume.restrict U) :=
      (memLp_const_add Q.volume_ne_top (c n).1.1.toH1Function.memLp_grad b.1).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun x => b.2 + (c n).1.2 x) (volume.restrict U) :=
      (memLp_const_add Q.volume_ne_top (c n).2.memL2 b.2).aestronglyMeasurable
    exact h1.prodMk h2
  -- the energy of one field
  obtain ⟨lam, Lam, hlam, -, hell⟩ := a.exists_elliptic Q
  have hEll : IsAEEllipticFieldOn lam Lam U a.field :=
    ⟨Q.measurableSet, fun i j =>
      aestronglyMeasurable_restrictCoeffField_carrier U Q.measurableSet
        (HDHC.CoeffSpace.toReg a) i j, hell⟩
  let system : AEEMuOperatorSystemData U a.field :=
    { correctionSpace := (PotentialSolenoidalL2Data.ofSubmoduleClosures U).toMuCorrectionSpaceData
      coeffOperatorData :=
        AEEMuCoeffOperatorData.ofIsAEEllipticFieldOn hEll (Q.volume_toReal_pos hQ) }
  let H : MuHilbertRealization U a.field := system.toMuHilbertRealization
  let f : HilbertBlockL2 U → ℝ := fun v => 2 * quadraticEnergy H.energyBilin v
  have hf : Continuous f := by
    unfold f quadraticEnergy
    exact continuous_const.mul (continuous_const.mul
      (H.energyBilin.continuous.clm_apply continuous_id))
  have hf0 : ∀ v, 0 ≤ f v := fun v =>
    mul_nonneg zero_le_two (quadraticEnergy_nonneg H.energyCoercive v)
  have henergy : ∀ c : C, HDHC.volumeAverage U (fun x =>
      HDHC.pairEnergy (a.field x) ((X c).potential x, (X c).flux x)) = f (T c) := by
    intro c
    have h1 : quadraticEnergy H.energyBilin (T c) =
        blockEnergyAverage U a.field (X c) := by
      simpa [T, H, system, AEEMuOperatorSystemData.toMuHilbertRealization,
        MuOperatorRealization.toMuHilbertRealization, MuHilbertRealization.ofOperator] using
        system.toMuOperatorRealization.quadraticEnergy_eq_blockEnergyAverage_of_blockState
          (X := X c) (hX c).memBlockL2_eval
    change _ = 2 * quadraticEnergy H.energyBilin (T c)
    rw [h1, blockEnergyAverage, ← volumeAverage_two_mul]
    exact congrArg _ (funext fun x => pairEnergy_eq_two_mul _ (X c) x)
  have hset : HDHC.competitorEnergies U a.field b = Set.range fun c : C => f (T c) := by
    ext m
    constructor
    · rintro ⟨u, F, hF, rfl⟩
      exact ⟨⟨(u, F), hF⟩, (henergy _).symm⟩
    · rintro ⟨c, rfl⟩
      exact ⟨c.1.1, c.1.2, c.2, (henergy c).symm⟩
  have hbdd : BddBelow (Set.range fun c : C => f (T c)) :=
    ⟨0, by rintro _ ⟨c, rfl⟩; exact hf0 _⟩
  have hbdd' : BddBelow (Set.range fun n => f (T (c n))) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact hf0 _⟩
  have hY : ∀ n, HDHC.volumeAverage U (fun x => HDHC.pairEnergy (a.field x)
      ((X (c n)).potential x, (X (c n)).flux x)) = f (T (c n)) := fun n => henergy (c n)
  refine Eq.trans ?_ (iInf_congr hY).symm
  rw [HDHC.responseForm, hset]
  refine le_antisymm (le_ciInf fun n => csInf_le hbdd ⟨c n, rfl⟩)
    (le_csInf (Set.range_nonempty _) ?_)
  rintro _ ⟨c₀, rfl⟩
  have key : ∀ y : Set.range T, (⨅ n, f (T (c n))) ≤ f y.1 := by
    intro y
    refine hξ.induction_on (p := fun y : Set.range T => (⨅ n, f (T (c n))) ≤ f y.1) y
      (isClosed_le continuous_const (hf.comp continuous_subtype_val)) fun n => ?_
    have hn : f (ξ n).1 = f (T (c n)) := congrArg f (hc n).symm
    exact (ciInf_le hbdd' n).trans_eq hn.symm
  exact key ⟨T c₀, c₀, rfl⟩

end HDHC.F2
