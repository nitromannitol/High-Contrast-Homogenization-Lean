module

public import HDHC.Defs.Exterior.ThinSetting
import HDHC.Proofs.Walk.WalkMeasurable

/-!
# Measurability for a measurable family of fields and masses

The resolvent, the flux, the local costs and the energies of the walk of a field `A ω` with a mass
`m ω` are measurable in `ω` if the entries of `A` and the values of `m` are. No condition of sign or
boundedness is used. This gives the measurability of the quantities of Sections 10 and 11, both for
the sample and for the cut.
-/

@[expose] public section

open MeasureTheory Matrix

namespace HDHC.ExtE

section Family

variable {Ω : Type} [MeasurableSpace Ω] {d n : ℕ}
  {A : Ω → (Fin d → ℤ) → CellMap d n} {m : Ω → Contact d n → ℝ}
  (hA : ∀ z a b, Measurable fun ω => A ω z a b) (hm : ∀ x, Measurable fun ω => m ω x)

include hA hm in
theorem measurable_family_resolvent (κ₀ t : ℝ) {g : Ω → Contact d n → ℝ}
    (hg : ∀ y, Measurable fun ω => g ω y) (x : Contact d n) :
    Measurable fun ω => (fieldWalk κ₀ (A ω) (m ω) t).resolvent (g ω) x := by
  have hr : ∀ (c : Fin d → ℤ) (y y' : Contact d n),
      Measurable fun ω => (fieldWalk κ₀ (A ω) (m ω) t).net.rate c y y' := by
    intro c y y'
    change Measurable fun ω => ∑ a, ∑ b,
      if glue c a = y ∧ glue c b = y' ∧ a ≠ b then (-A ω c a b).toNNReal else 0
    refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => ?_
    split_ifs
    · exact (hA c a b).neg.real_toNNReal
    · exact measurable_const
  exact (WalkMeasurable.proof (Fin d → ℤ) (Contact d n) Ω
    (fun ω => fieldWalk κ₀ (A ω) (m ω) t) hr hm measurable_const measurable_const).2.2.2 x
    (fun ω l => g ω (WalkPath.endpoint x l)) fun l => hg _

include hA hm in
theorem measurable_family_adjoint (κ₀ U t : ℝ) (o : Observation d) (x : Contact d n) :
    Measurable fun ω => o.adjoint κ₀ U t (A ω) (m ω) x := by
  have hs : ∀ y, Measurable fun ω => o.source U (A ω) (m ω) y := by
    intro y
    cases o with
    | mass r => exact (hm y).mul_const _
    | flux a c =>
      set F : Finset (Fin d → ℤ) := {y.1, y.1 + Pi.single y.2.1 1} with hF
      have h : ∀ ω, (Observation.flux a c).source U (A ω) (m ω) y =
          ∑ z ∈ F, ∑ b, if glue z b = y then
            ((A ω z)ᵀ *ᵥ cellFlatVolt (a z) + (√U)⁻¹ • flatCurrent (c z) :
              Terminal d n → ℝ) b else 0 := by
        intro ω
        refine tsum_eq_sum fun z hz => Finset.sum_eq_zero fun b _ => ite_eq_right fun hb => hz ?_
        rw [hF, Finset.mem_insert, Finset.mem_singleton, ← hb]
        unfold glue
        split_ifs
        · exact Or.inl rfl
        · exact Or.inr (sub_add_cancel _ _).symm
      simp only [h]
      refine Finset.measurable_sum _ fun z _ => Finset.measurable_sum _ fun b _ => ?_
      split_ifs
      swap
      · exact measurable_const
      simp only [Pi.add_apply, mulVec, dotProduct, transpose_apply]
      exact (Finset.measurable_sum _ fun i _ => (hA z i b).mul_const _).add_const _
  exact (measurable_family_resolvent (A := fun ω z => (A ω z)ᵀ) (fun z a b => hA z b a) hm
    κ₀ t (fun y => (hs y).div (hm y)) x).const_mul t

/-- The energy of a cell for a measurable voltage. -/
theorem measurable_family_energy {M : Ω → CellMap d n}
    (hM : ∀ a b, Measurable fun ω => M ω a b) {v : Ω → Terminal d n → ℝ}
    (hv : ∀ a, Measurable fun ω => v ω a) : Measurable fun ω => energy (M ω) (v ω) := by
  simp only [energy, pairing_eq_dotProduct, dotProduct, mulVec]
  exact Finset.measurable_sum _ fun a _ =>
    (hv a).mul (Finset.measurable_sum _ fun b _ => (hM a b).mul (hv b))

include hA hm in
theorem measurable_family_cost (κ₀ U t : ℝ) (o : Observation d) (z : Fin d → ℤ) :
    Measurable fun ω => o.cost κ₀ U t (A ω) (m ω) z := by
  have hu := measurable_family_adjoint hA hm κ₀ U t o
  unfold Observation.cost
  refine ((measurable_family_energy (hA z) fun a => ?_).add ?_).add_const _
  · exact (hu (glue z a)).sub_const _
  · unfold faceSum
    exact (Finset.measurable_sum _ fun s _ => (hm _).mul ((hu _).pow_const 2)).const_mul _

include hA hm in
theorem measurable_family_datumEnergy (t : ℝ) {u f₀ : Ω → Contact d n → ℝ}
    {s : Ω → (Fin d → ℤ) → ℝ} (hu : ∀ y, Measurable fun ω => u ω y)
    (hf : ∀ y, Measurable fun ω => f₀ ω y) (hs : ∀ z, Measurable fun ω => s ω z)
    (z : Fin d → ℤ) : Measurable fun ω => datumEnergy t (A ω) (m ω) (u ω) (f₀ ω) (s ω) z := by
  unfold datumEnergy cellE faceSum
  refine ((measurable_family_energy (hA z) fun a => hu (glue z a)).add
    (((hs z).pow_const 2).const_mul _)).add ?_
  exact (Finset.measurable_sum _ fun y _ =>
    (hm _).mul (((hu _).pow_const 2).add ((hf _).pow_const 2))).const_mul _

include hA in
theorem measurable_family_fluxValue (U : ℝ) (F : Finset (Fin d → ℤ)) {a c : (Fin d → ℤ) → Vec d}
    (hsupp : ∀ z ∉ F, a z = 0 ∧ c z = 0) {u : Ω → Contact d n → ℝ}
    (hu : ∀ y, Measurable fun ω => u ω y) :
    Measurable fun ω => Observation.fluxValue U (A ω) a c (u ω) := by
  have h : ∀ ω, Observation.fluxValue U (A ω) a c (u ω) =
      ∑ z ∈ F, ((A ω z *ᵥ cellVolt (u ω) z) ⬝ᵥ cellFlatVolt (a z) +
        (√U)⁻¹ * (flatCurrent (c z) ⬝ᵥ cellVolt (u ω) z)) := by
    intro ω
    refine tsum_eq_sum fun z hz => ?_
    have h1 : (cellFlatVolt (a z) : Terminal d n → ℝ) = 0 := by
      funext y; simp [cellFlatVolt, vecDot, (hsupp z hz).1]
    have h2 : (flatCurrent (c z) : Terminal d n → ℝ) = 0 := by
      funext y; simp [flatCurrent, vecDot, (hsupp z hz).2]
    rw [h1, h2]; simp
  simp only [h]
  refine Finset.measurable_sum _ fun z _ => Measurable.add ?_ (Measurable.const_mul ?_ _)
  · simp only [dotProduct, mulVec, cellVolt]
    exact Finset.measurable_sum _ fun i _ =>
      (Finset.measurable_sum _ fun j _ => (hA z i j).mul (hu _)).mul_const _
  · simp only [dotProduct, cellVolt]
    exact Finset.measurable_sum _ fun i _ => (hu _).const_mul _

end Family

end HDHC.ExtE
