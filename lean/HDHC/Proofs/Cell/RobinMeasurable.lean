module

public import HDHC.Proofs.Cell.RobinMeasurable.Solution
public import HDHC.Proofs.Cell.RobinMeasurable.Translation
public import HDHC.Proofs.Cell.RobinNetwork.Map
public import HDHC.Statements.Cell.RobinMeasurable

/-!
# `HDHC.RobinMeasurable.Stmt`: one measurable rule gives the Robin map of every cell

Lemma R1(d), with a dense sequence of `H¹(C_0)` in place of the smooth functions. The rule is the
Robin map of `C_0`; the Robin map of `C_z` is that of `C_0` for the translated field.

Hypotheses: the contacts of a cube are valid, the two facts on traces that give the trace
operator, and the well-posedness of the forward problem.
-/

public section

open MeasureTheory Matrix

namespace HDHC

namespace C3

variable {d : ℕ}

/-- The translation by `z` is measurable from the σ-field of `C_z` to that of `C_0`. -/
theorem measurable_translateCoeff_cell (z : Fin d → ℤ) :
    Measurable[coeffSigma d (unitCell z).toSet, coeffSigma d (unitCell (0 : Fin d → ℤ)).toSet]
      (translateCoeff z) := by
  refine @measurable_generateFrom _ _ (coeffSigma d (unitCell z).toSet) _ _ ?_
  rintro _ ⟨e, e', φ, hφ, t, ht, rfl⟩
  have h : translateCoeff z ⁻¹' (coeffPairing e e' φ ⁻¹' t) =
      coeffPairing e e' (fun y => φ (y - intVec z)) ⁻¹' t := by
    ext a
    simp only [Set.mem_preimage, coeffPairing_translateCoeff]
  rw [h]
  have hφ' : IsLocalTest (unitCell z).toSet fun y => φ (y - intVec z) := by
    refine ⟨hφ.contDiff.comp (contDiff_id.sub contDiff_const),
      hφ.hasCompactSupport.comp_homeomorph (Homeomorph.subRight (intVec z)), ?_⟩
    intro y hy
    have h1 : y - intVec z ∈ tsupport φ :=
      tsupport_comp_subset_preimage φ (continuous_id.sub continuous_const) hy
    have h2 := hφ.tsupport_subset h1
    intro i
    have h3 := h2 i
    simp only [unitCell, intVec, Pi.sub_apply, Int.cast_zero, Pi.zero_apply] at h3 ⊢
    constructor <;> linarith [h3.1, h3.2]
  exact measurable_coeffPairing_local e e' hφ' ht

/-- The cell `C_z` is `C_0 + z`. -/
theorem toBox_unitCell (z : Fin d → ℤ) : (unitCell z).toBox = shiftBox (cell0 d) (intVec z) := by
  ext i <;> simp [Cube.toBox, shiftBox, unitCell, intVec] <;> ring

/-- The contacts of `C_z` are those of `C_0`, translated. -/
theorem contacts_unitCell (z : Fin d → ℤ) (n : ℕ) :
    (unitCell z).contacts n (mesh n)⁻¹ = shiftContacts (contacts0 d n) (intVec z) := by
  refine congrArg (fun p => ContactSystem.mk p fun _ => (mesh n)⁻¹) (funext fun x => ?_)
  ext y
  have hpos : ∀ j, (unitCell z).position x j = intVec z j + (unitCell 0).position x j := by
    intro j
    simp [Cube.position, unitCell, intVec]
  refine and_congr ?_ (forall_congr' fun j => imp_congr_right fun _ => ?_)
  · rw [hpos]
    exact sub_eq_iff_eq_add'.symm
  · rw [hpos, ← sub_sub]
    rfl

/-- Forward extensions depend on the field only up to null sets. -/
theorem isForwardExtension_congr_coeff {X : Type*} [Fintype X] {O : Box d}
    {𝒦 : ContactSystem d X} {a b : CoeffField d} {f : X → ℝ} {u : H1Function O.toSet}
    {g : Vec d → ℝ} (hab : a =ᵐ[volume.restrict O.toSet] b)
    (h : IsForwardExtension O 𝒦 a f u g) : IsForwardExtension O 𝒦 b f u g := by
  refine ⟨h.trace, fun v k hk => ?_⟩
  rw [← h.weak v k hk]
  exact integral_congr_ae (hab.mono fun x hx => by simp only [hx])

/-- The field translated by `z`, shifted back by `z`, is the field. -/
theorem translateCoeff_field_sub (z : Fin d → ℤ) (a : CoeffSpace d) :
    (fun y => (translateCoeff z a).field (y - intVec z)) =ᵐ[volume] a.field := by
  have h := (measurePreserving_sub_right (volume : Measure (Vec d))
    (intVec z)).quasiMeasurePreserving.ae (translateField_ae z a.1)
  filter_upwards [h] with y hy
  change translateField z a.1 (y - intVec z) = a.field y
  rw [hy, sub_add_cancel]
  rfl

end C3

open C3

theorem RobinMeasurable.proof_of (hC : CellContacts.Stmt) (hE : TraceExists.Stmt)
    (hU : TraceUnique.Stmt) (hF : ForwardExtension.Stmt) : RobinMeasurable.Stmt := by
  intro d _ n
  have hO := isNondegenerate_cell0 d
  have h𝒦 := isValid_contacts0 hC d n
  have ha : ∀ a : CoeffSpace d, IsEllipticOn (cell0 d).toSet a.field := fun a =>
    isEllipticOn_field a _
  choose rule hrule using fun a : CoeffSpace d => exists_isRobinMap hF hO (ha a) h𝒦
  have hmeas : Measurable[coeffSigma d (unitCell (0 : Fin d → ℤ)).toSet] rule := by
    let _ : MeasurableSpace (CoeffSpace d) := coeffSigma d (unitCell (0 : Fin d → ℤ)).toSet
    obtain ⟨D⟩ := nonempty_traceData (cell0 d) hO hE hU
    refine measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun y => ?_
    obtain ⟨sol, hsol, hm⟩ := exists_measurable_solution hC D (Pi.single y 1 : Terminal d n → ℝ)
    set F : H1Space (cell0 d).toSet → ℝ := fun z =>
      load (cell0 d) (contacts0 d n) (Pi.single x 1) (D.T z) with hF'
    have hFc : Continuous F := (load _ _ _).continuous.comp D.T.continuous
    have heq : (fun a => rule a x y) = fun a => (contacts0 d n).cond x *
        (∫ _ in (contacts0 d n).patch x, (Pi.single y 1 : Terminal d n → ℝ) x
          ∂(cell0 d).surface) - F (sol a) := by
      funext a
      have h := robin_apply hF hO (ha a) h𝒦 (hrule a) (hsol a) x
      rw [mulVec_single_one, col_apply] at h
      have hint : Integrable (D.T (sol a))
          ((cell0 d).surface.restrict ((contacts0 d n).patch x)) :=
        ((Lp.memLp _).restrict _).integrable one_le_two
      have hFs : F (sol a) = (contacts0 d n).cond x *
          ∫ w in (contacts0 d n).patch x, D.T (sol a) w ∂(cell0 d).surface := by
        rw [hF']
        simp only [load_apply]
        rw [Finset.sum_eq_single x]
        · rw [Pi.single_eq_same, mul_one]
        · intro w _ hw
          rw [Pi.single_eq_of_ne hw, mul_zero, zero_mul]
        · simp
      rw [h, integral_sub (integrable_const _) hint, mul_sub, hFs]
    rw [heq]
    exact measurable_const.sub (hm F hFc)
  refine ⟨rule, hmeas, fun z => ⟨fun a f => ?_, ?_⟩⟩
  · obtain ⟨u, g, h, hk⟩ := hrule (translateCoeff z a) f
    obtain ⟨w, hwf, hwg⟩ := exists_shift_h1 u (intVec z)
    have h' := isForwardExtension_shift h hwf hwg
    have h'' := isForwardExtension_congr_coeff
      (ae_restrict_of_ae (translateCoeff_field_sub z a)) h'
    rw [toBox_unitCell, contacts_unitCell]
    refine ⟨w, _, h'', fun x => ?_⟩
    rw [hk x, setIntegral_shiftPatch]
    simp only [add_sub_cancel_right]
    rfl
  · exact hmeas.comp (measurable_translateCoeff_cell z)

end HDHC
