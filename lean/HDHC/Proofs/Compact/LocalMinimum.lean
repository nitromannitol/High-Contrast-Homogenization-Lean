module

public import HDHC.Proofs.Compact.LocalMinimizer
public import HDHC.Proofs.Compact.LocalMinimum.Region
public import HDHC.Statements.Compact.LocalMinimum

/-!
# The local minimum

Target `LocalMinimum.Stmt`: Outside the region the load and the correction vanish, so the minimum
sees only the cells of the region; the measurable minimizer is that of `LocalMinimizer.Stmt`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

open LocalMin in
theorem LocalMinimum.proof : LocalMinimum.Stmt := by
  intro d 𝔟 hd n S _ _ V K _ _ _ c F _ hF r Γ x₀ θ b hr hΓ hA hθ Z
  have hfin : Z.Finite := finite_cellsMeeting x₀ ((Γ * r) • F.A)
  set Zf : Finset (Fin d → ℤ) := hfin.toFinset with hZf
  have hZ : (Zf : Set (Fin d → ℤ)) = Z := hfin.coe_toFinset
  have hload : ∀ z ∉ Zf, (fun w => θ w • b) (intVec z) = 0 := by
    intro z hz
    have := theta_intVec_eq_zero (L := F.A) hr.le hΓ (x₀ := x₀) (θ := θ) hθ (z := z)
      (by rw [hZf, Set.Finite.mem_toFinset] at hz; exact hz)
    simp only [this, zero_smul]
  have hU : 0 < F.U := lt_of_lt_of_le one_pos hF.one_le
  have hs : 0 < (F.U * r ^ 2)⁻¹ := inv_pos.2 (mul_pos hU (pow_pos hr 2))
  set D : Zf → BlockVec d := fun z => θ (intVec z) • b with hD
  set M : Sample d S → Zf → CellMap d n := fun x z => F.field x z with hMdef
  have hM : Measurable fun x : Sample d S => (M x, D) := by
    refine Measurable.prodMk (Measurable.of_eval fun z => ?_) measurable_const
    refine Measurable.of_eval fun a => Measurable.of_eval fun b => ?_
    exact ((hF.measurable_net a b).comp (measurable_pi_apply (z : Fin d → ℤ))).const_mul _
  obtain ⟨y, j, q, hy, hj, hq, hcor, hopt, hval⟩ :=
    LocalMinimizer.proof d n Zf F.U (F.U * r ^ 2)⁻¹ hd hU hs
  have hae : ∀ᵐ x ∂V.law, IsCorrection Z (y (M x) D) (j (M x) D) ∧
      localMin F x r x₀ θ b Γ = (volume (ellipsoid x₀ (r • F.A)))⁻¹ *
        ENNReal.ofReal (q (M x) D) ∧
      loadCost F x (F.U * r ^ 2)⁻¹ (fun z => θ z • b) (y (M x) D) (j (M x) D) =
        ENNReal.ofReal (q (M x) D) := by
    filter_upwards [ae_field_network hF] with x hx
    have hx' : ∀ z ∈ Zf, IsNetwork (F.field x z) ∧ IsIrreducible (F.field x z) :=
      fun z _ => hx z
    refine ⟨hZ ▸ hcor _ _, hval S F x r Γ x₀ θ b rfl rfl hr hΓ hA hZ hθ hx', ?_⟩
    rw [loadCost_eq_regionCost F x hs.le hload hx' (hcor _ _)]
    exact congrArg _ (hopt (F.field x) hx' D).1
  refine ⟨?_, fun x x' _ hxx => ?_, fun x => y (M x) D, fun x => j (M x) D,
    fun a => (hy a).comp hM, fun z a => (hj z a).comp hM, ?_⟩
  · exact ⟨_, (hq.comp hM).ennreal_ofReal.const_mul _, hae.mono fun x hx => hx.2.1⟩
  · simp only [localMin]
    congr 1
    refine iInf_congr fun y' => iInf_congr fun h' => iInf_congr fun hc => ?_
    have hc' : IsCorrection (Zf : Set (Fin d → ℤ)) y' h' := by rw [hZ]; exact hc
    rw [loadCost_eq_sum F x _ hload hc', loadCost_eq_sum F x' _ hload hc']
    congr 1
    refine Finset.sum_congr rfl fun z hz => ?_
    have hz' : x z = x' z := hxx z (by rw [← hZ]; exact hz)
    simp only [loadPrice, Level.field, hz']
  · filter_upwards [hae] with x hx
    exact ⟨hx.1, hx.2.1.trans (by rw [hx.2.2])⟩

end HDHC
