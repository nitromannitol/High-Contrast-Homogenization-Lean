module

public import HDHC.Statements.Cell.TraceZero
public import HDHC.Proofs.Cell.TraceZero.Density
public import HDHC.Proofs.Cell.TraceZero.Limits

/-!
# Zero trace and zero normal trace

Target: `HDHC.TraceZero.Stmt`.
-/

public section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace HDHC

namespace CellC2

variable {d : ℕ}

/-- A function of `H¹₀` has the trace zero. -/
theorem isTrace_zero_of_h10 {O : Box d} (hO : O.IsNondegenerate) (u : H10Function O.toSet) :
    IsTrace O u.toH1Function fun _ => 0 := by
  refine ⟨MemLp.zero' (ε := ℝ), fun Φ hΦ => ?_⟩
  have hm : ∀ n, MemLp (u.approx n) 2 (volume.restrict O.toSet) := fun n =>
    memLp_box_of_continuous O (u.approx_smooth n).continuous
  have hdm : ∀ n i, MemLp (fun x => (fderiv ℝ (u.approx n) x) (Pi.single i 1)) 2
      (volume.restrict O.toSet) := fun n i =>
    memLp_box_of_continuous O
      (((u.approx_smooth n).continuous_fderiv (by simp)).clm_apply continuous_const)
  refine green_of_tendsto hO (g := fun _ => 0) (gn := fun _ _ => 0)
    (wn := u.approx) (Dwn := fun n x i => (fderiv ℝ (u.approx n) x) (Pi.single i 1))
    hm u.memL2 hdm u.gradMemL2 (fun _ => MemLp.zero' (ε := ℝ)) (MemLp.zero' (ε := ℝ))
    u.tendsto_approx u.tendsto_approx_grad ?_ hΦ fun n => ?_
  · simp
  have h := (isTrace_smooth hO (u.approx n) (u.approx_smooth n)).green Φ hΦ
  rw [smoothH1_toFun, smoothH1_grad] at h
  refine h.trans (integral_congr_ae ?_)
  filter_upwards [O.ae_surface_mem_boundary hO] with x hx
  have : u.approx n x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hmem => hx.2 (u.approx_support_subset n hmem)
  simp [this]

/-- A function of `H¹` with trace zero is in `H¹₀`. -/
theorem exists_h10_of_isTrace_zero {O : Box d} (hO : O.IsNondegenerate)
    (u : H1Function O.toSet) (hu : IsTrace O u fun _ => 0) :
    ∃ v : H10Function O.toSet, v.toH1Function = u := by
  have := isFiniteMeasure_restrict_box O
  obtain ⟨φ, hφ, hvan, hL, hD⟩ := exists_smooth_approx_off O hO (fun _ => True) (fun _ => True) u
    (by
      intro i χ hχ hχc _
      rw [integral_trace_dir hu i hχ]
      simp)
  have hsupp : ∀ n, HasCompactSupport (φ n) ∧ tsupport (φ n) ⊆ O.toSet := by
    intro n
    obtain ⟨η, hη, h⟩ := hvan n
    have h1 : Function.support (φ n) ⊆
        Set.univ.pi fun j => Set.Icc (O.lo j + η) (O.hi j - η) := by
      intro y hy j _
      refine ⟨not_lt.1 fun hlt => hy ?_, not_lt.1 fun hlt => hy ?_⟩
      · exact (h y).2 j trivial hlt
      · exact (h y).1 j trivial hlt
    have h2 := closure_minimal h1 (isClosed_set_pi fun _ _ => isClosed_Icc)
    refine ⟨(isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset (isClosed_tsupport _) h2,
      h2.trans fun y hy j => ?_⟩
    have := hy j trivial
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  exact ⟨⟨u, φ, hφ, fun n => (hsupp n).1, fun n => (hsupp n).2, hL, hD⟩, rfl⟩

/-- Zero divergence and zero normal trace in the sense of (1.1) is the normal trace zero. -/
theorem isSolenoidal_iff_isNormalTrace_zero {O : Box d} (hO : O.IsNondegenerate)
    (j : Vec d → Vec d) :
    IsSolenoidalZeroNormalTrace O.toSet j ↔ IsNormalTrace O j fun _ => 0 := by
  constructor
  · intro h
    refine ⟨h.memL2, MemLp.zero' (ε := ℝ), fun φ hφ => ?_⟩
    have := h.orthogonal (smoothH1 O φ hφ)
    rw [smoothH1_grad] at this
    simpa using this
  · intro h
    refine ⟨h.field_memL2, fun v => ?_⟩
    obtain ⟨φ, hφ, _, hD⟩ := exists_smooth_approx O hO v
    have hlim := tendsto_integral_vecDot (μ := volume.restrict O.toSet) (j := j) (F := v.grad)
      (Fn := fun n x i => (fderiv ℝ (φ n) x) (Pi.single i 1))
      (fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp_memLp'
        h.field_memL2)
      (fun n i => memLp_box_of_continuous O
        (((hφ n).continuous_fderiv (by simp)).clm_apply continuous_const))
      v.gradMemL2 hD
    have h0 : ∀ n, ∫ x in O.toSet, vecDot (j x) (fun i => (fderiv ℝ (φ n) x) (Pi.single i 1)) =
        0 := fun n => by
      rw [h.green _ (hφ n)]
      simp
    simp only [h0] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds

end CellC2

/-- **Zero trace and zero normal trace.** -/
theorem TraceZero.proof : TraceZero.Stmt := fun _ _ hO =>
  ⟨CellC2.isTrace_zero_of_h10 hO, CellC2.exists_h10_of_isTrace_zero hO,
    CellC2.isSolenoidal_iff_isNormalTrace_zero hO⟩

end HDHC
