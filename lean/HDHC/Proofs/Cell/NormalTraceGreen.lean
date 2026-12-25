module

public import HDHC.Statements.Cell.NormalTraceGreen
public import HDHC.Proofs.Cell.NormalTraceGreen.Traces

/-!
# Integration by parts for a current and a function of `H¹`

Target: `HDHC.NormalTraceGreen.Stmt`, from `HDHC.TraceExists.Stmt`.
-/

public section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace HDHC

namespace CellC2

variable {d : ℕ}

/-- Green's formula for a current with a normal trace on the whole boundary. -/
theorem integral_current_grad (hT : TraceExists.Stmt) {O : Box d} (hO : O.IsNondegenerate)
    {j : Vec d → Vec d} {b : Vec d → ℝ} (hj : IsNormalTrace O j b) {v : H1Function O.toSet}
    {h : Vec d → ℝ} (hv : IsTrace O v h) :
    ∫ x in O.toSet, vecDot (j x) (v.grad x) = ∫ x, b x * h x ∂O.surface := by
  obtain ⟨φ, hφ, _, hD, htr⟩ := exists_smooth_approx_trace hT hO hv
  have h1 := tendsto_integral_vecDot (μ := volume.restrict O.toSet) (j := j) (F := v.grad)
    (Fn := fun n x i => (fderiv ℝ (φ n) x) (Pi.single i 1))
    (fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp_memLp'
      hj.field_memL2)
    (fun n i => memLp_box_of_continuous O
      (((hφ n).continuous_fderiv (by simp)).clm_apply continuous_const))
    v.gradMemL2 hD
  have h2 := tendsto_integral_mul_L2 (μ := O.surface) (f := φ) (g := h) (b := b)
    (fun n => O.memLp_surface_of_continuousOn hO (hφ n).continuous.continuousOn 2)
    hv.memL2 hj.memL2 htr
  simp only [mul_comm _ (b _)] at h2
  exact tendsto_nhds_unique (h1.congr fun n => hj.green _ (hφ n)) h2

/-- A box inside another one has its corners inside. -/
theorem le_of_box_subset {O Q : Box d} (hO : O.IsNondegenerate) (h : O.toSet ⊆ Q.toSet)
    (i : Fin d) : Q.lo i ≤ O.lo i ∧ O.hi i ≤ Q.hi i := by
  have key : ∀ t ∈ Set.Ioo (O.lo i) (O.hi i), t ∈ Set.Ioo (Q.lo i) (Q.hi i) := by
    intro t ht
    have hx : Function.update (fun j => (O.lo j + O.hi j) / 2) i t ∈ O.toSet := by
      intro j
      by_cases hj : j = i
      · subst hj; simpa using ht
      · simp only [Function.update_of_ne hj]
        constructor <;> linarith [hO j]
    simpa using h hx i
  have hsub : Set.Ioo (O.lo i) (O.hi i) ⊆ Set.Ioo (Q.lo i) (Q.hi i) := key
  exact (Set.Ioo_subset_Ioo_iff (hO i)).1 hsub

/-- Green's formula for a current whose normal trace is known only off the part of the boundary
inside a larger box. -/
theorem integral_current_grad_off (hT : TraceExists.Stmt) {O Q : Box d} (hO : O.IsNondegenerate)
    (hOQ : O.toSet ⊆ Q.toSet) {j : Vec d → Vec d} {b : Vec d → ℝ}
    (hj : IsNormalTraceOff O (O.boundary \ Q.boundary) j b) {v : H1Function O.toSet}
    {h : Vec d → ℝ} (hv : IsTrace O v h)
    (h0 : h =ᵐ[O.surface.restrict (O.boundary \ Q.boundary)] 0) :
    ∫ x in O.toSet, vecDot (j x) (v.grad x) =
      ∫ x in (O.boundary \ Q.boundary)ᶜ, b x * h x ∂O.surface := by
  set Γ := O.boundary \ Q.boundary with hΓ
  have hle := le_of_box_subset hO hOQ
  have hzero : ∀ᵐ x ∂O.surface, x ∈ Γ → h x = 0 := ae_imp_of_ae_restrict h0
  -- an open face in a plane which is not a plane of a face of `Q` lies in `Γ`
  have hface : ∀ (i : Fin d) (t : ℝ), (t = O.lo i ∨ t = O.hi i) → Q.lo i < t → t < Q.hi i →
      ∀ x : Vec d, (x i = t ∧ ∀ j ≠ i, O.lo j < x j ∧ x j < O.hi j) → x ∈ Γ := by
    intro i t ht h1 h2 x hx
    refine ⟨⟨fun k => ?_, fun hmem => ?_⟩, fun hQ => hQ.2 fun k => ?_⟩
    · by_cases hk : k = i
      · subst hk
        rcases ht with ht | ht <;> rw [hx.1, ht]
        · exact ⟨le_rfl, (hO k).le⟩
        · exact ⟨(hO k).le, le_rfl⟩
      · exact ⟨(hx.2 k hk).1.le, (hx.2 k hk).2.le⟩
    · rcases ht with ht | ht
      · exact (hmem i).1.ne (by rw [hx.1, ht])
      · exact (hmem i).2.ne (by rw [hx.1, ht])
    · by_cases hk : k = i
      · subst hk; rw [hx.1]; exact ⟨h1, h2⟩
      · exact ⟨(hle k).1.trans_lt (hx.2 k hk).1, (hx.2 k hk).2.trans_le (hle k).2⟩
  have hsurf : ∀ (i : Fin d) (t : ℝ), (t = O.lo i ∨ t = O.hi i) → Q.lo i < t → t < Q.hi i →
      ∀ᵐ x ∂O.faceMeasure i t, h x = 0 := by
    intro i t ht h1 h2
    have hmono : O.faceMeasure i t ≤ O.surface := by
      have hs : O.faceMeasure i (O.hi i) + O.faceMeasure i (O.lo i) ≤ O.surface :=
        Finset.single_le_sum
          (f := fun i => O.faceMeasure i (O.hi i) + O.faceMeasure i (O.lo i))
          (fun _ _ => Measure.zero_le _) (Finset.mem_univ i)
      rcases ht with ht | ht <;> subst ht
      · exact le_trans (Measure.le_add_left le_rfl) hs
      · exact le_trans (Measure.le_add_right le_rfl) hs
    filter_upwards [ae_mono hmono hzero, O.ae_faceMeasure i t] with x h3 h4
    exact h3 (hface i t ht h1 h2 x h4)
  obtain ⟨φ, hφ, hvan, hL, hD⟩ := exists_smooth_approx_off O hO
    (fun i => O.hi i ≠ Q.hi i) (fun i => O.lo i ≠ Q.lo i) v (by
      intro i χ hχ _ ⟨η, hη, hsupp⟩
      rw [integral_trace_dir hv i hχ]
      refine integral_eq_zero_of_ae ?_
      have : ∀ᵐ y ∂O.surface, h y * χ y = 0 := by
        rw [Box.surface, ae_finsetSum_measure_iff]
        intro k _
        rw [ae_add_measure_iff]
        constructor
        · by_cases hk : O.hi k = Q.hi k
          · filter_upwards [O.ae_faceMeasure k (O.hi k)] with y hy
            rw [(hsupp y).1 k (not_not.2 hk) (by rw [hy.1]; linarith), mul_zero]
          · filter_upwards [hsurf k (O.hi k) (Or.inr rfl) ((hle k).1.trans_lt (hO k))
              (lt_of_le_of_ne (hle k).2 hk)] with y hy
            rw [hy, zero_mul]
        · by_cases hk : O.lo k = Q.lo k
          · filter_upwards [O.ae_faceMeasure k (O.lo k)] with y hy
            rw [(hsupp y).2 k (not_not.2 hk) (by rw [hy.1]; linarith), mul_zero]
          · filter_upwards [hsurf k (O.lo k) (Or.inl rfl)
              (lt_of_le_of_ne (hle k).1 (Ne.symm hk)) ((hO k).trans_le (hle k).2)] with y hy
            rw [hy, zero_mul]
      filter_upwards [this] with y hy
      rw [← mul_assoc, hy, zero_mul, Pi.zero_apply])
  have htr := tendsto_trace hT hO hv hφ hL hD
  have hφΓ : ∀ n, ∀ x ∈ Γ, φ n x = 0 := by
    intro n x hx
    obtain ⟨η, hη, hv0⟩ := hvan n
    have hxQ : x ∈ Q.toSet := by
      by_contra hc
      exact hx.2 ⟨fun k => ⟨(hle k).1.trans (hx.1.1 k).1, (hx.1.1 k).2.trans (hle k).2⟩, hc⟩
    obtain ⟨i, hi⟩ := not_forall.1 hx.1.2
    rcases (hx.1.1 i).1.eq_or_lt with hlo | hlo
    · refine (hv0 x).2 i (fun e => ?_) (by rw [← hlo]; linarith)
      exact (hxQ i).1.ne (by rw [← hlo, e])
    · have hhi : x i = O.hi i :=
        (hx.1.1 i).2.eq_or_lt.resolve_right fun h' => hi ⟨hlo, h'⟩
      refine (hv0 x).1 i (fun e => ?_) (by rw [hhi]; linarith)
      exact (hxQ i).2.ne (by rw [hhi, e])
  have h1 := tendsto_integral_vecDot (μ := volume.restrict O.toSet) (j := j) (F := v.grad)
    (Fn := fun n x i => (fderiv ℝ (φ n) x) (Pi.single i 1))
    (fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp_memLp'
      hj.field_memL2)
    (fun n i => memLp_box_of_continuous O
      (((hφ n).continuous_fderiv (by simp)).clm_apply continuous_const))
    v.gradMemL2 hD
  have h2 := tendsto_integral_mul_L2 (μ := O.surface.restrict Γᶜ) (f := φ) (g := h) (b := b)
    (fun n => (O.memLp_surface_of_continuousOn hO (hφ n).continuous.continuousOn 2).restrict _)
    (hv.memL2.restrict _) hj.memL2
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htr (fun _ => zero_le)
      fun n => eLpNorm_mono_measure _ Measure.restrict_le_self)
  simp only [mul_comm _ (b _)] at h2
  exact tendsto_nhds_unique (h1.congr fun n => hj.green _ (hφ n) (hφΓ n)) h2

end CellC2

/-- **Integration by parts for a current and a function of `H¹`**, from the bound of the trace. -/
theorem NormalTraceGreen.proof_of (hT : TraceExists.Stmt) : NormalTraceGreen.Stmt :=
  fun _ _ hO =>
    ⟨fun _ _ hj _ _ hv => CellC2.integral_current_grad hT hO hj hv,
      fun _ hOQ _ _ hj _ _ hv h0 => CellC2.integral_current_grad_off hT hO hOQ hj hv h0⟩

end HDHC
