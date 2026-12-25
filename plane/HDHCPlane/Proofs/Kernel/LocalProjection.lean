import HDHCPlane.Statements.Kernel.LocalProjection
import HDHCPlane.Proofs.Kernel.LocalProjection.Limits
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Lemma `l:meas`: measurable local solutions

Target: `LocalProjection.Stmt`, node S18.

The projection of `ψ₀` on the closure of the solutions exists by Hilbert space theory, and it is a
solution by the classical Caccioppoli inequality. For the measurability the Galerkin approximation
of the text is replaced by a selection: from fixed countable dense families one takes the first
function whose residual is small and whose distance to `ψ₀` is almost minimal. The index of that
function is measurable for the σ-field of `U`, and by Lax-Milgram the selected functions converge
to the projection.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff RealInnerProductSpace

namespace HDHC.Plane

namespace P9

variable (Q : Cube 2) (a : CoeffSpace 2)

/-- The closure in `L²(U)` of the solutions in `H¹(U)`. -/
noncomputable def solClosure : Submodule ℝ (Lp ℝ 2 (volume.restrict Q.toSet)) :=
  ((solSpace Q.isBounded Q.measurableSet a).map
    (comp Q.toSet 0).toLinearMap).topologicalClosure

theorem comp_mem_solClosure {s : Triple Q.toSet}
    (hs : s ∈ solSpace Q.isBounded Q.measurableSet a) : comp Q.toSet 0 s ∈ solClosure Q a :=
  Submodule.le_topologicalClosure _ (Submodule.mem_map_of_mem hs)

theorem exists_solution_near {f : Lp ℝ 2 (volume.restrict Q.toSet)} (hf : f ∈ solClosure Q a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s ∈ solSpace Q.isBounded Q.measurableSet a, ‖f - comp Q.toSet 0 s‖ < ε := by
  rw [solClosure, ← SetLike.mem_coe, Submodule.topologicalClosure_coe,
    Metric.mem_closure_iff] at hf
  obtain ⟨g, hg, hd⟩ := hf ε hε
  obtain ⟨s, hs, rfl⟩ := Submodule.mem_map.1 hg
  rw [dist_eq_norm] at hd
  exact ⟨s, hs, hd⟩

instance : CompleteSpace (solClosure Q a) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The orthogonal projection of `ψ` on the closure of the solutions. -/
noncomputable def proj (ψ : Lp ℝ 2 (volume.restrict Q.toSet)) :
    Lp ℝ 2 (volume.restrict Q.toSet) := (solClosure Q a).starProjection ψ

variable {Q a} {ψ : Lp ℝ 2 (volume.restrict Q.toSet)}

theorem proj_mem : proj Q a ψ ∈ solClosure Q a := Submodule.starProjection_apply_mem _ _

theorem pythagoras {f : Lp ℝ 2 (volume.restrict Q.toSet)} (hf : f ∈ solClosure Q a) :
    ‖ψ - f‖ ^ 2 = ‖ψ - proj Q a ψ‖ ^ 2 + ‖proj Q a ψ - f‖ ^ 2 := by
  have h := Submodule.starProjection_inner_eq_zero (K := solClosure Q a) ψ (proj Q a ψ - f)
    (Submodule.sub_mem _ proj_mem hf)
  have e : ψ - f = (ψ - proj Q a ψ) + (proj Q a ψ - f) := by abel
  rw [e, sq, sq, sq]
  exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h

theorem norm_sub_proj_le {f : Lp ℝ 2 (volume.restrict Q.toSet)} (hf : f ∈ solClosure Q a) :
    ‖ψ - proj Q a ψ‖ ≤ ‖ψ - f‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [pythagoras hf]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- A minimizer in the closure of the solutions is the projection. -/
theorem eq_proj_of_minimal {f : Lp ℝ 2 (volume.restrict Q.toSet)} (hf : f ∈ solClosure Q a)
    (hmin : ∀ s ∈ solSpace Q.isBounded Q.measurableSet a,
      ‖ψ - f‖ ≤ ‖ψ - comp Q.toSet 0 s‖) : f = proj Q a ψ := by
  have h1 : ‖ψ - f‖ ≤ ‖ψ - proj Q a ψ‖ := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨s, hs, h⟩ := exists_solution_near Q a (proj_mem (ψ := ψ)) hε
    refine (hmin s hs).trans ?_
    have h2 := norm_sub_le_norm_sub_add_norm_sub ψ (proj Q a ψ) (comp Q.toSet 0 s)
    linarith
  have h3 := pythagoras (ψ := ψ) hf
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h5 : ‖proj Q a ψ - f‖ ^ 2 ≤ 0 := by linarith
  have h6 : ‖proj Q a ψ - f‖ = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h5 (sq_nonneg _))
  exact (sub_eq_zero.1 (norm_eq_zero.1 h6)).symm

/-! ## Gradients of the limit -/

/-- If solutions `s_n` converge in `L²(U)` to a solution `u ∈ H¹_loc(U)`, and `h_n - s_n → 0`,
then `∇h_n → du` in `L²(K)`. -/
theorem tendsto_grad (hQ : 0 < Q.side) {K : Set (Vec 2)} (hK : IsCompact K) (hKQ : K ⊆ Q.toSet)
    {u : Vec 2 → ℝ} {du : Vec 2 → Vec 2} (hloc : IsH1Loc Q.toSet u du)
    (hsol : IsWeakSol a.field Q.toSet du) (hu : MemLp u 2 (volume.restrict Q.toSet))
    {s h : ℕ → Triple Q.toSet} (hs : ∀ n, s n ∈ solSpace Q.isBounded Q.measurableSet a)
    (hlim : Tendsto (fun n => comp Q.toSet 0 (s n)) atTop (𝓝 (hu.toLp u)))
    (hh : Tendsto (fun n => ‖h n - s n‖) atTop (𝓝 0)) (i : Fin 2) :
    Tendsto (fun n => ∫ x in K, (du x i - gradOf (h n) x i) ^ 2) atTop (𝓝 0) := by
  obtain ⟨C, hC, hcac⟩ := exists_grad_sub_le hQ a hK hKQ
  have h1 : Tendsto (fun n => 2 * (C * ‖hu.toLp u - comp Q.toSet 0 (s n)‖ ^ 2) +
      2 * ‖h n - s n‖ ^ 2) atTop (𝓝 0) := by
    have h2 := tendsto_iff_norm_sub_tendsto_zero.1 hlim
    simp only [norm_sub_rev _ (hu.toLp u)] at h2
    have h3 := (((h2.pow 2).const_mul C).const_mul 2).add ((hh.pow 2).const_mul 2)
    simpa using h3
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) h1
  obtain ⟨hi, hb⟩ := hcac u du hloc hsol hu (s n) (hs n) i
  have hm : MemLp (fun x => gradOf (s n) x i - gradOf (h n) x i) 2
      (volume.restrict Q.toSet) :=
    (memLp_grad_gradOf (s n) i).sub (memLp_grad_gradOf (h n) i)
  have hi2 : IntegrableOn (fun x => (gradOf (s n) x i - gradOf (h n) x i) ^ 2) Q.toSet :=
    hm.integrable_sq
  have h2 : ∫ x in K, (gradOf (s n) x i - gradOf (h n) x i) ^ 2 ≤ ‖h n - s n‖ ^ 2 := by
    refine (setIntegral_mono_set hi2 (ae_of_all _ fun _ => sq_nonneg _)
      hKQ.eventuallyLE).trans ?_
    have h3 : ∫ x in Q.toSet, (gradOf (s n) x i - gradOf (h n) x i) ^ 2 =
        ‖comp Q.toSet i.succ (s n - h n)‖ ^ 2 := by
      rw [real_norm_sq, map_sub]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (comp Q.toSet i.succ (s n)) (comp Q.toSet i.succ (h n))]
        with x hx
      rw [hx]
      rfl
    rw [h3, norm_sub_rev (h n)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_comp_le _ _) 2
  have hi3 : IntegrableOn (fun x => (gradOf (s n) x i - gradOf (h n) x i) ^ 2) K :=
    IntegrableOn.mono_set hi2 hKQ
  have hsum : ∫ x in K, (du x i - gradOf (h n) x i) ^ 2 ≤
      ∫ x in K, (2 * (du x i - gradOf (s n) x i) ^ 2 +
        2 * (gradOf (s n) x i - gradOf (h n) x i) ^ 2) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      ((hi.const_mul 2).add (hi3.const_mul 2)) (ae_of_all _ fun x => ?_)
    dsimp only
    nlinarith [sq_nonneg (du x i - gradOf (s n) x i - (gradOf (s n) x i - gradOf (h n) x i))]
  rw [integral_add (hi.const_mul 2) (hi3.const_mul 2), integral_const_mul,
    integral_const_mul] at hsum
  linarith

/-! ## Existence -/

/-- The projection has a representative in `H¹_loc(U)` that is a solution. -/
theorem exists_grad_proj (hQ : 0 < Q.side) (ψ : Lp ℝ 2 (volume.restrict Q.toSet)) :
    ∃ du : Vec 2 → Vec 2, IsH1Loc Q.toSet (fun x => proj Q a ψ x) du ∧
      IsWeakSol a.field Q.toSet du := by
  set p := proj Q a ψ with hp
  have hseq : ∀ n : ℕ, ∃ s ∈ solSpace Q.isBounded Q.measurableSet a,
      ‖p - comp Q.toSet 0 s‖ < 1 / (n + 1) := fun n =>
    exists_solution_near Q a proj_mem Nat.one_div_pos_of_nat
  choose s hs hsp using hseq
  have hlim : Tendsto (fun n => comp Q.toSet 0 (s n)) atTop (𝓝 p) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [norm_sub_rev]
    exact (hsp n).le
  -- the exhaustion by closed cubes
  set θ : ℕ → ℝ := fun m => 1 - 1 / (m + 2) with hθ
  have hθ1 : ∀ m, θ m < 1 := fun m => sub_lt_self _ (by positivity)
  have hθmono : Monotone θ := by
    intro m n h
    have : (m : ℝ) ≤ n := Nat.cast_le.2 h
    simp only [hθ]
    gcongr
  set K : ℕ → Set (Vec 2) := fun m => closedShrink Q (θ m) with hK
  have hKc : ∀ m, IsCompact (K m) := fun m => isCompact_closedShrink _ _
  have hKQ : ∀ m, K m ⊆ Q.toSet := fun m => closedShrink_subset_toSet hQ (hθ1 m)
  have hKmono : ∀ m n, m ≤ n → K m ⊆ K n := by
    intro m n h x hx i hi
    have h1 := hx i hi
    have h2 := mul_le_mul_of_nonneg_right (hθmono h) hQ.le
    exact ⟨le_trans (by linarith) h1.1, h1.2.trans (by linarith)⟩
  have hexh : ∀ L : Set (Vec 2), IsCompact L → L ⊆ Q.toSet → ∃ m, L ⊆ K m := by
    intro L hL hLQ
    obtain ⟨t, -, ht1, hLt⟩ := exists_subset_closedShrink hQ hL hLQ
    have h1 : Tendsto θ atTop (𝓝 1) := by
      have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)
      have h3 := h2.const_sub 1
      rw [sub_zero] at h3
      refine h3.congr fun n => ?_
      simp only [hθ, Function.comp, Nat.cast_add, Nat.cast_one]
      ring
    obtain ⟨m, hm⟩ := (h1.eventually_const_lt ht1).exists
    refine ⟨m, hLt.trans fun x hx i hi => ?_⟩
    have h4 := hx i hi
    have h5 := mul_lt_mul_of_pos_right hm hQ
    exact ⟨le_trans (by linarith) h4.1, h4.2.trans (by linarith)⟩
  have hfin : ∀ m, IsFiniteMeasure (volume.restrict (K m)) := fun m => ⟨by
    rw [Measure.restrict_apply_univ]
    exact (hKc m).measure_lt_top⟩
  -- the gradients are Cauchy on every cube of the exhaustion
  have hmem : ∀ (m n : ℕ) (i : Fin 2),
      MemLp (fun x => gradOf (s n) x i) 2 (volume.restrict (K m)) := fun m n i =>
    (memLp_grad_gradOf (s n) i).mono_measure (Measure.restrict_mono (hKQ m) le_rfl)
  have hcauchy : ∀ (m : ℕ) (i : Fin 2), ∃ g : Lp ℝ 2 (volume.restrict (K m)),
      Tendsto (fun n => (hmem m n i).toLp _) atTop (𝓝 g) := by
    intro m i
    refine cauchySeq_tendsto_of_complete ?_
    obtain ⟨C, hC, hcac⟩ := exists_grad_sub_le hQ a (hKc m) (hKQ m)
    have hbound : ∀ n l, ‖(hmem m n i).toLp _ - (hmem m l i).toLp _‖ ≤
        √C * ‖comp Q.toSet 0 (s l) - comp Q.toSet 0 (s n)‖ := by
      intro n l
      have hmemQ : MemLp (fun x => comp Q.toSet 0 (s l) x) 2 (volume.restrict Q.toSet) :=
        Lp.memLp _
      have h1 := (hcac _ _ (isH1Loc_of_mem_sobolev (hs l).1)
        (isWeakSol_of_mem_solSpace _ _ a (hs l)) hmemQ (s n) (hs n) i).2
      rw [Lp.toLp_coeFn] at h1
      have h2 : MemLp (fun x => gradOf (s n) x i - gradOf (s l) x i) 2
          (volume.restrict (K m)) := (hmem m n i).sub (hmem m l i)
      rw [show (hmem m n i).toLp _ - (hmem m l i).toLp _ = h2.toLp _ from
        (MemLp.toLp_sub _ _).symm, norm_toLp_eq_intNorm, intNorm]
      refine (Real.sqrt_le_sqrt (le_trans (le_of_eq ?_) h1)).trans (le_of_eq ?_)
      · exact integral_congr_ae (ae_of_all _ fun x => by ring)
      · rw [Real.sqrt_mul hC, Real.sqrt_sq (norm_nonneg _)]
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have h1 := Metric.cauchySeq_iff.1 hlim.cauchySeq (ε / (√C + 1)) (by positivity)
    obtain ⟨N, hN⟩ := h1
    refine ⟨N, fun n hn l hl => ?_⟩
    rw [dist_eq_norm]
    have h2 := hN l hl n hn
    rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at h2
    refine (hbound n l).trans_lt (lt_of_le_of_lt ?_ h2)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
  choose g hg using hcauchy
  have hsq : ∀ (m : ℕ) (i : Fin 2),
      Tendsto (fun n => ∫ x in K m, (g m i x - gradOf (s n) x i) ^ 2) atTop (𝓝 0) := by
    intro m i
    have h1 := (tendsto_iff_norm_sub_tendsto_zero.1 (hg m i)).pow 2
    rw [zero_pow two_ne_zero] at h1
    refine h1.congr fun n => ?_
    rw [norm_sub_rev, real_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (g m i) ((hmem m n i).toLp _), (hmem m n i).coeFn_toLp]
      with x h2 h3
    rw [h2, Pi.sub_apply, h3]
  have hcompat : ∀ (m n : ℕ) (i : Fin 2), m ≤ n →
      ∀ᵐ x ∂volume.restrict (K m), g m i x = g n i x := by
    intro m n i hmn
    have hgn : MemLp (fun x => g n i x) 2 (volume.restrict (K m)) :=
      (Lp.memLp (g n i)).mono_measure (Measure.restrict_mono (hKmono m n hmn) le_rfl)
    have h1 : Tendsto (fun l => (hmem m l i).toLp _) atTop (𝓝 (hgn.toLp _)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h2 := (hsq n i).sqrt
      rw [Real.sqrt_zero] at h2
      refine squeeze_zero (fun _ => norm_nonneg _) (fun l => ?_) h2
      have h3 : MemLp (fun x => gradOf (s l) x i - g n i x) 2 (volume.restrict (K m)) :=
        (hmem m l i).sub hgn
      rw [show (hmem m l i).toLp _ - hgn.toLp _ = h3.toLp _ from (MemLp.toLp_sub _ _).symm,
        norm_toLp_eq_intNorm, intNorm_sub_comm]
      refine Real.sqrt_le_sqrt (setIntegral_mono_set ?_ (ae_of_all _ fun _ => sq_nonneg _)
        (hKmono m n hmn).eventuallyLE)
      exact ((Lp.memLp (g n i)).sub (hmem n l i)).integrable_sq
    have h4 := tendsto_nhds_unique (hg m i) h1
    rw [h4]
    exact hgn.coeFn_toLp
  -- one function for all cubes
  classical
  set du : Vec 2 → Vec 2 := fun x i =>
    if h : ∃ m, x ∈ K m then g (Nat.find h) i x else 0 with hdu
  have hae : ∀ (m : ℕ) (i : Fin 2), (fun x => du x i) =ᵐ[volume.restrict (K m)] g m i := by
    intro m i
    have h1 : ∀ᵐ x ∂volume.restrict (K m), ∀ l ≤ m, x ∈ K l → g l i x = g m i x := by
      refine ae_all_iff.2 fun l => ?_
      by_cases hl : l ≤ m
      · have h2 := (ae_restrict_iff' (hKc l).measurableSet).1 (hcompat l m i hl)
        filter_upwards [ae_restrict_of_ae h2] with x hx _ using hx
      · exact ae_of_all _ fun x h => absurd h hl
    filter_upwards [h1, ae_restrict_mem (hKc m).measurableSet] with x hx hxm
    have hex : ∃ m, x ∈ K m := ⟨m, hxm⟩
    simp only [hdu, dite_eq_left hex]
    exact hx _ (Nat.find_min' hex hxm) (Nat.find_spec hex)
  have hdumem : ∀ (m : ℕ) (i : Fin 2), MemLp (fun x => du x i) 2 (volume.restrict (K m)) :=
    fun m i => (Lp.memLp (g m i)).ae_eq (hae m i).symm
  have hdulim : ∀ (m : ℕ) (i : Fin 2),
      Tendsto (fun n => ∫ x in K m, (du x i - gradOf (s n) x i) ^ 2) atTop (𝓝 0) := by
    intro m i
    refine (hsq m i).congr fun n => integral_congr_ae ?_
    filter_upwards [hae m i] with x hx
    rw [hx]
  -- a compact set carries the limit
  have hL : ∀ L : Set (Vec 2), IsCompact L → L ⊆ Q.toSet →
      (∀ i, MemLp (fun x => du x i) 2 (volume.restrict L)) ∧
      ∀ i : Fin 2, Tendsto (fun n => ∫ x in L, (du x i - gradOf (s n) x i) ^ 2) atTop (𝓝 0) := by
    intro L hL hLQ
    obtain ⟨m, hm⟩ := hexh L hL hLQ
    refine ⟨fun i => (hdumem m i).mono_measure (Measure.restrict_mono hm le_rfl), fun i => ?_⟩
    refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_)
      (hdulim m i)
    have hmn : MemLp (fun x => du x i - gradOf (s n) x i) 2 (volume.restrict (K m)) :=
      (hdumem m i).sub (hmem m n i)
    exact setIntegral_mono_set hmn.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)
      hm.eventuallyLE
  have hweak : ∀ (i : Fin 2) (φ : Vec 2 → ℝ), IsLocalTest Q.toSet φ →
      ∫ x in Q.toSet, p x * fderiv ℝ φ x (Pi.single i 1) = -∫ x in Q.toSet, du x i * φ x := by
    intro i φ hφ
    obtain ⟨hm, ht⟩ := hL (tsupport φ) hφ.hasCompactSupport.isCompact hφ.tsupport_subset
    obtain ⟨B, hB⟩ := hφ.hasCompactSupport.exists_bound_of_continuous hφ.contDiff.continuous
    have h1 := (tendsto_weighted a hφ.hasCompactSupport.isCompact hφ.tsupport_subset hm ht
      hφ.contDiff.continuous.aestronglyMeasurable hB
      (fun x hx => image_eq_zero_of_notMem_tsupport hx) i).1
    have h3 : Tendsto (fun n => ∫ x in Q.toSet, comp Q.toSet 0 (s n) x *
        fderiv ℝ φ x (Pi.single i 1)) atTop
        (𝓝 (∫ x in Q.toSet, p x * fderiv ℝ φ x (Pi.single i 1))) := by
      have h4 : Continuous fun f : Lp ℝ 2 (volume.restrict Q.toSet) =>
          ⟪f, (memLp_dtest hφ i).toLp _⟫ := continuous_id.inner continuous_const
      have e : ∀ f : Lp ℝ 2 (volume.restrict Q.toSet),
          ⟪f, (memLp_dtest hφ i).toLp _⟫ =
            ∫ x in Q.toSet, f x * fderiv ℝ φ x (Pi.single i 1) := by
        intro f
        rw [real_inner_eq]
        refine integral_congr_ae ?_
        filter_upwards [(memLp_dtest hφ i).coeFn_toLp] with x hx
        rw [hx]
      have h5 := (h4.tendsto p).comp hlim
      simp only [e] at h5
      exact h5
    have h6 : ∀ n, ∫ x in Q.toSet, comp Q.toSet 0 (s n) x * fderiv ℝ φ x (Pi.single i 1) =
        -∫ x in tsupport φ, φ x * gradOf (s n) x i := by
      intro n
      rw [(hs n).1 i φ hφ]
      congr 1
      have e1 : ∫ x in Q.toSet, comp Q.toSet i.succ (s n) x * φ x =
          ∫ x in Q.toSet, φ x * gradOf (s n) x i :=
        integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
      rw [e1, setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport φ) fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hx (hφ.tsupport_subset h), zero_mul]
    have h7 := tendsto_nhds_unique (h3.congr h6) h1.neg
    rw [h7]
    congr 1
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Q.toSet) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (hφ.tsupport_subset h), mul_zero]]
    exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  refine ⟨du, ⟨fun L _ hLQ => (Lp.memLp p).mono_measure (Measure.restrict_mono hLQ le_rfl),
    fun L hLc hLQ => MemLp.of_eval (hL L hLc hLQ).1,
    fun i φ hφ hc hsupp => hweak i φ ⟨hφ, hc, hsupp⟩⟩, fun φ hφ => ?_⟩
  -- the equation
  set L := tsupport φ with hLdef
  have hLc : IsCompact L := hφ.hasCompactSupport.isCompact
  have hLQ : L ⊆ Q.toSet := hφ.tsupport_subset
  obtain ⟨hm, ht⟩ := hL L hLc hLQ
  have hd0 : ∀ (i : Fin 2) (x : Vec 2), x ∉ L → grad φ x i = 0 := by
    intro i x hx
    simp [grad, fderiv_of_notMem_tsupport ℝ hx]
  have hdc : ∀ i : Fin 2, Continuous fun x => grad φ x i := fun i =>
    (hφ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdb : ∀ i : Fin 2, ∃ B : ℝ, ∀ x, |grad φ x i| ≤ B := fun i =>
    (hφ.hasCompactSupport.fderiv_apply ℝ (Pi.single i 1)).exists_bound_of_continuous (hdc i)
  have h1 : ∀ i : Fin 2, Tendsto (fun n => ∑ l : Fin 2, ∫ x in L,
      a.field x i l * (grad φ x i * gradOf (s n) x l)) atTop
      (𝓝 (∫ x, grad φ x i * matVecMul (a.field x) (du x) i)) := by
    intro i
    obtain ⟨B, hB⟩ := hdb i
    exact (tendsto_weighted a hLc hLQ hm ht (hdc i).aestronglyMeasurable hB (hd0 i) i).2
  have h2 := tendsto_finsetSum (Finset.univ : Finset (Fin 2)) fun i _ => h1 i
  have hfl : ∀ (g : Vec 2 → Vec 2) (i : Fin 2), (∀ j, MemLp (fun x => g x j) 2
      (volume.restrict L)) → Integrable (fun x => grad φ x i * matVecMul (a.field x) (g x) i)
      (volume.restrict L) := by
    intro g i hg
    have : IsFiniteMeasure (volume.restrict L) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact hLc.measure_lt_top⟩
    obtain ⟨B, hB⟩ := hdb i
    exact ((memLp_flux a hLc.isBounded hLc.measurableSet hg i).integrable one_le_two).bdd_mul
      (hdc i).aestronglyMeasurable (ae_of_all _ hB)
  have hsum : ∀ (g : Vec 2 → Vec 2), (∀ j, MemLp (fun x => g x j) 2 (volume.restrict L)) →
      ∫ x in Q.toSet, vecDot (matVecMul (a.field x) (g x)) (grad φ x) =
        ∑ i : Fin 2, ∫ x in L, grad φ x i * matVecMul (a.field x) (g x) i := by
    intro g hg
    have h0 : ∀ x, x ∉ L → vecDot (matVecMul (a.field x) (g x)) (grad φ x) = 0 := by
      intro x hx
      simp [vecDot, hd0 _ x hx]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Q.toSet) fun x hx =>
        h0 x fun h => hx (hLQ h),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := L) h0,
      ← integral_finsetSum _ fun i _ => hfl g i hg]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hsmem : ∀ n j, MemLp (fun x => gradOf (s n) x j) 2 (volume.restrict L) := fun n j =>
    (memLp_grad_gradOf (s n) j).mono_measure (Measure.restrict_mono hLQ le_rfl)
  have h3 : ∀ n, ∑ i : Fin 2, ∑ l : Fin 2, ∫ x in L,
      a.field x i l * (grad φ x i * gradOf (s n) x l) = 0 := by
    intro n
    have h4 := isWeakSol_of_mem_solSpace _ _ a (hs n) φ hφ
    rw [hsum _ (hsmem n)] at h4
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h4
    have hint : ∀ l : Fin 2, Integrable
        (fun x => a.field x i l * (grad φ x i * gradOf (s n) x l)) (volume.restrict L) := by
      intro l
      have : IsFiniteMeasure (volume.restrict L) := ⟨by
        rw [Measure.restrict_apply_univ]
        exact hLc.measure_lt_top⟩
      obtain ⟨B, hB⟩ := hdb i
      have h5 : Integrable (fun x => grad φ x i * gradOf (s n) x l) (volume.restrict L) :=
        ((hsmem n l).integrable one_le_two).bdd_mul (hdc i).aestronglyMeasurable
          (ae_of_all _ hB)
      exact h5.mul_of_top_right (memLp_top_entry a hLc.isBounded hLc.measurableSet i l)
    rw [← integral_finsetSum _ fun l _ => hint l]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [matVecMul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have h6 := tendsto_nhds_unique (h2.congr h3) tendsto_const_nhds
  have hdm : ∀ j, MemLp (fun x => du x j) 2 (volume.restrict L) := hm
  rw [hsum du hdm, ← h6]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [hd0 i x hx, zero_mul]

/-! ## The measurable selection -/

variable (Q) in
/-- The residual of `h` against the test functions `ζ l` is at most `δ`. -/
def Small (a : CoeffSpace 2) (ζ : ℕ → sobolevZero Q.toSet) (δ : ℝ) (h : Triple Q.toSet) :
    Prop :=
  ∀ l, |form Q.isBounded Q.measurableSet a h (ζ l)| ≤ δ * ‖(ζ l : Triple Q.toSet)‖

variable (Q) in
/-- `ξ k` has a small residual, and its distance to `ψ` is almost minimal among these. -/
def Good (a : CoeffSpace 2) (ζ : ℕ → sobolevZero Q.toSet) (ξ : ℕ → Triple Q.toSet)
    (ψ : Lp ℝ 2 (volume.restrict Q.toSet)) (n k : ℕ) : Prop :=
  Small Q a ζ (1 / (n + 1)) (ξ k) ∧ ∀ k', Small Q a ζ (1 / (n + 1)) (ξ k') →
    ‖ψ - comp Q.toSet 0 (ξ k)‖ < ‖ψ - comp Q.toSet 0 (ξ k')‖ + 1 / (n + 1)

variable {ζ : ℕ → sobolevZero Q.toSet} {ξ : ℕ → Triple Q.toSet}

theorem exists_small_near
    (hξ : ∀ h ∈ sobolev Q.toSet, ∀ ε : ℝ, 0 < ε → ∃ k, ‖ξ k - h‖ < ε)
    {s : Triple Q.toSet} (hs : s ∈ solSpace Q.isBounded Q.measurableSet a) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) : ∃ k, Small Q a ζ δ (ξ k) ∧ ‖ξ k - s‖ < ε := by
  have key : ∀ B : Triple Q.toSet →L[ℝ] Triple Q.toSet →L[ℝ] ℝ,
      (∀ l, B s (ζ l) = 0) → ∃ k, (∀ l, |B (ξ k) (ζ l)| ≤ δ * ‖(ζ l : Triple Q.toSet)‖) ∧
        ‖ξ k - s‖ < ε := by
    intro B h0
    have hη : 0 < min ε (δ / (‖B‖ + 1)) := lt_min hε (by positivity)
    obtain ⟨k, hk⟩ := hξ s hs.1 _ hη
    refine ⟨k, fun l => ?_, hk.trans_le (min_le_left _ _)⟩
    have e : B (ξ k) (ζ l) = B (ξ k - s) (ζ l) := by
      rw [map_sub, sub_apply, h0, sub_zero]
    rw [e, ← Real.norm_eq_abs]
    refine (B.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h1 : ‖ξ k - s‖ ≤ δ / (‖B‖ + 1) := (hk.trans_le (min_le_right _ _)).le
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [norm_nonneg B, norm_nonneg (ξ k - s)]
  exact key _ fun l => hs.2 _ (ζ l).2

theorem exists_good (hξ : ∀ h ∈ sobolev Q.toSet, ∀ ε : ℝ, 0 < ε → ∃ k, ‖ξ k - h‖ < ε)
    (ψ : Lp ℝ 2 (volume.restrict Q.toSet)) (n : ℕ) : ∃ k, Good Q a ζ ξ ψ n k := by
  have hn : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
  obtain ⟨k₀, hk₀, -⟩ := exists_small_near (a := a) (ζ := ζ) hξ (Submodule.zero_mem _) hn
    one_pos
  set S : Set ℝ := (fun k => ‖ψ - comp Q.toSet 0 (ξ k)‖) '' {k | Small Q a ζ (1 / (n + 1)) (ξ k)}
    with hS
  have hne : S.Nonempty := ⟨_, k₀, hk₀, rfl⟩
  have hbdd : BddBelow S := ⟨0, by rintro _ ⟨k, -, rfl⟩; exact norm_nonneg _⟩
  obtain ⟨t, ⟨k, hk, rfl⟩, ht⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf S) hn)
  refine ⟨k, hk, fun k' hk' => ht.trans_le ?_⟩
  exact add_le_add (csInf_le hbdd ⟨k', hk', rfl⟩) le_rfl

theorem measurable_form (f g : Triple Q.toSet) :
    Measurable[coeffSigma 2 Q.toSet] fun a : CoeffSpace 2 =>
      form Q.isBounded Q.measurableSet a f g := by
  let _ : MeasurableSpace (CoeffSpace 2) := coeffSigma 2 Q.toSet
  have e : (fun a : CoeffSpace 2 => form Q.isBounded Q.measurableSet a f g) =
      fun a => ∑ i : Fin 2, ∑ j : Fin 2, ∫ x in Q.toSet, a.field x i j *
        (comp Q.toSet j.succ f x * comp Q.toSet i.succ g x) :=
    funext fun a => form_apply _ _ _ _ _
  rw [e]
  refine Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => ?_
  exact measurable_pairing i j ((Lp.memLp _).integrable_mul (Lp.memLp _))

theorem measurableSet_small (δ : ℝ) (h : Triple Q.toSet) :
    MeasurableSet[coeffSigma 2 Q.toSet] {a : CoeffSpace 2 | Small Q a ζ δ h} := by
  let _ : MeasurableSpace (CoeffSpace 2) := coeffSigma 2 Q.toSet
  simp only [Small, ofPred_forall]
  refine MeasurableSet.iInter fun l => ?_
  exact measurableSet_le (continuous_abs.measurable.comp (measurable_form h (ζ l)))
    measurable_const

theorem measurableSet_good (ψ : Lp ℝ 2 (volume.restrict Q.toSet)) (n k : ℕ) :
    MeasurableSet[coeffSigma 2 Q.toSet] {a : CoeffSpace 2 | Good Q a ζ ξ ψ n k} := by
  let _ : MeasurableSpace (CoeffSpace 2) := coeffSigma 2 Q.toSet
  have e : {a : CoeffSpace 2 | Good Q a ζ ξ ψ n k} =
      {a | Small Q a ζ (1 / (n + 1)) (ξ k)} ∩ ⋂ k', {a | Small Q a ζ (1 / (n + 1)) (ξ k') →
        ‖ψ - comp Q.toSet 0 (ξ k)‖ < ‖ψ - comp Q.toSet 0 (ξ k')‖ + 1 / (n + 1)} := by
    ext a
    simp only [Good, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [e]
  refine (measurableSet_small _ _).inter (MeasurableSet.iInter fun k' => ?_)
  by_cases h : ‖ψ - comp Q.toSet 0 (ξ k)‖ < ‖ψ - comp Q.toSet 0 (ξ k')‖ + 1 / (n + 1)
  · simp only [h, implies_true, ofPred_true, MeasurableSet.univ]
  · simp only [h, imp_false]
    exact (measurableSet_small _ _).compl

theorem abs_form_le_of_small (hζ : DenseRange ζ) {δ : ℝ} {h : Triple Q.toSet}
    (hsm : Small Q a ζ δ h) :
    ∀ v ∈ sobolevZero Q.toSet, |form Q.isBounded Q.measurableSet a h v| ≤ δ * ‖v‖ := by
  intro v hv
  have key : ∀ B : Triple Q.toSet →L[ℝ] ℝ, (∀ l, |B (ζ l)| ≤ δ * ‖(ζ l : Triple Q.toSet)‖) →
      |B v| ≤ δ * ‖v‖ := by
    intro B hB
    have hcl : IsClosed {w : sobolevZero Q.toSet |
        |B (w : Triple Q.toSet)| ≤ δ * ‖(w : Triple Q.toSet)‖} :=
      isClosed_le (continuous_abs.comp (B.continuous.comp continuous_subtype_val))
        (continuous_const.mul continuous_subtype_val.norm)
    have h2 := closure_minimal (s := range ζ) (by rintro _ ⟨l, rfl⟩; exact hB l) hcl
    rw [hζ.closure_range] at h2
    exact h2 (mem_univ (⟨v, hv⟩ : sobolevZero Q.toSet))
  exact key _ hsm

theorem exists_solution_of_small (hζ : DenseRange ζ) {c : ℝ} (hc : 0 < c)
    (hco : ∀ v ∈ sobolevZero Q.toSet, c * ‖v‖ ^ 2 ≤ form Q.isBounded Q.measurableSet a v v)
    {δ : ℝ} (hδ : 0 ≤ δ) {h : Triple Q.toSet} (hh : h ∈ sobolev Q.toSet)
    (hsm : Small Q a ζ δ h) :
    ∃ s ∈ solSpace Q.isBounded Q.measurableSet a, ‖h - s‖ ≤ δ / c := by
  obtain ⟨s, hs, hd⟩ := exists_near_solution Q.isBounded Q.measurableSet a hc hco hh hδ
    (abs_form_le_of_small hζ hsm)
  exact ⟨s, hs, hd⟩

/-- Functions close to solutions, with small residual and almost minimal distance to `ψ`, give
solutions that converge to the projection of `ψ`. -/
theorem tendsto_of_good (hξ : ∀ h ∈ sobolev Q.toSet, ∀ ε : ℝ, 0 < ε → ∃ k, ‖ξ k - h‖ < ε)
    {ψ : Lp ℝ 2 (volume.restrict Q.toSet)} {k : ℕ → ℕ}
    (hk : ∀ n, Good Q a ζ ξ ψ n (k n)) {s : ℕ → Triple Q.toSet}
    (hs : ∀ n, s n ∈ solSpace Q.isBounded Q.measurableSet a) {η : ℕ → ℝ}
    (hη : Tendsto η atTop (𝓝 0)) (hsn : ∀ n, ‖ξ (k n) - s n‖ ≤ η n) :
    Tendsto (fun n => comp Q.toSet 0 (s n)) atTop (𝓝 (proj Q a ψ)) := by
  set p := proj Q a ψ with hp
  set d := ‖ψ - p‖ with hd
  have hupper : ∀ n : ℕ, ‖ψ - comp Q.toSet 0 (s n)‖ ≤ d + (1 / (n + 1) + η n) := by
    intro n
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨t, ht, htp⟩ := exists_solution_near Q a (proj_mem (ψ := ψ)) (half_pos hε)
    rw [← hp] at htp
    have hn : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
    obtain ⟨k', hk', hkt⟩ := exists_small_near (a := a) (ζ := ζ) hξ ht hn (half_pos hε)
    have h1 := (hk n).2 k' hk'
    have h2 : ‖ψ - comp Q.toSet 0 (ξ k')‖ ≤ d + ε := by
      have h3 := norm_sub_le_norm_sub_add_norm_sub ψ p (comp Q.toSet 0 (ξ k'))
      have h4 := norm_sub_le_norm_sub_add_norm_sub p (comp Q.toSet 0 t) (comp Q.toSet 0 (ξ k'))
      have h5 : ‖comp Q.toSet 0 t - comp Q.toSet 0 (ξ k')‖ ≤ ‖ξ k' - t‖ := by
        rw [norm_sub_rev, ← map_sub]
        exact norm_comp_le _ _
      linarith
    have h6 := norm_sub_le_norm_sub_add_norm_sub ψ (comp Q.toSet 0 (ξ (k n)))
      (comp Q.toSet 0 (s n))
    have h7 : ‖comp Q.toSet 0 (ξ (k n)) - comp Q.toSet 0 (s n)‖ ≤ η n := by
      rw [← map_sub]
      exact (norm_comp_le _ _).trans (hsn n)
    linarith
  have hnorm : Tendsto (fun n => ‖ψ - comp Q.toSet 0 (s n)‖) atTop (𝓝 d) := by
    have h1 : Tendsto (fun n : ℕ => d + (1 / (n + 1) + η n)) atTop (𝓝 d) := by
      have h2 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h3 := (h2.add hη).const_add d
      simpa only [add_zero] using h3
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
      (fun n => norm_sub_proj_le (comp_mem_solClosure Q a (hs n))) hupper
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun n => √(‖ψ - comp Q.toSet 0 (s n)‖ ^ 2 - d ^ 2)) atTop (𝓝 0) := by
    have h2 := ((hnorm.pow 2).sub_const (d ^ 2)).sqrt
    rwa [sub_self, Real.sqrt_zero] at h2
  refine h1.congr fun n => ?_
  rw [pythagoras (comp_mem_solClosure Q a (hs n)), ← hp, ← hd, add_sub_cancel_left,
    Real.sqrt_sq (norm_nonneg _), norm_sub_rev]

/-- **The selection.** There is a countable family of functions of `H¹(U)` and, for each `n`, an
index that depends measurably on the restriction of the field to `U`, such that the selected
functions are close to solutions that converge to the projection of `ψ`. -/
theorem exists_selection (hQ : 0 < Q.side) (ψ : Lp ℝ 2 (volume.restrict Q.toSet)) :
    ∃ (ξ : ℕ → Triple Q.toSet) (m : ℕ → CoeffSpace 2 → ℕ),
      (∀ n, Measurable[coeffSigma 2 Q.toSet] (m n)) ∧
      ∀ a : CoeffSpace 2, ∃ s : ℕ → Triple Q.toSet,
        (∀ n, s n ∈ solSpace Q.isBounded Q.measurableSet a) ∧
        Tendsto (fun n => comp Q.toSet 0 (s n)) atTop (𝓝 (proj Q a ψ)) ∧
        Tendsto (fun n => ‖ξ (m n a) - s n‖) atTop (𝓝 0) := by
  classical
  have : Fact ((2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞)) := ⟨ENNReal.ofNat_ne_top⟩
  have hU : Homogenization.IsOpenBoundedConvexDomain Q.toSet := (Q.domain hQ).isDomain
  have : Nonempty (sobolev Q.toSet) := ⟨0⟩
  have : Nonempty (sobolevZero Q.toSet) := ⟨0⟩
  obtain ⟨ξ₀, hξ₀⟩ := TopologicalSpace.exists_dense_seq (sobolev Q.toSet)
  obtain ⟨ζ, hζ⟩ := TopologicalSpace.exists_dense_seq (sobolevZero Q.toSet)
  set ξ : ℕ → Triple Q.toSet := fun k => (ξ₀ k : Triple Q.toSet) with hξdef
  have hξ : ∀ h ∈ sobolev Q.toSet, ∀ ε : ℝ, 0 < ε → ∃ k, ‖ξ k - h‖ < ε := by
    intro h hh ε hε
    obtain ⟨k, hk⟩ := hξ₀.exists_dist_lt ⟨h, hh⟩ hε
    rw [dist_comm, Subtype.dist_eq, dist_eq_norm] at hk
    exact ⟨k, hk⟩
  have hex : ∀ (n : ℕ) (a : CoeffSpace 2), ∃ k, Good Q a ζ ξ ψ n k := fun n a =>
    exists_good hξ ψ n
  refine ⟨ξ, fun n a => Nat.find (hex n a), fun n => ?_, fun a => ?_⟩
  · let _ : MeasurableSpace (CoeffSpace 2) := coeffSigma 2 Q.toSet
    exact measurable_find (fun a => hex n a) fun k => measurableSet_good ψ n k
  obtain ⟨c, hc, hco⟩ := exists_coercive Q.isBounded Q.measurableSet a hU
  have hsel : ∀ n, Good Q a ζ ξ ψ n (Nat.find (hex n a)) := fun n => Nat.find_spec (hex n a)
  have hsol : ∀ n : ℕ, ∃ s ∈ solSpace Q.isBounded Q.measurableSet a,
      ‖ξ (Nat.find (hex n a)) - s‖ ≤ 1 / (n + 1) / c := fun n =>
    exists_solution_of_small hζ hc hco (by positivity) (ξ₀ (Nat.find (hex n a))).2 (hsel n).1
  choose s hs hsn using hsol
  have hη : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) / c) atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const c
    rwa [zero_div] at h1
  exact ⟨s, hs, tendsto_of_good hξ hsel hs hη hsn,
    squeeze_zero (fun _ => norm_nonneg _) hsn hη⟩

end P9

open P9 in
/-- S18, `l:meas`. -/
theorem LocalProjection.proof : LocalProjection.Stmt := by
  intro Q hQ e c₀
  set ψ₀ : Vec 2 → ℝ := fun x => vecDot e x + c₀ with hψ₀
  have hfin : IsFiniteMeasure (volume.restrict Q.toSet) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact Q.isBounded.measure_lt_top⟩
  have hψc : Continuous ψ₀ := by
    refine (continuous_finsetSum _ fun i _ => ?_).add continuous_const
    exact continuous_const.mul (continuous_apply i)
  have hψm : MemLp ψ₀ 2 (volume.restrict Q.toSet) := by
    obtain ⟨B, hB⟩ := (isCompact_closedShrink Q 1).exists_bound_of_continuousOn
      hψc.continuousOn
    refine MemLp.of_bound hψc.aestronglyMeasurable B ?_
    filter_upwards [ae_restrict_mem Q.measurableSet] with x hx
    refine hB x fun i _ => ?_
    have h := hx i
    rw [one_mul]
    exact ⟨h.1.le, h.2.le⟩
  set ψ := hψm.toLp ψ₀ with hψ
  have hdist : ∀ (f : Vec 2 → ℝ) (hf : MemLp f 2 (volume.restrict Q.toSet)),
      intNorm Q.toSet (fun x => ψ₀ x - f x) = ‖ψ - hf.toLp f‖ := by
    intro f hf
    have h : MemLp (fun x => ψ₀ x - f x) 2 (volume.restrict Q.toSet) := hψm.sub hf
    rw [← norm_toLp_eq_intNorm h, hψ, show h.toLp (fun x => ψ₀ x - f x) =
      hψm.toLp ψ₀ - hf.toLp f from MemLp.toLp_sub hψm hf]
  have hH1 : ∀ (a : CoeffSpace 2) (w : H1Function Q.toSet), IsWeakSol a.field Q.toSet w.grad →
      ofH1 w ∈ solSpace Q.isBounded Q.measurableSet a ∧
      comp Q.toSet 0 (ofH1 w) = w.memL2.toLp w.toFun := by
    intro a w hw
    refine ⟨ofH1_mem_solSpace _ _ a w hw, ?_⟩
    rw [ofH1, comp_mkTriple]
    rfl
  constructor
  · intro a
    obtain ⟨du, hloc, hsol⟩ := exists_grad_proj (a := a) hQ ψ
    set p := proj Q a ψ with hp
    have hpm : MemLp (fun x => p x) 2 (volume.restrict Q.toSet) := Lp.memLp p
    have hpp : hpm.toLp _ = p := Lp.toLp_coeFn p hpm
    refine ⟨fun x => p x, du, hpm, hloc, hsol, fun ε hε => ?_, fun w hw => ?_⟩
    · obtain ⟨s, hs, hd⟩ := exists_solution_near Q a (proj_mem (ψ := ψ)) hε
      refine ⟨toH1Fun hs.1, isWeakSol_of_mem_solSpace _ _ a hs, ?_⟩
      have h : MemLp (fun x => p x - (toH1Fun hs.1).toFun x) 2 (volume.restrict Q.toSet) :=
        hpm.sub (toH1Fun hs.1).memL2
      rw [← norm_toLp_eq_intNorm h,
        show h.toLp _ = hpm.toLp _ - (toH1Fun hs.1).memL2.toLp _ from
          MemLp.toLp_sub hpm (toH1Fun hs.1).memL2, hpp,
        show (toH1Fun hs.1).memL2.toLp _ = comp Q.toSet 0 s from Lp.toLp_coeFn _ _]
      exact hd
    · rw [hdist _ hpm, hdist _ w.memL2, hpp, ← (hH1 a w hw).2]
      exact norm_sub_proj_le (comp_mem_solClosure Q a (hH1 a w hw).1)
  intro u du hproj k K hk ⟨B, hB⟩ hKc hKQ h0 j
  obtain ⟨ξ, m, hm, hsel⟩ := exists_selection hQ ψ
  -- every choice of the projection is the projection
  have huniq : ∀ a, (hproj a).memL2.toLp (u a) = proj Q a ψ := by
    intro a
    refine eq_proj_of_minimal ?_ fun s hs => ?_
    · rw [solClosure, ← SetLike.mem_coe, Submodule.topologicalClosure_coe,
        Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨w, hw, hd⟩ := (hproj a).mem_closure ε hε
      refine ⟨comp Q.toSet 0 (ofH1 w), Submodule.mem_map_of_mem (hH1 a w hw).1, ?_⟩
      have h : MemLp (fun x => u a x - w.toFun x) 2 (volume.restrict Q.toSet) :=
        (hproj a).memL2.sub w.memL2
      rw [dist_eq_norm, (hH1 a w hw).2,
        ← show h.toLp _ = (hproj a).memL2.toLp _ - w.memL2.toLp _ from
          MemLp.toLp_sub (hproj a).memL2 w.memL2, norm_toLp_eq_intNorm h]
      exact hd
    · have h := (hproj a).minimal (toH1Fun hs.1) (isWeakSol_of_mem_solSpace _ _ a hs)
      rwa [hdist _ (hproj a).memL2, hdist _ (toH1Fun hs.1).memL2,
        show (toH1Fun hs.1).memL2.toLp _ = comp Q.toSet 0 s from Lp.toLp_coeFn _ _] at h
  have hfinK : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hKc.measure_lt_top⟩
  have lim : ∀ a, Tendsto (fun n => ∫ x in K, k x * gradOf (ξ (m n a)) x j) atTop
        (𝓝 (∫ x, k x * du a x j)) ∧
      Tendsto (fun n => ∑ l : Fin 2, ∫ x in K, a.field x j l *
        (k x * gradOf (ξ (m n a)) x l)) atTop
        (𝓝 (∫ x, k x * matVecMul (a.field x) (du a x) j)) := by
    intro a
    obtain ⟨s, hs, hlim, hsmall⟩ := hsel a
    rw [← huniq a] at hlim
    have hdu : ∀ i, MemLp (fun x => du a x i) 2 (volume.restrict K) := fun i =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).comp_memLp'
        ((hproj a).isH1Loc.gradMemL2 K hKc hKQ)
    exact tendsto_weighted a hKc hKQ hdu (fun i => tendsto_grad hQ hKc hKQ (hproj a).isH1Loc
      (hproj a).isWeakSol (hproj a).memL2 hs hlim hsmall i) hk.aestronglyMeasurable hB h0 j
  let _ : MeasurableSpace (CoeffSpace 2) := coeffSigma 2 Q.toSet
  constructor
  · refine measurable_of_tendsto_metrizable
      (f := fun n a => ∫ x in K, k x * gradOf (ξ (m n a)) x j) (fun n => ?_)
      (tendsto_pi_nhds.2 fun a => (lim a).1)
    exact (measurable_from_nat (f := fun i => ∫ x in K, k x * gradOf (ξ i) x j)).comp (hm n)
  · refine measurable_of_tendsto_metrizable
      (f := fun n a => ∑ l : Fin 2, ∫ x in K, a.field x j l * (k x * gradOf (ξ (m n a)) x l))
      (fun n => ?_) (tendsto_pi_nhds.2 fun a => (lim a).2)
    have h1 : ∀ i : ℕ, Measurable fun a : CoeffSpace 2 =>
        ∑ l : Fin 2, ∫ x in K, a.field x j l * (k x * gradOf (ξ i) x l) := by
      intro i
      refine Finset.measurable_fun_sum _ fun l _ => ?_
      have hf : Integrable (K.indicator fun x => k x * gradOf (ξ i) x l)
          (volume.restrict Q.toSet) := by
        refine Integrable.indicator ?_ hKc.measurableSet
        exact ((memLp_grad_gradOf (ξ i) l).integrable one_le_two).bdd_mul
          hk.aestronglyMeasurable (ae_of_all _ hB)
      have e : (fun a : CoeffSpace 2 => ∫ x in K, a.field x j l * (k x * gradOf (ξ i) x l)) =
          fun a => ∫ x in Q.toSet, a.field x j l *
            K.indicator (fun x => k x * gradOf (ξ i) x l) x := by
        funext a
        have e2 : (fun x => a.field x j l * K.indicator (fun x => k x * gradOf (ξ i) x l) x) =
            K.indicator fun x => a.field x j l * (k x * gradOf (ξ i) x l) := by
          funext x
          by_cases hx : x ∈ K
          · simp only [indicator_of_mem hx]
          · simp only [indicator_of_notMem hx, mul_zero]
        rw [e2, setIntegral_indicator hKc.measurableSet, inter_eq_right.2 hKQ]
      rw [e]
      exact measurable_pairing j l hf
    have h2 : Measurable fun z : ℕ × CoeffSpace 2 =>
        ∑ l : Fin 2, ∫ x in K, z.2.field x j l * (k x * gradOf (ξ z.1) x l) :=
      measurable_from_prod_countable_right h1
    exact h2.comp ((hm n).prodMk measurable_id)

end HDHC.Plane
