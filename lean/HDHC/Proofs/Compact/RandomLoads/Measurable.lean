module

public import HDHC.Defs.Compact.Patches
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Measurability for random loads

Helper of `RandomLoads.Stmt` (node C3c):
the derivatives of a random load are jointly measurable, and a family that is continuous in the load
in `C^h` may be evaluated at a random load.
-/

@[expose] public section

open MeasureTheory Matrix Filter Topology
open scoped ENNReal ContDiff

namespace HDHC.CompactK5

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The derivatives of a random `C^h` function are measurable. -/
theorem measurable_iteratedFDeriv_apply {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W]
    [SecondCountableTopology W] {f : Ω → V → W} {h : ℕ} (hf : ∀ x, ContDiff ℝ h (f x))
    (hm : ∀ y, Measurable fun x => f x y) :
    ∀ k ≤ h, ∀ (w : Fin k → V) (y : V), Measurable fun x => iteratedFDeriv ℝ k (f x) y w := by
  intro k
  induction k with
  | zero =>
    intro _ w y
    simpa only [iteratedFDeriv_zero_apply] using hm y
  | succ k ih =>
    intro hk w y
    set t : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹ with ht
    have htt : Tendsto t atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        simpa only [one_div] using h
      · exact inv_ne_zero (Nat.cast_add_one_ne_zero n)
    refine measurable_of_tendsto_metrizable (f := fun n x => (t n)⁻¹ •
      (iteratedFDeriv ℝ k (f x) (y + t n • w 0) (Fin.tail w) -
        iteratedFDeriv ℝ k (f x) y (Fin.tail w))) (fun n => ?_) (tendsto_pi_nhds.2 fun x => ?_)
    · exact ((ih (by omega) (Fin.tail w) _).sub (ih (by omega) (Fin.tail w) y)).const_smul _
    · have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k (f x)) y :=
        ((hf x).differentiable_iteratedFDeriv (by exact_mod_cast (by omega : k < h))) y
      have h1 : HasLineDerivAt ℝ (fun z => iteratedFDeriv ℝ k (f x) z (Fin.tail w))
          (fderiv ℝ (iteratedFDeriv ℝ k (f x)) y (w 0) (Fin.tail w)) y (w 0) :=
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => V) W
          (Fin.tail w)).hasFDerivAt.comp y hd.hasFDerivAt).hasLineDerivAt (w 0)
      have h2 := h1.tendsto_slope_zero.comp htt
      rw [iteratedFDeriv_succ_apply_left]
      exact h2

/-- `∂_L^α` of a random `C^h` field is jointly measurable. -/
theorem measurable_coordDeriv {d : ℕ} {h : ℕ} {b : Ω → Vec d → BlockVec d}
    (hb : ∀ x, ContDiff ℝ h (b x)) (hm : ∀ y, Measurable fun x => b x y) (L : Mat d) {k : ℕ}
    (hk : k ≤ h) (j : Fin k → Fin d) :
    Measurable fun p : Ω × Vec d => coordDeriv L j (b p.1) p.2 := by
  have hj : Measurable fun q : Vec d × Ω => b q.2 q.1 :=
    measurable_uncurry_of_continuous_of_measurable (u := fun y x => b x y)
      (fun x => (hb x).continuous) hm
  have hf : ∀ p : Ω × Vec d, ContDiff ℝ h fun w : Vec d => b p.1 (p.2 + L *ᵥ w) := by
    intro p
    have h1 : ContDiff ℝ h fun w : Vec d => p.2 + L *ᵥ w :=
      contDiff_const.add (LinearMap.toContinuousLinearMap (Matrix.mulVecLin L)).contDiff
    exact (hb p.1).comp h1
  exact measurable_iteratedFDeriv_apply (f := fun (p : Ω × Vec d) w => b p.1 (p.2 + L *ᵥ w)) hf
    (fun w => hj.comp ((measurable_snd.add_const (L *ᵥ w)).prodMk measurable_fst)) k hk _ 0

theorem measurable_patchIntegral {d h : ℕ} {b : Ω → Vec d → BlockVec d}
    (hb : ∀ x, ContDiff ℝ h (b x)) (hm : ∀ y, Measurable fun x => b x y) {form : BlockVec d → ℝ}
    (hform : Measurable form) (L : Mat d) (k : Fin d → ℤ) :
    Measurable fun x => patchIntegral form L h (b x) k := by
  unfold patchIntegral
  refine Finset.measurable_sum _ fun i hi => Finset.measurable_sum _ fun j _ => ?_
  refine Measurable.lintegral_prod_right' (ν := volume.restrict (patch L k))
    (f := fun p : Ω × Vec d => ENNReal.ofReal (form (coordDeriv L j (b p.1) p.2))) ?_
  exact (hform.comp (measurable_coordDeriv hb hm L
    (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) j)).ennreal_ofReal

/-- The norm of a multilinear map is at most the sum of its values on the basis vectors. -/
theorem norm_multilinear_le_sum {d i : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin i => Vec d) W) :
    ‖f‖ ≤ ∑ j : Fin i → Fin d, ‖f fun l => Pi.single (j l) 1‖ := by
  refine f.opNorm_le_bound (by positivity) fun v => ?_
  have h1 : f v = ∑ j : Fin i → Fin d, (∏ l, v l (j l)) • f fun l => Pi.single (j l) 1 := by
    have h2 : v = fun l => ∑ a : Fin d, v l a • (Pi.single a 1 : Vec d) := by
      funext l
      exact pi_eq_sum_univ' (v l)
    conv_lhs => rw [h2]
    rw [← ContinuousMultilinearMap.coe_coe, MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact f.toMultilinearMap.map_smul_univ (fun l => v l (j l)) fun l => Pi.single (j l) 1
  rw [h1, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, norm_prod, mul_comm]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    fun l _ => norm_le_pi_norm (v l) (j l)) (norm_nonneg _)

/-- A family that is measurable for each load and continuous in the load in `C^h` may be evaluated
at a random load with support in a fixed compact set. -/
theorem aemeasurable_random_load {d h : ℕ} {μ : Measure Ω} {D : Set (Vec d)} (hD : IsCompact D)
    {b : Ω → Vec d → BlockVec d} (hb : ∀ x, IsLoadField h (b x)) (hbD : ∀ x, tsupport (b x) ⊆ D)
    (hm : ∀ y, Measurable fun x => b x y) (Φ : (Vec d → BlockVec d) → Ω → ℝ)
    (hΦm : ∀ β, IsLoadField h β → Measurable (Φ β))
    (hΦ : ∀ᵐ x ∂μ, ∃ c : ℝ, ∀ β β' (M : ℝ), IsLoadField h β → IsLoadField h β' →
      (∀ i ≤ h, ∀ y, ‖iteratedFDeriv ℝ i β y - iteratedFDeriv ℝ i β' y‖ ≤ M) →
      |Φ β x - Φ β' x| ≤ c * M) :
    AEMeasurable (fun x => Φ (b x) x) μ := by
  classical
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD
  let T : Type _ := {β : Vec d → BlockVec d // IsLoadField h β ∧ tsupport β ⊆ D}
  let e : (i : ℕ) → (Fin i → Fin d) → Fin i → Vec d := fun _ j l => Pi.single (j l) 1
  have hcont : ∀ (β : T) (i : Fin (h + 1)), Continuous fun y : D =>
      fun j => iteratedFDeriv ℝ (i : ℕ) β.1 y (e i j) := by
    intro β i
    refine continuous_pi fun j => ?_
    have h1 := β.2.1.contDiff.continuous_iteratedFDeriv
      (m := (i : ℕ)) (by exact_mod_cast Nat.lt_succ_iff.1 i.2)
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i : ℕ) => Vec d) (BlockVec d)
      (e i j)).continuous.comp (h1.comp continuous_subtype_val)
  let Ψ : T → (i : Fin (h + 1)) → C(D, (Fin (i : ℕ) → Fin d) → BlockVec d) :=
    fun β i => ⟨_, hcont β i⟩
  let _ : TopologicalSpace T := TopologicalSpace.induced Ψ inferInstance
  have : SecondCountableTopology T := TopologicalSpace.secondCountableTopology_induced _ _ Ψ
  have : Nonempty T := by
    refine ⟨⟨0, ⟨contDiff_const, HasCompactSupport.zero⟩, ?_⟩⟩
    simp [tsupport]
  set β := TopologicalSpace.denseSeq T with hβ
  set bx : Ω → T := fun x => ⟨b x, hb x, hbD x⟩ with hbx
  -- the derivatives vanish outside `D`
  have hzero : ∀ (t : T) (i : ℕ) (y : Vec d), y ∉ D → iteratedFDeriv ℝ i t.1 y = 0 := by
    intro t i y hy
    by_contra hne
    exact hy (t.2.2 (support_iteratedFDeriv_subset i hne))
  obtain ⟨q, hq⟩ : ∃ q : ℕ → Vec d, (∀ m, q m ∈ D ∨ D = ∅) ∧ D ⊆ closure (Set.range q ∩ D) := by
    rcases D.eq_empty_or_nonempty with hD0 | hD0
    · exact ⟨fun _ => 0, fun _ => Or.inr hD0, by simp [hD0]⟩
    · have : Nonempty D := hD0.to_subtype
      refine ⟨fun m => (TopologicalSpace.denseSeq D m : Vec d),
        fun m => Or.inl (TopologicalSpace.denseSeq D m).2, fun y hy => ?_⟩
      have h1 : (⟨y, hy⟩ : D) ∈ closure (Set.range (TopologicalSpace.denseSeq D)) :=
        TopologicalSpace.denseRange_denseSeq D _
      have h2 := image_closure_subset_closure_image (f := ((↑) : D → Vec d))
        continuous_subtype_val ⟨_, h1, rfl⟩
      refine closure_mono ?_ h2
      rintro _ ⟨z, ⟨m, rfl⟩, rfl⟩
      exact ⟨⟨m, rfl⟩, Subtype.coe_prop _⟩
  set P : ℕ → ℕ → Ω → Prop := fun N n x => ∀ i : Fin (h + 1), ∀ m, q m ∈ D → ∀ j,
    ‖iteratedFDeriv ℝ (i : ℕ) (β n).1 (q m) (e i j) -
      iteratedFDeriv ℝ (i : ℕ) (b x) (q m) (e i j)‖ ≤ ((N : ℝ) + 1)⁻¹ with hP
  have hPm : ∀ N n, MeasurableSet {x | P N n x} := by
    intro N n
    have h1 : {x | P N n x} = ⋂ i : Fin (h + 1), ⋂ m, ⋂ _ : q m ∈ D, ⋂ j,
        {x | ‖iteratedFDeriv ℝ (i : ℕ) (β n).1 (q m) (e i j) -
          iteratedFDeriv ℝ (i : ℕ) (b x) (q m) (e i j)‖ ≤ ((N : ℝ) + 1)⁻¹} := by
      ext x
      simp only [hP, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [h1]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun m =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun j => ?_
    refine measurableSet_le ?_ measurable_const
    exact (measurable_const.sub (measurable_iteratedFDeriv_apply (fun x => (hb x).contDiff) hm i
      (Nat.lt_succ_iff.1 i.2) (e i j) (q m))).norm
  have hex : ∀ N x, ∃ n, P N n x := by
    intro N x
    have hN : (0 : ℝ) < ((N : ℝ) + 1)⁻¹ := by positivity
    have hopen : IsOpen (Ψ ⁻¹' Metric.ball (Ψ (bx x)) ((N : ℝ) + 1)⁻¹) :=
      isOpen_induced Metric.isOpen_ball
    obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq T).exists_mem_open hopen
      ⟨bx x, Metric.mem_ball_self hN⟩
    refine ⟨n, fun i m hqm j => ?_⟩
    have h1 : dist (Ψ (β n) i) (Ψ (bx x) i) ≤ ((N : ℝ) + 1)⁻¹ :=
      (dist_le_pi_dist _ _ i).trans (Metric.mem_ball.1 hn).le
    have h2 := (ContinuousMap.dist_apply_le_dist (f := Ψ (β n) i) (g := Ψ (bx x) i)
      ⟨q m, hqm⟩).trans h1
    have h3 := (dist_le_pi_dist _ _ j).trans h2
    rwa [dist_eq_norm] at h3
  set idx : ℕ → Ω → ℕ := fun N x => Nat.find (hex N x) with hidx
  have hidxm : ∀ N, Measurable (idx N) := fun N => measurable_find _ (hPm N)
  have hfm : ∀ N, Measurable fun x => Φ (β (idx N x)).1 x := by
    intro N
    have h1 : Measurable fun p : Ω × ℕ => Φ (β p.2).1 p.1 :=
      measurable_from_prod_countable_left fun n => hΦm _ (β n).2.1
    exact h1.comp (measurable_id.prodMk (hidxm N))
  refine aemeasurable_of_tendsto_metrizable_ae' (fun N => (hfm N).aemeasurable) ?_
  filter_upwards [hΦ] with x ⟨c, hc⟩
  set A : ℝ := ∑ i ∈ Finset.range (h + 1), ((d : ℝ) ^ i) with hA
  have hbound : ∀ N, |Φ (β (idx N x)).1 x - Φ (b x) x| ≤ c * (A * ((N : ℝ) + 1)⁻¹) := by
    intro N
    refine hc _ _ _ (β (idx N x)).2.1 (hb x) fun i hi y => ?_
    have hN : (0 : ℝ) ≤ ((N : ℝ) + 1)⁻¹ := by positivity
    have hA' : (d : ℝ) ^ i ≤ A := Finset.single_le_sum (f := fun i => (d : ℝ) ^ i)
      (fun _ _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    have hA0 : 0 ≤ A := (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ i).trans hA'
    by_cases hy : y ∈ D
    swap
    · rw [hzero (β (idx N x)) i y hy, hzero (bx x) i y hy, sub_self, norm_zero]
      positivity
    have hj : ∀ j, ‖(iteratedFDeriv ℝ i (β (idx N x)).1 y -
        iteratedFDeriv ℝ i (b x) y) (e i j)‖ ≤ ((N : ℝ) + 1)⁻¹ := by
      intro j
      have hcl : IsClosed {z : Vec d | ‖iteratedFDeriv ℝ i (β (idx N x)).1 z (e i j) -
          iteratedFDeriv ℝ i (b x) z (e i j)‖ ≤ ((N : ℝ) + 1)⁻¹} := by
        have h1 : ∀ t : T, Continuous fun z => iteratedFDeriv ℝ i t.1 z (e i j) := fun t =>
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => Vec d) (BlockVec d)
            (e i j)).continuous.comp
            (t.2.1.contDiff.continuous_iteratedFDeriv (by exact_mod_cast hi))
        exact isClosed_le ((h1 _).sub (h1 (bx x))).norm continuous_const
      refine closure_minimal ?_ hcl (hq.2 hy)
      rintro _ ⟨⟨m, rfl⟩, hm'⟩
      exact Nat.find_spec (hex N x) ⟨i, Nat.lt_succ_of_le hi⟩ m hm' j
    refine (norm_multilinear_le_sum _).trans ((Finset.sum_le_sum fun j _ => hj j).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_right hA' hN
  have h0 : Tendsto (fun N : ℕ => c * (A * ((N : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simp only [one_div] at h
    simpa using (h.const_mul A).const_mul c
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun N => hbound N) h0

end HDHC.CompactK5
