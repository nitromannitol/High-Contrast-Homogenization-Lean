module

public import HDHC.Statements.Exterior.TrialMeasurable
public import HDHC.Proofs.Compact.MeanPotential
public import HDHC.Proofs.Compact.FieldRegularity
public import HDHC.Proofs.Compact.FieldMeasurable
public import HDHC.Proofs.Compact.FieldIdentities.Potential
public import HDHC.Proofs.Compact.PotentialMoments.Cells
public import HDHC.Proofs.Compact.CutCorrection.Totals

/-!
# `TrialMeasurable.Stmt`: the trial is measurable in the sample

The pairs of nodes E27 and E30a as functions of the sample. All fields are jointly measurable in the
sample and the point: `Φ` and `J` are continuous in the point and finite sums near each point, `∇Φ`
and the row divergence of a band are derivatives, and the means and skew potentials are integrals
with a parameter. The face integrals and the transfers are then integrals and finite sums.
-/

public section

open MeasureTheory Matrix Filter
open scoped ENNReal ContDiff Topology

namespace HDHC

namespace X5

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- A jointly measurable field is measurable in the sample at every point. -/
theorem measurable_at {E : Type*} [MeasurableSpace E] {g : Ω → Vec d → E}
    (hg : Measurable fun p : Ω × Vec d => g p.1 p.2) (y : Vec d) : Measurable fun x => g x y :=
  hg.comp (measurable_id.prodMk measurable_const)

/-- A derivative of a field that is differentiable in the point and jointly measurable. -/
theorem measurable_fderiv_of_differentiable {g : Ω → Vec d → ℝ}
    (hg : Measurable fun p : Ω × Vec d => g p.1 p.2) (hd : ∀ x, Differentiable ℝ (g x))
    (w : Vec d) : Measurable fun p : Ω × Vec d => fderiv ℝ (g p.1) p.2 w := by
  refine measurable_of_tendsto_metrizable
    (f := fun (m : ℕ) (p : Ω × Vec d) =>
      (1 / ((m : ℝ) + 1))⁻¹ • (g p.1 (p.2 + (1 / ((m : ℝ) + 1)) • w) - g p.1 p.2))
    (fun m => ?_) (tendsto_pi_nhds.2 fun p => ?_)
  · have h1 : Measurable fun p : Ω × Vec d => g p.1 (p.2 + (1 / ((m : ℝ) + 1)) • w) :=
      hg.comp (measurable_fst.prodMk (measurable_snd.add_const _))
    exact (h1.sub hg).const_mul _
  · have h1 := ((hd p.1 p.2).hasFDerivAt.hasLineDerivAt w).tendsto_slope_zero_right
    have h2 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun m => Set.mem_Ioi.2 (by positivity)⟩
    exact h1.comp h2

/-- The skew potential is jointly measurable in the sample and the point. -/
theorem measurable_skewPotential_param {χ : Vec d → ℝ} (hχ : Measurable χ) (L : Mat d)
    {D : Ω → Vec d → Vec d} (hD : Measurable fun p : Ω × Vec d => D p.1 p.2) (i j : Fin d) :
    Measurable fun p : Ω × Vec d => skewPotential χ L (D p.1) p.2 i j := by
  have hD' : Measurable (Function.uncurry fun (q : Ω × Vec d) y => D q.1 (y + q.2)) :=
    hD.comp (measurable_fst.fst.prodMk (measurable_snd.add measurable_fst.snd))
  have h := TrialLoad.measurable_skewPotential hχ L hD' 0 i j
  have e : (fun p : Ω × Vec d => skewPotential χ L (D p.1) p.2 i j) =
      fun q => skewPotential χ L (fun y => D q.1 (y + q.2)) 0 i j := by
    funext q
    simp only [skewPotential, of_apply, zero_sub, neg_add_eq_sub]
  rw [e]
  exact h

/-- A face current of a jointly measurable field is measurable in the sample. -/
theorem measurable_faceFlux {V : Ω → Vec d → Vec d}
    (hV : Measurable fun p : Ω × Vec d => V p.1 p.2) (z : Fin d → ℤ) (a : Terminal d n) :
    Measurable fun x => faceFlux (V x) z a := by
  have hs : Continuous fun t : Vec d => intVec z + squarePoint a t := by
    unfold squarePoint
    have h : Continuous fun t : Vec d => Function.update t a.dir (0 : ℝ) :=
      continuous_id.update _ continuous_const
    exact continuous_const.add (continuous_const.add (h.const_smul (mesh n)))
  have h1 : Measurable fun p : Ω × Vec d => vecDot (V p.1 (intVec z + squarePoint a p.2))
      a.normal := by
    have h2 : Measurable fun p : Ω × Vec d => V p.1 (intVec z + squarePoint a p.2) :=
      hV.comp (measurable_fst.prodMk (hs.measurable.comp measurable_snd))
    exact Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp h2).mul_const _
  exact ((h1.stronglyMeasurable.integral_prod_right
    (ν := volume.restrict (closedCell d))).measurable).const_mul _

/-- The potential of a random voltage is jointly measurable. -/
theorem measurable_potential_joint (a : Vec d) {v : Ω → Contact d n → ℝ}
    (hv : ∀ y, Measurable fun x => v x y) :
    Measurable fun p : Ω × Vec d => potential a (v p.1) p.2 :=
  TrialLoad.measurable_uncurry_of_continuous (g := fun x => potential a (v x))
    (fun x => (FieldRegularity.locallyLipschitz_potential a (v x)).continuous)
    fun y => TrialLoad.measurable_potential a hv y

/-- The field `J` of random currents is jointly measurable. -/
theorem measurable_fluxField_joint {ρ : Vec d → ℝ} (hρ : IsBump ρ) (c : Vec d)
    {H : Ω → (Fin d → ℤ) → Terminal d n → ℝ} (hH : ∀ z a, Measurable fun x => H x z a) :
    Measurable fun p : Ω × Vec d => fluxField ρ c (H p.1) p.2 := by
  refine TrialLoad.measurable_uncurry_of_continuous (g := fun x => fluxField ρ c (H x))
    (fun x => (FieldFlux.contDiff_fluxField hρ c (H x)).continuous) fun y => ?_
  set s : Finset (Fin d → ℤ) := Fintype.piFinset fun i => Finset.Icc ⌈y i - 3 / 2⌉ ⌊y i + 3 / 2⌋
    with hs
  have e : (fun x => fluxField ρ c (H x) y) = fun x => ∑ z ∈ s, cellFlux ρ c (H x z) z y := by
    funext x
    refine tsum_eq_sum fun z hz => ?_
    by_contra h
    refine hz (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_)
    have h1 := abs_le.1 (CutCorrection.abs_sub_le_of_cellFlux_ne_zero hρ h i)
    exact ⟨Int.ceil_le.2 (by linarith [h1.2]), Int.le_floor.2 (by linarith [h1.1])⟩
  rw [e]
  exact Finset.measurable_sum _ fun z _ => PotentialMoments.measurable_cellFlux ρ c (hH z) z y

/-- The transfer `τ` of C10 is measurable in the sample. -/
theorem measurable_shift (hd : 1 ≤ d) {ρ θ : Vec d → ℝ} (hρ : IsBump ρ) (hθ : ContDiff ℝ ∞ θ)
    (hθc : HasCompactSupport θ) (c : Vec d) {H : Ω → (Fin d → ℤ) → Terminal d n → ℝ}
    (hH : ∀ z a, Measurable fun x => H x z a) (u : Fin d → ℤ) (a : Terminal d n) :
    Measurable fun x => transferCurrent (fun z w => ∫ y in closedCell d,
      vecDot (cellFlux ρ c (H x z) z (intVec w + y)) (vecGrad θ (intVec w + y))) u a := by
  set q : Ω → (Fin d → ℤ) → (Fin d → ℤ) → ℝ := fun x z w => ∫ y in closedCell d,
    vecDot (cellFlux ρ c (H x z) z (intVec w + y)) (vecGrad θ (intVec w + y)) with hq
  have hθg : Continuous (vecGrad θ) := (MeanPotential.contDiff_vecGrad hθ).continuous
  have hqm : ∀ z w, Measurable fun x => q x z w := by
    intro z w
    have hcell : Measurable fun p : Ω × Vec d => cellFlux ρ c (H p.1 z) z p.2 := by
      refine TrialLoad.measurable_uncurry_of_continuous
        (g := fun x => cellFlux ρ c (H x z) z) (fun x => ?_)
        fun y => PotentialMoments.measurable_cellFlux ρ c (hH z) z y
      exact (PotentialMoments.contDiff_cellFlux FieldRegularity.proof hd hρ c (H x z) z).continuous
    have hsh : Measurable fun p : Ω × Vec d => (p.1, intVec w + p.2) :=
      measurable_fst.prodMk (measurable_snd.const_add _)
    have h1 : Measurable fun p : Ω × Vec d =>
        vecDot (cellFlux ρ c (H p.1 z) z (intVec w + p.2)) (vecGrad θ (intVec w + p.2)) :=
      Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp (hcell.comp hsh)).mul
        ((measurable_pi_apply i).comp (hθg.measurable.comp (measurable_snd.const_add _)))
    exact (h1.stronglyMeasurable.integral_prod_right
      (ν := volume.restrict (closedCell d))).measurable
  -- only finitely many pairs of cells contribute
  obtain ⟨R, hR⟩ := hθc.isCompact.isBounded.subset_closedBall (0 : Vec d)
  set s : Finset (Fin d → ℤ) := latticeBox (⌈R⌉₊ + 2) 0 with hs
  have hqs : ∀ x z w, q x z w ≠ 0 → z ∈ s ∧ w ∈ s := by
    intro x z w h
    obtain ⟨y, hy, hne⟩ : ∃ y ∈ closedCell d,
        vecDot (cellFlux ρ c (H x z) z (intVec w + y)) (vecGrad θ (intVec w + y)) ≠ 0 := by
      by_contra hcon
      refine h (setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_)
      by_contra h0
      exact hcon ⟨y, hy, h0⟩
    have h1 : vecGrad θ (intVec w + y) ≠ 0 := fun h0 => hne (by simp [h0, vecDot])
    have h2 : cellFlux ρ c (H x z) z (intVec w + y) ≠ 0 := fun h0 => hne (by simp [h0, vecDot])
    have h3 : intVec w + y ∈ tsupport θ := by
      by_contra h4
      refine h1 (funext fun i => ?_)
      have h0 : fderiv ℝ θ (intVec w + y) = 0 := by
        by_contra h5
        exact h4 (support_fderiv_subset ℝ h5)
      simp [vecGrad, h0]
    have h4 : ‖intVec w + y‖ ≤ R := by simpa using hR h3
    have h5 := Nat.le_ceil R
    have hmem : ∀ v : Fin d → ℤ, (∀ i, |(v i : ℝ)| ≤ (⌈R⌉₊ + 2 : ℕ)) → v ∈ s := by
      intro v hv
      have h6 : ∀ i, |v i| ≤ (⌈R⌉₊ + 2 : ℕ) := fun i => by exact_mod_cast hv i
      rw [hs, latticeBox, Finset.mem_Icc]
      constructor <;> intro i <;> have := abs_le.1 (h6 i) <;> simp only [Pi.zero_apply] <;> omega
    have h6 : ∀ i, |(w i : ℝ) + y i| ≤ R := fun i => by
      have := (norm_le_pi_norm (intVec w + y) i).trans h4
      simpa [intVec, Real.norm_eq_abs] using this
    refine ⟨hmem z fun i => ?_, hmem w fun i => ?_⟩
    · have h7 := CutCorrection.abs_sub_le_of_cellFlux_ne_zero hρ h2 i
      have h8 := abs_le.1 (h6 i)
      simp only [Pi.add_apply, intVec] at h7
      rw [abs_le] at h7 ⊢
      push_cast
      constructor <;> linarith [h7.1, h7.2, h8.1, h8.2]
    · have h7 : |y i| ≤ 1 / 2 := hy i
      have h8 := abs_le.1 (h6 i)
      rw [abs_le] at h7 ⊢
      push_cast
      constructor <;> linarith [h7.1, h7.2, h8.1, h8.2]
  have e : (fun x => transferCurrent (q x) u a) = fun x => -(a.sign * contactArea d n *
      ∑ z ∈ s, ∑ w ∈ s, pathCrossing z w (glue u a).1 a.dir * q x z w) := by
    funext x
    have h1 : ∀ z w, z ∉ s ∨ w ∉ s → pathCrossing z w (glue u a).1 a.dir * q x z w = 0 := by
      intro z w h
      have : q x z w = 0 := by
        by_contra h0
        rcases h with h | h
        · exact h (hqs x z w h0).1
        · exact h (hqs x z w h0).2
      rw [this, mul_zero]
    rw [transferCurrent]
    congr 2
    rw [tsum_eq_sum (s := s) fun z hz => by
      simp only [fun w => h1 z w (Or.inl hz), tsum_zero]]
    exact Finset.sum_congr rfl fun z _ => tsum_eq_sum fun w hw => h1 z w (Or.inr hw)
  change Measurable fun x => transferCurrent (q x) u a
  rw [e]
  exact ((Finset.measurable_sum _ fun z _ => Finset.measurable_sum _ fun w _ =>
    (hqm z w).const_mul _).const_mul _).neg

end X5

open X5

/-- The measurability of the trial. -/
theorem TrialMeasurable.proof : TrialMeasurable.Stmt := by
  intro d n m S _ F ρ χ θ b u₁ u₂ hd hρ hχ hθ hθc hnet hu₁ hu₂
  have hχm : Measurable χ := hχ.contDiff.continuous.measurable
  set v : Sample d S → Contact d n → ℝ := fun x => u₁ x + u₂ x with hv
  have hvm : ∀ y, Measurable fun x => v x y := fun y => (hu₁ y).add (hu₂ y)
  set H : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ :=
    fun x => pairCurrent F (u₁ x) (u₂ x) x with hHdef
  have hH : ∀ z a, Measurable fun x => H x z a := fun z a =>
    PotentialMoments.measurable_pairCurrent F hnet hu₁ hu₂ z a
  have hΦ : Measurable fun p : Sample d S × Vec d => potential b.1 (v p.1) p.2 :=
    measurable_potential_joint b.1 hvm
  have hF : Measurable fun p : Sample d S × Vec d => vecGrad (potential b.1 (v p.1)) p.2 :=
    PairFields.measurable_gradField_param b.1 hvm
  have hJ : Measurable fun p : Sample d S × Vec d => fluxField ρ b.2 (H p.1) p.2 :=
    measurable_fluxField_joint hρ b.2 hH
  have hθg : Continuous (vecGrad θ) := (MeanPotential.contDiff_vecGrad hθ).continuous
  have hsm : ∀ {g : Sample d S → Vec d → ℝ}, Measurable (Function.uncurry g) → ∀ L : Mat d,
      Measurable fun p : Sample d S × Vec d => kernelMean χ L (g p.1) p.2 :=
    fun hg L => TrialLoad.measurable_kernelMean hχm L hg
  have hJm : ∀ L : Mat d, Measurable fun p : Sample d S × Vec d =>
      kernelMean χ L (fluxField ρ b.2 (H p.1)) p.2 :=
    fun L => TrialLoad.measurable_kernelMean hχm L (g := fun x => fluxField ρ b.2 (H x)) hJ
  have hD : ∀ (o : Option (Mat d)) (K' : Mat d), Measurable fun p : Sample d S × Vec d =>
      driftField χ o K' (vecGrad (potential b.1 (v p.1))) (fluxField ρ b.2 (H p.1)) p.2 :=
    fun o K' => TrialLoad.measurable_driftField hχm o K'
      (F := fun x => vecGrad (potential b.1 (v x))) (J := fun x => fluxField ρ b.2 (H x)) hF hJ
  refine ⟨fun L K' _ => ?_, fun A K' l hA hl => ⟨fun y => ?_, fun z a => ?_⟩⟩
  · intro X
    refine ⟨fun y => ?_, fun z a => ?_⟩
    · -- the voltage
      have hmean : Measurable fun x =>
          kernelMean χ (L (Fin.last m)) (potential b.1 (v x)) y.point :=
        measurable_at (hsm (g := fun x => potential b.1 (v x)) hΦ (L (Fin.last m))) y.point
      change Measurable fun x => kernelMean ρ 1 θ y.point *
        (v x y - vecDot b.1 y.point - kernelMean χ (L (Fin.last m)) (potential b.1 (v x)) y.point)
      exact (((hvm y).sub_const _).sub hmean).const_mul _
    · -- the current
      have hterm : ∀ k : Option (Fin m × Bool), Measurable fun p : Sample d S × Vec d =>
          (X p.1).termField k p.2 := by
        intro k
        set T := chainTerm L K' k with hT
        have h1 : Measurable fun p : Sample d S × Vec d =>
            meanDiff χ T.inner T.outer (potential b.1 (v p.1)) p.2 :=
          TrialLoad.measurable_meanDiff hχm T.inner T.outer (g := fun x => potential b.1 (v x)) hΦ
        have h2 : ∀ i j, Measurable fun p : Sample d S × Vec d => skewPotential χ T.outer
            (driftField χ T.inner T.skew (vecGrad (potential b.1 (v p.1)))
              (fluxField ρ b.2 (H p.1))) p.2 i j := fun i j =>
          measurable_skewPotential_param hχm T.outer (D := fun x => driftField χ T.inner T.skew
            (vecGrad (potential b.1 (v x))) (fluxField ρ b.2 (H x))) (hD _ _) i j
        have h3 : ∀ i, Measurable fun p : Sample d S × Vec d => (T.skew *ᵥ vecGrad θ p.2) i :=
          fun i => (((continuous_apply i).comp
            (continuous_const.matrix_mulVec hθg)).measurable).comp measurable_snd
        have h4 : ∀ j, Measurable fun p : Sample d S × Vec d => vecGrad θ p.2 j := fun j =>
          (((continuous_apply j).comp hθg).measurable).comp measurable_snd
        refine Measurable.of_eval fun i => ?_
        change Measurable fun p : Sample d S × Vec d =>
          meanDiff χ T.inner T.outer (potential b.1 (v p.1)) p.2 * (T.skew *ᵥ vecGrad θ p.2) i +
            ∑ j, skewPotential χ T.outer (driftField χ T.inner T.skew
              (vecGrad (potential b.1 (v p.1))) (fluxField ρ b.2 (H p.1))) p.2 i j *
              vecGrad θ p.2 j
        exact (h1.mul (h3 i)).add (Finset.measurable_sum _ fun j _ => (h2 i j).mul (h4 j))
      have hbar : Measurable fun x => kernelMean ρ 1 θ (intVec z + a.point) *
          (H x z a - flatCurrent b.2 a) := ((hH z a).sub_const _).const_mul _
      have hshift : Measurable fun x => (X x).shift z a :=
        measurable_shift hd hρ hθ hθc b.2 hH z a
      have hsum : Measurable fun x => ∑ k, (chainTerm L K' k).sign *
          faceFlux ((X x).termField k) z a :=
        Finset.measurable_sum _ fun k _ =>
          (measurable_faceFlux (V := fun x => (X x).termField k) (hterm k) z a).const_mul _
      have hflux : Measurable fun x => faceFlux
          (fun y => θ y • kernelMean χ (L (Fin.last m)) (fluxField ρ b.2 (H x)) y) z a := by
        refine measurable_faceFlux
          (V := fun x y => θ y • kernelMean χ (L (Fin.last m)) (fluxField ρ b.2 (H x)) y) ?_ z a
        exact (hθ.continuous.measurable.comp measurable_snd).smul (hJm (L (Fin.last m)))
      change Measurable fun x => kernelMean ρ 1 θ (intVec z + a.point) *
          (H x z a - flatCurrent b.2 a) + (X x).shift z a +
        ∑ k, (chainTerm L K' k).sign * faceFlux ((X x).termField k) z a -
        faceFlux (fun y => θ y • kernelMean χ (L (Fin.last m)) (fluxField ρ b.2 (H x)) y) z a
      exact ((hbar.add hshift).add hsum).sub hflux
  · -- the voltage of a band
    have h1 : ∀ M : Mat d, Measurable fun x => kernelMean χ M (potential b.1 (v x)) y.point :=
      fun M => measurable_at (hsm (g := fun x => potential b.1 (v x)) hΦ M) y.point
    change Measurable fun x => θ y.point *
      (kernelMean χ (l • A) (potential b.1 (v x)) y.point -
        kernelMean χ ((2 * l) • A) (potential b.1 (v x)) y.point)
    exact ((h1 _).sub (h1 _)).const_mul _
  · -- the current of a band
    set s : Sample d S → Vec d → Mat d := fun x => minBandTensor F ρ χ A l K' b u₁ u₂ x with hs
    have hL : (l • A).PosDef := hA.smul hl
    have hL' : ((2 * l) • A).PosDef := hA.smul (by positivity)
    have hentry : ∀ i k, (Measurable fun p : Sample d S × Vec d => θ p.2 * s p.1 p.2 i k) ∧
        ∀ x, ContDiff ℝ ∞ fun y => θ y * s x y i k := by
      intro i k
      have hσ : ∀ M M' : Mat d, Measurable fun p : Sample d S × Vec d => skewPotential χ M'
          (driftField χ (some M) K' (vecGrad (potential b.1 (v p.1)))
            (fluxField ρ b.2 (H p.1))) p.2 i k := fun M M' =>
        measurable_skewPotential_param hχm M' (D := fun x => driftField χ (some M) K'
          (vecGrad (potential b.1 (v x))) (fluxField ρ b.2 (H x))) (hD _ _) i k
      have hf : Measurable fun p : Sample d S × Vec d =>
          bandPot χ A l (potential b.1 (v p.1)) p.2 :=
        (hsm (g := fun x => potential b.1 (v x)) hΦ (l • A)).sub
          (hsm (g := fun x => potential b.1 (v x)) hΦ ((2 * l) • A))
      refine ⟨(hθ.continuous.measurable.comp measurable_snd).mul
        (((hf.mul_const (K' i k)).add (hσ (l • A) ((2 * l) • A))).sub
          (hσ ((2 * l) • A) (l • A))), fun x => ?_⟩
      have hΦx := FieldRegularity.locallyLipschitz_potential b.1 (v x)
      have hJx : ContDiff ℝ ∞ (fluxField ρ b.2 (H x)) := FieldFlux.contDiff_fluxField hρ b.2 (H x)
      have hfs : ∀ M : Mat d, M.PosDef → ContDiff ℝ ∞ (kernelMean χ M (potential b.1 (v x))) :=
        fun M hM => MeanPotential.contDiff_kernelMean hχ hM hΦx.continuous.locallyIntegrable
      have hD0 : LocallyIntegrable fun y =>
          fluxField ρ b.2 (H x) y - K' *ᵥ vecGrad (potential b.1 (v x)) y := by
        refine hJx.continuous.locallyIntegrable.sub fun y => ?_
        obtain ⟨t, ht, hi⟩ := MeanPotential.locallyIntegrable_vecGrad hΦx y
        exact ⟨t, ht, (Matrix.mulVecLin K').toContinuousLinearMap.integrable_comp hi⟩
      have hσs : ∀ M M' : Mat d, M.PosDef → M'.PosDef → ContDiff ℝ ∞ fun y => skewPotential χ M'
          (driftField χ (some M) K' (vecGrad (potential b.1 (v x)))
            (fluxField ρ b.2 (H x))) y i k := fun M M' hM hM' =>
        MeanPotential.contDiff_skewPotential hχ hM'
          (MeanPotential.contDiff_kernelMean hχ hM hD0) i k
      exact hθ.mul (((((hfs _ hL).sub (hfs _ hL')).mul contDiff_const).add
        (hσs _ _ hL hL')).sub (hσs _ _ hL' hL))
    have hV : Measurable fun p : Sample d S × Vec d => rowDiv (fun y => θ y • s p.1 y) p.2 := by
      refine Measurable.of_eval fun i => ?_
      have e : (fun p : Sample d S × Vec d => rowDiv (fun y => θ y • s p.1 y) p.2 i) =
          fun p => ∑ k, fderiv ℝ (fun y => θ y * s p.1 y i k) p.2 (Pi.single k 1) := by
        funext p
        change ∑ k, fderiv ℝ (fun y => (θ y • s p.1 y) i) p.2 (Pi.single k 1) k = _
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [fderiv_pi (φ := fun k y => (θ y • s p.1 y) i k) fun k =>
          ((hentry i k).2 p.1).differentiable (by simp) p.2]
        rfl
      rw [e]
      exact Finset.measurable_sum _ fun k _ =>
        measurable_fderiv_of_differentiable (g := fun x y => θ y * s x y i k) (hentry i k).1
          (fun x => ((hentry i k).2 x).differentiable (by simp)) _
    change Measurable fun x => faceFlux (rowDiv fun y => θ y • s x y) z a
    exact measurable_faceFlux (V := fun x => rowDiv fun y => θ y • s x y) hV z a

end HDHC
