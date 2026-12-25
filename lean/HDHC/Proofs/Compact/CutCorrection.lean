module

public import HDHC.Statements.Compact.CutCorrection
public import HDHC.Statements.Compact.FieldRegularity
public import HDHC.Proofs.Compact.MeanPotential
public import HDHC.Proofs.Compact.CutCorrection.Paths
public import HDHC.Proofs.Compact.CutCorrection.Totals
public import HDHC.Proofs.Walk.GlobalNetwork.Glue

/-!
# `CutCorrection.Stmt`: the compatible correction for a smooth cutoff

The regularity of `Φ` and `J` (node C4) enters through the hypothesis `FieldRegularity.Stmt`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

namespace CutCorrection

variable {d n m : ℕ}

/-- The signed terms `ς (I - P') P` add up to `I - P_m`, if the means of the chain commute. -/
theorem sum_chainTerm_meanDiff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (χ : Vec d → ℝ) (L : Fin (m + 1) → Mat d) (K : Fin m → Bool → Mat d) (g : Vec d → V)
    (x : Vec d)
    (hcomm : ∀ i : Fin m, kernelMean χ (L i.succ) (kernelMean χ (L i.castSucc) g) x =
      kernelMean χ (L i.castSucc) (kernelMean χ (L i.succ) g) x) :
    ∑ k, (chainTerm L K k).sign • meanDiff χ (chainTerm L K k).inner (chainTerm L K k).outer g x =
      g x - kernelMean χ (L (Fin.last m)) g x := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, chainTerm, meanDiff, optMean, one_smul, neg_one_smul]
  set f : Fin (m + 1) → V := fun j => kernelMean χ (L j) g x with hf
  have h : ∀ i : Fin m, (kernelMean χ (L i.castSucc) g x -
        kernelMean χ (L i.succ) (kernelMean χ (L i.castSucc) g) x) +
      -(kernelMean χ (L i.succ) g x -
        kernelMean χ (L i.castSucc) (kernelMean χ (L i.succ) g) x) = f i.castSucc - f i.succ := by
    intro i
    simp only [hcomm i, hf]
    abel
  rw [Finset.sum_congr rfl fun i _ => h i]
  have h2 : ∀ (k : ℕ) (f : Fin (k + 1) → V),
      ∑ i : Fin k, (f i.castSucc - f i.succ) = f 0 - f (Fin.last k) := by
    intro k
    induction k with
    | zero => intro f; simp
    | succ k ih =>
      intro f
      rw [Fin.sum_univ_castSucc]
      have := ih fun i => f i.castSucc
      simp only [← Fin.succ_castSucc] at this ⊢
      rw [this, Fin.castSucc_zero, Fin.succ_last]
      abel
  rw [h2 m f, hf]
  simp only []
  abel

theorem divergence_smul {θ : Vec d → ℝ} {M : Vec d → Vec d} (hθ : ContDiff ℝ 1 θ)
    (hM : ContDiff ℝ 1 M) (x : Vec d) :
    divergence (fun y => θ y • M y) x = vecDot (vecGrad θ x) (M x) + θ x * divergence M x := by
  have hθd := hθ.differentiable one_ne_zero x
  have hMd := hM.differentiable one_ne_zero x
  have h : ∀ i, (fderiv ℝ (fun y => θ y • M y) x) (Pi.single i 1) i =
      vecGrad θ x i * M x i + θ x * (fderiv ℝ M x) (Pi.single i 1) i := by
    intro i
    rw [fderiv_fun_smul hθd hMd]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecGrad]
    ring
  simp only [divergence, h, Finset.sum_add_distrib, vecDot, Finset.mul_sum]

end CutCorrection

open CutCorrection

/-- C10, from the regularity of the two fields. -/
theorem CutCorrection.proof_of (hR : FieldRegularity.Stmt) : CutCorrection.Stmt := by
  intro d hd
  refine ⟨5, fun n m X hX => ?_⟩
  have hρ := hX.bump_ρ
  have hχ := hX.bump_χ
  have hθ := hX.contDiff
  have hθc := hX.hasCompactSupport
  have hH := hX.isCurrentField
  -- the two fields
  have hreg := hR d n X.ρ (by omega) hρ
  have hΦ : LocallyLipschitz X.Φ := (hreg.1 X.a X.v).1
  have hJ : ContDiff ℝ ∞ X.J := (hreg.2 X.c X.H).1
  have hweak := (hreg.2 X.c X.H).2 hH
  have hdivJ := MeanPotential.divergence_eq_zero_of_weak hJ hweak
  have hC9 := MeanPotential.proof d X.χ hd hχ
  -- the telescoping sums
  have hcomm : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (g : Vec d → V), LocallyIntegrable g → ∀ x,
      ∑ k, (chainTerm X.L X.K k).sign •
          meanDiff X.χ (chainTerm X.L X.K k).inner (chainTerm X.L X.K k).outer g x =
        g x - kernelMean X.χ (X.L (Fin.last m)) g x := fun g hg x =>
    sum_chainTerm_meanDiff X.χ X.L X.K g x fun i =>
      MeanPotential.kernelMean_comm hχ (hX.posDef _) (hX.posDef _) hg x
  have htel : ∀ x, ∑ k, (chainTerm X.L X.K k).sign * X.termPot k x = X.Φ x - X.meanPot x :=
    fun x => hcomm X.Φ hΦ.continuous.locallyIntegrable x
  -- the fields `B` of the terms
  have hterm : ∀ k : Option (Fin m × Bool), ContDiff ℝ ∞ (X.termField k) ∧
      (∀ x, divergence (X.termField k) x = -vecDot (vecGrad X.θ x)
        (meanDiff X.χ (chainTerm X.L X.K k).inner (chainTerm X.L X.K k).outer X.J x)) ∧
      ∀ x, vecGrad X.θ x = 0 → X.termField k x = 0 := by
    intro k
    have hk : (∀ L, (chainTerm X.L X.K k).inner = some L → L.PosDef) ∧
        (chainTerm X.L X.K k).outer.PosDef ∧ IsSkewMat (chainTerm X.L X.K k).skew ∧
        ((chainTerm X.L X.K k).inner = none → (chainTerm X.L X.K k).skew = 0) := by
      rcases k with _ | ⟨i, _ | _⟩
      · exact ⟨fun L h => by simp [chainTerm] at h, hX.posDef _, by simp [chainTerm, IsSkewMat],
          fun _ => rfl⟩
      · refine ⟨fun L h => ?_, hX.posDef _, hX.isSkew _ _, fun h => by simp [chainTerm] at h⟩
        simp only [chainTerm, Option.some.injEq] at h
        exact h ▸ hX.posDef _
      · refine ⟨fun L h => ?_, hX.posDef _, hX.isSkew _ _, fun h => by simp [chainTerm] at h⟩
        simp only [chainTerm, Option.some.injEq] at h
        exact h ▸ hX.posDef _
    obtain ⟨-, hB, -, -, -, hdivB, -⟩ := hC9.2.2 (chainTerm X.L X.K k).inner
      (chainTerm X.L X.K k).outer (chainTerm X.L X.K k).skew X.θ X.Φ X.J hk.1 hk.2.1 hk.2.2.1
      hk.2.2.2 hθ hθc hΦ hJ hweak
    refine ⟨hB, hdivB, fun x hx => ?_⟩
    simp only [CutData.termField, cutField, hx, mulVec_zero, smul_zero, add_zero]
  -- the last mean
  have hlast : (X.L (Fin.last m)).PosDef := hX.posDef _
  have hPJ : ContDiff ℝ ∞ X.meanFlux :=
    MeanPotential.contDiff_kernelMean hχ hlast hJ.continuous.locallyIntegrable
  have hdivPJ : ∀ x, divergence X.meanFlux x = 0 :=
    MeanPotential.divergence_kernelMean_eq_zero hχ hlast hJ hdivJ
  set V₀ : Vec d → Vec d := fun y => X.θ y • X.meanFlux y with hV₀
  have hV₀s : ContDiff ℝ ∞ V₀ := hθ.smul hPJ
  -- supports
  have hgrad : ∀ x, vecGrad X.θ x ≠ 0 → x ∈ tsupport X.θ := by
    intro x hx
    by_contra h
    refine hx (funext fun i => ?_)
    have h0 : fderiv ℝ X.θ x = 0 := by
      by_contra h1
      exact h (support_fderiv_subset ℝ h1)
    simp [vecGrad, h0]
  have hfield : ∀ k x, X.termField k x ≠ 0 → x ∈ tsupport X.θ := fun k x hx =>
    hgrad x fun h => hx ((hterm k).2.2 x h)
  have hV₀z : ∀ x, V₀ x ≠ 0 → x ∈ tsupport X.θ := fun x hx =>
    subset_tsupport _ fun h => hx (by simp [hV₀, h])
  set q : (Fin d → ℤ) → (Fin d → ℤ) → ℝ := fun z w => ∫ y in closedCell d,
    vecDot (cellFlux X.ρ X.c (X.H z) z (intVec w + y)) (vecGrad X.θ (intVec w + y)) with hq
  have hshift : X.shift = transferCurrent q := rfl
  have hqne : ∀ z w, q z w ≠ 0 → ∃ y ∈ closedCell d, intVec w + y ∈ tsupport X.θ ∧
      ∀ i, |(intVec w + y) i - z i| ≤ 3 / 2 := by
    intro z w h
    obtain ⟨y, hy, hne⟩ : ∃ y ∈ closedCell d,
        vecDot (cellFlux X.ρ X.c (X.H z) z (intVec w + y)) (vecGrad X.θ (intVec w + y)) ≠ 0 := by
      by_contra hc
      refine h (setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_)
      by_contra h0
      exact hc ⟨y, hy, h0⟩
    have h1 : vecGrad X.θ (intVec w + y) ≠ 0 := fun h0 => hne (by simp [h0, vecDot])
    have h2 : cellFlux X.ρ X.c (X.H z) z (intVec w + y) ≠ 0 := fun h0 => hne (by simp [h0, vecDot])
    exact ⟨y, hy, hgrad _ h1, abs_sub_le_of_cellFlux_ne_zero hρ h2⟩
  set Z : Set (Fin d → ℤ) :=
    {z | ∃ z' ∈ cellsMeeting (tsupport X.θ), z ∈ latticeBox 5 z'} with hZ
  have hnear : ∀ (u : Fin d → ℤ) (p : Vec d), p ∈ tsupport X.θ → (∀ i, |p i - u i| ≤ 9 / 2) →
      u ∈ Z := by
    intro u p hp hpu
    set z' : Fin d → ℤ := fun i => ⌊p i + 1 / 2⌋ with hz'
    have h1 : ∀ i, |p i - z' i| ≤ 1 / 2 := by
      intro i
      have h2 := Int.floor_le (p i + 1 / 2)
      have h3 := Int.lt_floor_add_one (p i + 1 / 2)
      rw [abs_le]
      constructor <;> simp only [hz'] <;> linarith
    refine ⟨z', ⟨p - intVec z', fun i => h1 i, ?_⟩, ?_⟩
    · rwa [add_sub_cancel]
    have h4 : ∀ i, |u i - z' i| ≤ 5 := by
      intro i
      have h5 : |(u i : ℝ) - z' i| ≤ 5 := by
        have := abs_sub_le (u i : ℝ) (p i) (z' i)
        rw [abs_sub_comm (u i : ℝ) (p i)] at this
        linarith [hpu i, h1 i]
      exact_mod_cast h5
    rw [latticeBox, Finset.mem_Icc]
    constructor <;> intro i <;> have := abs_le.1 (h4 i) <;> push_cast <;> omega
  -- the current on the two sides of a face
  have hHstep : ∀ (u : Fin d → ℤ) (a : Terminal d n),
      X.H (u + a.step) a.opposite = -X.H u a := by
    intro u a
    have h := hH.2 (glue u a)
    rw [W3.glueSum_eq] at h
    obtain ⟨i, p, s⟩ := a
    cases p
    · have e : u + (⟨i, false, s⟩ : Terminal d n).step = u - Pi.single i 1 := by
        simp [Terminal.step, Pi.single_neg, sub_eq_add_neg]
      have e2 : W3.nextCell (glue u (⟨i, false, s⟩ : Terminal d n)) = u := by
        simp [W3.nextCell, glue]
      rw [e2] at h
      rw [e]
      change X.H (u - Pi.single i 1) ⟨i, true, s⟩ + X.H u ⟨i, false, s⟩ = 0 at h
      change X.H (u - Pi.single i 1) ⟨i, true, s⟩ = -X.H u ⟨i, false, s⟩
      linarith
    · have e : u + (⟨i, true, s⟩ : Terminal d n).step =
          W3.nextCell (glue u (⟨i, true, s⟩ : Terminal d n)) := by
        simp [Terminal.step, W3.nextCell, glue]
      rw [e]
      change X.H u ⟨i, true, s⟩ + X.H (W3.nextCell (glue u (⟨i, true, s⟩ : Terminal d n)))
        ⟨i, false, s⟩ = 0 at h
      change X.H (W3.nextCell (glue u (⟨i, true, s⟩ : Terminal d n))) ⟨i, false, s⟩ =
        -X.H u ⟨i, true, s⟩
      linarith
  have hstep : ∀ (u : Fin d → ℤ) (a : Terminal d n),
      X.current (u + a.step) a.opposite = -X.current u a := by
    intro u a
    have hpt : intVec (u + a.step) + a.opposite.point = intVec u + a.point := by
      rw [← glue_point, ← glue_point, WalkW10.glue_step]
    simp only [CutData.current, hpt, hHstep, WalkW10.flatCurrent_opposite, hshift,
      transferCurrent_step, faceFlux_step, mul_neg, Finset.sum_neg_distrib]
    ring
  -- the total of the current on a cell
  obtain ⟨R, hR'⟩ := hθc.isCompact.isBounded.subset_closedBall (0 : Vec d)
  set S₀ : Finset (Fin d → ℤ) := latticeBox (⌈R⌉₊ + 3) 0 with hS₀
  have hmemS : ∀ (z : Fin d → ℤ) (p : Vec d), p ∈ tsupport X.θ → (∀ i, |p i - z i| ≤ 5 / 2) →
      z ∈ S₀ := by
    intro z p hp hpz
    have h1 : ‖p‖ ≤ R := by simpa using hR' hp
    have h2 : ∀ i, |z i| ≤ (⌈R⌉₊ + 3 : ℕ) := by
      intro i
      have h3 : |p i| ≤ R := (Real.norm_eq_abs _ ▸ norm_le_pi_norm p i).trans h1
      have h4 : |(z i : ℝ)| ≤ (⌈R⌉₊ + 3 : ℕ) := by
        have := abs_sub_le (z i : ℝ) (p i) 0
        rw [sub_zero, sub_zero, abs_sub_comm (z i : ℝ) (p i)] at this
        have h5 := Nat.le_ceil R
        push_cast
        linarith [hpz i]
      exact_mod_cast h4
    rw [hS₀, latticeBox, Finset.mem_Icc]
    constructor <;> intro i <;> have := abs_le.1 (h2 i) <;> simp only [Pi.zero_apply] <;> omega
  have htotal : ∀ u, IsZeroTotal (X.current u) := by
    intro u
    set S := insert u S₀ with hS
    have huS : u ∈ S := Finset.mem_insert_self _ _
    have hsub : S₀ ⊆ S := Finset.subset_insert _ _
    have hqS : ∀ z w, q z w ≠ 0 → z ∈ S ∧ w ∈ S := by
      intro z w h
      obtain ⟨y, hy, hp, hz⟩ := hqne z w h
      refine ⟨hsub (hmemS z _ hp fun i => (hz i).trans (by norm_num)),
        hsub (hmemS w _ hp fun i => ?_)⟩
      have : |y i| ≤ 1 / 2 := hy i
      simp only [Pi.add_apply, intVec, add_sub_cancel_left]
      linarith
    set f : (Fin d → ℤ) → Vec d → ℝ := fun z x =>
      vecDot (cellFlux X.ρ X.c (X.H z) z x) (vecGrad X.θ x) with hf
    have hcell : ∀ z, ContDiff ℝ ∞ (cellFlux X.ρ X.c (X.H z) z) := by
      intro z
      -- `J_z` is `J` for the currents of the cell `z` alone
      have h := (hreg.2 X.c (fun w => if w = z then X.H z else flatCurrent X.c)).1
      have e : fluxField X.ρ X.c (fun w => if w = z then X.H z else flatCurrent X.c) =
          fun x => cellFlux X.ρ X.c (X.H z) z x := by
        funext x
        rw [fluxField, tsum_eq_single z]
        · rw [ite_eq_left rfl]
        · intro w hw
          rw [ite_eq_right hw, cellFlux]
          exact Finset.sum_eq_zero fun a _ => by rw [sub_self, zero_mul, zero_smul]
      rwa [e] at h
    have hgc : Continuous (vecGrad X.θ) := (MeanPotential.contDiff_vecGrad hθ).continuous
    have hfc : ∀ z, Continuous (f z) := fun z =>
      continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp (hcell z).continuous).mul ((continuous_apply i).comp hgc)
    have hfs : ∀ z, HasCompactSupport (f z) := by
      intro z
      refine HasCompactSupport.intro hθc.isCompact fun x hx => ?_
      have : vecGrad X.θ x = 0 := by
        by_contra h
        exact hx (hgrad x h)
      simp [hf, this, vecDot]
    have hfi : ∀ z, Integrable (f z) := fun z => (hfc z).integrable_of_hasCompactSupport (hfs z)
    -- the data
    have h1 : ∑ a : Terminal d n, X.θbar (intVec u + a.point) * (X.H u a - flatCurrent X.c a) =
        ∫ x, f u x :=
      sum_kernelMean_mul_eq hρ hθ hθc X.c (hH.1 u) u
    have h2 : ∑ w ∈ S, q u w = ∫ x, f u x := by
      rw [integral_eq_sum_cells (hfi u) S fun w y hy h => ?_]
      have hp : intVec w + y ∈ tsupport X.θ := by
        refine hgrad _ fun h0 => h ?_
        simp [hf, h0, vecDot]
      refine hsub (hmemS w _ hp fun i => ?_)
      have : |y i| ≤ 1 / 2 := hy i
      simp only [Pi.add_apply, intVec, add_sub_cancel_left]
      linarith
    -- the integrals over the cell `u`
    have hint : ∀ g : Vec d → ℝ, Continuous g →
        Integrable g (volume.restrict (closedCell d)) := fun g hg =>
      hg.continuousOn.integrableOn_compact (isCompact_closedCell d)
    have hsh : Continuous fun y : Vec d => intVec u + y := continuous_const.add continuous_id
    set g₁ : Vec d → ℝ := fun y => vecDot (vecGrad X.θ (intVec u + y)) (X.J (intVec u + y))
      with hg₁
    set g₂ : Vec d → ℝ := fun y => vecDot (vecGrad X.θ (intVec u + y)) (X.meanFlux (intVec u + y))
      with hg₂
    have hdot : ∀ M : Vec d → Vec d, Continuous M →
        Continuous fun y => vecDot (vecGrad X.θ (intVec u + y)) (M (intVec u + y)) := by
      intro M hM
      exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp (hgc.comp hsh)).mul
        ((continuous_apply i).comp (hM.comp hsh))
    have hg₁c : Continuous g₁ := hdot _ hJ.continuous
    have hg₂c : Continuous g₂ := hdot _ hPJ.continuous
    have h3 : ∑ z ∈ S, q z u = ∫ y in closedCell d, g₁ y := by
      have e : ∀ z, q z u = ∫ y in closedCell d, f z (intVec u + y) := fun z => rfl
      simp only [e]
      rw [← integral_finsetSum S fun z _ => hint (fun y => f z (intVec u + y)) ((hfc z).comp hsh)]
      refine setIntegral_congr_fun (measurableSet_closedCell d) fun y _ => ?_
      by_cases h0 : vecGrad X.θ (intVec u + y) = 0
      · simp [hf, hg₁, h0, vecDot]
      have hp := hgrad _ h0
      have hJS : X.J (intVec u + y) = ∑ z ∈ S, cellFlux X.ρ X.c (X.H z) z (intVec u + y) := by
        refine tsum_eq_sum fun z hz => ?_
        by_contra h
        exact hz (hsub (hmemS z _ hp fun i =>
          (abs_sub_le_of_cellFlux_ne_zero hρ h i).trans (by norm_num)))
      change ∑ z ∈ S, cellFlux X.ρ X.c (X.H z) z (intVec u + y) ⬝ᵥ vecGrad X.θ (intVec u + y) =
        vecGrad X.θ (intVec u + y) ⬝ᵥ X.J (intVec u + y)
      rw [hJS, dotProduct_comm, sum_dotProduct]
    have h4 : ∑ k, (chainTerm X.L X.K k).sign *
        ∑ a : Terminal d n, faceFlux (X.termField k) u a =
          -(∫ y in closedCell d, g₁ y) + ∫ y in closedCell d, g₂ y := by
      have e : ∀ k, ∑ a : Terminal d n, faceFlux (X.termField k) u a =
          ∫ y in closedCell d, divergence (X.termField k) (intVec u + y) := fun k =>
        sum_faceFlux (contDiff_infty.1 (hterm k).1 1) u
      have hdc : ∀ k, Continuous fun y => divergence (X.termField k) (intVec u + y) := by
        intro k
        refine continuous_finsetSum _ fun i _ => (continuous_apply i).comp ?_
        exact (((hterm k).1.continuous_fderiv (by simp)).comp hsh).clm_apply continuous_const
      simp only [e, ← integral_const_mul]
      rw [← integral_finsetSum _ fun k _ => (hint _ (hdc k)).const_mul _, ← integral_neg,
        ← integral_add (show Integrable (fun y => -g₁ y) (volume.restrict (closedCell d)) from
          (hint g₁ hg₁c).neg) (hint g₂ hg₂c)]
      refine setIntegral_congr_fun (measurableSet_closedCell d) fun y _ => ?_
      have htelJ := hcomm X.J hJ.continuous.locallyIntegrable (intVec u + y)
      have h5 : ∑ k, (chainTerm X.L X.K k).sign * divergence (X.termField k) (intVec u + y) =
          -(vecGrad X.θ (intVec u + y) ⬝ᵥ ∑ k, (chainTerm X.L X.K k).sign •
            meanDiff X.χ (chainTerm X.L X.K k).inner (chainTerm X.L X.K k).outer X.J
              (intVec u + y)) := by
        rw [dotProduct_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [(hterm k).2.1, dotProduct_smul, smul_eq_mul, mul_neg]
        rfl
      change ∑ k, (chainTerm X.L X.K k).sign * divergence (X.termField k) (intVec u + y) =
        -g₁ y + g₂ y
      rw [h5, htelJ, dotProduct_sub, neg_sub]
      change g₂ y - g₁ y = -g₁ y + g₂ y
      ring
    have h5 : ∑ a : Terminal d n, faceFlux V₀ u a = ∫ y in closedCell d, g₂ y := by
      rw [sum_faceFlux (contDiff_infty.1 hV₀s 1) u]
      refine setIntegral_congr_fun (measurableSet_closedCell d) fun y _ => ?_
      rw [hV₀, divergence_smul (contDiff_infty.1 hθ 1) (contDiff_infty.1 hPJ 1), hdivPJ, mul_zero,
        add_zero]
    have h6 : ∑ a : Terminal d n, ∑ k, (chainTerm X.L X.K k).sign * faceFlux (X.termField k) u a =
        ∑ k, (chainTerm X.L X.K k).sign * ∑ a : Terminal d n, faceFlux (X.termField k) u a := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    change ∑ a, X.current u a = 0
    simp only [CutData.current, hshift, ← hV₀]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, h1,
      sum_transferCurrent q S hqS u huS, h2, h3, h6, h4, h5]
    ring
  -- the current vanishes away from the support
  have hzero : ∀ u ∉ Z, X.current u = 0 := by
    intro u hu
    funext a
    have h1 : X.θbar (intVec u + a.point) = 0 := by
      by_contra h
      obtain ⟨p, hp, hpx⟩ := exists_of_kernelMean_one_ne_zero hρ h
      refine hu (hnear u p (subset_tsupport _ hp) fun i => ?_)
      have h2 : |a.point i| ≤ 1 / 2 := Terminal.point_mem a i
      have h3 := hpx i
      simp only [Pi.add_apply, intVec] at h3
      rw [abs_le] at h2 h3 ⊢
      constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
    have h2 : transferCurrent q u a = 0 := by
      by_contra h
      obtain ⟨z, w, hzw, hbox⟩ := exists_of_transferCurrent_ne_zero h
      obtain ⟨y, hy, hp, hz⟩ := hqne z w hzw
      refine hu (hnear u _ hp fun i => ?_)
      have h3 : |y i| ≤ 1 / 2 := hy i
      have h4 := hz i
      simp only [Pi.add_apply, intVec] at h4 ⊢
      have h5 : |w i - z i| ≤ 2 := by
        have : |(w i : ℝ) - z i| < 3 := by
          rw [abs_le] at h3 h4
          rw [abs_lt]
          constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
        have h6 : |w i - z i| < 3 := by exact_mod_cast this
        omega
      have h7 : |(u i : ℝ) - z i| ≤ 3 := by
        have := hbox i
        exact_mod_cast (show |u i - z i| ≤ 3 by omega)
      rw [abs_le] at h4 h7 ⊢
      constructor <;> linarith [h4.1, h4.2, h7.1, h7.2]
    have h3 : ∀ V : Vec d → Vec d, (∀ x, V x ≠ 0 → x ∈ tsupport X.θ) → faceFlux V u a = 0 := by
      intro V hV
      by_contra h
      obtain ⟨x, hx, hxu⟩ := exists_of_faceFlux_ne_zero h
      exact hu (hnear u x (hV x hx) fun i => (hxu i).trans (by norm_num))
    simp only [CutData.current, hshift, ← hV₀, h1, h2, zero_mul, zero_add, Pi.zero_apply,
      h3 _ (hfield _), h3 V₀ hV₀z, mul_zero, Finset.sum_const_zero, sub_zero]
  refine ⟨fun G => ⟨⟨htotal, fun x => ?_⟩, hzero, fun u hu => ?_⟩, fun z => ?_⟩
  · rw [W3.glueSum_eq]
    have e1 : W3.nextCell x = x.1 + (W3.posTerm (n := n) x).step := by
      simp [W3.nextCell, W3.posTerm, Terminal.step]
    have e2 : W3.negTerm x = (W3.posTerm (n := n) x).opposite := rfl
    rw [e1, e2, hstep, add_neg_cancel]
  · funext a
    have h1 : X.θbar (intVec u + a.point) = 0 := by
      by_contra h
      obtain ⟨p, hp, hpx⟩ := exists_of_kernelMean_one_ne_zero hρ h
      refine hu (hnear u p (subset_tsupport _ hp) fun i => ?_)
      have h2 : |a.point i| ≤ 1 / 2 := Terminal.point_mem a i
      have h3 := hpx i
      simp only [Pi.add_apply, intVec] at h3
      rw [abs_le] at h2 h3 ⊢
      constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
    simp only [cellVolt, CutData.voltage, glue_point, h1, zero_mul, Pi.zero_apply]
  · intro main
    have hadd : ∀ a : Terminal d n, vecDot X.a (intVec z + a.point) =
        vecDot X.a (intVec z) + vecDot X.a a.point := by
      intro a
      simp [vecDot, mul_add, Finset.sum_add_distrib]
    refine ⟨fun c₀ => ⟨X.θ (intVec z) * (X.Φ (intVec z) - c₀), fun a => ?_⟩,
      ⟨X.θ (intVec z) * (X.Φ (intVec z) - X.meanPot (intVec z)), fun a => ?_⟩⟩ <;>
    · simp only [main, ← Finset.sum_mul, htel, cellVolt, CutData.voltage, glue_point,
        cellFlatVolt, CutData.residualConst, CutData.residualMean, CutData.taylorError,
        CutData.cellValue, hadd]
      ring

end HDHC
