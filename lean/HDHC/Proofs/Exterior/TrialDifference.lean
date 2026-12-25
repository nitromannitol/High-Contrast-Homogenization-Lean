module

public import HDHC.Statements.Exterior.TrialDifference
public import HDHC.Proofs.Exterior.TrialParts
public import HDHC.Proofs.Exterior.ReturnedMean.Faces
public import HDHC.Proofs.Compact.CutCorrection
public import HDHC.Proofs.Compact.FieldRegularity

/-!
# `TrialDifference.Stmt`: the trial and the exact difference

The trial is admissible by C10 (`CutCorrection.Stmt`); the two identities are linear algebra with
`Σ_i θ_i = 1 - ξ₀`; the last clause is the finite range of the mean `ρ *`, of the paths of the
transfer `τ` and of the face integrals.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

namespace X5

variable {d n m : ℕ}

theorem integrable_bumpMean {ρ f : Vec d → ℝ} (hρ : IsBump ρ) (hf : Continuous f) (x : Vec d) :
    Integrable fun y => (((1 : Mat d).det)⁻¹ * ρ ((1 : Mat d)⁻¹ *ᵥ (x - y))) • f y := by
  simp only [det_one, inv_one, one_mul, one_mulVec, smul_eq_mul]
  have hc' : HasCompactSupport fun y => ρ (x - y) :=
    (MeanPotential.hasCompactSupport_bump hρ).comp_homeomorph (Homeomorph.subLeft x)
  exact ((hρ.contDiff.continuous.comp (by fun_prop)).mul hf).integrable_of_hasCompactSupport
    hc'.mul_right

theorem bumpMean_sub_const {ρ f : Vec d → ℝ} (hρ : IsBump ρ) (hf : Continuous f) (c : ℝ)
    (x : Vec d) : kernelMean ρ 1 (fun y => f y - c) x = kernelMean ρ 1 f x - c := by
  have h1 : ∫ y, ρ (x - y) = 1 := by rw [integral_sub_left_eq_self ρ volume x, hρ.integral]
  have e := integral_sub (integrable_bumpMean hρ hf x)
    (integrable_bumpMean hρ (continuous_const (y := c)) x)
  unfold kernelMean
  simp only [smul_eq_mul, mul_sub] at e ⊢
  rw [e, integral_mul_const]
  simp [h1]

theorem bumpMean_sum {ι : Type*} (s : Finset ι) {ρ : Vec d → ℝ} (hρ : IsBump ρ)
    {f : ι → Vec d → ℝ} (hf : ∀ i, Continuous (f i)) (x : Vec d) :
    kernelMean ρ 1 (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, kernelMean ρ 1 (f i) x := by
  unfold kernelMean
  simp only [Finset.smul_sum]
  exact integral_finsetSum _ fun i _ => integrable_bumpMean hρ (hf i) x

theorem bumpMean_one_sub {ρ f : Vec d → ℝ} (hρ : IsBump ρ) (hf : Continuous f) (x : Vec d) :
    kernelMean ρ 1 (fun y => 1 - f y) x = 1 - kernelMean ρ 1 f x := by
  have h := bumpMean_sub_const hρ hf 1 x
  have e : kernelMean ρ 1 (fun y => 1 - f y) x = -kernelMean ρ 1 (fun y => f y - 1) x := by
    unfold kernelMean
    rw [← integral_neg]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [smul_eq_mul]
    ring
  rw [e, h]
  ring

theorem vecGrad_sub_const (f : Vec d → ℝ) (c : ℝ) : vecGrad (fun y => f y - c) = vecGrad f := by
  funext y i
  simp only [vecGrad, fderiv_sub_const]

/-- The voltage of the difference of the trial and the pair of the top level. -/
theorem trial_voltage (k : ℕ) (m : Fin (k + 1) → ℕ) (X : ∀ i, CutData d n (m i)) (ρ : Vec d → ℝ)
    (p q : Vec d) (hX : ∀ i, (X i).IsAdmissible ∧ (X i).ρ = ρ ∧ (X i).a = p ∧ (X i).c = q)
    (z : Fin d → ℤ) (a : Terminal d n) :
    (flatVolt p z a + ∑ i, cellVolt ((X i).voltage (X i).meanPot) z a) -
        (X (Fin.last k)).v (glue z a) =
      kernelMean ρ 1 (fun y => 1 - ∑ i, (X i).θ y) (intVec z + a.point) * cellFlatVolt p a +
        ∑ i, ((X i).withCutoff fun y =>
          (X i).θ y - if i = Fin.last k then 1 else 0).stripVolt z a -
        (X (Fin.last k)).meanPot (intVec z + a.point) := by
  have hρ : IsBump ρ := (hX 0).2.1 ▸ (hX 0).1.bump_ρ
  have hc : ∀ i, Continuous (X i).θ := fun i => (hX i).1.contDiff.continuous
  set x := intVec z + a.point with hx
  have h0 : kernelMean ρ 1 (fun y => 1 - ∑ i, (X i).θ y) x = 1 - ∑ i, (X i).θbar x := by
    rw [bumpMean_one_sub hρ (continuous_finsetSum _ fun i _ => hc i), bumpMean_sum _ hρ hc]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [CutData.θbar, (hX i).2.1])
  have h1 : ∀ i, ((X i).withCutoff fun y =>
      (X i).θ y - if i = Fin.last k then 1 else 0).stripVolt z a =
      (X i).θbar x * ((X i).v (glue z a) - vecDot p (intVec z) - (X i).meanPot x) -
        if i = Fin.last k then ((X i).v (glue z a) - vecDot p (intVec z) - (X i).meanPot x)
        else 0 := by
    intro i
    have e : ((X i).withCutoff fun y => (X i).θ y - if i = Fin.last k then 1 else 0).θbar x =
        (X i).θbar x - if i = Fin.last k then 1 else 0 :=
      bumpMean_sub_const (hX i).1.bump_ρ (hc i) _ x
    change CutData.θbar _ x * ((X i).v (glue z a) - vecDot (X i).a (intVec z) - (X i).meanPot x) = _
    rw [e, (hX i).2.2.1]
    split_ifs <;> ring
  have h2 : ∀ i, cellVolt ((X i).voltage (X i).meanPot) z a =
      (X i).θbar x * ((X i).v (glue z a) - vecDot p (intVec z) - (X i).meanPot x) -
        (X i).θbar x * cellFlatVolt p a := by
    intro i
    have e : vecDot p x = vecDot p (intVec z) + cellFlatVolt p a := flatVolt_eq p z a
    simp only [cellVolt, CutData.voltage, glue_point, ← hx, (hX i).2.2.1, e]
    ring
  rw [h0, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_congr rfl fun i _ => h2 i, flatVolt_eq]
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ← Finset.sum_mul]
  ring

/-- The current of the difference; the continuity of the mean flux is a hypothesis here. -/
theorem trial_current (k : ℕ) (m : Fin (k + 1) → ℕ) (X : ∀ i, CutData d n (m i)) (ρ : Vec d → ℝ)
    (p q : Vec d) (hX : ∀ i, (X i).IsAdmissible ∧ (X i).ρ = ρ ∧ (X i).a = p ∧ (X i).c = q)
    (hJ : ∀ i, Continuous (X i).meanFlux) (z : Fin d → ℤ) (a : Terminal d n) :
    (flatCurrent q a + ∑ i, (X i).current z a) - (X (Fin.last k)).H z a =
      kernelMean ρ 1 (fun y => 1 - ∑ i, (X i).θ y) (intVec z + a.point) * flatCurrent q a +
        ∑ i, ((X i).withCutoff fun y =>
          (X i).θ y - if i = Fin.last k then 1 else 0).stripCurrent z a -
        faceFlux (X (Fin.last k)).meanFlux z a := by
  have hρ : IsBump ρ := (hX 0).2.1 ▸ (hX 0).1.bump_ρ
  have hc : ∀ i, Continuous (X i).θ := fun i => (hX i).1.contDiff.continuous
  set x := intVec z + a.point with hx
  have h0 : kernelMean ρ 1 (fun y => 1 - ∑ i, (X i).θ y) x = 1 - ∑ i, (X i).θbar x := by
    rw [bumpMean_one_sub hρ (continuous_finsetSum _ fun i _ => hc i), bumpMean_sum _ hρ hc]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [CutData.θbar, (hX i).2.1])
  have h1 : ∀ i, ((X i).withCutoff fun y =>
      (X i).θ y - if i = Fin.last k then 1 else 0).stripCurrent z a =
      (X i).current z a + (X i).θbar x * flatCurrent q a -
        if i = Fin.last k then (X i).H z a - faceFlux (X i).meanFlux z a else 0 := by
    intro i
    set c : ℝ := if i = Fin.last k then 1 else 0 with hcdef
    have e : ((X i).withCutoff fun y => (X i).θ y - c).θbar x = (X i).θbar x - c :=
      bumpMean_sub_const (hX i).1.bump_ρ (hc i) _ x
    have es : ((X i).withCutoff fun y => (X i).θ y - c).shift z a = (X i).shift z a := by
      simp only [CutData.shift, CutData.withCutoff, vecGrad_sub_const]
    have et : ∀ j, ((X i).withCutoff fun y => (X i).θ y - c).termField j = (X i).termField j := by
      intro j
      funext y
      simp only [CutData.termField, CutData.withCutoff, cutField, vecGrad_sub_const, CutData.Φ,
        CutData.F, CutData.J]
    have ef : faceFlux (fun y => ((X i).θ y - c) • (X i).meanFlux y) z a =
        faceFlux (fun y => (X i).θ y • (X i).meanFlux y) z a - c * faceFlux (X i).meanFlux z a := by
      simp only [sub_smul]
      rw [faceFlux_sub (V := fun y => (X i).θ y • (X i).meanFlux y)
        (W := fun y => c • (X i).meanFlux y) ((hc i).smul (hJ i)) ((hJ i).const_smul c),
        faceFlux_const_smul]
    have eg : ((X i).withCutoff fun y => (X i).θ y - c).stripCurrent z a =
        ((X i).θbar x - c) * (X i).H z a + (X i).shift z a +
          ∑ j, (chainTerm (X i).L (X i).K j).sign * faceFlux ((X i).termField j) z a -
          (faceFlux (fun y => (X i).θ y • (X i).meanFlux y) z a -
            c * faceFlux (X i).meanFlux z a) := by
      have es' : ∑ j, (chainTerm (X i).L (X i).K j).sign * faceFlux ((X i).termField j) z a =
          ∑ j, (chainTerm (X i).L (X i).K j).sign * faceFlux
            (((X i).withCutoff fun y => (X i).θ y - c).termField j) z a :=
        Finset.sum_congr rfl fun j _ => by rw [et j]
      rw [← ef, ← e, ← es, es']
      rfl
    rw [eg, CutData.current, (hX i).2.2.2, ← hx, hcdef]
    split_ifs <;> ring
  rw [h0, Finset.sum_congr rfl fun i _ => h1 i]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, ← Finset.sum_mul]
  ring

/-- A point at maximum distance at most `R` from `z` is at Euclidean distance at most `d R`. -/
theorem eucDist_le_of_abs_le (hd : 1 ≤ d) {y z : Vec d} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ i, |y i - z i| ≤ R) : eucDist y z ≤ d * R := by
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (Nat.cast_nonneg _) hR, ?_⟩
  have h1 : vecNormSq (y - z) ≤ ∑ _i : Fin d, R * R := by
    change ∑ i, (y - z) i * (y - z) i ≤ _
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Pi.sub_apply, ← abs_mul_abs_self]
    exact mul_le_mul (h i) (h i) (abs_nonneg _) hR
  have h2 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have h3 : 0 ≤ (d : ℝ) * (R * R) * (d - 1) :=
    mul_nonneg (mul_nonneg (by positivity) (mul_self_nonneg R)) (sub_nonneg.2 h2)
  nlinarith

/-- The terms of a strip vanish on the cells around which the multiplier vanishes. -/
theorem strip_eq_zero (X : CutData d n m) (hρ : IsBump X.ρ) (z : Fin d → ℤ)
    (h : ∀ y : Vec d, (∀ i, |y i - z i| ≤ 10) → X.θ y = 0) :
    X.stripVolt (n := n) z = 0 ∧ X.stripCurrent z = 0 := by
  -- the mean of the multiplier at the terminals
  have hbar : ∀ a : Terminal d n, X.θbar (intVec z + a.point) = 0 := by
    intro a
    by_contra hne
    obtain ⟨y, hy, hyx⟩ := CutCorrection.exists_of_kernelMean_one_ne_zero hρ hne
    refine hy (h y fun i => ?_)
    have h1 : |a.point i| ≤ 1 / 2 := Terminal.point_mem a i
    have h2 := hyx i
    simp only [Pi.add_apply, intVec] at h2
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  -- the gradient near the cell
  have hgrad : ∀ y : Vec d, (∀ i, |y i - z i| < 10) → vecGrad X.θ y = 0 := by
    intro y hy
    have hopen : IsOpen {y : Vec d | ∀ i, |y i - z i| < 10} := by
      have e : {y : Vec d | ∀ i, |y i - z i| < 10} = ⋂ i, {y : Vec d | |y i - z i| < 10} := by
        ext y
        simp
      rw [e]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt ((continuous_apply i).sub continuous_const).abs continuous_const
    have h0 : X.θ =ᶠ[nhds y] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds hy] with y' hy' using h y' fun i => (hy' i).le
    funext i
    simp only [vecGrad, h0.fderiv_eq, fderiv_const_apply, _root_.zero_apply, Pi.zero_apply]
  refine ⟨funext fun a => ?_, funext fun a => ?_⟩
  · simp only [CutData.stripVolt, hbar a, zero_mul, Pi.zero_apply]
  have hterm : ∀ j, faceFlux (X.termField j) z a = 0 := by
    intro j
    refine faceFlux_eq_zero (fun y hy => ?_) a
    have h0 := hgrad y fun i => (hy i).trans_lt (by norm_num)
    simp only [CutData.termField, cutField, h0, mulVec_zero, smul_zero, add_zero]
  have hflux : faceFlux (fun y => X.θ y • X.meanFlux y) z a = 0 := by
    refine faceFlux_eq_zero (fun y hy => ?_) a
    rw [h y fun i => (hy i).trans (by norm_num), zero_smul]
  have hshift : X.shift z a = 0 := by
    by_contra hne
    obtain ⟨z', w, hq, hbox⟩ := CutCorrection.exists_of_transferCurrent_ne_zero hne
    obtain ⟨y, hy, hne'⟩ : ∃ y ∈ closedCell d,
        vecDot (cellFlux X.ρ X.c (X.H z') z' (intVec w + y)) (vecGrad X.θ (intVec w + y)) ≠ 0 := by
      by_contra hc
      refine hq (setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_)
      by_contra h0
      exact hc ⟨y, hy, h0⟩
    have h1 : vecGrad X.θ (intVec w + y) ≠ 0 := fun h0 => hne' (by simp [h0, vecDot])
    have h2 : cellFlux X.ρ X.c (X.H z') z' (intVec w + y) ≠ 0 := fun h0 =>
      hne' (by simp [h0, vecDot])
    refine h1 (hgrad _ fun i => ?_)
    have h3 : |y i| ≤ 1 / 2 := hy i
    have h4 := CutCorrection.abs_sub_le_of_cellFlux_ne_zero hρ h2 i
    simp only [Pi.add_apply, intVec] at h4 ⊢
    have h5 : |w i - z' i| ≤ 2 := by
      have h6 : |(w i : ℝ) - z' i| < 3 := by
        rw [abs_le] at h3 h4
        rw [abs_lt]
        constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
      have h7 : |w i - z' i| < 3 := by exact_mod_cast h6
      omega
    have h8 : |w i - z i| ≤ 5 := by
      have h9 := hbox i
      have h10 := abs_sub_le (w i) (z' i) (z i)
      rw [abs_sub_comm (z' i) (z i)] at h10
      omega
    have h11 : |(w i : ℝ) - z i| ≤ 5 := by exact_mod_cast h8
    rw [abs_le] at h3 h11
    rw [abs_lt]
    constructor <;> linarith [h3.1, h3.2, h11.1, h11.2]
  simp only [CutData.stripCurrent, hbar a, zero_mul, hshift, hterm, hflux, mul_zero,
    Finset.sum_const_zero, add_zero, sub_zero, Pi.zero_apply]

/-- A correction supported near a multiplier that vanishes near the boundary of the cube is a
correction on the cube. -/
theorem cellsNear_subset_cubeCells {θ : Vec d → ℝ} {z₀ : Fin d → ℤ} {L k : ℕ} {r : ℝ}
    (hr : (k : ℝ) + 2 ≤ r) (h : ∀ y ∉ innerBox z₀ L r, θ y = 0) :
    {z | ∃ z' ∈ cellsMeeting (tsupport θ), z ∈ latticeBox k z'} ⊆
      (cubeCells z₀ L : Set (Fin d → ℤ)) := by
  rintro z ⟨z', ⟨y, hy, hys⟩, hz⟩
  have hsub : tsupport θ ⊆ innerBox z₀ L r := by
    refine closure_minimal (fun x hx => ?_) (isClosed_innerBox r)
    by_contra hx'
    exact hx (h x hx')
  rw [SetLike.mem_coe, cubeCells, Fintype.mem_piFinset]
  intro i
  have h1 := hsub hys i
  have h2 : |y i| ≤ 1 / 2 := hy i
  rw [latticeBox, Finset.mem_Icc] at hz
  have h3 : z' i - k ≤ z i := hz.1 i
  have h4 : z i ≤ z' i + k := hz.2 i
  simp only [Pi.add_apply, intVec] at h1
  rw [abs_le] at h2
  have h5 : (z₀ i : ℝ) + k ≤ z' i := by linarith [h1.1, h2.2]
  have h6 : (z' i : ℝ) + k + 1 ≤ z₀ i + L := by linarith [h1.2, h2.1]
  have h7 : z₀ i + (k : ℤ) ≤ z' i := by exact_mod_cast h5
  have h8 : z' i + (k : ℤ) + 1 ≤ z₀ i + L := by exact_mod_cast h6
  rw [Finset.mem_Ico]
  omega

end X5

open X5

/-- E27. -/
theorem TrialDifference.proof : TrialDifference.Stmt := by
  intro d hd
  obtain ⟨k₀, hC10⟩ := CutCorrection.proof_of FieldRegularity.proof d hd
  set R : ℝ := (k₀ : ℝ) + 10 with hR
  have hR0 : 0 ≤ R := by positivity
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hRd : R ≤ d * R := le_mul_of_one_le_left hR0 hd1
  refine ⟨d * R, mul_nonneg (Nat.cast_nonneg _) hR0, ?_⟩
  intro n k m X ρ p q z₀ L _ hX hθ ξ₀ ξ Z T f h
  have hρ : IsBump ρ := (hX 0).2.1 ▸ (hX 0).1.bump_ρ
  have hcorr : ∀ i, IsCorrection (cubeCells z₀ L : Set (Fin d → ℤ))
      ((X i).voltage (X i).meanPot) (X i).current := by
    intro i
    have h1 := (hC10 n (m i) (X i) (hX i).1).1 (X i).meanPot
    have h2 := cellsNear_subset_cubeCells (k := k₀) (r := d * R) (by
      refine le_trans ?_ hRd
      rw [hR]
      linarith) (hθ i)
    exact ⟨h1.isCurrentField, fun z hz => h1.current_eq_zero z fun h => hz (h2 h),
      fun z hz => h1.volt_eq_zero z fun h => hz (h2 h)⟩
  have hJ : ∀ i, Continuous (X i).meanFlux := by
    intro i
    have hreg := FieldRegularity.proof d n (X i).ρ (by omega) (hX i).1.bump_ρ
    exact (MeanPotential.contDiff_kernelMean (hX i).1.bump_χ ((hX i).1.posDef _)
      (hreg.2 (X i).c (X i).H).1.continuous.locallyIntegrable).continuous
  refine ⟨?_, fun z a => trial_voltage k m X ρ p q hX z a,
    fun z a => trial_current k m X ρ p q hX hJ z a, fun i z hz => ?_⟩
  · exact (isAdmissiblePair_flat (cubeCells z₀ L) (p, q)).add_corrections Finset.univ
      (y := fun i => (X i).voltage (X i).meanPot) (k := fun i => (X i).current)
      fun i _ => hcorr i
  · refine strip_eq_zero (Z i) (hX i).1.bump_ρ z fun y hy => hz y ?_
    refine eucDist_le_of_abs_le (by omega) hR0 fun j => (hy j).trans ?_
    rw [hR]
    linarith [(Nat.cast_nonneg k₀ : (0 : ℝ) ≤ k₀)]

end HDHC
