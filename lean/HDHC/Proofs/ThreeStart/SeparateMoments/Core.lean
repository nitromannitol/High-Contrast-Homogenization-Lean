module

public import HDHC.Proofs.ThreeStart.SeparateMoments.Stationary

/-!
# The averages of the slopes and of the currents

Helper for `SeparateMoments.Stmt`. The bound of the flux minus the effective response of the
average, `StrictGain`, gives the same bound for the two averages: the gradient part of the averaged
slope is orthogonal to the corrected moments, which have no divergence.
-/

@[expose] public section

open MeasureTheory Matrix Filter
open scoped ENNReal Topology

namespace HDHC.T4

variable {n : ℕ} {S : Type*} [MeasurableSpace S]

/-- `Σ_z θ_z (g_{C_z}(u) - p)`. -/
noncomputable def gradAvg (u : Sample 3 S → Contact 3 n → ℝ) (p : Vec 3)
    (Θ : Finset (Fin 3 → ℤ)) (θ : (Fin 3 → ℤ) → ℝ) (x : Sample 3 S) : Vec 3 :=
  fun i => ∑ z ∈ Θ, θ z * slopeErr u p i x z

/-- `Σ_z θ_z (j_{C_z} - D₀ p)`. -/
noncomputable def fluxAvg (E : WalkEnv 3 n S) (U : ℝ) (D₀ : Mat 3)
    (u : Sample 3 S → Contact 3 n → ℝ) (p : Vec 3) (Θ : Finset (Fin 3 → ℤ))
    (θ : (Fin 3 → ℤ) → ℝ) (x : Sample 3 S) : Vec 3 :=
  fun i => ∑ z ∈ Θ, θ z * (cellMoment (E.physCurrent U u x z) i - (D₀ *ᵥ p) i)

theorem vecNormSq_eq (v : Vec 3) : vecNormSq v = ∑ i, v i ^ 2 := by
  simp only [vecNormSq, vecDot, sq]

/-- Young's inequality for the identity between the corrected moments and the gradient part. -/
private theorem young_le {T Km : Mat 3} (hKm : Kmᵀ = -Km) {lam : ℝ} (hlam : 0 < lam)
    (hlow : ∀ v, lam * vecNormSq v ≤ v ⬝ᵥ T *ᵥ v) {B Q R : Vec 3}
    (hQ : Q = (T + Km) *ᵥ B + R) :
    lam / 2 * vecNormSq B ≤ ∑ i, Q i * B i + vecNormSq R / (2 * lam) := by
  have h1 : B ⬝ᵥ (Km *ᵥ B) = 0 := by
    have h2 : B ⬝ᵥ (Km *ᵥ B) = -(B ⬝ᵥ (Km *ᵥ B)) := by
      conv_lhs => rw [dotProduct_mulVec, ← mulVec_transpose, hKm, neg_mulVec, neg_dotProduct,
        dotProduct_comm]
    linarith
  have h3 : ∑ i, Q i * B i = B ⬝ᵥ (T *ᵥ B) + B ⬝ᵥ R := by
    have : ∑ i, Q i * B i = B ⬝ᵥ Q := by
      rw [dotProduct_comm]
      rfl
    rw [this, hQ, dotProduct_add, add_mulVec, dotProduct_add, h1, add_zero]
  have h4 : -(B ⬝ᵥ R) ≤ lam / 2 * vecNormSq B + vecNormSq R / (2 * lam) := by
    have h5 : 0 ≤ (∑ i, (lam * B i + R i) ^ 2) / (2 * lam) :=
      div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    have h6 : (∑ i, (lam * B i + R i) ^ 2) / (2 * lam) =
        lam / 2 * vecNormSq B + vecNormSq R / (2 * lam) + B ⬝ᵥ R := by
      rw [vecNormSq_eq, vecNormSq_eq]
      simp only [dotProduct, Fin.sum_univ_three]
      field_simp
      ring
    linarith
  have h7 := hlow B
  linarith

private theorem integral_sq_eq {d : ℕ} {Q : Measure (Sample d S)} (hQ : ShiftInvariant Q)
    {X : Sample d S → (Fin d → ℤ) → ℝ} (hX : LatStat Q X) (z : Fin d → ℤ) :
    ∫ x, X x z ^ 2 ∂Q = ∫ x, X x 0 ^ 2 ∂Q := by
  have h := LatStat.integral_mul_shift hQ hX hX z 0 0
  simp only [zero_add, ← sq] at h
  exact h.symm

variable {E : WalkEnv 3 n S} {s : WalkConst} {K U κ : ℝ} {p : Vec 3}
  {u : Sample 3 S → Contact 3 n → ℝ}

/-- The gradient of the flat part: `b_{z + e_i} - b_z` is the limit of the differences of the area
means of the stationary functions that approximate `u - p · x`. -/
private theorem exists_potential (hE : E.IsEnvironment s K U) (hu : E.IsSolution U p u) :
    ∃ β : ℕ → Sample 3 S → (Fin 3 → ℤ) → ℝ, (∀ k, LatStat E.law (β k)) ∧ ∀ i : Fin 3,
      Tendsto (fun k => ∫ x, (β k x (0 + unit i) - β k x 0 -
        (bmean u p x (0 + unit i) - bmean u p x 0)) ^ 2 ∂E.law) atTop (𝓝 0) := by
  have hprob := hE.isProbabilityMeasure
  have hQ := shiftInvariant_law hE
  obtain ⟨ψ, hψm, hψs, hψ⟩ := hu.approx
  set β : ℕ → Sample 3 S → (Fin 3 → ℤ) → ℝ :=
    fun k x z => areaMean (cellVolt (ψ k x) z) with hβdef
  set c : ℝ := (2 * ((3 : ℕ) : ℝ))⁻¹ * contactArea 3 n with hc
  have hmean : ∀ v : Terminal 3 n → ℝ, areaMean v = ∑ a, c * v a := by
    intro v
    simp only [areaMean, smul_eq_mul, Finset.mul_sum, hc, mul_assoc]
  have hψshift : ∀ k (a : Fin 3 → ℤ), ∀ᵐ x ∂E.law, ∀ z,
      cellVolt (ψ k (shiftSample a x)) z = cellVolt (ψ k x) (z + a) := by
    intro k a
    filter_upwards [hψs k a] with x hx z
    funext b
    simp only [cellVolt]
    rw [hx, shiftContact_glue]
  have hβ : ∀ k, LatStat E.law (β k) := by
    intro k
    refine ⟨?_, fun a => (hψshift k a).mono fun x hx z => by simp only [hβdef, hx z]⟩
    simp only [hβdef, hmean, cellVolt]
    exact memLp_finsetSum _ fun a _ => (hψm k _).const_mul _
  refine ⟨β, hβ, fun i => ?_⟩
  -- the differences of the error
  set f : Terminal 3 n → Terminal 3 n → ℕ → Sample 3 S → (Fin 3 → ℤ) → ℝ :=
    fun a₀ a k x z => (cellVolt (ψ k x) z a - cellVolt (ψ k x) z a₀) -
      (cen u p x z a - cen u p x z a₀) with hf
  have hcen : ∀ (a₀ a : Terminal 3 n) (x : Sample 3 S), cen u p x 0 a - cen u p x 0 a₀ =
      (cellVolt (u x) 0 a - cellVolt (u x) 0 a₀) - vecDot p (a.point - a₀.point) := by
    intro a₀ a x
    have h1 : vecDot p (a.point - a₀.point) = vecDot p a.point - vecDot p a₀.point := by
      simp only [vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [h1]
    simp only [cen]
    ring
  have hfm : ∀ a₀ a k, MemLp (fun x => f a₀ a k x 0) 2 E.law := by
    intro a₀ a k
    simp only [hf, hcen]
    exact ((hψm k _).sub (hψm k _)).sub ((hu.volt_sq a a₀).sub (memLp_const _))
  have hf0 : ∀ a₀ a, Tendsto (fun k => ∫ x, f a₀ a k x 0 ^ 2 ∂E.law) atTop (𝓝 0) := by
    intro a₀ a
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hψ a a₀)
    rw [ENNReal.toReal_zero] at h1
    refine h1.congr fun k => ?_
    rw [Function.comp_apply, integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun x => sq_nonneg _) ((hfm a₀ a k).aestronglyMeasurable.pow 2)]
    congr 1
    refine lintegral_congr fun x => ?_
    congr 1
    simp only [hf, hcen]
    ring
  set D : Terminal 3 n → ℕ → Sample 3 S → (Fin 3 → ℤ) → ℝ :=
    fun a₀ k x z => ∑ a, c * f a₀ a k x z with hD
  have hDstat : ∀ a₀ k, LatStat E.law (D a₀ k) := by
    intro a₀ k
    refine ⟨memLp_finsetSum _ fun a _ => (hfm a₀ a k).const_mul c, fun a => ?_⟩
    filter_upwards [hψshift k a, cen_shift (p := p) hu.volt_diff a] with x h1 h2 z
    simp only [hD, hf, h1 z, h2 z]
  have hD0 : ∀ a₀, Tendsto (fun k => ∫ x, D a₀ k x 0 ^ 2 ∂E.law) atTop (𝓝 0) := fun a₀ =>
    tendsto_integral_sq_sum Finset.univ (fun _ => c) (f := fun a k x => f a₀ a k x 0)
      (fun a _ k => hfm a₀ a k) fun a _ => hf0 a₀ a
  have hDeq : ∀ a₀ k x z, D a₀ k x z = β k x z - ψ k x (glue z a₀) + cen u p x z a₀ := by
    intro a₀ k x z
    have h1 : D a₀ k x z = areaMean (fun a => (cellVolt (ψ k x) z a - cellVolt (ψ k x) z a₀) -
        (cen u p x z a - cen u p x z a₀)) := (hmean _).symm
    rw [h1, areaMean_sub, areaMean_sub, areaMean_sub, areaMean_const (by norm_num),
      areaMean_const (by norm_num), areaMean_cen]
    simp only [hβdef, cellVolt]
    ring
  set s0 : {j : Fin 3 // j ≠ i} → Fin (3 ^ n) := fun _ => 0 with hs0
  set ap : Terminal 3 n := ⟨i, true, s0⟩ with hap
  set am : Terminal 3 n := ⟨i, false, s0⟩ with ham
  have herr : ∀ k x, β k x (0 + unit i) - β k x 0 -
      (bmean u p x (0 + unit i) - bmean u p x 0) = D am k x (0 + unit i) - D ap k x 0 := by
    intro k x
    have h1 : glue (0 : Fin 3 → ℤ) ap = glue (0 + unit i) am := W3.glue_shared 0 i s0
    rw [hDeq, hDeq, ← cellVolt_sub_bmean, ← cellVolt_sub_bmean]
    simp only [cellVolt, h1]
    ring
  have hbound : ∀ k, ∫ x, (β k x (0 + unit i) - β k x 0 -
      (bmean u p x (0 + unit i) - bmean u p x 0)) ^ 2 ∂E.law ≤
      2 * ∫ x, D am k x 0 ^ 2 ∂E.law + 2 * ∫ x, D ap k x 0 ^ 2 ∂E.law := by
    intro k
    simp only [herr]
    have i1 := ((hDstat am k).memLp hQ (0 + unit i)).integrable_sq
    have i2 := ((hDstat ap k).memLp hQ 0).integrable_sq
    rw [← integral_sq_eq hQ (hDstat am k) (0 + unit i), ← integral_const_mul,
      ← integral_const_mul, ← integral_add (i1.const_mul 2) (i2.const_mul 2)]
    refine integral_mono_ae ?_ ((i1.const_mul 2).add (i2.const_mul 2))
      (.of_forall fun x => ?_)
    · exact (((hDstat am k).memLp hQ _).sub ((hDstat ap k).memLp hQ _)).integrable_sq
    · nlinarith only [sq_nonneg (D am k x (0 + unit i) + D ap k x 0)]
  refine squeeze_zero (fun k => integral_nonneg fun x => sq_nonneg _) hbound ?_
  simpa using ((hD0 am).const_mul 2).add ((hD0 ap).const_mul 2)

/-- The two averages are bounded by the average of the flux minus the effective response and by the
size of the cells. -/
theorem integral_averages_le (hE : E.IsEnvironment s K U) (hU : 1 ≤ U)
    (hu : E.IsSolution U p u) {T Km : Mat 3} (hKm : Kmᵀ = -Km) {lam τ L : ℝ} (hlam : 0 < lam)
    (hlow : ∀ v, lam * vecNormSq v ≤ v ⬝ᵥ T *ᵥ v)
    (hup : ∀ v, vecNormSq ((T + Km) *ᵥ v) ≤ τ * vecNormSq v) (hτL : τ ≤ L)
    (hlamL : 1 ≤ L * lam ^ 2) (hL : 1 ≤ L) (hκ : 1 ≤ κ) (hc : s.c ≤ κ) {cU : ℝ}
    (hcU1 : 1 ≤ cU) (hcU : cU ≤ κ)
    (hprice : ∀ (H : ℝ), 1 ≤ H → ∀ A : CellMap 3 n, IsRegularCellMap U s.c H A →
      (∀ v h v' h' : Terminal 3 n → ℝ, IsZeroTotal h → IsZeroTotal h' →
        |pairPairing v h v' h'| / √U ≤ √(unitPrice U A v h * unitPrice U A v' h')) ∧
      (∀ v, unitPrice U A v (√U • A *ᵥ v) = 2 * energy A v) ∧
      (∀ v h : Terminal 3 n → ℝ, IsZeroTotal h → energy A v ≤ unitPrice U A v h) ∧
      ∀ (ℓ h : Terminal 3 n → ℝ) (b : ℝ), 0 ≤ b → HasLipBound ℓ b → IsZeroTotal h →
        unitPrice U A ℓ h ≤ cU * H ^ cU * (b ^ 2 + currentNormSq h))
    (Θ : Finset (Fin 3 → ℤ)) {θ : (Fin 3 → ℤ) → ℝ} (hΘ : ∀ z ∉ Θ, θ z = 0) {δ : ℝ}
    (hδ : ∀ (i : Fin 3) (D : Finset (Fin 3 → ℤ)), ∑ z ∈ D, |θ (z + unit i) - θ z| ≤ δ)
    {M : ℝ} (hΨi : Integrable (fun x => cellSize E U κ p u x 0) E.law)
    (hΨ : ∫ x, cellSize E U κ p u x 0 ∂E.law ≤ M) :
    Integrable (fun x => vecNormSq (fluxAvg E U (T + Km) u p Θ θ x -
        (T + Km) *ᵥ gradAvg u p Θ θ x)) E.law ∧
      Integrable (fun x => vecNormSq (gradAvg u p Θ θ x) +
        vecNormSq (fluxAvg E U (T + Km) u p Θ θ x)) E.law ∧
      ∫ x, (vecNormSq (gradAvg u p Θ θ x) + vecNormSq (fluxAvg E U (T + Km) u p Θ θ x))
          ∂E.law ≤
        26 * L ^ 3 * ((∫ x, vecNormSq (fluxAvg E U (T + Km) u p Θ θ x -
            (T + Km) *ᵥ gradAvg u p Θ θ x) ∂E.law) +
          3 * (δ ^ 2 * ((2 * κ + 9) * M)) + 400 * κ * (δ ^ 2 * M)) := by
  have hprob := hE.isProbabilityMeasure
  have hQ := shiftInvariant_law hE
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  have hM : 0 ≤ M := by
    refine le_trans (integral_nonneg_of_ae (hE.isNetworkField.mono fun x hx => ?_)) hΨ
    exact cellSize_nonneg hU0 hx 0
  set D₀ : Mat 3 := T + Km with hD₀
  set Ψ : Sample 3 S → (Fin 3 → ℤ) → ℝ := fun x z => cellSize E U κ p u x z with hΨdef
  have hκ0 : 0 ≤ κ := zero_le_one.trans hκ
  -- the faces and the slopes
  have hface : ∀ i, LatStat E.law (faceRem u p i) ∧
      ∫ x, faceRem u p i x 0 ^ 2 ∂E.law ≤ (2 * κ + 9) * M := by
    intro i
    have h := latStat_of_sq_le (Q := E.law) (f := faceRem u p i) (Ψ := Ψ) (K := 2 * κ + 9) hΨi
      (measurable_faceMean_cen hu.measurable_volt 0 i false).aestronglyMeasurable
      (hE.isNetworkField.mono fun x hx =>
        (faceMean_sq_le _ i false).trans (areaNormSq_cen_le hU0 hκ hc hx 0))
      fun a => (cen_shift (p := p) hu.volt_diff a).mono fun x hx z => by
        simp only [faceRem, hx z]
    exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left hΨ (by positivity))⟩
  have hslope : ∀ i, LatStat E.law (slopeErr u p i) := by
    intro i
    have hm : Measurable fun x => slopeErr u p i x 0 := by
      simp only [slopeErr_eq]
      exact (measurable_faceMean_cen hu.measurable_volt 0 i true).sub
        (measurable_faceMean_cen hu.measurable_volt 0 i false)
    refine (latStat_of_sq_le (Q := E.law) (f := slopeErr u p i) (Ψ := Ψ)
      (K := 2 * (2 * κ + 9)) hΨi hm.aestronglyMeasurable
      (hE.isNetworkField.mono fun x hx => ?_)
      fun a => (cen_shift (p := p) hu.volt_diff a).mono fun x hx z => by
        simp only [slopeErr_eq, hx z]).1
    have h1 := areaNormSq_cen_le (u := u) (p := p) hU0 hκ hc hx 0
    have h2 := sum_faceMean_sq_le (cen u p x 0)
    have h3 := Finset.single_le_sum (f := fun i => ∑ e : Bool, faceMean i e (cen u p x 0) ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    simp only [Fintype.sum_bool] at h3 h2
    rw [slopeErr_eq]
    nlinarith only [h1, h2, h3,
      sq_nonneg (faceMean i true (cen u p x 0) + faceMean i false (cen u p x 0))]
  -- the gradient part
  set db : Fin 3 → Sample 3 S → (Fin 3 → ℤ) → ℝ := fun i x z =>
    slopeErr u p i x z + faceRem u p i x z - faceRem u p i x (z + unit i) with hdb
  have hdbS : ∀ i, LatStat E.law (db i) := fun i =>
    ((hslope i).add (hface i).1).sub ((hface i).1.translate hQ (unit i))
  -- the moments
  have hW : ∀ A : Finset (Fin 3),
      LatStat E.law (fun x => cornerMoment (E.physCurrent U u x) A) ∧
      ∀ z, ∫ x, cornerMoment (E.physCurrent U u x) A z ^ 2 ∂E.law ≤ 18 * κ * M := by
    intro A
    have h1 := latStat_cornerMoment hu A
    refine ⟨h1, fun z => ?_⟩
    rw [integral_sq_eq hQ h1 z]
    refine le_trans (integral_mono_ae (h1.memLp hQ 0).integrable_sq
      (hΨi.const_mul (18 * κ)) (hE.isNetworkField.mono fun x hx => ?_)) ?_
    · exact sq_cornerMoment_le hκ hcU1 hcU hU hprice hx A 0
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hΨ (by positivity)
  set sol : Fin 3 → Sample 3 S → (Fin 3 → ℤ) → ℝ := fun i x z =>
    solMoment (E.physCurrent U u x) i z - (D₀ *ᵥ p) i with hsol
  have hsolS : ∀ i, LatStat E.law (sol i) := fun i =>
    (latStat_solMoment hE hu i).sub (LatStat.const _)
  have hmom : ∀ (i : Fin 3) z,
      MemLp (fun x => cellMoment (E.physCurrent U u x z) i) 2 E.law := by
    intro i z
    refine ((hW {i}).1.memLp hQ z).ae_eq (hu.isCurrentField.mono fun x hx => ?_)
    exact (cellMoment_eq_dot_corner (hx.1 z) i).symm
  -- the averages
  set G : Fin 3 → Sample 3 S → ℝ := fun i x => gradAvg u p Θ θ x i with hG
  set J : Fin 3 → Sample 3 S → ℝ := fun i x => fluxAvg E U D₀ u p Θ θ x i with hJ
  set B : Fin 3 → Sample 3 S → ℝ := fun i x => ∑ z ∈ Θ, θ z * db i x z with hB
  set Q : Fin 3 → Sample 3 S → ℝ := fun i x => ∑ z ∈ Θ, θ z * sol i x z with hQdef
  set F : Sample 3 S → Vec 3 := fun x =>
    fluxAvg E U D₀ u p Θ θ x - D₀ *ᵥ gradAvg u p Θ θ x with hF
  set R : Sample 3 S → Vec 3 := fun x => fun i => G i x - B i x with hR
  set Z : Sample 3 S → Vec 3 := fun x => fun i => Q i x - J i x with hZ
  set R' : Sample 3 S → Vec 3 := fun x => F x + D₀ *ᵥ R x + Z x with hR'
  have hGm : ∀ i, MemLp (G i) 2 E.law := fun i =>
    memLp_finsetSum _ fun z _ => ((hslope i).memLp hQ z).const_mul _
  have hJm : ∀ i, MemLp (J i) 2 E.law := fun i =>
    memLp_finsetSum _ fun z _ => ((hmom i z).sub (memLp_const _)).const_mul _
  have hBm : ∀ i, MemLp (B i) 2 E.law := fun i =>
    memLp_finsetSum _ fun z _ => ((hdbS i).memLp hQ z).const_mul _
  have hQm : ∀ i, MemLp (Q i) 2 E.law := fun i =>
    memLp_finsetSum _ fun z _ => ((hsolS i).memLp hQ z).const_mul _
  have hmul : ∀ (M : Mat 3) (v : Sample 3 S → Vec 3),
      (∀ i, MemLp (fun x => v x i) 2 E.law) → ∀ i, MemLp (fun x => (M *ᵥ v x) i) 2 E.law := by
    intro M v hv i
    simp only [mulVec, dotProduct]
    exact memLp_finsetSum _ fun j _ => (hv j).const_mul _
  have hFm : ∀ i, MemLp (fun x => F x i) 2 E.law := fun i =>
    (hJm i).sub (hmul D₀ _ hGm i)
  have hRm : ∀ i, MemLp (fun x => R x i) 2 E.law := fun i => (hGm i).sub (hBm i)
  have hZm : ∀ i, MemLp (fun x => Z x i) 2 E.law := fun i => (hQm i).sub (hJm i)
  have hR'm : ∀ i, MemLp (fun x => R' x i) 2 E.law := fun i =>
    ((hFm i).add (hmul D₀ _ hRm i)).add (hZm i)
  have hsq : ∀ v : Sample 3 S → Vec 3, (∀ i, MemLp (fun x => v x i) 2 E.law) →
      Integrable (fun x => vecNormSq (v x)) E.law ∧
      ∫ x, vecNormSq (v x) ∂E.law = ∑ i, ∫ x, v x i ^ 2 ∂E.law := by
    intro v hv
    simp only [vecNormSq_eq]
    exact ⟨integrable_finsetSum _ fun i _ => (hv i).integrable_sq,
      integral_finsetSum _ fun i _ => (hv i).integrable_sq⟩
  -- the remainders
  have hsum : ∀ (X : Sample 3 S → (Fin 3 → ℤ) → ℝ), LatStat E.law X → ∀ (i : Fin 3)
      (D : Finset (Fin 3 → ℤ)) (N : ℝ), ∫ x, X x 0 ^ 2 ∂E.law ≤ N →
      ∫ x, (∑ z ∈ D, (θ (z + unit i) - θ z) * X x z) ^ 2 ∂E.law ≤ δ ^ 2 * N := by
    intro X hX i D N hN
    refine (integral_sq_average_le hQ hX D _).trans (mul_le_mul ?_ hN
      (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _))
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hδ i D) 2
  have hRR : ∫ x, vecNormSq (R x) ∂E.law ≤ 3 * (δ ^ 2 * ((2 * κ + 9) * M)) := by
    rw [(hsq R hRm).2]
    have h1 : ∀ i, ∫ x, R x i ^ 2 ∂E.law ≤ δ ^ 2 * ((2 * κ + 9) * M) := by
      intro i
      set D := Θ ∪ Θ.image (fun z => z - unit i) with hD
      have h2 : ∀ x, R x i ^ 2 =
          (∑ z ∈ D, (θ (z + unit i) - θ z) * faceRem u p i x (z + unit i)) ^ 2 := by
        intro x
        have h3 := sum_mul_sub_shift Θ hΘ (unit i) fun z => faceRem u p i x (z + unit i)
        simp only [sub_add_cancel] at h3
        rw [← h3, ← neg_sq]
        congr 1
        simp only [hR, hG, hB, gradAvg, hdb, ← Finset.sum_sub_distrib,
          ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun z _ => by ring
      simp only [h2]
      refine hsum _ ((hface i).1.translate hQ (unit i)) i D _ ?_
      rw [integral_sq_eq hQ (hface i).1]
      exact (hface i).2
    refine (Finset.sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hZZ : ∫ x, vecNormSq (Z x) ∂E.law ≤ 400 * κ * (δ ^ 2 * M) := by
    rw [(hsq Z hZm).2, Fin.sum_univ_three]
    have hZeq : ∀ x i, Z x i = ∑ z ∈ Θ, θ z *
        (solMoment (E.physCurrent U u x) i z - cellMoment (E.physCurrent U u x z) i) := by
      intro x i
      simp only [hZ, hQdef, hJ, fluxAvg, hsol, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun z _ => by ring
    have hC : LatStat E.law (fun x => corr01 (E.physCurrent U u x)) ∧
        ∫ x, corr01 (E.physCurrent U u x) 0 ^ 2 ∂E.law ≤ 162 * κ * M := by
      have h1 := (hW {0, 1}).1.add
        (((hW {0, 1, 2}).1.translate hQ (-unit 2)).sub (hW {0, 1, 2}).1)
      simp only [← sub_eq_add_neg] at h1
      refine ⟨h1, ?_⟩
      have i1 := ((hW {0, 1}).1.memLp hQ 0).integrable_sq
      have i2 := ((hW {0, 1, 2}).1.memLp hQ (0 - unit 2)).integrable_sq
      have i3 := ((hW {0, 1, 2}).1.memLp hQ 0).integrable_sq
      have h2 : ∫ x, corr01 (E.physCurrent U u x) 0 ^ 2 ∂E.law ≤
          ∫ x, 3 * (cornerMoment (E.physCurrent U u x) {0, 1} 0 ^ 2 +
            cornerMoment (E.physCurrent U u x) {0, 1, 2} (0 - unit 2) ^ 2 +
            cornerMoment (E.physCurrent U u x) {0, 1, 2} 0 ^ 2) ∂E.law := by
        refine integral_mono_ae (h1.memLp hQ 0).integrable_sq (((i1.add i2).add i3).const_mul 3)
          (.of_forall fun x => ?_)
        dsimp only [corr01]
        set a := cornerMoment (E.physCurrent U u x) {0, 1} 0
        set b := cornerMoment (E.physCurrent U u x) {0, 1, 2} (0 - unit 2)
        set c := cornerMoment (E.physCurrent U u x) {0, 1, 2} 0
        nlinarith only [sq_nonneg (a - b), sq_nonneg (a + c), sq_nonneg (b + c)]
      have i12 : Integrable (fun x => cornerMoment (E.physCurrent U u x) {0, 1} 0 ^ 2 +
          cornerMoment (E.physCurrent U u x) {0, 1, 2} (0 - unit 2) ^ 2) E.law := i1.add i2
      rw [integral_const_mul, integral_add i12 i3, integral_add i1 i2] at h2
      have h3 := (hW {0, 1}).2 0
      have h4 := (hW {0, 1, 2}).2 (0 - unit 2)
      have h5 := (hW {0, 1, 2}).2 0
      linarith
    have hz0 : ∫ x, Z x 0 ^ 2 ∂E.law ≤ 360 * κ * (δ ^ 2 * M) := by
      set D1 := Θ ∪ Θ.image (fun z => z - unit 1) with hD1
      set D2 := Θ ∪ Θ.image (fun z => z - unit 2) with hD2
      set X : Sample 3 S → ℝ := fun x =>
        ∑ z ∈ D1, (θ (z + unit 1) - θ z) * corr01 (E.physCurrent U u x) z with hX
      set Y : Sample 3 S → ℝ := fun x => ∑ z ∈ D2, (θ (z + unit 2) - θ z) *
        cornerMoment (E.physCurrent U u x) {0, 2} z with hY
      have h1 : ∀ x, Z x 0 = X x + Y x := by
        intro x
        rw [hZeq, hX, hY]
        dsimp only
        rw [← sum_mul_sub_shift Θ hΘ (unit 1) (corr01 (E.physCurrent U u x)),
          ← sum_mul_sub_shift Θ hΘ (unit 2) (cornerMoment (E.physCurrent U u x) {0, 2}),
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← mul_add]
        simp only [solMoment, Matrix.cons_val_zero]
        ring
      have mX : MemLp X 2 E.law :=
        memLp_finsetSum _ fun z _ => (hC.1.memLp hQ z).const_mul _
      have mY : MemLp Y 2 E.law :=
        memLp_finsetSum _ fun z _ => ((hW {0, 2}).1.memLp hQ z).const_mul _
      have hXb : ∫ x, X x ^ 2 ∂E.law ≤ δ ^ 2 * (162 * κ * M) := hsum _ hC.1 1 D1 _ hC.2
      have hYb : ∫ x, Y x ^ 2 ∂E.law ≤ δ ^ 2 * (18 * κ * M) :=
        hsum _ (hW {0, 2}).1 2 D2 _ ((hW {0, 2}).2 0)
      have h2 : ∫ x, Z x 0 ^ 2 ∂E.law ≤ ∫ x, 2 * X x ^ 2 + 2 * Y x ^ 2 ∂E.law := by
        refine integral_mono_ae (hZm 0).integrable_sq
          ((mX.integrable_sq.const_mul 2).add (mY.integrable_sq.const_mul 2))
          (.of_forall fun x => ?_)
        dsimp only
        rw [h1]
        nlinarith only [sq_nonneg (X x - Y x)]
      rw [integral_add (mX.integrable_sq.const_mul 2) (mY.integrable_sq.const_mul 2),
        integral_const_mul, integral_const_mul] at h2
      linarith
    have hz1 : ∫ x, Z x 1 ^ 2 ∂E.law ≤ 18 * κ * (δ ^ 2 * M) := by
      set D2 := Θ ∪ Θ.image (fun z => z - unit 2) with hD2
      have h1 : ∀ x, Z x 1 = ∑ z ∈ D2, (θ (z + unit 2) - θ z) *
          cornerMoment (E.physCurrent U u x) {1, 2} z := by
        intro x
        rw [hZeq, ← sum_mul_sub_shift Θ hΘ (unit 2) (cornerMoment (E.physCurrent U u x) {1, 2})]
        refine Finset.sum_congr rfl fun z _ => ?_
        simp only [solMoment, Matrix.cons_val_one, Matrix.cons_val_zero]
        ring
      simp only [h1]
      refine (hsum _ (hW {1, 2}).1 2 D2 _ ((hW {1, 2}).2 0)).trans (le_of_eq ?_)
      ring
    have hz2 : ∫ x, Z x 2 ^ 2 ∂E.law = 0 := by
      have h1 : ∀ x, Z x 2 = 0 := by
        intro x
        rw [hZeq]
        refine Finset.sum_eq_zero fun z _ => ?_
        simp [solMoment]
      simp [h1]
    have h0 : 0 ≤ κ * (δ ^ 2 * M) := mul_nonneg hκ0 (mul_nonneg (sq_nonneg _) hM)
    linarith
  -- orthogonality
  have horth : ∑ i, ∫ x, Q i x * B i x ∂E.law = 0 := by
    obtain ⟨β, hβ, hβlim⟩ := exists_potential hE hu
    refine sum_integral_average_eq_zero hQ (X := sol) (g := db) (β := β)
      (err := fun i k x z => β k x (z + unit i) - β k x z - db i x z) hsolS hdbS hβ
      (fun i k => (((hβ k).translate hQ (unit i)).sub (hβ k)).sub (hdbS i)) ?_
      (fun i k x z => by simp only [unit]; ring) (fun i => ?_) Θ θ
    · filter_upwards [hu.isCurrentField] with x hx z
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (sum_div_solMoment hx z)
      simp only [hsol, unit]
      ring
    · refine (hβlim i).congr fun k => integral_congr_ae (.of_forall fun x => ?_)
      simp only [hdb, bmean_sub i x 0]
  have hBB : ∫ x, vecNormSq (fun i => B i x) ∂E.law ≤
      (∫ x, vecNormSq (R' x) ∂E.law) / lam ^ 2 := by
    have iB := (hsq (fun x i => B i x) hBm).1
    have iR := (hsq R' hR'm).1
    have iQB : ∀ i, Integrable (fun x => Q i x * B i x) E.law := fun i =>
      (hQm i).integrable_mul (hBm i)
    have h1 : ∫ x, lam / 2 * vecNormSq (fun i => B i x) ∂E.law ≤
        ∫ x, (∑ i, Q i x * B i x) + vecNormSq (R' x) / (2 * lam) ∂E.law := by
      refine integral_mono_ae (iB.const_mul _)
        ((integrable_finsetSum _ fun i _ => iQB i).add (iR.div_const _))
        (.of_forall fun x => ?_)
      refine young_le hKm hlam hlow (Q := fun i => Q i x) ?_
      have h2 : (fun i => B i x) + R x = gradAvg u p Θ θ x := by
        funext i
        simp only [Pi.add_apply, hR, hG]
        ring
      have h3 : (fun i => Q i x) = fluxAvg E U D₀ u p Θ θ x + Z x := by
        funext i
        simp only [Pi.add_apply, hZ, hJ]
        ring
      rw [h3, ← hD₀]
      simp only [hR', hF]
      rw [← h2, mulVec_add]
      abel
    rw [integral_const_mul, integral_add (integrable_finsetSum _ fun i _ => iQB i)
      (iR.div_const _), integral_finsetSum _ fun i _ => iQB i, horth, zero_add,
      integral_div] at h1
    rw [le_div_iff₀ (by positivity)]
    have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * lam by positivity)
    have h5 : 2 * lam * ((∫ x, vecNormSq (R' x) ∂E.law) / (2 * lam)) =
        ∫ x, vecNormSq (R' x) ∂E.law := by
      field_simp
    rw [h5] at h4
    calc _ = 2 * lam * (lam / 2 * ∫ x, vecNormSq (fun i => B i x) ∂E.law) := by ring
      _ ≤ _ := h4
  -- conclusion
  have hFi := (hsq F hFm).1
  have hGi := (hsq (fun x i => G i x) hGm).1
  have hJi := (hsq (fun x i => J i x) hJm).1
  refine ⟨hFi, hGi.add hJi, ?_⟩
  set NF := ∫ x, vecNormSq (F x) ∂E.law with hNF
  set NR := 3 * (δ ^ 2 * ((2 * κ + 9) * M)) with hNR
  set NZ := 400 * κ * (δ ^ 2 * M) with hNZ
  have hNF0 : 0 ≤ NF := integral_nonneg fun x => vecNormSq_nonneg _
  have hNR0 : 0 ≤ NR := by positivity
  have hNZ0 : 0 ≤ NZ := by positivity
  have hDv : ∀ v, vecNormSq (D₀ *ᵥ v) ≤ L * vecNormSq v := fun v =>
    (hup v).trans (mul_le_mul_of_nonneg_right hτL (vecNormSq_nonneg v))
  have hRR' : ∫ x, vecNormSq (R' x) ∂E.law ≤ 3 * (L * (NF + NR + NZ)) := by
    have iR := (hsq R hRm).1
    have iZ := (hsq Z hZm).1
    have h1 : ∫ x, vecNormSq (R' x) ∂E.law ≤
        ∫ x, 3 * (vecNormSq (F x) + L * vecNormSq (R x) + vecNormSq (Z x)) ∂E.law := by
      refine integral_mono_ae (hsq R' hR'm).1 (((hFi.add (iR.const_mul L)).add iZ).const_mul 3)
        (.of_forall fun x => ?_)
      have h2 : ∀ a b c : Vec 3,
          vecNormSq (a + b + c) ≤ 3 * (vecNormSq a + vecNormSq b + vecNormSq c) := by
        intro a b c
        simp only [vecNormSq_eq, ← Finset.sum_add_distrib, Finset.mul_sum, Pi.add_apply]
        refine Finset.sum_le_sum fun i _ => ?_
        nlinarith only [sq_nonneg (a i - b i), sq_nonneg (a i - c i), sq_nonneg (b i - c i)]
      refine (h2 _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      exact add_le_add (add_le_add le_rfl (hDv _)) le_rfl
    have i1 : Integrable (fun x => vecNormSq (F x) + L * vecNormSq (R x)) E.law :=
      hFi.add (iR.const_mul L)
    rw [integral_const_mul, integral_add i1 iZ, integral_add hFi (iR.const_mul L),
      integral_const_mul, ← hNF] at h1
    have h3 := mul_le_mul_of_nonneg_left hRR (zero_le_one.trans hL)
    have h4 := le_mul_of_one_le_left hNF0 hL
    have h5 := le_mul_of_one_le_left hNZ0 hL
    have h6 : 3 * (L * (NF + NR + NZ)) = 3 * (L * NF + L * NR + L * NZ) := by ring
    rw [h6]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    linarith
  set N := NF + NR + NZ with hN
  have hN0 : 0 ≤ N := by positivity
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hB3 : ∫ x, vecNormSq (fun i => B i x) ∂E.law ≤ 3 * (L ^ 2 * N) := by
    refine hBB.trans ?_
    rw [div_le_iff₀ (by positivity)]
    refine hRR'.trans ?_
    have h1 := le_mul_of_one_le_right (mul_nonneg hL0 hN0) hlamL
    calc 3 * (L * N) ≤ 3 * (L * N * (L * lam ^ 2)) := by linarith
      _ = 3 * (L ^ 2 * N) * lam ^ 2 := by ring
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hGG : ∫ x, vecNormSq (fun i => G i x) ∂E.law ≤ 8 * (L ^ 2 * N) := by
    have iB := (hsq (fun x i => B i x) hBm).1
    have iR := (hsq R hRm).1
    have h1 : ∫ x, vecNormSq (fun i => G i x) ∂E.law ≤
        ∫ x, 2 * vecNormSq (fun i => B i x) + 2 * vecNormSq (R x) ∂E.law := by
      refine integral_mono_ae hGi ((iB.const_mul 2).add (iR.const_mul 2))
        (.of_forall fun x => ?_)
      simp only [vecNormSq_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [hR]
      nlinarith only [sq_nonneg (G i x - 2 * B i x)]
    rw [integral_add (iB.const_mul 2) (iR.const_mul 2), integral_const_mul,
      integral_const_mul] at h1
    have h2 : NR ≤ L ^ 2 * N :=
      (show NR ≤ N by rw [hN]; linarith).trans (le_mul_of_one_le_left hN0 hL2)
    linarith
  have hJJ : ∫ x, vecNormSq (fun i => J i x) ∂E.law ≤
      2 * NF + 2 * L * ∫ x, vecNormSq (fun i => G i x) ∂E.law := by
    have h1 : ∫ x, vecNormSq (fun i => J i x) ∂E.law ≤
        ∫ x, 2 * vecNormSq (F x) + 2 * L * vecNormSq (fun i => G i x) ∂E.law := by
      refine integral_mono_ae hJi ((hFi.const_mul 2).add (hGi.const_mul (2 * L)))
        (.of_forall fun x => ?_)
      have h2 : (fun i => J i x) = F x + D₀ *ᵥ (fun i => G i x) := by
        funext i
        simp only [hJ, hF, hG, Pi.add_apply, Pi.sub_apply]
        ring
      have h3 : ∀ a b : Vec 3, vecNormSq (a + b) ≤ 2 * vecNormSq a + 2 * vecNormSq b := by
        intro a b
        simp only [vecNormSq_eq, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply]
        refine Finset.sum_le_sum fun i _ => ?_
        nlinarith only [sq_nonneg (a i - b i)]
      dsimp only
      rw [h2]
      refine (h3 _ _).trans (add_le_add le_rfl ?_)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hDv _) zero_le_two
    rwa [integral_add (hFi.const_mul 2) (hGi.const_mul (2 * L)), integral_const_mul,
      integral_const_mul, ← hNF] at h1
  have hsplit : ∫ x, (vecNormSq (gradAvg u p Θ θ x) + vecNormSq (fluxAvg E U D₀ u p Θ θ x))
      ∂E.law = (∫ x, vecNormSq (fun i => G i x) ∂E.law) +
        ∫ x, vecNormSq (fun i => J i x) ∂E.law := integral_add hGi hJi
  rw [hsplit]
  have h1 : NF ≤ L ^ 3 * N :=
    (show NF ≤ N by rw [hN]; linarith).trans (le_mul_of_one_le_left hN0 (one_le_pow₀ hL))
  have h2 := mul_le_mul_of_nonneg_left hGG (show 0 ≤ 1 + 2 * L by positivity)
  have h3 : L ^ 2 * N ≤ L ^ 3 * N :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (by norm_num)) hN0
  have h4 : (1 + 2 * L) * (8 * (L ^ 2 * N)) = 8 * (L ^ 2 * N) + 16 * (L ^ 3 * N) := by ring
  have h5 : 26 * L ^ 3 * N = 26 * (L ^ 3 * N) := by ring
  rw [h5]
  have h6 : 0 ≤ L ^ 3 * N := mul_nonneg (by positivity) hN0
  linarith

end HDHC.T4
