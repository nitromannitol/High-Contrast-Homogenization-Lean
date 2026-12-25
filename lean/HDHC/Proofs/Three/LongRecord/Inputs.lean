module

public import HDHC.Defs.SanityLinear
public import HDHC.Defs.Three.Tests
public import HDHC.Proofs.Walk.AffineEnvironment.Moments
public import HDHC.Proofs.Walk.EnvironmentTranspose
public import HDHC.Proofs.Walk.GlobalNetwork
public import HDHC.Proofs.Walk.RecordLocality.Fill
public import HDHC.Proofs.Walk.WalkMeasurable
public import HDHC.Proofs.Walk.WalkRange

/-!
# Measurability, admissibility and moments for the projection on long records

The observation is measurable, the walk is admissible, the starting mass is a function of the
record, the mass of a box has a second moment, and `H_t ≥ 1`.
-/

@[expose] public section

open MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal

namespace HDHC.LongRecord

variable {d n : ℕ} {S : Type} [MeasurableSpace S]

/-- An observation with finitely many data is measurable. -/
theorem measurable_observe {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}
    (hE : E.IsEnvironment s K U) (U' : ℝ) (p : Vec d) (t : ℝ) (o : Observation d)
    (lo hi : Fin d → ℤ) (ho : o.SupportedIn (Set.Icc lo hi)) :
    Measurable (E.observe U' p t o) := by
  have hv : ∀ y, Measurable fun x => E.volt p t x y :=
    WalkW7.measurable_volt WalkMeasurable.proof hE p t
  have hfin : ∀ z ∉ Finset.Icc lo hi, z ∉ Set.Icc lo hi := fun z hz h => hz (Finset.mem_Icc.2 h)
  cases o with
  | mass r =>
    have h : E.observe U' p t (.mass r) = fun x => ∑ z ∈ Finset.Icc lo hi,
        r z * faceSum z fun y => E.mass x y * E.corr p t x y := by
      funext x
      exact tsum_eq_sum fun z hz => by rw [ho z (hfin z hz), zero_mul]
    rw [h]
    refine Finset.measurable_sum _ fun z _ => Measurable.const_mul ?_ _
    simp only [faceSum, WalkEnv.corr]
    exact Finset.measurable_sum _ fun a _ => (hE.measurable_mass _).mul ((hv _).sub_const _)
  | flux a c =>
    have h : E.observe U' p t (.flux a c) = fun x => ∑ z ∈ Finset.Icc lo hi,
        ((E.field x z *ᵥ cellVolt (E.volt p t x) z) ⬝ᵥ cellFlatVolt (a z) +
          (√U')⁻¹ * (flatCurrent (c z) ⬝ᵥ cellVolt (E.volt p t x) z)) := by
      funext x
      refine tsum_eq_sum fun z hz => ?_
      obtain ⟨h1, h2⟩ := ho z (hfin z hz)
      have h3 : cellFlatVolt (n := n) (0 : Vec d) = 0 := by
        funext y; simp [cellFlatVolt, vecDot]
      have h4 : flatCurrent (n := n) (0 : Vec d) = 0 := by
        funext y; simp [flatCurrent, vecDot]
      rw [h1, h2, h3, h4]
      simp
    rw [h]
    refine Finset.measurable_sum _ fun z _ => Measurable.add ?_ (Measurable.const_mul ?_ _)
    · simp only [dotProduct, mulVec, cellVolt]
      refine Finset.measurable_sum _ fun i _ => Measurable.mul_const ?_ _
      exact Finset.measurable_sum _ fun j _ =>
        ((hE.measurable_map i j).comp (measurable_pi_apply z)).mul (hv _)
    · simp only [dotProduct, cellVolt]
      exact Finset.measurable_sum _ fun i _ => (hv _).const_mul _

/-- The environment of a level is an environment for both orientations. -/
theorem isEnvironment_sideEnv [StandardBorelSpace S] {F : Level d n S} {V : CellEnv d S}
    {m : Sample d S → Contact d n → ℝ} {κ₀ : ℝ} {s : WalkConst} {K : ℝ}
    (hE : (F.walkEnv V m κ₀).IsEnvironment s K F.U) (side : Bool) :
    (F.sideEnv V m κ₀ side).IsEnvironment s K F.U := by
  cases side with
  | false => exact hE
  | true => exact (EnvironmentTranspose.proof d n s S _ K F.U hE).1

/-- The walk of an environment is almost surely admissible. -/
theorem ae_isAdmissible (hd : 1 ≤ d) {E : WalkEnv d n S} {s : WalkConst} {K U t : ℝ}
    (hE : E.IsEnvironment s K U) (ht : 0 < t) : ∀ᵐ x ∂E.law, (E.walk t x).IsAdmissible := by
  filter_upwards [hE.isNetworkField, hE.isSpeedMass] with x h1 h2
  exact W3.isAdmissible_fieldWalk hd h1 ht h2.area_le

/-- The starting mass is a measurable function of the record. -/
theorem exists_mass_record {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ} {Q : Measure (Sample d S)}
    [Nonempty (Sample d S)] {m : Sample d S → Contact d n → ℝ} {k R : ℕ} (hkR : k ≤ R)
    (hloc : ∀ x x' y, (∀ z ∈ latticeBox k y.1, x z = x' z) → m x y = m x' y)
    (hmm : ∀ y, Measurable fun x => m x y)
    {W : Sample d S → KilledWalk (Fin d → ℤ) (Contact d n)} (hadm : ∀ᵐ x ∂Q, (W x).IsAdmissible)
    {ρ : ℕ → ℝ≥0∞} {P : Contact d n → Procedure Ξ fun _ : Fin d → ℤ => S}
    {path : Contact d n → Record Ξ (fun _ : Fin d → ℤ => S) →
      List (List (WalkStep (Fin d → ℤ) (Contact d n)))}
    (hrec : ∀ y, RecordsWalk ν W (fun y' => latticeBox R y'.1) ρ y (P y) (path y)) :
    ∃ mb : Contact d n → Record Ξ (fun _ : Fin d → ℤ => S) → ℝ≥0∞, (∀ y, Measurable (mb y)) ∧
      ∀ y, ∀ᵐ x ∂Q, ∀ᵐ ξ ∂ν, mb y ((P y).record ξ x) = ENNReal.ofReal (m x y) := by
  classical
  let x₀ : Sample d S := Classical.arbitrary _
  refine ⟨fun y w => ENNReal.ofReal (m (RecordW1.fill x₀ w) y), fun y =>
    ((hmm y).comp (RecordW1.measurable_fill x₀)).ennreal_ofReal, fun y => ?_⟩
  filter_upwards [hadm] with x hx
  filter_upwards [(hrec y).queried x hx] with ξ hξ
  congr 1
  refine hloc _ _ _ fun z hz => ?_
  refine RecordW1.fill_record (P y) x₀ x ξ ?_
  rw [hξ.2]
  refine Set.mem_iUnion₂.2 ⟨y, List.mem_cons_self, ?_⟩
  simp only [latticeBox, Finset.mem_Icc, Pi.le_def, Finset.coe_Icc, Set.mem_Icc] at hz ⊢
  exact ⟨fun i => by have := hz.1 i; omega, fun i => by have := hz.2 i; omega⟩

/-- The second moment of the mass of one face. -/
theorem lintegral_faceSum_sq_le {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}
    (hE : E.IsEnvironment s K U) (hK : 1 ≤ K) (z : Fin d → ℤ) :
    ∫⁻ x, ENNReal.ofReal (faceSum z (E.mass x)) ^ 2 ∂E.law ≤
      ENNReal.ofReal (max s.c 1 ^ 2 * ((2 * s.k + 1) ^ d : ℕ) *
        (2 * K) ^ max (s.cH (max s.c 1 * 2)) 0) := by
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = max s.c 1 := ⟨_, rfl⟩
  have h1 : 1 ≤ c₁ := hc₁ ▸ le_max_right _ _
  have h0 : 0 ≤ c₁ := zero_le_one.trans h1
  rw [← hc₁]
  have h2 : ∀ᵐ x ∂E.law, ENNReal.ofReal (faceSum z (E.mass x)) ^ 2 ≤
      ENNReal.ofReal c₁ ^ 2 *
        ((latticeBox s.k z).sup fun z => ENNReal.ofReal (E.weights x z) ^ c₁) ^ (2 : ℝ) := by
    filter_upwards [WalkW7.ae_good hE] with x hx
    rw [← hc₁] at hx
    have hw : ∀ z, 0 ≤ E.weights x z := fun z => zero_le_one.trans (hx.1.one_le_H z)
    obtain ⟨z₁, hz₁, hmax⟩ := Finset.exists_max_image (latticeBox s.k z) (E.weights x)
      ⟨z, by simp [latticeBox, Pi.le_def]⟩
    rw [ENNReal.rpow_ofNat, ← mul_pow]
    gcongr
    refine (ENNReal.ofReal_le_ofReal (hx.2.mass_le z _ hmax)).trans ?_
    rw [ENNReal.ofReal_mul h0, ← ENNReal.ofReal_rpow_of_nonneg (hw z₁) h0]
    gcongr
    exact Finset.le_sup (f := fun z => ENNReal.ofReal (E.weights x z) ^ c₁) hz₁
  refine (lintegral_mono_ae h2).trans ?_
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  refine (mul_le_mul_right (WalkW7.lintegral_sup_weights_rpow_le hE hK _ h1 one_le_two) _).trans
    (le_of_eq ?_)
  rw [← ENNReal.ofReal_pow h0, ← ENNReal.ofReal_mul (by positivity), W3.card_latticeBox,
    mul_assoc]

/-- The number of cells of a box. -/
theorem card_Icc_le {lo hi : Fin d → ℤ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ i, (hi i : ℝ) - lo i + 1 ≤ ρ) : ((Finset.Icc lo hi).card : ℝ) ≤ ρ ^ d := by
  rw [Pi.card_Icc]
  push_cast
  calc ∏ i, ((Finset.Icc (lo i) (hi i)).card : ℝ) ≤ ∏ _i : Fin d, ρ := by
        refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
        rw [Int.card_Icc]
        have h1 : (((hi i + 1 - lo i).toNat : ℤ) : ℝ) = max ((hi i : ℝ) + 1 - lo i) 0 := by
          rw [Int.toNat_eq_max]; push_cast; rfl
        rw [Int.cast_natCast] at h1
        rw [h1]
        exact max_le (by linarith [h i]) hρ
    _ = ρ ^ d := by simp

/-- The second moment of the mass of a box of polynomial size. -/
theorem exists_mass_moment (d : ℕ) (s : WalkConst) (M' : ℝ) (hM' : 0 ≤ M') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (S : Type) [MeasurableSpace S] (E : WalkEnv d n S) (K U T : ℝ),
      E.IsEnvironment s K U → 1 ≤ K → 1 ≤ T → ∀ lo hi : Fin d → ℤ,
      (∀ i, (hi i : ℝ) - lo i + 1 ≤ T ^ M') →
      ∫⁻ x, (∑ z ∈ Finset.Icc lo hi, ENNReal.ofReal (faceSum z (E.mass x))) ^ 2 ∂E.law ≤
        ENNReal.ofReal ((2 * K * T) ^ C) := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = max s.c 1 ^ 2 * ((2 * s.k + 1) ^ d : ℕ) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = max (s.cH (max s.c 1 * 2)) 0 := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have ha0 : 0 ≤ a := ha ▸ le_max_right _ _
  refine ⟨2 * D + a + 2 * (M' * d), by positivity, ?_⟩
  intro n S _ E K U T hE hK hT lo hi hbox
  have hT0 : 0 < T := by linarith
  have hb : 2 ≤ 2 * K := by linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = (Finset.Icc lo hi).card := ⟨_, rfl⟩
  have hN' : (N : ℝ) ≤ T ^ (M' * d) := by
    rw [hN, Real.rpow_mul hT0.le, Real.rpow_natCast]
    exact card_Icc_le (Real.rpow_nonneg hT0.le _) hbox
  have h1 : ∫⁻ x, (∑ z ∈ Finset.Icc lo hi, ENNReal.ofReal (faceSum z (E.mass x))) ^ 2 ∂E.law ≤
      N * ∑ z ∈ Finset.Icc lo hi, ∫⁻ x, ENNReal.ofReal (faceSum z (E.mass x)) ^ 2 ∂E.law := by
    have hm : ∀ z, Measurable fun x => ENNReal.ofReal (faceSum z (E.mass x)) ^ 2 := fun z =>
      (WalkW7.measurable_faceSum_mass hE z).ennreal_ofReal.pow_const 2
    rw [← lintegral_finsetSum _ fun z _ => hm z,
      ← lintegral_const_mul _ (Finset.measurable_sum _ fun z _ => hm z)]
    refine lintegral_mono fun x => ?_
    rw [hN]
    have := ENNReal.rpow_sum_le_const_mul_sum_rpow (Finset.Icc lo hi)
      (fun z => ENNReal.ofReal (faceSum z (E.mass x))) one_le_two
    simp only [ENNReal.rpow_ofNat] at this
    norm_num at this
    exact this
  refine h1.trans ?_
  calc (N : ℝ≥0∞) * ∑ z ∈ Finset.Icc lo hi,
        ∫⁻ x, ENNReal.ofReal (faceSum z (E.mass x)) ^ 2 ∂E.law ≤
      N * ∑ _z ∈ Finset.Icc lo hi, ENNReal.ofReal (D * (2 * K) ^ a) := by
        gcongr with z _
        rw [hD, ha]
        exact lintegral_faceSum_sq_le hE hK z
    _ = ENNReal.ofReal (N * (N * (D * (2 * K) ^ a))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← hN, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hbT : 2 * K ≤ 2 * K * T := le_mul_of_one_le_right (by linarith) hT
        have hTb : T ≤ 2 * K * T := le_mul_of_one_le_left hT0.le (by linarith)
        have hp : 0 < 2 * K * T := by positivity
        have e1 : D ≤ (2 * K * T) ^ (2 * D) := by
          have h2 : D ≤ (2 * K) ^ (2 * D) := by
            have := WalkW7.add_mul_rpow_le (b := 2 * K) hb hD0 le_rfl le_rfl le_rfl
            simpa using this
          exact h2.trans (Real.rpow_le_rpow (by linarith) hbT (by positivity))
        have e2 : (2 * K) ^ a ≤ (2 * K * T) ^ a := Real.rpow_le_rpow (by linarith) hbT ha0
        have e3 : (N : ℝ) ≤ (2 * K * T) ^ (M' * d) :=
          hN'.trans (Real.rpow_le_rpow hT0.le hTb (by positivity))
        have e4 : (2 * K * T) ^ (2 * D + a + 2 * (M' * d)) = (2 * K * T) ^ (M' * d) *
            ((2 * K * T) ^ (M' * d) * ((2 * K * T) ^ (2 * D) * (2 * K * T) ^ a)) := by
          rw [← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_add hp]
          congr 1; ring
        rw [e4]
        gcongr

/-- A positive semidefinite matrix with shortest radius at least one has determinant at least
one. -/
theorem one_le_det {L : Mat d} (hL : L.PosSemidef) {ρ : ℝ} (hρ : 1 ≤ ρ) (h : HasRadiusGE L ρ) :
    1 ≤ L.det := by
  rw [hL.isHermitian.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  refine Finset.one_le_prod₀ fun i _ => ?_
  have h0 := hL.eigenvalues_nonneg i
  obtain ⟨v, hv⟩ : ∃ v : Vec d, v = (hL.isHermitian.eigenvectorBasis i).ofLp := ⟨_, rfl⟩
  have h1 : vecNormSq v = 1 := by
    have := norm_toLp_sq v
    rw [← this, hv]
    simp
  have h2 : L *ᵥ v = hL.isHermitian.eigenvalues i • v := by
    rw [hv]; exact hL.isHermitian.mulVec_eigenvectorBasis i
  have h3 := h v
  rw [h2, h1] at h3
  have h4 : vecNormSq (hL.isHermitian.eigenvalues i • v) = hL.isHermitian.eigenvalues i ^ 2 := by
    have : vecNormSq (hL.isHermitian.eigenvalues i • v) =
        hL.isHermitian.eigenvalues i ^ 2 * vecNormSq v := by
      simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, h1, mul_one]
  rw [h4] at h3
  nlinarith

/-- `H_t ≥ 1` for `t ≥ T_*`. -/
theorem one_le_visitVolume {𝔟 : CompactBase} {E₀ : ℝ → ℝ → ℝ} {β e c E K : ℝ} {n : ℕ} {S : Type}
    [MeasurableSpace S] [StandardBorelSpace S] {V : CellEnv d S} {F : Level d n S}
    (hd : 1 ≤ d) (hE₀ : IsThreshold d 𝔟 E₀) (hsh : IsShape β e) (hc : 1 ≤ c) (hE : E₀ e c ≤ E)
    (hn : 1 ≤ n) (hK : 1 < K) (hV : IsCellEnv 𝔟 K V) (hF : IsLevel V c F) {t : ℝ}
    (ht : F.U * F.radius β e E K ^ 2 ≤ t) :
    1 ≤ F.radius β e E K ∧ 1 ≤ F.visitVolume (F.radius β e E K) t := by
  obtain ⟨h1, h2, -⟩ := hE₀.one_level β e c E hsh hc hE n S V K hn hK hV F hF
  have hU := hF.one_le
  have hUβ : 1 ≤ F.U ^ β := Real.one_le_rpow hU (by linarith [hsh.half_lt])
  have hr : 1 ≤ F.radius β e E K := hUβ.trans h1
  refine ⟨hr, ?_⟩
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h3 : 1 ≤ (F.L β e E K).det := by
    refine one_le_det ((psdSqrt_posSemidef F.M).smul (by linarith)) ?_ h2
    nlinarith
  have h4 : (F.L β e E K).det = F.radius β e E K ^ d * F.A.det := by
    rw [Level.L, det_smul, Fintype.card_fin]
  rw [h4] at h3
  have h5 : 1 ≤ t / (F.U * F.radius β e E K ^ 2) := (one_le_div (by positivity)).2 ht
  exact one_le_mul_of_one_le_of_one_le h3 h5

end HDHC.LongRecord
