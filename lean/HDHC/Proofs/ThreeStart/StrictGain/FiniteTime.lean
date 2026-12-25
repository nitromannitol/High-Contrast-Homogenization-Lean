module

public import HDHC.Statements.ThreeStart.LinearVariance
public import HDHC.Proofs.ThreeStart.StrictGain.Cell
public import HDHC.Proofs.ThreeStart.StrictGain.Monomials
public import HDHC.Proofs.ThreeStart.StrictGain.Tiles

/-!
# The flux defect of the massive voltage

Step 4 of the proof of `StrictGain.Stmt`: the sum `Σ θ_z F_{C_z}(u_T)` is `√U` times a flux
observation, so `LinearVariance` bounds its variance at the time `T ≈ r^{9/5}` by `r^{-1.082}`.
-/

public section

open MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal

namespace HDHC.StrictGain

variable {n : ℕ} {S : Type} [MeasurableSpace S]

theorem flatCurrent_dotProduct (c : Vec 3) (v : Terminal 3 n → ℝ) :
    flatCurrent c ⬝ᵥ v = vecDot c (cellSlope v) := by
  simp only [dotProduct, flatCurrent, vecDot, cellSlope, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring

theorem dotProduct_cellFlatVolt (U : ℝ) (hU : 0 < U) (A : CellMap 3 n) (a : Vec 3)
    (v : Terminal 3 n → ℝ) :
    (A *ᵥ v) ⬝ᵥ cellFlatVolt a = (√U)⁻¹ * vecDot a (cellMoment (physMap U A *ᵥ v)) := by
  have h : √U ≠ 0 := (Real.sqrt_pos.2 hU).ne'
  simp only [dotProduct, cellFlatVolt, vecDot, cellMoment, physMap, smul_mulVec, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by field_simp

/-- The slopes of the data whose observation is the component `i` of the flux defect. -/
noncomputable def dataA (θ : (Fin 3 → ℤ) → ℝ) (i : Fin 3) (z : Fin 3 → ℤ) : Vec 3 :=
  θ z • Pi.single i 1

/-- The currents of the data whose observation is the component `i` of the flux defect. -/
noncomputable def dataC (D₀ : Mat 3) (θ : (Fin 3 → ℤ) → ℝ) (i : Fin 3) (z : Fin 3 → ℤ) : Vec 3 :=
  -(θ z • (D₀ᵀ *ᵥ Pi.single i 1))

theorem observe_eq (E : WalkEnv 3 n S) {U : ℝ} (hU : 0 < U) (D₀ : Mat 3) (p : Vec 3) (t : ℝ)
    (θ : (Fin 3 → ℤ) → ℝ) (Q : Finset (Fin 3 → ℤ)) (hθ : ∀ z ∉ Q, θ z = 0) (i : Fin 3)
    (x : Sample 3 S) :
    (∑ z ∈ Q, θ z • fluxDefect U D₀ (E.field x z) (cellVolt (E.volt p t x) z)) i =
      √U * E.observe U p t (.flux (dataA θ i) (dataC D₀ θ i)) x := by
  have hs : √U ≠ 0 := (Real.sqrt_pos.2 hU).ne'
  have h1 : E.observe U p t (.flux (dataA θ i) (dataC D₀ θ i)) x =
      ∑ z ∈ Q, (√U)⁻¹ *
        (θ z * fluxDefect U D₀ (E.field x z) (cellVolt (E.volt p t x) z) i) := by
    simp only [WalkEnv.observe, Observation.value, Observation.fluxValue]
    rw [tsum_eq_sum (s := Q)]
    · refine Finset.sum_congr rfl fun z _ => ?_
      rw [dotProduct_cellFlatVolt U hU, flatCurrent_dotProduct]
      have h2 : ∀ y : Vec 3, vecDot (dataA θ i z) y = θ z * y i := fun y => by
        change (θ z • Pi.single i 1 : Vec 3) ⬝ᵥ y = _
        rw [smul_dotProduct, single_one_dotProduct, smul_eq_mul]
      have h3 : ∀ y : Vec 3, vecDot (dataC D₀ θ i z) y = -(θ z * (D₀ *ᵥ y) i) := fun y => by
        change (-(θ z • (D₀ᵀ *ᵥ Pi.single i 1)) : Vec 3) ⬝ᵥ y = _
        rw [neg_dotProduct, smul_dotProduct, mulVec_transpose, ← dotProduct_mulVec,
          single_one_dotProduct, smul_eq_mul]
      rw [h2, h3, fluxDefect, Pi.sub_apply]
      ring
    · intro z hz
      have h0 : θ z = 0 := hθ z hz
      have h2 : dataA θ i z = 0 := by rw [dataA, h0, zero_smul]
      have h3 : dataC D₀ θ i z = 0 := by rw [dataC, h0, zero_smul, neg_zero]
      rw [h2, h3]
      have h4 : (cellFlatVolt (0 : Vec 3) : Terminal 3 n → ℝ) = 0 := by
        funext a
        simp [cellFlatVolt, vecDot]
      have h5 : (flatCurrent (0 : Vec 3) : Terminal 3 n → ℝ) = 0 := by
        funext a
        simp [flatCurrent, vecDot]
      rw [h4, h5, dotProduct_zero, zero_dotProduct, mul_zero, add_zero]
  rw [h1, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hs]

/-- A cube that contains the support of weights at side `r`, of side at most `2 C₀ r`. -/
theorem exists_support_cube {C₀ r : ℝ} {θ : (Fin 3 → ℤ) → ℝ} (hC : 1 ≤ C₀) (hr : 1 ≤ r)
    (h : IsBoundedWeight C₀ r θ) :
    ∃ (lo : Fin 3 → ℤ) (m : ℕ), 1 ≤ m ∧ (m : ℝ) ≤ 2 * C₀ * r ∧
      ∀ z ∉ cubeCells lo m, θ z = 0 := by
  obtain ⟨lo, hlo⟩ := h.support
  have h0 : 0 ≤ C₀ * r := by positivity
  have h1 : 1 ≤ C₀ * r := one_le_mul_of_one_le_of_one_le hC hr
  refine ⟨lo, ⌊C₀ * r⌋₊ + 1, by omega, ?_, fun z hz => ?_⟩
  · push_cast
    linarith [Nat.floor_le h0]
  by_contra h2
  refine hz (Fintype.mem_piFinset.2 fun i => Finset.mem_Ico.2 ?_)
  obtain ⟨h3, h4⟩ := hlo z h2 i
  refine ⟨h3, ?_⟩
  have h5 : ((z i - lo i).toNat : ℝ) ≤ C₀ * r := by
    have h6 : (((z i - lo i).toNat : ℕ) : ℤ) = z i - lo i := Int.toNat_of_nonneg (by omega)
    have h7 : (((z i - lo i).toNat : ℕ) : ℝ) = (z i : ℝ) - lo i := by
      rw [← Int.cast_natCast, h6]
      push_cast
      ring
    rw [h7]
    linarith
  have h8 := Nat.le_floor h5
  omega

/-- The sum of the absolute values of the weights is bounded. -/
theorem sum_abs_weight_le {C₀ r : ℝ} {θ : (Fin 3 → ℤ) → ℝ} (hC : 1 ≤ C₀) (hr : 1 ≤ r)
    (h : IsBoundedWeight C₀ r θ) {lo : Fin 3 → ℤ} {m : ℕ} (hm : (m : ℝ) ≤ 2 * C₀ * r) :
    ∑ z ∈ cubeCells lo m, |θ z| ≤ 8 * C₀ ^ 4 ∧
      ∑ z ∈ cubeCells lo m, θ z ^ 2 ≤ 8 * C₀ ^ 5 * r ^ (-3 : ℝ) := by
  have hr0 : 0 < r := by linarith
  have hsize : ∀ z, |θ z| ≤ C₀ * r ^ (-3 : ℝ) := fun z => by
    have := h.size z
    norm_num at this ⊢
    exact this
  have hcard : ((cubeCells lo m).card : ℝ) ≤ 8 * C₀ ^ 3 * r ^ 3 := by
    rw [card_cubeCells]
    push_cast
    exact (pow_le_pow_left₀ (Nat.cast_nonneg m) hm 3).trans_eq (by ring)
  have h3 : r ^ 3 * r ^ (-3 : ℝ) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr0]
    norm_num
  constructor
  · refine (Finset.sum_le_card_nsmul _ _ _ fun z _ => hsize z).trans ?_
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
    linear_combination 8 * C₀ ^ 4 * h3
  · have h4 : ∀ z ∈ cubeCells lo m, θ z ^ 2 ≤ (C₀ * r ^ (-3 : ℝ)) ^ 2 := fun z _ => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hsize z) 2
    refine (Finset.sum_le_card_nsmul _ _ _ h4).trans ?_
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
    linear_combination (8 * C₀ ^ 5 * r ^ (-3 : ℝ)) * h3

/-- The real number behind the variance bound: it is at most `B^a r^{-541/500}`. -/
theorem variance_number {B r T C₀ U K c aT aτ : ℝ} {m N : ℕ} (hB : 2 ≤ B) (hr : 1 ≤ r)
    (hC : 1 ≤ C₀) (hU : 1 ≤ U) (hUB : U ≤ B) (hK : 1 ≤ 2 * K) (hKB : 2 * K ≤ B)
    (hrT : r ^ (9 / 5 : ℝ) ≤ T) (hTr : T ≤ B ^ aT * r ^ (9 / 5 : ℝ))
    (hm : (m : ℝ) ≤ 2 * C₀ * r) (hN : 120 * C₀ ^ 5 * (1 + 2 * C₀) ≤ 2 ^ N) :
    U * ((2 * K) ^ c * T ^ (1 / 100 : ℝ) *
        (U * (T * (1 + m / √T)) * (8 * C₀ ^ 5 * r ^ (-3 : ℝ) * (1 + 4 * (B ^ aτ) ^ 2)))) *
        (3 * B ^ (0 : ℝ)) ≤
      B ^ (2 + |c| + aT * (101 / 100) + 2 * max aτ 0 + N) * r ^ (-(541 / 500) : ℝ) := by
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hr0 : 0 < r := by linarith
  have hT0 : 0 < T := (Real.rpow_pos_of_pos hr0 _).trans_le hrT
  have h1 : (2 * K) ^ c ≤ B ^ |c| := rpow_le_base_rpow hK hKB
  have h2 : T * T ^ (1 / 100 : ℝ) ≤ B ^ (aT * (101 / 100)) * r ^ (909 / 500 : ℝ) := by
    have h3 : T * T ^ (1 / 100 : ℝ) = T ^ (101 / 100 : ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one T]
      rw [← Real.rpow_add hT0]
      norm_num
    rw [h3]
    refine (Real.rpow_le_rpow hT0.le hTr (by norm_num)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hB0.le,
      ← Real.rpow_mul hr0.le]
    norm_num
  have h4 : 1 + m / √T ≤ (1 + 2 * C₀) * r ^ (1 / 10 : ℝ) := by
    have h5 : r ^ (9 / 10 : ℝ) ≤ √T := by
      have h6 := Real.sqrt_le_sqrt hrT
      rwa [Real.sqrt_eq_rpow (r ^ (9 / 5 : ℝ)), ← Real.rpow_mul hr0.le,
        show (9 / 5 : ℝ) * (1 / 2) = 9 / 10 by norm_num] at h6
    have h7 : (m : ℝ) / √T ≤ 2 * C₀ * r ^ (1 / 10 : ℝ) := by
      rw [div_le_iff₀ (Real.sqrt_pos.2 hT0)]
      have h8 : r ^ (1 / 10 : ℝ) * r ^ (9 / 10 : ℝ) = r := by
        rw [← Real.rpow_add hr0]
        norm_num
      have h9 := mul_le_mul_of_nonneg_left h5
        (by positivity : (0 : ℝ) ≤ 2 * C₀ * r ^ (1 / 10 : ℝ))
      rw [mul_assoc (2 * C₀) (r ^ (1 / 10 : ℝ)) (r ^ (9 / 10 : ℝ)), h8] at h9
      linarith
    have h10 : (1 : ℝ) ≤ r ^ (1 / 10 : ℝ) := Real.one_le_rpow hr (by norm_num)
    linarith
  have h11 : 1 + 4 * (B ^ aτ) ^ 2 ≤ 5 * B ^ (2 * max aτ 0) := by
    have h12 : (B ^ aτ) ^ 2 ≤ B ^ (2 * max aτ 0) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hB0.le]
      refine Real.rpow_le_rpow_of_exponent_le hB1 ?_
      push_cast
      linarith [le_max_left aτ 0]
    have h13 : (1 : ℝ) ≤ B ^ (2 * max aτ 0) :=
      Real.one_le_rpow hB1 (by positivity)
    linarith
  have hU2 : U * U ≤ B ^ (2 : ℝ) := by
    rw [Real.rpow_two, sq]
    exact mul_le_mul hUB hUB (by linarith) hB0.le
  have hN' : 120 * C₀ ^ 5 * (1 + 2 * C₀) ≤ B ^ (N : ℝ) := by
    rw [Real.rpow_natCast]
    exact hN.trans (pow_le_pow_left₀ zero_le_two hB N)
  have hm0 : 0 ≤ 1 + (m : ℝ) / √T := by positivity
  have hrexp : r ^ (909 / 500 : ℝ) * r ^ (1 / 10 : ℝ) * r ^ (-3 : ℝ) =
      r ^ (-(541 / 500) : ℝ) := by
    rw [← Real.rpow_add hr0, ← Real.rpow_add hr0]
    norm_num
  calc U * ((2 * K) ^ c * T ^ (1 / 100 : ℝ) *
        (U * (T * (1 + m / √T)) * (8 * C₀ ^ 5 * r ^ (-3 : ℝ) * (1 + 4 * (B ^ aτ) ^ 2)))) *
        (3 * B ^ (0 : ℝ))
      = (U * U) * (2 * K) ^ c * (T * T ^ (1 / 100 : ℝ)) * (1 + m / √T) *
          (1 + 4 * (B ^ aτ) ^ 2) * (24 * C₀ ^ 5 * r ^ (-3 : ℝ)) := by
        rw [Real.rpow_zero]
        ring
    _ ≤ B ^ (2 : ℝ) * B ^ |c| * (B ^ (aT * (101 / 100)) * r ^ (909 / 500 : ℝ)) *
          ((1 + 2 * C₀) * r ^ (1 / 10 : ℝ)) * (5 * B ^ (2 * max aτ 0)) *
          (24 * C₀ ^ 5 * r ^ (-3 : ℝ)) := by
        have hK0 : 0 ≤ (2 * K) ^ c := Real.rpow_nonneg (by linarith) c
        gcongr
    _ = B ^ (2 : ℝ) * B ^ |c| * B ^ (aT * (101 / 100)) * B ^ (2 * max aτ 0) *
          (120 * C₀ ^ 5 * (1 + 2 * C₀)) *
          (r ^ (909 / 500 : ℝ) * r ^ (1 / 10 : ℝ) * r ^ (-3 : ℝ)) := by ring
    _ ≤ B ^ (2 : ℝ) * B ^ |c| * B ^ (aT * (101 / 100)) * B ^ (2 * max aτ 0) * B ^ (N : ℝ) *
          r ^ (-(541 / 500) : ℝ) := by
        rw [hrexp]
        gcongr
    _ = _ := by
        rw [← Real.rpow_add hB0, ← Real.rpow_add hB0, ← Real.rpow_add hB0, ← Real.rpow_add hB0]

/-- Step 4: the variance of `Σ θ_z F_{C_z}(u_T)`. -/
theorem finite_time_variance (h : LinearVariance.Stmt) (s : WalkConst) {C₀ aT aτ : ℝ}
    (hC : 1 ≤ C₀) : ∃ a : ℝ,
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv 3 n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U →
      ∀ (D₀ : Mat 3) (p : Vec 3) (T r : ℝ) (θ : (Fin 3 → ℤ) → ℝ) (lo : Fin 3 → ℤ) (m : ℕ)
        (e : ℝ≥0∞),
      (∀ y : Vec 3, vecNormSq (D₀ᵀ *ᵥ y) ≤ 4 * ((2 * K * U) ^ aτ) ^ 2 * vecNormSq y) →
      1 ≤ r → IsBoundedWeight C₀ r θ → 1 ≤ m → (m : ℝ) ≤ 2 * C₀ * r →
      (∀ z ∉ cubeCells lo m, θ z = 0) → U ≤ T → r ^ (9 / 5 : ℝ) ≤ T →
      T ≤ (2 * K * U) ^ aT * r ^ (9 / 5 : ℝ) → E.slopeEnergy p T ≤ 3 * e →
      (∀ i, AEStronglyMeasurable (fun x => (∑ z ∈ cubeCells lo m,
        θ z • fluxDefect U D₀ (E.field x z) (cellVolt (E.volt p T x) z)) i) E.law) ∧
      (∀ i, MemLp (fun x => (∑ z ∈ cubeCells lo m,
        θ z • fluxDefect U D₀ (E.field x z) (cellVolt (E.volt p T x) z)) i) 2 E.law) ∧
      ∑ i, evariance (fun x => (∑ z ∈ cubeCells lo m,
        θ z • fluxDefect U D₀ (E.field x z) (cellVolt (E.volt p T x) z)) i) E.law ≤
        mon (2 * K * U) r a (-(21 / 20)) * e := by
  obtain ⟨c, hc⟩ := h 3 s (2 * C₀) (by norm_num) (by linarith) (1 / 100) (by norm_num)
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (120 * C₀ ^ 5 * (1 + 2 * C₀)) one_lt_two
  refine ⟨2 + |c| + aT * (101 / 100) + 2 * max aτ 0 + N + 2, ?_⟩
  intro n S _ _ E K U hK hU hE D₀ p T r θ lo m e hD hr hθ hm1 hm hsupp hUT hrT hTr hslope
  have hU0 : 0 < U := by linarith
  have hB : 2 ≤ 2 * K * U := by
    have := mul_le_mul hK hU zero_le_one (by linarith)
    linarith
  have hUB : U ≤ 2 * K * U := le_mul_of_one_le_left hU0.le (by linarith)
  have hKB : 2 * K ≤ 2 * K * U := le_mul_of_one_le_right (by linarith) hU
  have hmT : (m : ℝ) ≤ 2 * C₀ * T := by
    have h1 : r ≤ T := by
      refine le_trans ?_ hrT
      exact (Real.rpow_one r).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hr (by norm_num))
    exact hm.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
  have hT0 : 0 ≤ T := by linarith
  have key : ∀ i : Fin 3, MemLp (fun x => (∑ z ∈ cubeCells lo m,
      θ z • fluxDefect U D₀ (E.field x z) (cellVolt (E.volt p T x) z)) i) 2 E.law ∧
      evariance (fun x => (∑ z ∈ cubeCells lo m,
        θ z • fluxDefect U D₀ (E.field x z) (cellVolt (E.volt p T x) z)) i) E.law ≤
      mon (2 * K * U) r (2 + |c| + aT * (101 / 100) + 2 * max aτ 0 + N) (-(21 / 20)) * e := by
    intro i
    have hsup : (Observation.flux (dataA θ i) (dataC D₀ θ i)).SupportedIn (cubeCells lo m) := by
      intro z hz
      have h0 := hsupp z (by simpa using hz)
      exact ⟨by rw [dataA, h0, zero_smul], by rw [dataC, h0, zero_smul, neg_zero]⟩
    obtain ⟨hL, hV⟩ := hc n S E K U hK hU hE p T m lo _ _ hUT hm1 hmT hsup
    have hfun : (fun x => (∑ z ∈ cubeCells lo m,
        θ z • fluxDefect U D₀ (E.field x z) (cellVolt (E.volt p T x) z)) i) =
        fun x => √U * E.observe U p T (.flux (dataA θ i) (dataC D₀ θ i)) x :=
      funext fun x => observe_eq E hU0 D₀ p T θ _ hsupp i x
    rw [hfun]
    refine ⟨hL.const_mul _, ?_⟩
    rw [evariance_mul, Real.sq_sqrt hU0.le]
    -- the data
    have hsum : ∑ z ∈ cubeCells lo m, (vecNormSq (dataA θ i z) + vecNormSq (dataC D₀ θ i z)) ≤
        8 * C₀ ^ 5 * r ^ (-3 : ℝ) * (1 + 4 * ((2 * K * U) ^ aτ) ^ 2) := by
      have h1 : vecNormSq (Pi.single i 1 : Vec 3) = 1 := by
        change (Pi.single i 1 : Vec 3) ⬝ᵥ Pi.single i 1 = 1
        rw [single_one_dotProduct, Pi.single_eq_same]
      have h2 : ∀ (c : ℝ) (y : Vec 3), vecNormSq (c • y) = c ^ 2 * vecNormSq y := by
        intro c y
        simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      have h3 : ∀ z, vecNormSq (dataA θ i z) + vecNormSq (dataC D₀ θ i z) ≤
          θ z ^ 2 * (1 + 4 * ((2 * K * U) ^ aτ) ^ 2) := by
        intro z
        have h4 : dataC D₀ θ i z = (-θ z) • (D₀ᵀ *ᵥ Pi.single i 1) := by
          rw [dataC, neg_smul]
        have h5 := hD (Pi.single i 1)
        rw [h1, mul_one] at h5
        rw [dataA, h4, h2, h2, h1, neg_sq]
        nlinarith [mul_le_mul_of_nonneg_left h5 (sq_nonneg (θ z))]
      refine (Finset.sum_le_sum fun z _ => h3 z).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_abs_weight_le hC hr hθ hm).2 (by positivity)
    have hX : U * (T * (1 + m / √T)) *
        ∑ z ∈ cubeCells lo m, (vecNormSq (dataA θ i z) + vecNormSq (dataC D₀ θ i z)) ≤
        U * (T * (1 + m / √T)) *
          (8 * C₀ ^ 5 * r ^ (-3 : ℝ) * (1 + 4 * ((2 * K * U) ^ aτ) ^ 2)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    have hK0 : (0 : ℝ) ≤ (2 * K) ^ c * T ^ (1 / 100 : ℝ) :=
      mul_nonneg (Real.rpow_nonneg (by linarith) c) (Real.rpow_nonneg hT0 _)
    refine (mul_le_mul_right (hV.trans (mul_le_mul' (mul_le_mul_right
      (ENNReal.ofReal_le_ofReal hX) _) hslope)) _).trans ?_
    have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
    rw [lossFactor, ← ENNReal.ofReal_mul hK0, h3, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul hU0.le, ← ENNReal.ofReal_mul]
    swap
    · exact mul_nonneg hU0.le (mul_nonneg hK0 (by positivity))
    refine mul_le_mul_left ((ofReal_le_mon ?_).trans (mon_mono hB hr le_rfl
      (by norm_num : (-(541 / 500) : ℝ) ≤ -(21 / 20)))) e
    have := variance_number (c := c) (aT := aT) (aτ := aτ) (m := m) (N := N) hB hr hC hU hUB
      (by linarith) hKB hrT hTr hm hN.le
    rwa [Real.rpow_zero, mul_one] at this
  refine ⟨fun i => (key i).1.aestronglyMeasurable, fun i => (key i).1, ?_⟩
  refine (Finset.sum_le_sum fun i _ => (key i).2).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul_left ?_ e
  have h3 : ((3 : ℕ) : ℝ≥0∞) ≤ mon (2 * K * U) r 2 0 := by
    have := ofReal_le_mon_const (r := r) hB (x := 3) (k := 2) (by norm_num)
    simpa using this
  refine (mul_le_mon' hB hr h3 le_rfl).trans (mon_mono hB hr ?_ ?_)
  · linarith
  · norm_num

end HDHC.StrictGain
