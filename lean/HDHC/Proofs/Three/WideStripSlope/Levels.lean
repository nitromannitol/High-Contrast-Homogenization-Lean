module

public import HDHC.Defs.Three.Trial
public import HDHC.Proofs.Closing.Walk
public import HDHC.Proofs.Compact.ChainExistence
public import HDHC.Proofs.Compact.ListGeometry
public import HDHC.Proofs.Exterior.Costs
public import HDHC.Proofs.Exterior.TrialParts
public import HDHC.Proofs.Three.DeterminantRatio.LevelComparison

/-!
# The list of levels of a level with `e = 1/2`

Helper of `WideStripSlope.Stmt` and `WideStripLocal.Stmt`. A level is a reduction of itself; the
members of the list are below the level; the lengths and the matrices of a level `Z ≤ U` for the
shape exponent `e = 1/2`, where `S_Z² ‖M_Z‖ = (2K)^{2E} Z^{2β+1}`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff
open HDHC.CompactK2 (eLen eLen_nonneg)
open HDHC.CompactK1 (sq_pairing_add_le)
open HDHC.ThreeRatio (opNorm_M_pos)

namespace HDHC.H8

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {𝔟 : CompactBase} {V : CellEnv d S}
  {c : ℝ}

/-- A level is a reduction of itself. -/
theorem isReduction_refl [NeZero d] {κ : ℝ} (hκ : 2 ≤ κ) {F : Level d n S} (hU : 1 ≤ F.U)
    (hn : ∀ᵐ x ∂V.law, ∀ z, IsNetwork (F.net (x z)) ∧ IsIrreducible (F.net (x z))) :
    IsReduction V κ F F := by
  have h1 : √(F.U / F.U) = 1 := by rw [div_self (by linarith), Real.sqrt_one]
  have hκ1 : 1 ≤ κ := by linarith
  refine ⟨le_rfl, ?_, ?_, ?_⟩
  · filter_upwards [hn] with x hx z f
    have := le_mul_of_one_le_left ((hx z).1.energy_nonneg f) hκ1
    rw [h1, mul_one]
    exact ⟨this, this⟩
  · filter_upwards [hn] with x hx z v f
    have h2 := mul_nonneg ((hx z).1.energy_nonneg v) ((hx z).1.energy_nonneg f)
    rw [h1, Real.sqrt_one, mul_one]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hκ (Real.sqrt_nonneg _))
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt h2]
    exact (sq_pairing_add_le (hx z).1 v f).trans_eq (by ring)
  · filter_upwards [hn] with x hx z f h hh
    have := le_mul_of_one_le_left (price_nonneg_cell (hx z) f hh) hκ1
    rw [h1, mul_one]
    exact ⟨this, this⟩

variable {N : ℕ} {F : Level d n S} {G : ℕ → Level d n S}

/-- A member of the list of a level is below it. -/
theorem isChainBelow_of_list (h : IsLevelList 𝔟 V c N F G) {i : ℕ} (hi : i ≤ N) :
    IsChainBelow V 𝔟.compare c (N - i) F (G i) := by
  have h1 : ∀ j, ∀ l ≤ N, j ≤ l → IsChainBelow V 𝔟.compare c j (G l) (G (l - j)) := by
    intro j
    induction j with
    | zero => intro l _ _; rfl
    | succ j ih =>
      intro l hl hj
      have h2 := (h.step (l - 1) (by omega)).1
      rw [show l - 1 + 1 = l by omega] at h2
      have h3 := ih (l - 1) (by omega) (by omega)
      rw [show l - 1 - j = l - (j + 1) by omega] at h3
      exact ⟨G (l - 1), h.level _ (by omega), h2, h3⟩
  have h4 := h1 (N - i) N le_rfl (Nat.sub_le _ _)
  rwa [show N - (N - i) = i by omega, h.last] at h4

theorem U_le_of_list (h : IsLevelList 𝔟 V c N F G) {i : ℕ} (hi : i ≤ N) : (G i).U ≤ F.U := by
  have h1 : ∀ j, i + j ≤ N → (G i).U ≤ (G (i + j)).U := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih => intro hj; exact (ih (by omega)).trans (h.step (i + j) (by omega)).1.le
  have h2 := h1 (N - i) (by omega)
  rwa [show i + (N - i) = N by omega, h.last] at h2

/-- `S_Z² ‖M_Z‖ = (2K)^{2E} Z^{2β+1}` exactly for `e = 1/2`. -/
theorem radius_sq_mul {S : Type*} (F : Level d n S) {β E K : ℝ} (hK : 0 < 2 * K) (hU : 0 < F.U)
    (hM : 0 < opNorm F.M) :
    F.radius β (1 / 2) E K ^ 2 * opNorm F.M = (2 * K) ^ (2 * E) * F.U ^ (2 * β + 1) := by
  have e1 : (opNorm F.M ^ (-(1 / 2) : ℝ)) ^ 2 = (opNorm F.M)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM.le, ← Real.rpow_neg_one]
    norm_num
  have e2 : ((2 * K) ^ E) ^ 2 = (2 * K) ^ (2 * E) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hK.le]; congr 1; push_cast; ring
  have e3 : (F.U ^ (β + 1 / 2)) ^ 2 = F.U ^ (2 * β + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hU.le]; congr 1; push_cast; ring
  rw [Level.radius, mul_pow, mul_pow, e1, e2, e3]
  field_simp

theorem rampWidth_sq {S : Type*} (F : Level d n S) {β Cw K : ℝ} (hK : 0 < 2 * K) (hU : 0 < F.U) :
    F.rampWidth β Cw K ^ 2 = (2 * K) ^ (2 * Cw) * F.U ^ (2 * β + 1) := by
  rw [Level.rampWidth, mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hK.le,
    ← Real.rpow_mul hU.le]
  congr 2 <;> push_cast <;> ring

theorem eLen_A_le {F : Level d n S} (hF : IsLevel V c F) (v : Vec d) :
    eLen (F.A *ᵥ v) ≤ √(opNorm F.M) * eLen v := by
  have h1 : eLen (F.A *ᵥ v) ^ 2 = v ⬝ᵥ F.M *ᵥ v := by
    rw [← CompactK2.vecNormSq_eq_eLen_sq, Level.A,
      CompactK1.vecNormSq_psdSqrt hF.posDef_M.posSemidef]
  have h2 : v ⬝ᵥ F.M *ᵥ v ≤ opNorm F.M * eLen v ^ 2 := by
    have h3 : v ⬝ᵥ F.M *ᵥ v = inner ℝ (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))
        (WithLp.toLp 2 (F.M *ᵥ v)) := by
      rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
    rw [h3]
    refine (real_inner_le_norm _ _).trans ?_
    have h4 := TrialLoad.eLen_mulVec_le F.M v
    have h5 := eLen_nonneg v
    change eLen v * eLen (F.M *ᵥ v) ≤ _
    calc _ ≤ eLen v * (opNorm F.M * eLen v) := mul_le_mul_of_nonneg_left h4 h5
      _ = _ := by ring
  have h0 : 0 ≤ opNorm F.M := norm_nonneg _
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (eLen_nonneg _))
  rw [h1, mul_pow, Real.sq_sqrt h0]
  exact h2

/-- The lengths and the matrices of a level `Z ≤ U`. -/
structure IsLevelData (β E K A : ℝ) (U : ℝ) (Z : Level d n S) : Prop where
  one_le_radius : 1 ≤ Z.radius β (1 / 2) E K
  norm_pos : 0 < opNorm Z.M
  radius_sq : Z.radius β (1 / 2) E K ^ 2 * opNorm Z.M = (2 * K) ^ (2 * E) * Z.U ^ (2 * β + 1)
  norm_le : opNorm Z.M ≤ (2 * K) ^ (4 * E) * Z.U
  length : ∀ v, eLen (Z.L β (1 / 2) E K *ᵥ v) ≤ (2 * K) ^ A * Z.U ^ (β + 1 / 2) * eLen v
  root : ∀ v, eLen (Z.A *ᵥ v) ≤ √(opNorm Z.M) * eLen v
  symm : Z.Aᵀ = Z.A
  posDef : (Z.L β (1 / 2) E K).PosDef
  posDef_A : Z.A.PosDef
  radiusGE : HasRadiusGE (Z.L β (1 / 2) E K) 1
  norm_length : opNorm (Z.L β (1 / 2) E K) + opNorm (Z.L β (1 / 2) E K)⁻¹ ≤ (2 * K * U) ^ A
  norm_skew : opNorm Z.Km ≤ (2 * K * U) ^ A
  norm_inv : opNorm Z.A⁻¹ ≤ (2 * K) ^ A
  skew : IsSkewMat Z.Km

theorem exists_level_data (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β : ℝ) (hd : 3 ≤ d)
    (hE₀ : IsThreshold d 𝔟 E₀) (hβ : IsShape β (1 / 2)) (c E : ℝ) (hc : 1 ≤ c)
    (hE : E₀ (1 / 2) c ≤ E) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F Z : Level d n S, IsLevel V c F → IsLevel V c Z →
      Z.U ≤ F.U → IsLevelData β E K A F.U Z := by
  obtain ⟨κ, hκ, hlev⟩ := TrialLoad.exists_level_bounds LevelDecay.proof MeanComparison.proof d
    𝔟 c hd hc
  obtain ⟨C, hC, hthr⟩ := hE₀.two_levels (1 / 2) c 0 hβ.quarter_le hβ.le_half hc
  have hβ0 : 0 < β := by linarith [hβ.half_lt]
  have hE0 : 0 ≤ E := (hE₀.nonneg (1 / 2) c).trans hE
  set A : ℝ := C + E + 2 * κ + β + 3 with hA
  refine ⟨A, by positivity, ?_⟩
  intro n S _ _ V K hn hK hV F Z hF hZ hZU
  have : NeZero d := ⟨by omega⟩
  have hU := hF.one_le
  have hZ1 := hZ.one_le
  have hU0 : 0 < F.U := by linarith
  have hZ0 : 0 < Z.U := by linarith
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have h2KU : 1 ≤ 2 * K * F.U := one_le_mul_of_one_le_of_one_le h2K hU
  obtain ⟨hS1, hS2, hS3⟩ := hE₀.one_level β (1 / 2) c E hβ hc hE n S V K hn hK hV Z hZ
  have hself := (hthr β E hβ hE n S V K hn hK hV Z Z hZ rfl).2.2.2.2.2
  have hS : 1 ≤ Z.radius β (1 / 2) E K := (Real.one_le_rpow hZ1 hβ0.le).trans hS1
  have hS0 : 0 < Z.radius β (1 / 2) E K := by linarith
  have hm := opNorm_M_pos (by omega : 1 ≤ d) hZ
  have hsq := radius_sq_mul (β := β) (E := E) Z h2K0 hZ0 hm
  have hAZ := hZ.posDef_A
  have hLp : (Z.L β (1 / 2) E K).PosDef := hAZ.smul hS0
  have hKC : ∀ {t : ℝ}, t ≤ A → (2 * K) ^ t ≤ (2 * K) ^ A := fun ht =>
    Real.rpow_le_rpow_of_exponent_le h2K ht
  have hlen : opNorm (Z.L β (1 / 2) E K) ≤ (2 * K) ^ (C + E) * Z.U ^ (β + 1 / 2) := hself
  have hinv : opNorm Z.A⁻¹ ≤ (2 * K) ^ κ :=
    TrialLoad.opNorm_le_of_eLen (by positivity) fun v => (hlev n S V K hn hK hV _ hZ v).2.1
  have hroot : √Z.U ≤ F.U ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow hZ0.le hZU (by norm_num)
  refine ⟨hS, hm, hsq, ?_, ?_, fun v => eLen_A_le hZ v, psdSqrt_transpose _, hLp, hAZ,
    ?_, ?_, ?_, hinv.trans (hKC (by linarith)), hZ.isMeanMatrix.skew⟩
  · -- the norm of `M`
    have h1 : Z.U ^ (2 * β + 1 / 2) * √(opNorm Z.M) ≤
        (2 * K) ^ (2 * E) * Z.U ^ (2 * β + 1) := by
      refine (mul_le_mul_of_nonneg_right hS3 (Real.sqrt_nonneg _)).trans_eq ?_
      rw [mul_assoc, Real.mul_self_sqrt hm.le, hsq]
    have h2 : √(opNorm Z.M) ≤ (2 * K) ^ (2 * E) * Z.U ^ (1 / 2 : ℝ) := by
      have hp : 0 < Z.U ^ (2 * β + 1 / 2) := Real.rpow_pos_of_pos hZ0 _
      refine le_of_mul_le_mul_left (h1.trans_eq ?_) hp
      rw [show 2 * β + 1 = (2 * β + 1 / 2) + 1 / 2 by ring, Real.rpow_add hZ0]
      ring
    have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    rw [Real.sq_sqrt hm.le, mul_pow, ← Real.rpow_natCast ((2 * K) ^ (2 * E)),
      ← Real.rpow_mul h2K0.le, ← Real.rpow_natCast (Z.U ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul hZ0.le] at h3
    refine h3.trans_eq ?_
    congr 1
    · congr 1; push_cast; ring
    · norm_num
  · intro v
    refine (TrialLoad.eLen_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right
      (hlen.trans ?_) (eLen_nonneg _))
    exact mul_le_mul_of_nonneg_right (hKC (by linarith)) (by positivity)
  · have h1 : (1 : ℝ) ≤ Z.U ^ β := Real.one_le_rpow hZ1 hβ0.le
    have h2 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    have h3 : (1 : ℝ) ≤ 10 * d * Z.U ^ β :=
      one_le_mul_of_one_le_of_one_le (by linarith) h1
    intro v
    have h0 : 0 ≤ vecNormSq v := by
      unfold vecNormSq vecDot
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one h3 2) h0).trans (hS2 v)
  · have h7 : opNorm (Z.L β (1 / 2) E K) ≤ (2 * K * F.U) ^ (A - 1) := by
      refine hlen.trans ?_
      rw [Real.mul_rpow h2K0.le hU0.le]
      have h8 : Z.U ^ (β + 1 / 2) ≤ F.U ^ (A - 1) :=
        (Real.rpow_le_rpow hZ0.le hZU (by linarith)).trans
          (Real.rpow_le_rpow_of_exponent_le hU (by linarith))
      have h9 : (2 * K) ^ (C + E) ≤ (2 * K) ^ (A - 1) :=
        Real.rpow_le_rpow_of_exponent_le h2K (by linarith)
      exact mul_le_mul h9 h8 (by positivity) (by positivity)
    have h10 : opNorm (Z.L β (1 / 2) E K)⁻¹ ≤ (2 * K * F.U) ^ (A - 1) := by
      have e2 : (Z.L β (1 / 2) E K)⁻¹ = (Z.radius β (1 / 2) E K)⁻¹ • Z.A⁻¹ :=
        TrialLoad.inv_smul_mat hS0.ne' hAZ.det_pos.ne'.isUnit
      rw [e2]
      refine TrialLoad.opNorm_le_of_eLen (by positivity) fun v => ?_
      rw [smul_mulVec, TrialLoad.eLen_smul, abs_of_pos (inv_pos.2 hS0)]
      calc _ ≤ 1 * ((2 * K) ^ κ * eLen v) := mul_le_mul (inv_le_one_of_one_le₀ hS)
            ((hlev n S V K hn hK hV _ hZ v).2.1) (eLen_nonneg _) zero_le_one
        _ ≤ _ := by
          rw [one_mul]
          refine mul_le_mul_of_nonneg_right ?_ (eLen_nonneg _)
          exact (Real.rpow_le_rpow h2K0.le (le_mul_of_one_le_right h2K0.le hU) hκ).trans
            (Real.rpow_le_rpow_of_exponent_le h2KU (by linarith))
    have h11 : 2 * (2 * K * F.U) ^ (A - 1) ≤ (2 * K * F.U) ^ A := by
      have : (2 * K * F.U) ^ A = (2 * K * F.U) ^ (A - 1) * (2 * K * F.U) := by
        rw [← Real.rpow_add_one (by positivity)]; congr 1; ring
      rw [this, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      nlinarith
    linarith
  · refine TrialLoad.opNorm_le_of_eLen (by positivity) fun v => ?_
    obtain ⟨g1, -, g3⟩ := hlev n S V K hn hK hV _ hZ v
    refine (g3.trans (mul_le_mul_of_nonneg_left g1 (by positivity))).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (eLen_nonneg _)
    calc (2 * K) ^ κ * ((2 * K) ^ κ * √Z.U) = (2 * K) ^ (κ + κ) * √Z.U := by
          rw [Real.rpow_add h2K0]; ring
      _ ≤ (2 * K) ^ A * F.U ^ A := by
          refine mul_le_mul (hKC (by linarith)) (hroot.trans ?_) (Real.sqrt_nonneg _)
            (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le hU (by linarith)
      _ = _ := (Real.mul_rpow h2K0.le hU0.le).symm

/-- Every level of the class `c` has a mass and the decay DEC with a polynomial first time. -/
theorem exists_mass_decay (d : ℕ) (𝔟 : CompactBase) (c : ℝ) (hd : 3 ≤ d) (hc : 1 ≤ c) :
    ∃ (s : WalkConst) (C₀ δ₁ MT : ℝ) (cw : ℝ → ℝ → ℕ → ℝ → ℝ), 0 < δ₁ ∧ 0 ≤ MT ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
      ∃ (m : Sample d S → Contact d n → ℝ) (κ₀ T₀ : ℝ), IsMassLevel 𝔟 s K c V F m κ₀ ∧
        1 ≤ T₀ ∧ T₀ ≤ (2 * K * F.U) ^ MT ∧
        HasDecay (F.walkEnv V m κ₀) K F.U T₀ (1 / 4) C₀ δ₁ cw := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  set θ₀ : ℝ := ((d : ℝ) + 1) / (d - 2) + 1 with hθ
  have hθ0 : 0 ≤ θ₀ := by
    have h : 0 ≤ ((d : ℝ) + 1) / (d - 2) := div_nonneg (by linarith) (by linarith)
    linarith
  obtain ⟨s, k, C₀, δ₁, cw, hk, hδ₁, -, H⟩ := LevelDecay.proof d 𝔟 c (1 / 4) θ₀
    hd hc (by norm_num) (lt_min (by norm_num) (by linarith)) (by linarith)
  refine ⟨s, C₀, δ₁, max k θ₀, cw, hδ₁, hk.trans (le_max_left _ _), ?_⟩
  intro n S _ _ V K hn hK hV F hF
  obtain ⟨m, κ₀, hm, hD⟩ := H n S V K hn hK hV F hF
  have hU := hF.one_le
  have h2K : 1 ≤ 2 * K := by linarith
  have hB : 1 ≤ 2 * K := h2K
  refine ⟨m, κ₀, _, hm, ?_, ?_, hD⟩
  · exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hB hk) (Real.one_le_rpow hU hθ0)
  · have e : (2 * K * F.U) ^ max k θ₀ = (2 * K) ^ max k θ₀ * F.U ^ max k θ₀ :=
      Real.mul_rpow (by linarith) (by linarith)
    rw [e]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le h2K (le_max_left _ _))
      (Real.rpow_le_rpow_of_exponent_le hU (le_max_right _ _)) (by positivity) (by positivity)

end HDHC.H8
