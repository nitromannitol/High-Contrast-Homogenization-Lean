module

public import HDHC.Proofs.Closing.Start
public import HDHC.Proofs.Compact.ListGeometry
public import HDHC.Proofs.Exterior.Costs
public import HDHC.Proofs.Exterior.StripSlope.Cutoff
public import HDHC.Proofs.Exterior.TrialParts
public import HDHC.Proofs.Three.DeterminantRatio.LevelComparison

/-!
# The levels of the two lists

Helper of `StripSlope.Stmt`. The lengths and matrices of a level `Z ≤ U`; the mass and the decay of
every level, from DEC (C16b); the transfer of prices along the successive reductions of the first
list.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff
open HDHC.ThreeRatio (opNorm_M_pos)

namespace HDHC.X7.Slope

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {𝔟 : CompactBase} {V : CellEnv d S} {c : ℝ}

theorem eLen_A_le {F : Level d n S} (hF : IsLevel V c F) (v : Vec d) :
    CompactK2.eLen (F.A *ᵥ v) ≤ √(opNorm F.M) * CompactK2.eLen v := by
  have h1 : CompactK2.eLen (F.A *ᵥ v) ^ 2 = v ⬝ᵥ F.M *ᵥ v := by
    rw [← CompactK2.vecNormSq_eq_eLen_sq, Level.A,
      CompactK1.vecNormSq_psdSqrt hF.posDef_M.posSemidef]
  have h2 : v ⬝ᵥ F.M *ᵥ v ≤ opNorm F.M * CompactK2.eLen v ^ 2 := by
    have h3 : v ⬝ᵥ F.M *ᵥ v = inner ℝ (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))
        (WithLp.toLp 2 (F.M *ᵥ v)) := by
      rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
    rw [h3]
    refine (real_inner_le_norm _ _).trans ?_
    have h4 := TrialLoad.eLen_mulVec_le F.M v
    have h5 := CompactK2.eLen_nonneg v
    change CompactK2.eLen v * CompactK2.eLen (F.M *ᵥ v) ≤ _
    calc _ ≤ CompactK2.eLen v * (opNorm F.M * CompactK2.eLen v) :=
          mul_le_mul_of_nonneg_left h4 h5
      _ = _ := by ring
  have h0 : 0 ≤ opNorm F.M := norm_nonneg _
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (CompactK2.eLen_nonneg _))
  rw [h1, mul_pow, Real.sq_sqrt h0]
  exact h2

/-- `‖M‖ ≤ t²` if `‖A v‖ ≤ t ‖v‖`. -/
theorem opNorm_M_le_sq {F : Level d n S} (hF : IsLevel V c F) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ v, CompactK2.eLen (F.A *ᵥ v) ≤ t * CompactK2.eLen v) : opNorm F.M ≤ t ^ 2 := by
  refine TrialLoad.opNorm_le_of_eLen (sq_nonneg t) fun v => ?_
  have h1 : F.A * F.A = F.M := psdSqrt_mul_self hF.posDef_M.posSemidef
  rw [← h1, ← mulVec_mulVec, pow_two, mul_assoc]
  exact (h _).trans (mul_le_mul_of_nonneg_left (h v) ht)

/-- The facts about the lengths and matrices of a level `Z ≤ U` that the proof uses. -/
structure IsLevelData (β E K Cl U : ℝ) (Z : Level d n S) : Prop where
  one_le_radius : 1 ≤ Z.radius β (1 / 4) E K
  le_radius_sq : Z.U ≤ Z.radius β (1 / 4) E K ^ 2
  norm_pos : 0 < opNorm Z.M
  norm_le : opNorm Z.M ≤ (2 * K) ^ Cl * Z.U
  one_le_norm : 1 ≤ (2 * K) ^ Cl * opNorm Z.M
  radius_sq : Z.radius β (1 / 4) E K ^ 2 * opNorm Z.M =
    (2 * K) ^ (2 * E) * Z.U ^ (2 * β + 1 / 2) * √(opNorm Z.M)
  root : ∀ v, CompactK2.eLen (Z.A *ᵥ v) ≤ √(opNorm Z.M) * CompactK2.eLen v
  symm : Z.Aᵀ = Z.A
  posDef_A : Z.A.PosDef
  norm_length : opNorm (Z.L β (1 / 4) E K) ≤ (2 * K) ^ Cl * Z.U ^ (β + 1 / 2)
  radius_le : Z.radius β (1 / 4) E K ≤ (2 * K * U) ^ Cl
  norm_skew : opNorm Z.Km ≤ (2 * K * U) ^ Cl
  norm_inv : opNorm Z.A⁻¹ ≤ (2 * K) ^ Cl
  scaled : ∀ r B : ℝ, 1 ≤ r → 0 ≤ B → r ≤ (2 * K * U) ^ B → (r • Z.A).PosDef ∧
    opNorm (r • Z.A) + opNorm (r • Z.A)⁻¹ ≤ (2 * K * U) ^ (B + Cl)
  hasRadius : HasRadiusGE (Z.L β (1 / 4) E K) 1

theorem exists_level_data (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β : ℝ) (hd : 3 ≤ d)
    (hE₀ : IsThreshold d 𝔟 E₀) (hβ : IsShape β (1 / 4)) (c E : ℝ) (hc : 1 ≤ c)
    (hE : E₀ (1 / 4) c ≤ E) : ∃ Cl : ℝ, 0 ≤ Cl ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ (U : ℝ) (Z : Level d n S), IsLevel V c Z → Z.U ≤ U →
      IsLevelData β E K Cl U Z := by
  obtain ⟨κ, hκ, hlev⟩ := TrialLoad.exists_level_bounds LevelDecay.proof MeanComparison.proof d
    𝔟 c hd hc
  obtain ⟨C, hC, hthr⟩ := hE₀.two_levels (1 / 4) c 0 le_rfl (by norm_num) hc
  have hβ0 : 0 < β := by linarith [hβ.half_lt]
  have hE0 : 0 ≤ E := (hE₀.nonneg (1 / 4) c).trans hE
  set Cl : ℝ := C + E + 2 * κ + β + 3 with hCl
  refine ⟨Cl, by positivity, ?_⟩
  intro n S _ _ V K hn hK hV U Z hZ hZU
  have : NeZero d := ⟨by omega⟩
  have hZ1 := hZ.one_le
  have hZ0 : 0 < Z.U := by linarith
  have hU : 1 ≤ U := hZ1.trans hZU
  have hU0 : 0 < U := by linarith
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have h2KU : 1 ≤ 2 * K * U := one_le_mul_of_one_le_of_one_le h2K hU
  have h2KU0 : 0 < 2 * K * U := by linarith
  obtain ⟨hS1, hrad, -⟩ := hE₀.one_level β (1 / 4) c E hβ hc hE n S V K hn hK hV Z hZ
  have hself := (hthr β E hβ hE n S V K hn hK hV Z Z hZ rfl).2.2.2.2.2
  have hS : 1 ≤ Z.radius β (1 / 4) E K := (Real.one_le_rpow hZ1 hβ0.le).trans hS1
  have hS0 : 0 < Z.radius β (1 / 4) E K := by linarith
  have hm := opNorm_M_pos (by omega : 1 ≤ d) hZ
  have hAZ := hZ.posDef_A
  have hKC : ∀ {t : ℝ}, t ≤ Cl → (2 * K) ^ t ≤ (2 * K) ^ Cl := fun ht =>
    Real.rpow_le_rpow_of_exponent_le h2K ht
  have hKU : ∀ {t : ℝ}, 0 ≤ t → t ≤ Cl → (2 * K) ^ t ≤ (2 * K * U) ^ Cl := fun ht0 ht =>
    (Real.rpow_le_rpow h2K0.le (le_mul_of_one_le_right h2K0.le hU) ht0).trans
      (Real.rpow_le_rpow_of_exponent_le h2KU ht)
  have hAroot : ∀ v, CompactK2.eLen (Z.A *ᵥ v) ≤ (2 * K) ^ κ * √Z.U * CompactK2.eLen v :=
    fun v => (hlev n S V K hn hK hV _ hZ v).1
  have hinvb : ∀ v, CompactK2.eLen (Z.A⁻¹ *ᵥ v) ≤ (2 * K) ^ κ * CompactK2.eLen v :=
    fun v => (hlev n S V K hn hK hV _ hZ v).2.1
  have hinv : opNorm Z.A⁻¹ ≤ (2 * K) ^ κ :=
    TrialLoad.opNorm_le_of_eLen (by positivity) hinvb
  have hsqrtU : √Z.U ^ 2 = Z.U := Real.sq_sqrt hZ0.le
  have hNle : opNorm Z.M ≤ (2 * K) ^ (2 * κ) * Z.U := by
    have h := opNorm_M_le_sq hZ (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.sqrt_nonneg _))
      hAroot
    refine h.trans_eq ?_
    rw [mul_pow, hsqrtU, ← Real.rpow_natCast, ← Real.rpow_mul h2K0.le]
    congr 2
    push_cast
    ring
  -- `1 ≤ (2K)^{2κ} ‖M‖`
  have hone : 1 ≤ (2 * K) ^ (2 * κ) * opNorm Z.M := by
    have h1 : 1 ≤ (2 * K) ^ κ * √(opNorm Z.M) := by
      set v : Vec d := Pi.single ⟨0, by omega⟩ 1 with hv
      have h2 : CompactK2.eLen v = 1 := eLen_single_one _
      have h3 := hinvb (Z.A *ᵥ v)
      have e : Z.A⁻¹ *ᵥ (Z.A *ᵥ v) = v := by
        rw [mulVec_mulVec, nonsing_inv_mul _ hAZ.det_pos.ne'.isUnit, one_mulVec]
      rw [e, h2] at h3
      have h4 := eLen_A_le hZ v
      rw [h2, mul_one] at h4
      exact h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
    have h5 := one_le_pow₀ h1 (n := 2)
    rw [mul_pow, Real.sq_sqrt hm.le, ← Real.rpow_natCast, ← Real.rpow_mul h2K0.le] at h5
    refine h5.trans_eq ?_
    congr 2
    push_cast
    ring
  have hrsq : Z.radius β (1 / 4) E K ^ 2 * opNorm Z.M =
      (2 * K) ^ (2 * E) * Z.U ^ (2 * β + 1 / 2) * √(opNorm Z.M) := by
    have e1 : (opNorm Z.M ^ (-(1 / 4) : ℝ)) ^ 2 * opNorm Z.M = √(opNorm Z.M) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm.le, Real.sqrt_eq_rpow]
      nth_rw 2 [← Real.rpow_one (opNorm Z.M)]
      rw [← Real.rpow_add hm]
      norm_num
    have e2 : ((2 * K) ^ E) ^ 2 = (2 * K) ^ (2 * E) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h2K0.le]; congr 1; push_cast; ring
    have e3 : (Z.U ^ (β + 1 / 4)) ^ 2 = Z.U ^ (2 * β + 1 / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hZ0.le]; congr 1; push_cast; ring
    rw [Level.radius, mul_pow, mul_pow, e2, e3, ← e1]
    ring
  have hlen : opNorm (Z.L β (1 / 4) E K) ≤ (2 * K) ^ (C + E) * Z.U ^ (β + 1 / 2) := hself
  have hradle : Z.radius β (1 / 4) E K ≤ (2 * K * U) ^ Cl := by
    have h1 : opNorm Z.M ^ (-(1 / 4) : ℝ) ≤ (2 * K) ^ (κ / 2) := by
      have h2 : (2 * K) ^ (-(2 * κ)) ≤ opNorm Z.M := by
        rw [Real.rpow_neg h2K0.le, inv_le_iff_one_le_mul₀' (Real.rpow_pos_of_pos h2K0 _)]
        exact hone
      refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos h2K0 _) h2
        (by norm_num)).trans_eq ?_
      rw [← Real.rpow_mul h2K0.le]
      congr 1
      ring
    have h3 : Z.U ^ (β + 1 / 4) ≤ U ^ (β + 1 / 4) := Real.rpow_le_rpow hZ0.le hZU (by linarith)
    have h4 : Z.radius β (1 / 4) E K ≤ (2 * K) ^ (E + κ / 2) * U ^ (β + 1 / 4) := by
      rw [Level.radius, Real.rpow_add h2K0, mul_right_comm]
      refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h3 (by positivity)
        (by positivity)
    refine h4.trans ?_
    rw [Real.mul_rpow h2K0.le hU0.le]
    exact mul_le_mul (hKC (by linarith))
      (Real.rpow_le_rpow_of_exponent_le hU (by linarith)) (by positivity) (by positivity)
  have hskew : opNorm Z.Km ≤ (2 * K * U) ^ Cl := by
    have h0 : opNorm Z.Km ≤ (2 * K) ^ (2 * κ) * √Z.U := by
      refine TrialLoad.opNorm_le_of_eLen (by positivity) fun v => ?_
      have g3 := (hlev n S V K hn hK hV _ hZ v).2.2
      refine (g3.trans (mul_le_mul_of_nonneg_left (hAroot v) (by positivity))).trans_eq ?_
      rw [show 2 * κ = κ + κ by ring, Real.rpow_add h2K0]
      ring
    refine h0.trans ?_
    rw [Real.mul_rpow h2K0.le hU0.le]
    refine mul_le_mul (hKC (by linarith)) ?_ (Real.sqrt_nonneg _) (by positivity)
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow hZ0.le hZU (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le hU (by linarith))
  refine ⟨hS, ?_, hm, hNle.trans (mul_le_mul_of_nonneg_right (hKC (by linarith)) hZ0.le),
    hone.trans (mul_le_mul_of_nonneg_right (hKC (by linarith)) hm.le), hrsq,
    fun v => eLen_A_le hZ v, psdSqrt_transpose _, hAZ,
    hlen.trans (mul_le_mul_of_nonneg_right (hKC (by linarith)) (by positivity)), hradle, hskew,
    hinv.trans (hKC (by linarith)), fun r B hr hB hrB => ?_,
    CompactK5.hasRadiusGE_mono hrad zero_le_one (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (by exact_mod_cast (by omega : 1 ≤ d)))
      (Real.one_le_rpow hZ1 hβ0.le))⟩
  · have h1 : Z.U ^ (1 / 2 : ℝ) ≤ Z.radius β (1 / 4) E K :=
      (Real.rpow_le_rpow_of_exponent_le hZ1 hβ.half_lt.le).trans hS1
    rw [← Real.sqrt_eq_rpow] at h1
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [hsqrtU] at h2
  have hr0 : 0 < r := by linarith
  have hA1 : opNorm (r • Z.A) ≤ (2 * K * U) ^ (B + Cl - 1) := by
    have h0 : opNorm Z.A ≤ (2 * K) ^ κ * √Z.U :=
      TrialLoad.opNorm_le_of_eLen (by positivity) hAroot
    refine TrialLoad.opNorm_le_of_eLen (by positivity) fun v => ?_
    rw [smul_mulVec, TrialLoad.eLen_smul, abs_of_pos hr0]
    have h1 : (2 * K) ^ κ * √Z.U ≤ (2 * K * U) ^ (Cl - 1) := by
      have h2 : √Z.U ≤ U ^ (Cl - 1) := by
        rw [Real.sqrt_eq_rpow]
        exact (Real.rpow_le_rpow hZ0.le hZU (by norm_num)).trans
          (Real.rpow_le_rpow_of_exponent_le hU (by linarith))
      rw [Real.mul_rpow h2K0.le hU0.le]
      exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le h2K (by linarith)) h2
        (Real.sqrt_nonneg _) (by positivity)
    have e : (2 * K * U) ^ (B + Cl - 1) = (2 * K * U) ^ B * (2 * K * U) ^ (Cl - 1) := by
      rw [← Real.rpow_add h2KU0]; congr 1; ring
    rw [e, mul_assoc]
    exact mul_le_mul hrB ((hAroot v).trans (mul_le_mul_of_nonneg_right h1
      (CompactK2.eLen_nonneg _))) (CompactK2.eLen_nonneg _) (by positivity)
  have hA2 : opNorm (r • Z.A)⁻¹ ≤ (2 * K * U) ^ (B + Cl - 1) := by
    have e2 : (r • Z.A)⁻¹ = r⁻¹ • Z.A⁻¹ :=
      TrialLoad.inv_smul_mat hr0.ne' hAZ.det_pos.ne'.isUnit
    rw [e2]
    refine TrialLoad.opNorm_le_of_eLen (by positivity) fun v => ?_
    rw [smul_mulVec, TrialLoad.eLen_smul, abs_of_pos (inv_pos.2 hr0)]
    calc _ ≤ 1 * ((2 * K) ^ κ * CompactK2.eLen v) := mul_le_mul (inv_le_one_of_one_le₀ hr)
          (hinvb v) (CompactK2.eLen_nonneg _) zero_le_one
      _ ≤ _ := by
        rw [one_mul]
        refine mul_le_mul_of_nonneg_right ?_ (CompactK2.eLen_nonneg _)
        exact (Real.rpow_le_rpow h2K0.le (le_mul_of_one_le_right h2K0.le hU) hκ).trans
          (Real.rpow_le_rpow_of_exponent_le h2KU (by linarith))
  refine ⟨hAZ.smul hr0, ?_⟩
  have h11 : 2 * (2 * K * U) ^ (B + Cl - 1) ≤ (2 * K * U) ^ (B + Cl) := by
    have : (2 * K * U) ^ (B + Cl) = (2 * K * U) ^ (B + Cl - 1) * (2 * K * U) := by
      rw [← Real.rpow_add_one h2KU0.ne']; congr 1; ring
    rw [this, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : (1 : ℝ) * 2 ≤ U * (2 * K) := mul_le_mul hU (by linarith) (by norm_num) hU0.le
    linarith
  linarith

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
  refine ⟨m, κ₀, _, hm, ?_, ?_, hD⟩
  · exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow h2K hk) (Real.one_le_rpow hU hθ0)
  · have e : (2 * K * F.U) ^ max k θ₀ = (2 * K) ^ max k θ₀ * F.U ^ max k θ₀ :=
      Real.mul_rpow (by linarith) (by linarith)
    rw [e]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le h2K (le_max_left _ _))
      (Real.rpow_le_rpow_of_exponent_le hU (le_max_right _ _)) (by positivity) (by positivity)

/-! ## The first list -/

variable {F : Level d n S} {N : ℕ} {G : ℕ → Level d n S}

/-- The prices of `F` are at most `κ^{N-i+1}` times those of the `i`-th level of the list. -/
theorem price_le_of_list {κ : ℝ} (hκ : 0 ≤ κ) (hF : IsLevel V c F)
    (hlev : ∀ i ≤ N, IsLevel V c (G i)) (hstep : ∀ i < N, IsReduction V κ (G i) (G (i + 1)))
    (hlast : IsReduction V κ (G N) F) (i : ℕ) (hi : i ≤ N) :
    ∀ᵐ x ∂V.law, ∀ z, ∀ f k : Terminal d n → ℝ, IsZeroTotal k →
      unitPrice F.U (F.field x z) f k ≤ κ ^ (N - i + 1) * unitPrice (G i).U ((G i).field x z) f k
    := by
  have key : ∀ j, j ≤ N → ∀ᵐ x ∂V.law, ∀ z, ∀ f k : Terminal d n → ℝ, IsZeroTotal k →
      unitPrice F.U (F.field x z) f k ≤
        κ ^ (j + 1) * unitPrice (G (N - j)).U ((G (N - j)).field x z) f k := by
    intro j
    induction j with
    | zero =>
      intro _
      filter_upwards [unitPrice_le_of_isReduction hF (hlev N le_rfl) hlast] with x hx z f k hk
      simpa using hx z f k hk
    | succ j ih =>
      intro hj
      have h1 := hstep (N - (j + 1)) (by omega)
      rw [show N - (j + 1) + 1 = N - j by omega] at h1
      filter_upwards [ih (by omega), unitPrice_le_of_isReduction (hlev (N - j) (by omega))
        (hlev (N - (j + 1)) (by omega)) h1] with x hx hy z f k hk
      refine (hx z f k hk).trans ?_
      rw [pow_succ κ (j + 1), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hy z f k hk) (pow_nonneg hκ _)
  have h := key (N - i) (Nat.sub_le _ _)
  rwa [show N - (N - i) = i by omega] at h

theorem U_le_of_list {κ : ℝ} (hstep : ∀ i < N, IsReduction V κ (G i) (G (i + 1))) {i : ℕ}
    (hi : i ≤ N) : (G i).U ≤ (G N).U := by
  have h1 : ∀ j, i + j ≤ N → (G i).U ≤ (G (i + j)).U := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih => intro hj; exact (ih (by omega)).trans (hstep (i + j) (by omega)).le
  have h2 := h1 (N - i) (by omega)
  rwa [show i + (N - i) = N by omega] at h2

end HDHC.X7.Slope
