module

public import HDHC.Statements.Compact.SmoothedGradient
public import HDHC.Statements.Compact.LowerLevelLoads
public import HDHC.Proofs.Compact.GoodPatches
public import HDHC.Proofs.Compact.SmoothedGradient.Point

/-!
# C14: the smoothed gradient of a solution

Proof of `HDHC.SmoothedGradient.Stmt`, from `LowerLevelLoads` and `KernelDerivative` (hypotheses)
and `GoodPatches`.

The load of a test function is corrected at the lower level `W`, and the bound is proved at each
point (`Pointwise.lean`, `Loads.lean`, `Point.lean`). The
integral and the counting norm follow by summing the
local energies over the cells near a point, so no duality argument is used.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

namespace CompactK10

open CompactK2

variable {d n : ℕ} {S : Type} [MeasurableSpace S]

omit [MeasurableSpace S] in
/-- The points near `x ∈ 𝒰` stay in a larger ball about `y₀`. -/
theorem mem_bigBall {W : Level d n S} {S₀ ρ Λc K t r M C₃ : ℝ} (hg : LowerGeom W S₀ ρ Λc)
    (hr : S₀ ≤ r) (hK : 1 < K) (ht : 1 ≤ t) (hUt : W.U ≤ t) (hC₃ : 0 ≤ C₃)
    (hΛ : Λc = (2 * K) ^ C₃) (hrM : r ≤ (2 * K * t) ^ M) {x y₀ q : Vec d}
    (hx : x ∈ ellipsoid y₀ ((2 * K * t) ^ M • 1)) (hq : q ∈ ellipsoid x ((1 : ℝ) • (r • W.A))) :
    q ∈ ellipsoid y₀ ((2 * K * t) ^ (M + C₃ + 2) • 1) := by
  have h2K : 2 ≤ 2 * K * t := by nlinarith
  have h1K : 1 ≤ 2 * K * t := one_le_two.trans h2K
  have h0K : 0 < 2 * K * t := lt_of_lt_of_le one_pos h1K
  have h1 : (1 : Mat d).det ≠ 0 := by simp
  have hr0 : 0 < r := hg.radius_pos.trans_le hr
  have hdet : (r • W.A).det ≠ 0 := (hg.posDef.smul hr0).det_pos.ne'
  rw [mem_ellipsoid_smul_iff h1 (Real.rpow_pos_of_pos h0K _), inv_one, one_mulVec] at hx ⊢
  rw [mem_ellipsoid_smul_iff hdet one_pos] at hq
  have h2 : eLen (q - x) ≤ r * (Λc * √W.U) := by
    have h3 : q - x = r • (W.A *ᵥ ((r • W.A)⁻¹ *ᵥ (q - x))) := by
      rw [← smul_mulVec, mulVec_inv_mulVec hdet]
    have hΛ0 : 0 ≤ Λc * √W.U := by
      rw [hΛ]
      exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.sqrt_nonneg _)
    rw [h3, eLen_smul, abs_of_pos hr0]
    refine mul_le_mul_of_nonneg_left ((hg.reach _).trans ?_) hr0.le
    exact mul_le_of_le_one_right hΛ0 hq.le
  have h4 : r * (Λc * √W.U) ≤ (2 * K * t) ^ (M + C₃ + 1) := by
    have h5 : Λc ≤ (2 * K * t) ^ C₃ := by
      rw [hΛ]
      exact Real.rpow_le_rpow (by linarith) (le_mul_of_one_le_right (by linarith) ht) hC₃
    have h6 : √W.U ≤ 2 * K * t := by
      refine Real.sqrt_le_iff.2 ⟨h0K.le, hUt.trans ?_⟩
      have h7 : t ≤ 2 * K * t := le_mul_of_one_le_left (by linarith) (by linarith)
      exact h7.trans (le_self_pow₀ h1K two_ne_zero)
    rw [Real.rpow_add h0K, Real.rpow_add h0K, Real.rpow_one, mul_assoc]
    refine mul_le_mul hrM (mul_le_mul h5 h6 (Real.sqrt_nonneg _) (Real.rpow_nonneg h0K.le _))
      (mul_nonneg ?_ (Real.sqrt_nonneg _)) (Real.rpow_nonneg h0K.le _)
    rw [hΛ]
    exact Real.rpow_nonneg (by linarith) _
  have h8 : (2 * K * t) ^ M ≤ (2 * K * t) ^ (M + C₃ + 1) :=
    Real.rpow_le_rpow_of_exponent_le h1K (by linarith)
  have h9 : (2 * K * t) ^ (M + C₃ + 1) * 2 ≤ (2 * K * t) ^ (M + C₃ + 2) := by
    have h10 : M + C₃ + 2 = (M + C₃ + 1) + 1 := by ring
    rw [h10, Real.rpow_add h0K (M + C₃ + 1) 1, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left h2K (Real.rpow_nonneg h0K.le _)
  have h11 : q - y₀ = (q - x) + (x - y₀) := by abel
  rw [h11]
  refine (eLen_add_le _ _).trans_lt ?_
  linarith

/-- The sum of the local energies of the cells near a point, against an integral or a counting
norm. -/
theorem lintegral_lattice_le {L : Mat d} (hL : HasRadiusGE L 1) (hdet : 0 < L.det) {Γ : ℝ}
    (hΓ : 0 < Γ) {𝒰 : Set (Vec d)} {O : Set (Fin d → ℤ)} {g : Vec d → ℝ≥0∞}
    {H : (Fin d → ℤ) → ℝ≥0∞} {a : ℝ≥0∞} (N : Vec d → Finset (Fin d → ℤ))
    (hN : ∀ x z, z ∈ N x ↔ z ∈ cellsMeeting (ellipsoid x (Γ • L)))
    (hNO : ∀ x ∈ 𝒰, ∀ z ∈ N x, z ∈ O) (hg : ∀ x ∈ 𝒰, g x ≤ a * ∑ z ∈ N x, H z) :
    let b := a * ENNReal.ofReal ((Γ + 2 * √d) ^ d * L.det * ballVol d) * ∑' z : O, H z
    ∫⁻ y in 𝒰, g y ≤ b ∧
      ∀ y₁ : Vec d, ∑' q : {q : Fin d → ℤ | intVec q + y₁ ∈ 𝒰}, g (intVec q + y₁) ≤ b := by
  intro b
  have hs : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  set E : (Fin d → ℤ) → Set (Vec d) := fun z => ellipsoid (intVec z) ((Γ + √d) • L) with hE
  have hEm : ∀ z, MeasurableSet (E z) := fun z =>
    measurableSet_ellipsoid_smul hdet.ne' (by positivity) _
  have hpt : ∀ x ∈ 𝒰, g x ≤ a * ∑' z : O, H z * (E z).indicator (fun _ => 1) x := by
    intro x hx
    refine (hg x hx).trans (mul_le_mul_right ?_ _)
    have h1 : ∑ z ∈ N x, H z = ∑ z ∈ N x, O.indicator (fun z => H z * (E z).indicator
        (fun _ => (1 : ℝ≥0∞)) x) z := by
      refine Finset.sum_congr rfl fun z hz => ?_
      have h2 : x ∈ E z :=
        mem_ellipsoid_of_mem_cellsMeeting hL hΓ ((hN x z).1 hz)
      rw [Set.indicator_of_mem (hNO x hx z hz), Set.indicator_of_mem h2, mul_one]
    rw [h1, tsum_subtype O fun z => H z * (E z).indicator (fun _ => (1 : ℝ≥0∞)) x]
    exact ENNReal.sum_le_tsum _
  have hvol : ∀ z, volume (E z) ≤ ENNReal.ofReal ((Γ + 2 * √d) ^ d * L.det * ballVol d) := by
    intro z
    rw [hE, volume_ellipsoid_smul_det _ hdet (by positivity)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith) d) hdet.le) (ballVol_nonneg d))
  constructor
  · have hmeas : Measurable fun x => ∑' z : O, H z * (E z).indicator (fun _ => (1 : ℝ≥0∞)) x :=
      Measurable.tsum fun z : O => (measurable_const.indicator (hEm z)).const_mul (H z)
    refine (setLIntegral_mono (hmeas.const_mul a) hpt).trans ?_
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [lintegral_const_mul _ hmeas, lintegral_tsum fun (z : O) =>
        ((measurable_const.indicator (hEm z)).const_mul (H z)).aemeasurable]
    change _ ≤ a * _ * _
    rw [mul_assoc, ← ENNReal.tsum_mul_left (a := ENNReal.ofReal _)]
    refine mul_le_mul_right (ENNReal.tsum_le_tsum fun z => ?_) _
    rw [lintegral_const_mul _ (measurable_const.indicator (hEm z)),
      lintegral_indicator_const (hEm z), one_mul, mul_comm]
    exact mul_le_mul_left (hvol z) _
  · intro y₁
    refine (ENNReal.tsum_le_tsum fun q : {q : Fin d → ℤ | intVec q + y₁ ∈ 𝒰} =>
      hpt _ q.2).trans ?_
    rw [ENNReal.tsum_mul_left]
    change _ ≤ a * _ * _
    rw [mul_assoc, ← ENNReal.tsum_mul_left (a := ENNReal.ofReal _)]
    refine mul_le_mul_right ?_ _
    rw [ENNReal.tsum_comm]
    refine ENNReal.tsum_le_tsum fun z => ?_
    rw [ENNReal.tsum_mul_left, mul_comm]
    refine mul_le_mul_left ?_ _
    refine (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
      (fun q => (E z).indicator (fun _ => (1 : ℝ≥0∞)) (intVec q + y₁))).trans ?_
    refine (tsum_indicator_lattice_le hL (κ := Γ + √d) (by positivity) (intVec z) y₁).trans ?_
    have h1 : Γ + √d + √d = Γ + 2 * √d := by ring
    rw [h1, volume_ellipsoid_smul_det _ hdet (by positivity)]

/-- The constants: everything that does not depend on `K` is absorbed into the exponent. -/
theorem const_le {K t U D Q₁ G₀ C_G C₃ δ : ℝ} (hK1 : 1 ≤ K) (ht : 0 ≤ t) (hU : 0 ≤ U)
    (hD : 0 < D) (hQ₁ : 0 ≤ Q₁) (hG₀ : 0 ≤ G₀) :
    d * Q₁ * ((2 * K) ^ C₃) ^ 2 * ((2 * K) ^ C_G * t ^ δ) * U / D *
        (((2 * K) ^ G₀ + 3 + 2 * √d) ^ d * D * ballVol d) ≤
      (2 * K) ^ (C_G + 2 * C₃ + G₀ * d + d * Q₁ * ballVol d * (4 + 2 * √d) ^ d) * t ^ δ * U := by
  have h2K0 : 0 < 2 * K := by linarith
  have h2K : 1 ≤ 2 * K := by linarith
  have hs : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  have hbv := ballVol_nonneg d
  set Q₂ : ℝ := d * Q₁ * ballVol d * (4 + 2 * √d) ^ d with hQ₂
  have hQ₂0 : 0 ≤ Q₂ := by positivity
  set Γ := (2 * K) ^ G₀ with hΓ
  have hΓ1 : 1 ≤ Γ := Real.one_le_rpow h2K hG₀
  have h1 : (Γ + 3 + 2 * √d) ^ d ≤ (2 * K) ^ (G₀ * d) * (4 + 2 * √d) ^ d := by
    have h2 : Γ + 3 + 2 * √d ≤ Γ * (4 + 2 * √d) := by
      have h3 := mul_le_mul_of_nonneg_right hΓ1 (show (0 : ℝ) ≤ 3 + 2 * √d by positivity)
      linear_combination h3
    refine (pow_le_pow_left₀ (by positivity) h2 d).trans_eq ?_
    rw [mul_pow, hΓ, Real.rpow_mul_natCast h2K0.le]
  have h3 : ((2 * K) ^ C₃) ^ 2 = (2 * K) ^ (2 * C₃) := by
    rw [mul_comm (2 : ℝ) C₃, Real.rpow_mul h2K0.le, Real.rpow_two]
  have h4 : Q₂ ≤ (2 * K) ^ Q₂ := le_two_mul_rpow hK1 hQ₂0
  set X := (2 * K) ^ C_G * (2 * K) ^ (2 * C₃) * (2 * K) ^ (G₀ * d) * t ^ δ * U with hX
  have hX0 : 0 ≤ X := by
    have := Real.rpow_nonneg ht δ
    positivity
  have h5 : (2 * K) ^ (C_G + 2 * C₃ + G₀ * d + Q₂) * t ^ δ * U = (2 * K) ^ Q₂ * X := by
    rw [hX, Real.rpow_add h2K0, Real.rpow_add h2K0, Real.rpow_add h2K0]
    ring
  have h6 : d * Q₁ * ((2 * K) ^ C₃) ^ 2 * ((2 * K) ^ C_G * t ^ δ) * U / D *
        ((Γ + 3 + 2 * √d) ^ d * D * ballVol d) =
      (d * Q₁ * ballVol d * (2 * K) ^ (2 * C₃) * (2 * K) ^ C_G * t ^ δ * U) *
        (Γ + 3 + 2 * √d) ^ d := by
    rw [h3]
    field_simp
  have h7 : 0 ≤ d * Q₁ * ballVol d * (2 * K) ^ (2 * C₃) * (2 * K) ^ C_G * t ^ δ * U := by
    have := Real.rpow_nonneg ht δ
    positivity
  rw [h5, h6]
  refine (mul_le_mul_of_nonneg_left h1 h7).trans ?_
  have h8 : d * Q₁ * ballVol d * (2 * K) ^ (2 * C₃) * (2 * K) ^ C_G * t ^ δ * U *
      ((2 * K) ^ (G₀ * d) * (4 + 2 * √d) ^ d) = Q₂ * X := by
    rw [hX, hQ₂]
    ring
  rw [h8]
  exact mul_le_mul_of_nonneg_right h4 hX0

end CompactK10

open CompactK10 CompactK2 in
/-- C14, from `LowerLevelLoads` and `KernelDerivative`. -/
theorem SmoothedGradient.proof_of (hL : LowerLevelLoads.Stmt) (hKD : KernelDerivative.Stmt) :
    SmoothedGradient.Stmt := by
  intro d 𝔟 E₀ β e m₀ hd h2000 hth hsh hm₀ hcb c E hc hE
  obtain ⟨G₀, prof, r₀, hG₀, hfam⟩ := hL d 𝔟 E₀ β e m₀ hd h2000 hth hsh hm₀ hcb c E hc hE
  refine ⟨G₀ + 3, by linarith, fun χ₀ hχ s N k A M w δ hA hM hw hδ => ?_⟩
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  have hχs : HasCompactSupport χ₀ :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _)
      ((isBounded_ellipsoid 0 1).subset hχ.support)
  obtain ⟨Mφ, hMφ0, hMφ⟩ := exists_bound_coordDeriv hχ.contDiff hχs k (m₀ + d + 1)
  obtain ⟨C₂, hC₂0, hC₂⟩ := hth.two_levels e c 0 hsh.quarter_le hsh.le_half hc
  have hE0 : 0 ≤ E := (hth.nonneg e c).trans hE
  set c₁ : ℝ := max s.c 1 with hc₁
  have hc₁1 : 1 ≤ c₁ := le_max_right _ _
  set M' : ℝ := M + (C₂ + E) + 2 with hM'
  obtain ⟨C_G, hCG0, hGP⟩ := GoodPatches.proof d 𝔟 E₀ β e hd hth hsh c E G₀ (prof s N A 0)
    M' δ c₁ w (r₀ s)
    hc hE hG₀ (by linarith) hδ (lt_of_lt_of_le one_pos hc₁1) hw
  set Q₁ : ℝ := Mφ ^ 2 * (32 * costConst d (m₀ + d + 1) + 2 * errConst d * c₁) with hQ₁
  set Q₂ : ℝ := d * Q₁ * ballVol d * (4 + 2 * √d) ^ d with hQ₂
  have hQ₁0 : 0 ≤ Q₁ := by
    have := costConst_nonneg hd1 (m₀ + d + 1)
    have := errConst_nonneg d
    positivity
  have hQ₂0 : 0 ≤ Q₂ := by
    have := ballVol_nonneg d
    positivity
  set C : ℝ := C_G + 2 * (C₂ + E) + G₀ * d + Q₂ with hC
  have hGd : 0 ≤ G₀ * d := mul_nonneg hG₀ (Nat.cast_nonneg d)
  have hCCG : C_G ≤ C := by linarith
  refine ⟨C, by linarith, ?_⟩
  intro n S _ _ V K hn hK F W m κ₀ t hmass hW hchain hFt hAt y₀
  have hK1 : 1 ≤ K := hK.le
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have hV := hmass.cellEnv
  have ht1 : 1 ≤ t := hmass.level.one_le.trans hFt
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht1
  have hWF : W.U ≤ F.U := chain_U_le hchain
  have hWt : W.U ≤ t := hWF.trans hFt
  have hF0 : 0 < F.U := lt_of_lt_of_le one_pos hmass.level.one_le
  have hgeo := lowerGeom hth (C₂ := C₂) (K := K) hd hsh hc hE hn hK hV hW
    (fun F' G' hF' hch => (hC₂ β E hsh hE n S V K hn hK hV F' G' hF' hch).2.2.2.2.2)
  set S₀ := W.radius β e E K with hS₀
  set ρ : ℝ := 10 * d * W.U ^ β with hρ
  set Λc : ℝ := (2 * K) ^ (C₂ + E) with hΛc
  obtain ⟨Y, hY, hZex⟩ := hfam n S V K hn hK hV W hW
  obtain ⟨Z, hZt, -, hZb⟩ := hZex s N A 0 F m κ₀ t hA le_rfl hmass hchain hAt ht0
  have hZt' : IsTameFamily V.law (prof s N A 0) K t Z := by
    refine ⟨hZt.measurable, hZt.one_le, fun q => fun p δ' hp hδ' => ?_⟩
    refine (hZt.tame q p δ' hp hδ').trans (mul_le_mul_left ?_ _)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hF0.le hFt hδ'.le) (Real.rpow_nonneg h2K0.le _))
  have hbad := hGP n S V K hn hK hV W hW Z t y₀ hWt hZt'
  refine le_trans (measure_mono_ae ?_) (hbad.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h2K hCCG)
      (Real.rpow_nonneg ht0.le _))))
  have hnet : ∀ᵐ x ∂V.law, IsNetworkField F.U s.c (F.walkEnv V m κ₀).rateBound (F.field x)
      (fun z => V.weight (x z)) := hmass.environment.isNetworkField
  have hspeed : ∀ᵐ x ∂V.law, ∀ y, 0 ≤ m x y := by
    have h1 : ∀ᵐ x ∂V.law, IsSpeedMass s.c s.k (F.field x) (fun z => V.weight (x z)) (m x) :=
      hmass.environment.isSpeedMass
    filter_upwards [h1] with x hx y
    exact (contactArea_pos d n).le.trans (hx.area_le y)
  filter_upwards [hnet, hspeed, hY.isCorrection, hY.eq_zero, hZb] with x hnx hmx hcor hzero hload
  intro hx
  by_contra hgood
  refine hx ?_
  intro 𝓐 h𝓐 r 𝒰 v f l k₁ hr hrM h𝒰 h𝒰y 𝒰' hsol i hi j L g bound
  -- the orientation
  obtain ⟨σ, hσ, hAn, hAi, hQ, hEn⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (∀ z, IsNetwork (𝓐 x z)) ∧ (∀ z, IsIrreducible (𝓐 x z)) ∧
      (∀ z (f' k' : Terminal d n → ℝ),
        unitPrice F.U (𝓐 x z) f' k' = unitPrice F.U (F.field x z) f' (σ • k')) ∧
      (∀ z (v' : Contact d n → ℝ), cellE (𝓐 x) z v' = cellE (F.field x) z v') := by
    have hn0 : ∀ z, IsNetwork (F.field x z) := fun z => (hnx.regular z).isNetwork
    have hi0 : ∀ z, IsIrreducible (F.field x z) := fun z => (hnx.regular z).isIrreducible
    rcases h𝓐 with h | h
    · subst h
      exact ⟨1, Or.inl rfl, hn0, hi0, fun z f' k' => by rw [one_smul], fun z v' => rfl⟩
    · rw [Set.mem_singleton_iff] at h
      subst h
      refine ⟨-1, Or.inr rfl, fun z => (hn0 z).transpose, fun z => (hi0 z).transpose,
        fun z f' k' => ?_, fun z v' => energy_transpose _ _⟩
      rw [unitPrice, unitPrice, price_transpose, smul_comm, neg_one_smul]
  have hr0 : 0 < r := hgeo.radius_pos.trans_le hr
  have hLρ : HasRadiusGE L ρ := hgeo.radius r hr
  have hL1 : HasRadiusGE L 1 := hasRadiusGE_mono hLρ zero_le_one hgeo.one_le_rho
  have hLp : L.PosDef := hgeo.posDef.smul hr0
  have hdet : 0 < L.det := hLp.det_pos
  have hρ0 : 0 < ρ := lt_of_lt_of_le one_pos hgeo.one_le_rho
  set Γ₀ : ℝ := (2 * K) ^ G₀ with hΓ₀
  have hΓ1 : 1 ≤ Γ₀ := Real.one_le_rpow h2K hG₀
  set Λz : ℝ := (2 * K) ^ C_G * t ^ δ with hΛz
  have hΛz0 : 0 ≤ Λz := mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg ht0.le _)
  have hfin : ∀ x' : Vec d, (cellsMeeting (ellipsoid x' ((Γ₀ + 3) • L))).Finite := fun x' =>
    finite_cellsMeeting (isBounded_ellipsoid _ _)
  set Nx : Vec d → Finset (Fin d → ℤ) := fun x' => (hfin x').toFinset with hNx
  have hNmem : ∀ x' z, z ∈ Nx x' ↔ z ∈ cellsMeeting (ellipsoid x' ((Γ₀ + 3) • L)) :=
    fun x' z => (hfin x').mem_toFinset
  have hNO : ∀ x' ∈ 𝒰, ∀ z ∈ Nx x', z ∈ cellsMeeting 𝒰' := by
    intro x' hx' z hz
    obtain ⟨q, hq, h⟩ := (hNmem x' z).1 hz
    refine ⟨q, hq, x', hx', ?_⟩
    have h1 : Γ₀ + 3 ≤ (2 * K) ^ (G₀ + 3) := by
      rw [Real.rpow_add h2K0, ← hΓ₀]
      have h2 : (8 : ℝ) ≤ (2 * K) ^ (3 : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact le_trans (by norm_num)
          (pow_le_pow_left₀ zero_le_two (by linarith : (2 : ℝ) ≤ 2 * K) 3)
      nlinarith
    have h3 := ellipsoid_smul_subset x' L (by linarith : 0 ≤ Γ₀ + 3) h1 h
    have h4 : ((2 * K) ^ (G₀ + 3) * r) • W.A = (2 * K) ^ (G₀ + 3) • L := (smul_smul _ _ _).symm
    rw [h4]
    exact h3
  -- the weights and the variables `Z_k` near a point of `𝒰`
  have hnear : ∀ x' ∈ 𝒰, ∀ k' : Fin d → ℤ, ∀ q ∈ ellipsoid x' ((1 : ℝ) • L),
      q ∈ patch (W.L β e E K) k' → Z k' x ≤ lossFactor K t C_G δ ∧
        ∀ z ∈ patchCells (W.L β e E K) Γ₀ k',
          ENNReal.ofReal (V.weight (x z)) ^ c₁ ≤ lossFactor K t C_G δ := by
    intro x' hx' k' q hq hqk
    have hball := mem_bigBall hgeo hr hK ht1 hWt (add_nonneg hC₂0 hE0) rfl hrM
      (h𝒰y hx') hq
    constructor
    · refine le_of_not_gt fun h => hgood ⟨k', ⟨q, hqk, hball⟩, Or.inl h⟩
    · intro z hz
      refine le_of_not_gt fun h => hgood ⟨k', ⟨q, hqk, hball⟩, Or.inr ⟨z, hz, z, ?_, h⟩⟩
      exact Finset.mem_Icc.2 ⟨fun a => by simp, fun a => by simp⟩
  have hbound : ∀ x' ∈ 𝒰, ∀ z ∈ cellsMeeting (ellipsoid x' ((1 : ℝ) • L)),
      ∀ g' : Terminal d n → ℝ, areaNormSq (fun a => g' a - areaMean g') ≤
        c₁ * Λz * F.U * energy (F.field x z) g' := by
    intro x' hx' z hz g'
    obtain ⟨q, hq, hqL⟩ := hz
    set q' : Vec d := intVec z + q with hq'
    obtain ⟨k', hk'⟩ : ∃ k', Y.bump k' q' ≠ 0 := by
      by_contra h
      push Not at h
      have h1 := hY.sum_bump q'
      rw [tsum_congr h, tsum_zero] at h1
      exact zero_ne_one h1
    have hqb := hY.support_bump k' (subset_tsupport _ hk')
    have hLw : (W.L β e E K).det ≠ 0 := (hgeo.posDef.smul hgeo.radius_pos).det_pos.ne'
    have h1 : q' ∈ ellipsoid (patchCenter (W.L β e E K) k') ((1 : ℝ) • W.L β e E K) := by
      rwa [one_smul]
    have hz' : z ∈ patchCells (W.L β e E K) Γ₀ k' :=
      ⟨q, hq, ellipsoid_smul_subset _ _ zero_le_one hΓ1 h1⟩
    have h2 := (hnear x' hx' k' q' hqL
      (ellipsoid_smul_subset _ _ zero_le_one one_le_two h1)).2 z hz'
    have hH := hnx.one_le_H z
    have h3 : V.weight (x z) ^ c₁ ≤ Λz := by
      rw [ENNReal.ofReal_rpow_of_pos (lt_of_lt_of_le one_pos hH)] at h2
      exact (ENNReal.ofReal_le_ofReal_iff hΛz0).1 h2
    refine ((hnx.regular z).bounds.mean g').trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hF0.le)
      ((hnx.regular z).isNetwork.energy_nonneg _)
    refine mul_le_mul (le_max_left _ _) ((Real.rpow_le_rpow_of_exponent_le hH
      (le_max_left _ _)).trans h3) (Real.rpow_nonneg (zero_le_one.trans hH) _)
      (zero_le_one.trans hc₁1)
  -- the bound at a point
  set H : (Fin d → ℤ) → ℝ := fun z => cellData F.U t (𝓐 x) (m x) v f l k₁ z with hH
  have hH0 : ∀ z, 0 ≤ H z := fun z => cellData_nonneg hAn hAi ht0.le hmx hsol.1 z
  have hΛc1 : 1 ≤ Λc := Real.one_le_rpow h2K (add_nonneg hC₂0 hE0)
  set a₀ : ℝ := d * Q₁ * Λc ^ 2 * Λz * F.U / L.det with ha₀
  have ha₀0 : 0 ≤ a₀ := by
    have h1 : 0 ≤ Λc := Real.rpow_nonneg h2K0.le _
    have := hdet.le
    have := hF0.le
    positivity
  have hpt : ∀ x' ∈ 𝒰, g x' ≤ ENNReal.ofReal a₀ * ∑ z ∈ Nx x', ENNReal.ofReal (H z) := by
    intro x' hx'
    have h1 := vecNormSq_smoothed_le hKD hd1 hχ hχs (V := V) (F := F) (W := W) (m := m) (x := x)
      (t := t) ht0 hF0 hW.one_le hW.isMeanMatrix.posDef hgeo hΛc1 hr (Γ := Γ₀) (Λz := Λz)
      (c₁ := c₁) (Mφ := Mφ) (σ := σ) (A := 𝓐 x) hΓ1 hΛz0 (zero_le_one.trans hc₁1) hmx
      (fun z => (hnx.regular z).isNetwork) (fun z => (hnx.regular z).isIrreducible)
      hAn hAi hσ hQ hEn (h := m₀ + d + 1) (by omega) (Y := Y) (Z := Z)
      (fun k' b hb => hcor k' b hb) (fun k' b hb h => hzero k' b hb h)
      (fun b hb => (hload b hb).1) x'
      (fun k' ⟨q, hqk, hqL⟩ => (hnear x' hx' k' q hqL hqk).1) (hbound x' hx') j
      (fun i' hi' u => hMφ i hi j i' hi' u) hsol (Nx x') (hNmem x') (hNO x' hx')
    rw [← ENNReal.ofReal_sum_of_nonneg fun z _ => hH0 z, ← ENNReal.ofReal_mul ha₀0]
    exact ENNReal.ofReal_le_ofReal h1
  have hfinal := lintegral_lattice_le hL1 hdet (Γ := Γ₀ + 3) (by linarith)
    (O := cellsMeeting 𝒰') Nx hNmem hNO hpt
  have hle : ENNReal.ofReal a₀ *
        ENNReal.ofReal ((Γ₀ + 3 + 2 * √d) ^ d * L.det * ballVol d) *
        (∑' z : cellsMeeting 𝒰', ENNReal.ofReal (H z)) ≤ bound := by
    change _ ≤ lossFactor K t C δ * ENNReal.ofReal F.U *
      ∑' z : cellsMeeting 𝒰', ENNReal.ofReal (H z)
    refine mul_le_mul_left ?_ _
    rw [lossFactor, ← ENNReal.ofReal_mul ha₀0, ← ENNReal.ofReal_mul
      (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg ht0.le _))]
    refine ENNReal.ofReal_le_ofReal ?_
    exact const_le (d := d) hK1 ht0.le hF0.le hdet hQ₁0 (G₀ := G₀) (C_G := C_G)
      (C₃ := C₂ + E) (δ := δ) hG₀
  exact ⟨hfinal.1.trans hle, fun y₁ => (hfinal.2 y₁).trans hle⟩

end HDHC
