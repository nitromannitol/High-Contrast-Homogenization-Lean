module

public import HDHC.Statements.Three.SlopeCorrection
public import HDHC.Defs.Compact.Patches
public import HDHC.Proofs.Compact.RadiusCovering.Geometry
import HDHC.Proofs.Three.SlopeCorrection.Sample
import HDHC.Proofs.Three.SlopeCorrection.Energy
import HDHC.Proofs.Closing.Walk
import HDHC.Proofs.Closing.Oscillation
import HDHC.Proofs.Compact.GoodPatches
import HDHC.Proofs.Walk.UnitPriceBounds
import HDHC.Proofs.Network.PriceValues
import HDHC.Proofs.Compact.SmoothedGradient.Kernel
import HDHC.Proofs.Compact.SmoothedOscillation.Chain
import HDHC.Proofs.Compact.MeanPotential.Means
import HDHC.Proofs.Compact.ListGeometry

/-!
# The correction of the flux: step 4 of AC17

This file proves `SlopeCorrection.Stmt`: the correction of the slope of the smoothing of `v`, on the
other sample or with the other skew part.

The slope `χ∇w_0 + (w_0 - c_C)∇χ` is split as `χ∇w_0 + Σ_{i ≤ N} (w_{i-1} - w_i)∇χ +
(w_N - c_C)∇χ`, where `w_i` is the smoothing of `b` with the length of the level
`Z_i = U^{(N - i)/N}`. Every term but the last is corrected by the family of its level.
-/

public section

open MeasureTheory Matrix HDHC.CompactK2
open scoped ENNReal ContDiff

namespace HDHC

namespace H11

variable {d n : ℕ}

theorem isBounded_of_eLen {y₀ : Vec d} {R : ℝ} {𝒰 : Set (Vec d)}
    (h : ∀ p ∈ 𝒰, eLen (p - y₀) < R) : Bornology.IsBounded 𝒰 := by
  refine (Metric.isBounded_closedBall (x := y₀) (r := R)).subset fun p hp => ?_
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (norm_le_eLen _).trans (h p hp).le

theorem mem_ellipsoid_one {y₀ p : Vec d} {R : ℝ} (hR : 0 < R) (h : eLen (p - y₀) < R) :
    p ∈ ellipsoid y₀ (R • (1 : Mat d)) := by
  rw [mem_ellipsoid_smul_iff (by rw [det_one]; exact one_ne_zero) hR, inv_one, one_mulVec]
  exact h

theorem eLen_intVec_le (hd : 1 ≤ d) (z z' : Fin d → ℤ) :
    eLen (intVec z - intVec z') ≤ d * latticeSize (z - z') := by
  refine (eLen_le_norm hd _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).2 fun i => ?_
  have h1 : ((z - z') i).natAbs ≤ latticeSize (z - z') :=
    Finset.le_sup (f := fun i => ((z - z') i).natAbs) (Finset.mem_univ i)
  have h2 : ‖(intVec z - intVec z') i‖ = (((z - z') i).natAbs : ℝ) := by
    rw [Real.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs, Pi.sub_apply, Pi.sub_apply,
      Int.cast_sub]
    rfl
  rw [h2]
  exact_mod_cast h1

/-- The sizes of the region `𝒰`: it lies in the ball of radius `B^M` about the centre of the
lattice ball, where `B = 2KU`. -/
theorem eLen_region_lt (hd : 1 ≤ d) {L : Mat d} (hL : L.det ≠ 0) {B R M M' Q : ℝ} (hB : 2 ≤ B)
    (hM : 0 ≤ M) (hM' : 1 ≤ M') (hQ : 0 ≤ Q) (hR0 : 0 ≤ R) (hR : R ≤ B ^ (10 * Q + 10))
    (htop : ∀ u : Vec d, eLen (L *ᵥ u) ≤ R * eLen u) {z₀ z₁ : Fin d → ℤ}
    (hz : (latticeSize (z₁ - z₀) : ℝ) ≤ (B ^ M) ^ M') {p : Vec d}
    (hp : p ∈ ellipsoid (intVec z₁) ((4 : ℝ) • L)) :
    eLen (p - intVec z₀) < B ^ (11 * Q + M * M' + d + 20) := by
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have h4 := (mem_ellipsoid_smul_iff hL (by norm_num) _ _).1 hp
  have h1 : eLen (p - intVec z₁) ≤ R * 4 := by
    have h2 := htop (L⁻¹ *ᵥ (p - intVec z₁))
    rw [mulVec_inv_mulVec hL] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left h4.le hR0)
  have h3 : eLen (intVec z₁ - intVec z₀) ≤ d * B ^ (M * M') := by
    refine (eLen_intVec_le hd _ _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    rwa [Real.rpow_mul hB0.le]
  have h5 := eLen_sub_le p (intVec z₁) (intVec z₀)
  set E₀ : ℝ := 10 * Q + 10 + M * M' with hE₀
  have hMM : 0 ≤ M * M' := mul_nonneg hM (by linarith)
  have h6 : R ≤ B ^ E₀ :=
    hR.trans (Real.rpow_le_rpow_of_exponent_le hB1 (by rw [hE₀]; linarith))
  have h7 : B ^ (M * M') ≤ B ^ E₀ :=
    Real.rpow_le_rpow_of_exponent_le hB1 (by rw [hE₀]; linarith)
  have h8 : (4 + d : ℝ) < B ^ ((d + 4 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    have h9 : ((d + 4 : ℕ) : ℝ) < 2 ^ (d + 4) := by exact_mod_cast Nat.lt_two_pow_self
    push_cast at h9
    refine lt_of_lt_of_le (by linarith) (pow_le_pow_left₀ zero_le_two hB _)
  have h10 : eLen (p - intVec z₀) ≤ (4 + d) * B ^ E₀ := by
    have h11 := mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg (α := ℝ) d)
    nlinarith [h1, h3, h5, h6, h11]
  refine h10.trans_lt ((mul_lt_mul_of_pos_right h8 (Real.rpow_pos_of_pos hB0 _)).trans_le ?_)
  rw [← Real.rpow_add hB0]
  refine Real.rpow_le_rpow_of_exponent_le hB1 ?_
  rw [hE₀]
  push_cast
  linarith

/-- A patch that meets `𝒰` has its cells in an enlargement of `D`. -/
theorem patchCells_subset {L Li : Mat d} (hL : L.det ≠ 0) (hLi : Li.det ≠ 0) {Λ Γ : ℝ}
    (hΛ : 0 < Λ) (hΓ : 0 < Γ) (hcmp : ∀ u : Vec d, eLen (L⁻¹ *ᵥ (Li *ᵥ u)) ≤ Λ * eLen u)
    {D : Set (Fin d → ℤ)} {k : Fin d → ℤ} {p : Vec d} (hp : p ∈ patch Li k) {z₁ : Fin d → ℤ}
    (hz₁ : z₁ ∈ D) (hp₁ : p ∈ ellipsoid (intVec z₁) ((4 : ℝ) • L)) {a : ℝ}
    (ha : Λ * (Γ + 2) + 4 ≤ a) : patchCells Li Γ k ⊆ enlargeCells (a • L) D := by
  rintro z ⟨y, hy, hq⟩
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  refine mem_enlargeCells_of_eLen hL ha0 hz₁ hy (lt_of_lt_of_le ?_ ha)
  have h1 := (mem_ellipsoid_smul_iff hLi hΓ _ _).1 hq
  have h2 := (mem_ellipsoid_smul_iff hLi two_pos _ _).1 hp
  have h3 := (mem_ellipsoid_smul_iff hL (by norm_num) _ _).1 hp₁
  have h4 : eLen (Li⁻¹ *ᵥ (intVec z + y - p)) ≤ Γ + 2 := by
    have e : Li⁻¹ *ᵥ (intVec z + y - p) = Li⁻¹ *ᵥ (intVec z + y - patchCenter Li k) -
        Li⁻¹ *ᵥ (p - patchCenter Li k) := by
      rw [← mulVec_sub, sub_sub_sub_cancel_right]
    rw [e, sub_eq_add_neg]
    refine (eLen_add_le _ _).trans ?_
    rw [eLen_neg']
    linarith
  have h5 : eLen (L⁻¹ *ᵥ (intVec z + y - p)) ≤ Λ * (Γ + 2) := by
    have h6 := hcmp (Li⁻¹ *ᵥ (intVec z + y - p))
    rw [mulVec_inv_mulVec hLi] at h6
    exact h6.trans (mul_le_mul_of_nonneg_left h4 hΛ.le)
  have e : L⁻¹ *ᵥ (intVec z + y - intVec z₁) =
      L⁻¹ *ᵥ (intVec z + y - p) + L⁻¹ *ᵥ (p - intVec z₁) := by
    rw [← mulVec_add, sub_add_sub_cancel]
  rw [e]
  exact (eLen_add_le _ _).trans_lt (add_lt_add_of_le_of_lt h5 h3)

/-- The cells of an enlargement of `𝒰` lie in an enlargement of `D`. -/
theorem cellsMeeting_enlarge_subset {L Li : Mat d} (hL : L.det ≠ 0) (hLi : Li.det ≠ 0)
    {Λ Γ : ℝ} (hΛ : 0 < Λ) (hΓ : 0 < Γ)
    (hcmp : ∀ u : Vec d, eLen (L⁻¹ *ᵥ (Li *ᵥ u)) ≤ Λ * eLen u) {D : Set (Fin d → ℤ)} {a : ℝ}
    (ha : Λ * Γ + 4 ≤ a) :
    cellsMeeting (enlarge (⋃ z ∈ D, ellipsoid (intVec z) ((4 : ℝ) • L)) (Γ • Li)) ⊆
      enlargeCells (a • L) D := by
  rintro z ⟨y, hy, u, hu, hq⟩
  obtain ⟨z₁, hz₁, hu₁⟩ := Set.mem_iUnion₂.1 hu
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  refine mem_enlargeCells_of_eLen hL ha0 hz₁ hy (lt_of_lt_of_le ?_ ha)
  have h1 := (mem_ellipsoid_smul_iff hLi hΓ _ _).1 hq
  have h3 := (mem_ellipsoid_smul_iff hL (by norm_num) _ _).1 hu₁
  have h5 : eLen (L⁻¹ *ᵥ (intVec z + y - u)) ≤ Λ * Γ := by
    have h6 := hcmp (Li⁻¹ *ᵥ (intVec z + y - u))
    rw [mulVec_inv_mulVec hLi] at h6
    exact h6.trans (mul_le_mul_of_nonneg_left h1.le hΛ.le)
  have e : L⁻¹ *ᵥ (intVec z + y - intVec z₁) =
      L⁻¹ *ᵥ (intVec z + y - u) + L⁻¹ *ᵥ (u - intVec z₁) := by
    rw [← mulVec_add, sub_add_sub_cancel]
  rw [e]
  exact (eLen_add_le _ _).trans_lt (add_lt_add_of_le_of_lt h5 h3)

/-- A number against a power of the base. -/
theorem exists_nat_le_rpow (x : ℝ) : ∃ k : ℕ, ∀ b : ℝ, 2 ≤ b → x ≤ b ^ (k : ℝ) := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt x (one_lt_two (α := ℝ))
  refine ⟨k, fun b hb => ?_⟩
  rw [Real.rpow_natCast]
  exact hk.le.trans (pow_le_pow_left₀ zero_le_two hb _)

end H11

open H11

theorem SlopeCorrection.proof : SlopeCorrection.Stmt := by
  intro d 𝔟 E₀ β e m₀ hd h𝔟 hth hsh hm₀ hcb χ₀ hχ₀ s c E M M' δ hc hE hM hM' hδ
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  have h𝔟1 : 1 ≤ 𝔟.compare := le_trans (by norm_num) h𝔟
  have hβ : 1 / 2 < β := hsh.half_lt
  have hM0 : 0 ≤ M := le_trans zero_le_one hM
  have hM'0 : 0 ≤ M' := le_trans zero_le_one hM'
  have hδ4 : 0 < δ / 4 := by positivity
  -- the number of levels
  set N : ℕ := ⌈40 / δ⌉₊ + 1 with hNdef
  have hN1 : 1 ≤ N := Nat.le_add_left 1 _
  have hNδ : 10 / (N : ℝ) ≤ δ / 4 := by
    have h1 : 40 / δ ≤ (N : ℝ) := by
      refine (Nat.le_ceil _).trans ?_
      rw [hNdef]
      push_cast
      linarith
    rw [div_le_iff₀ hδ] at h1
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
    rw [div_le_iff₀ hN0]
    linarith
  obtain ⟨c', E', Q, κf, hcc, hEE, hE', hQ0, hκf1, hchain⟩ := exists_chain d hd 𝔟 E₀ β e h𝔟 hth
    hsh (ChainExistence.proof d 𝔟 hd h𝔟) c E hc hE N hN1
  have hκf0 : 0 ≤ κf := le_trans zero_le_one hκf1
  have hcls : ∀ i, 1 ≤ cc c c' i ∧ E₀ e (cc c c' i) ≤ cc E E' i := by
    intro i
    unfold cc
    split_ifs
    · exact ⟨hc, hE⟩
    · exact ⟨hc.trans hcc, hE'⟩
  have hE0 : 0 ≤ E := (hth.nonneg e c).trans hE
  set h : ℕ := m₀ + d + 1 with hhdef
  -- the inputs, one for each level of the chain
  have hLL := fun i => LowerLevelLoads.proof d 𝔟 E₀ β e m₀ hd h𝔟 hth hsh hm₀ hcb (cc c c' i)
    (cc E E' i) (hcls i).1 (hcls i).2
  choose GLL prof r₀ hGLL hLLb using hLL
  have h14 := fun i => SmoothedGradient.proof d 𝔟 E₀ β e m₀ hd h𝔟 hth hsh hm₀ hcb (cc c c' i)
    (cc E E' i) (hcls i).1 (hcls i).2
  choose G14 hG14 h14b using h14
  have h15 := fun i => SmoothedOscillation.proof d 𝔟 E₀ β e m₀ hd h𝔟 hth hsh hm₀ hcb (cc c c' i)
    (cc E E' i) (hcls i).1 (hcls i).2 χ₀ hχ₀ s i (2 * Q) (δ / 4) (by positivity) hδ4
  choose G15 hG15 h15b using h15
  obtain ⟨cu, hcu, hprice⟩ := UnitPriceBounds.proof d s.c hd1
  obtain ⟨Cχ, hCχ, hcut⟩ := exists_cut_bounds d hd1 χ₀ hχ₀ (h + 1)
  set Gm : ℝ := ∑ i ∈ Finset.range (N + 1), (G14 i + G15 i + GLL i) with hGm
  have hGm0 : ∀ i ∈ Finset.range (N + 1), 0 ≤ G14 i + G15 i + GLL i := fun i _ =>
    add_nonneg (add_nonneg (hG14 i) (hG15 i)) (hGLL i)
  have hGmle : ∀ i ≤ N, G14 i ≤ Gm ∧ G15 i ≤ Gm ∧ GLL i ≤ Gm := by
    intro i hi
    have h1 := Finset.single_le_sum hGm0 (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    rw [← hGm] at h1
    exact ⟨by linarith [hG15 i, hGLL i], by linarith [hG14 i, hGLL i],
      by linarith [hG14 i, hG15 i]⟩
  have hGm00 : 0 ≤ Gm := Finset.sum_nonneg hGm0
  set G : ℝ := Q + Gm + d + 10 with hGdef
  have hG0 : 0 ≤ G := by positivity
  refine ⟨G, hG0, fun w₀ hw₀ => ?_⟩
  set M14 : ℝ := 11 * Q + M * M' + d + 20 with hM14
  have hM14p : 0 < M14 := by
    have := mul_nonneg hM0 hM'0
    positivity
  set wm : ℝ := M * w₀ with hwm
  have hwm0 : 0 < wm := mul_pos (lt_of_lt_of_le one_pos hM) hw₀
  have k14 := fun i => h14b i χ₀ hχ₀ s i h (2 * Q) M14 wm (δ / 4) (by positivity) hM14p.le
    hwm0 hδ4
  choose C14 hC14 h14c using k14
  have k15 := fun i => h15b i M14 wm hM14p.le hwm0
  choose C15 hC15 h15c using k15
  have kGP := fun i => GoodPatches.proof d 𝔟 E₀ β e hd hth hsh (cc c c' i) (cc E E' i) (GLL i)
    (prof i s i (2 * Q) 0) M14 (δ / 4) cu wm 0 (hcls i).1 (hcls i).2 (hGLL i) hM14p hδ4
    (lt_of_lt_of_le one_pos hcu) hwm0
  choose CGP hCGP hGPc using kGP
  set Cm : ℝ := ∑ i ∈ Finset.range (N + 1), (C14 i + C15 i + CGP i) with hCm
  have hCm0 : ∀ i ∈ Finset.range (N + 1), 0 ≤ C14 i + C15 i + CGP i := fun i _ =>
    add_nonneg (add_nonneg (hC14 i) (hC15 i)) (hCGP i)
  have hCmle : ∀ i ≤ N, C14 i ≤ Cm ∧ C15 i ≤ Cm ∧ CGP i ≤ Cm := by
    intro i hi
    have h1 := Finset.single_le_sum hCm0 (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    rw [← hCm] at h1
    exact ⟨by linarith [hC15 i, hCGP i], by linarith [hC14 i, hCGP i],
      by linarith [hC14 i, hC15 i]⟩
  have hCm00 : 0 ≤ Cm := Finset.sum_nonneg hCm0
  set K0 : ℝ := ((N + 2 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) * cZero d h Cχ κf cu * ((d + 2 : ℕ) : ℝ)
    with hK0
  have hK00 : 0 ≤ K0 := by
    have := cZero_nonneg d h (Cχ := Cχ) hκf0 (le_trans zero_le_one hcu)
    positivity
  obtain ⟨k1, hk1⟩ := exists_nat_le_rpow K0
  obtain ⟨k2, hk2⟩ := exists_nat_le_rpow (((N + 1 : ℕ) : ℝ) * 3)
  set C : ℝ := Q * (4 * h + 4 : ℕ) + 2 * Cm + M * wm + wm + k1 + k2 with hCdef
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C + M * w₀, by positivity, ?_⟩
  intro n S _ _ V K hn hK F m κ₀ hmass T L t ht1 ht2 z₀
  -- the environment and the chain
  have hV := hmass.cellEnv
  have hFlev := hmass.level
  obtain ⟨Gs, hCF⟩ := hchain n S V K hn hK hV F hFlev
  have h2K : 2 ≤ 2 * K := by linarith
  have h2K1 : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have hFU : 1 ≤ F.U := hFlev.one_le
  have hFU0 : 0 < F.U := lt_of_lt_of_le one_pos hFU
  set Λ : ℝ := (2 * K) ^ Q with hΛdef
  have hΛ1 : 1 ≤ Λ := Real.one_le_rpow h2K1 hQ0
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ1
  set B : ℝ := 2 * K * F.U with hBdef
  have hB2 : 2 ≤ B := le_trans h2K (le_mul_of_one_le_right h2K0.le hFU)
  have hB1 : 1 ≤ B := le_trans one_le_two hB2
  have hB0 : 0 < B := lt_of_lt_of_le one_pos hB1
  have hUB : F.U ≤ B := le_mul_of_one_le_left hFU0.le h2K1
  have hTdef : T = B ^ M := rfl
  have hUT : F.U ≤ T := by
    rw [hTdef]
    refine hUB.trans ?_
    conv_lhs => rw [← Real.rpow_one B]
    exact Real.rpow_le_rpow_of_exponent_le hB1 hM
  have hT0 : 0 < T := lt_of_lt_of_le hFU0 hUT
  set ρ : ℕ → ℝ := rho β e E E' K Gs with hρ
  set Li : ℕ → Mat d := lin β e E E' K Gs with hLidef
  have hρ0eq : ρ 0 = F.radius β e E K := by
    change (Gs 0).radius β e (cc E E' 0) K = _
    rw [hCF.top]
    rfl
  have hL0 : Li 0 = L := by
    change (Gs 0).L β e (cc E E' 0) K = F.L β e E K
    rw [hCF.top]
    rfl
  have hρ1 : ∀ i ≤ N, 1 ≤ ρ i := hCF.one_le_rho
  have hρ00 : 0 < ρ 0 := lt_of_lt_of_le one_pos (hρ1 0 (Nat.zero_le _))
  have hUt : F.U ≤ t := by
    refine le_trans ?_ ht1
    rw [← hρ0eq]
    exact le_mul_of_one_le_right hFU0.le (one_le_pow₀ (hρ1 0 (Nat.zero_le _)))
  have ht0 : 0 < t := lt_of_lt_of_le hFU0 hUt
  have hcond : ∀ i ≤ N, (2 * K) ^ (-(2 * Q)) * (F.U * (Gs i).radius β e (cc E E' i) K ^ 2) ≤ t := by
    intro i hi
    change (2 * K) ^ (-(2 * Q)) * (F.U * ρ i ^ 2) ≤ t
    have h1 : ρ i ^ 2 ≤ (Λ * ρ 0) ^ 2 :=
      pow_le_pow_left₀ (zero_le_one.trans (hρ1 i hi)) (hCF.rho_le i hi) 2
    have h2 : (2 * K) ^ (-(2 * Q)) * Λ ^ 2 = 1 := by
      rw [hΛdef, ← Real.rpow_natCast ((2 * K) ^ Q), ← Real.rpow_mul h2K0.le,
        ← Real.rpow_add h2K0]
      have e0 : -(2 * Q) + Q * ((2 : ℕ) : ℝ) = 0 := by
        push_cast
        ring
      rw [e0, Real.rpow_zero]
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hFU0.le)
      (Real.rpow_nonneg h2K0.le _)) (le_trans (le_of_eq ?_) ht1)
    rw [← hρ0eq, mul_pow]
    linear_combination (F.U * ρ 0 ^ 2) * h2
  have hmassc : ∀ i, IsMassLevel 𝔟 s K (cc c c' i) V F m κ₀ := by
    intro i
    refine ⟨hV, ?_, hmass.environment, hmass.admissible⟩
    unfold cc
    split_ifs
    · exact hFlev
    · exact CompactK10.level_mono hV hc hcc hFlev
  set y₀ : Vec d := intVec z₀ with hy₀
  -- the families and the random variables of the levels
  have hfam : ∀ i : Fin (N + 1), ∃ (Y : LoadFamily d n S)
      (Z : (Fin d → ℤ) → Sample d S → ℝ≥0∞),
      IsLoadFamily V.law (Gs i).net (Li i) ((2 * K) ^ GLL i) h Y ∧
      IsTameFamily V.law (prof i s i (2 * Q) 0) K F.U Z ∧
      HasLoadBound V.law (Gs i).form (Li i) h Y Z (fun x => massCost V F (m x) t 0 x) := by
    intro i
    have hi : (i : ℕ) ≤ N := Nat.lt_succ_iff.1 i.2
    obtain ⟨Y, hY, hrest⟩ := hLLb i n S V K hn hK hV (Gs i) (hCF.level i hi)
    obtain ⟨Z, hZ, _, hbd⟩ := hrest s i (2 * Q) 0 F m κ₀ t (by positivity) le_rfl (hmassc i)
      (hCF.chain i hi) (hcond i hi) ht0
    exact ⟨Y, Z, hY, hZ, hbd⟩
  choose Y Z hY hZ hbd using hfam
  -- the three kinds of bad samples
  have p14 := fun i : Fin (N + 1) => h14c i n S V K hn hK F (Gs i) m κ₀ t (hmassc i)
    (hCF.level i (Nat.lt_succ_iff.1 i.2)) (hCF.chain i (Nat.lt_succ_iff.1 i.2)) hUt
    (hcond i (Nat.lt_succ_iff.1 i.2)) y₀
  have p15 := fun i : Fin (N + 1) => h15c i n S V K hn hK F (Gs i) m κ₀ t (hmassc i)
    (hCF.level i (Nat.lt_succ_iff.1 i.2)) (hCF.chain i (Nat.lt_succ_iff.1 i.2)) hUt
    (hcond i (Nat.lt_succ_iff.1 i.2)) y₀
  have pGP := fun i : Fin (N + 1) => hGPc i n S V K hn hK hV (Gs i)
    (hCF.level i (Nat.lt_succ_iff.1 i.2)) (Z i) F.U y₀ (hCF.U_le i (Nat.lt_succ_iff.1 i.2))
    (hZ i)
  -- the almost sure properties
  have hae : ∀ᵐ x ∂V.law, (∀ i : Fin (N + 1),
        (∀ k b, IsLoadField h b → IsCorrection (patchCells (Li i) ((2 * K) ^ GLL i) k)
          ((Y i).volt k b x) ((Y i).current k b x)) ∧
        (∀ k b, IsLoadField h b → Disjoint (patch (Li i) k) (tsupport b) →
          (Y i).volt k b x = 0 ∧ (Y i).current k b x = 0) ∧
        ∀ b, IsLoadField h b →
          massCost V F (m x) t 0 x b ((Y i).sumVolt b x) ((Y i).sumCurrent b x) ≤
            ∑' k, Z i k x * patchIntegral (Gs i).form (Li i) h b k) ∧
      IsNetworkField F.U s.c κ₀ (F.field x) (fun z => V.weight (x z)) ∧
      IsSpeedMass s.c s.k (F.field x) (fun z => V.weight (x z)) (m x) := by
    have h1 : ∀ᵐ x ∂V.law, IsNetworkField F.U s.c κ₀ (F.field x) (fun z => V.weight (x z)) :=
      hmass.environment.isNetworkField
    have h2 : ∀ᵐ x ∂V.law,
        IsSpeedMass s.c s.k (F.field x) (fun z => V.weight (x z)) (m x) :=
      hmass.environment.isSpeedMass
    have h3 : ∀ᵐ x ∂V.law, ∀ i : Fin (N + 1),
        (∀ k b, IsLoadField h b → IsCorrection (patchCells (Li i) ((2 * K) ^ GLL i) k)
          ((Y i).volt k b x) ((Y i).current k b x)) ∧
        (∀ k b, IsLoadField h b → Disjoint (patch (Li i) k) (tsupport b) →
          (Y i).volt k b x = 0 ∧ (Y i).current k b x = 0) ∧
        ∀ b, IsLoadField h b →
          massCost V F (m x) t 0 x b ((Y i).sumVolt b x) ((Y i).sumCurrent b x) ≤
            ∑' k, Z i k x * patchIntegral (Gs i).form (Li i) h b k := by
      rw [ae_all_iff]
      intro i
      filter_upwards [(hY i).isCorrection, (hY i).eq_zero, hbd i] with x a1 a2 a3
      exact ⟨a1, a2, fun b hb => (a3 b hb).1⟩
    filter_upwards [h1, h2, h3] with x a1 a2 a3
    exact ⟨a3, a1, a2⟩
  -- the good samples
  set bad : Set (Sample d S) := {x | ¬ ((∀ i : Fin (N + 1),
        (∀ k b, IsLoadField h b → IsCorrection (patchCells (Li i) ((2 * K) ^ GLL i) k)
          ((Y i).volt k b x) ((Y i).current k b x)) ∧
        (∀ k b, IsLoadField h b → Disjoint (patch (Li i) k) (tsupport b) →
          (Y i).volt k b x = 0 ∧ (Y i).current k b x = 0) ∧
        ∀ b, IsLoadField h b →
          massCost V F (m x) t 0 x b ((Y i).sumVolt b x) ((Y i).sumCurrent b x) ≤
            ∑' k, Z i k x * patchIntegral (Gs i).form (Li i) h b k) ∧
      IsNetworkField F.U s.c κ₀ (F.field x) (fun z => V.weight (x z)) ∧
      IsSpeedMass s.c s.k (F.field x) (fun z => V.weight (x z)) (m x))} with hbad
  have hnull : V.law bad = 0 := ae_iff.1 hae
  set p : ℝ≥0∞ := ENNReal.ofReal ((2 * K) ^ (Cm + M * wm) * T ^ (-w₀)) with hp
  have hUw : F.U ^ (-wm) ≤ (2 * K) ^ (M * wm) * T ^ (-w₀) := by
    have e1 : T ^ (-w₀) = (2 * K) ^ (-wm) * F.U ^ (-wm) := by
      rw [hTdef, ← Real.rpow_mul hB0.le, show M * -w₀ = -wm by rw [hwm]; ring, hBdef,
        Real.mul_rpow h2K0.le hFU0.le]
    calc F.U ^ (-wm) = (2 * K) ^ wm * T ^ (-w₀) := by
          rw [e1, ← mul_assoc, ← Real.rpow_add h2K0, add_neg_cancel, Real.rpow_zero, one_mul]
      _ ≤ (2 * K) ^ (M * wm) * T ^ (-w₀) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h2K1
            (le_mul_of_one_le_left hwm0.le hM)) (Real.rpow_nonneg hT0.le _)
  have htw : t ^ (-wm) ≤ F.U ^ (-wm) := Real.rpow_le_rpow_of_nonpos hFU0 hUt (by linarith)
  have hsmall : ∀ (C₁ : ℝ), C₁ ≤ Cm → ∀ X : ℝ, X ≤ F.U ^ (-wm) → 0 ≤ X →
      ENNReal.ofReal ((2 * K) ^ C₁ * X) ≤ p := by
    intro C₁ hC₁ X hX hX0
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_add h2K0, mul_assoc]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le h2K1 hC₁) (hX.trans hUw) hX0
      (Real.rpow_nonneg h2K0.le _)
  set bad3 : Fin (N + 1) → Set (Sample d S) := fun i =>
    {x | ¬ ∀ 𝓐 ∈ ({fun x => F.field x, fun x z => (F.field x z)ᵀ} :
          Set (Sample d S → (Fin d → ℤ) → CellMap d n)),
        ∀ (r : ℝ) (𝒰 : Set (Vec d)) (v f : Contact d n → ℝ)
          (l k₁ : (Fin d → ℤ) → Terminal d n → ℝ),
          (Gs i).radius β e (cc E E' i) K ≤ r → r ≤ (2 * K * t) ^ M14 → IsOpen 𝒰 →
          𝒰 ⊆ ellipsoid y₀ ((2 * K * t) ^ M14 • 1) →
          let 𝒰' := enlarge 𝒰 (((2 * K) ^ G14 i * r) • (Gs i).A)
          SolvesLoaded F.U (𝓐 x) (m x) v f l k₁ 𝒰' →
          ∀ j' ≤ h, ∀ j : Fin j' → Fin d,
            let L := r • (Gs i).A
            let g : Vec d → ℝ≥0∞ := fun y => ENNReal.ofReal (vecNormSq (coordDeriv L j
              (fun y' => (Gs i).A *ᵥ vecGrad (kernelMean χ₀ L (cellStep v)) y') y))
            let bound := lossFactor K t (C14 i) (δ / 4) * ENNReal.ofReal F.U *
              loadedEnergy F.U t (𝓐 x) (m x) v f l k₁ 𝒰'
            ∫⁻ y in 𝒰, g y ≤ bound ∧
              ∀ y₁ : Vec d, ∑' z : {z : Fin d → ℤ | intVec z + y₁ ∈ 𝒰}, g (intVec z + y₁) ≤ bound}
    with hbad3
  set bad5 : Fin (N + 1) → Set (Sample d S) := fun i =>
    {x | ¬ ∀ 𝓐 ∈ ({fun x => F.field x, fun x z => (F.field x z)ᵀ} :
          Set (Sample d S → (Fin d → ℤ) → CellMap d n)),
        ∀ (r : ℝ) (𝒰 : Set (Vec d)) (v f : Contact d n → ℝ)
          (l k₁ : (Fin d → ℤ) → Terminal d n → ℝ),
          (Gs i).radius β e (cc E E' i) K ≤ r → r ≤ (2 * K * t) ^ M14 → IsOpen 𝒰 →
          𝒰 ⊆ ellipsoid y₀ ((2 * K * t) ^ M14 • 1) →
          let 𝒰' := enlarge 𝒰 (((2 * K) ^ G15 i * r) • (Gs i).A)
          let g : Vec d → ℝ≥0∞ := fun y =>
            ENNReal.ofReal ((cellStep v y - kernelMean χ₀ (r • (Gs i).A) (cellStep v) y) ^ 2)
          (SolvesLoaded F.U (𝓐 x) (m x) v f l k₁ 𝒰' →
            let bound := lossFactor K t (C15 i) (δ / 4) * ENNReal.ofReal (r ^ 2 * F.U) *
              loadedEnergy F.U t (𝓐 x) (m x) v f l k₁ 𝒰'
            ∫⁻ y in 𝒰, g y ≤ bound ∧
              ∑' z : {z : Fin d → ℤ | intVec z ∈ 𝒰}, g (intVec z) ≤ bound) ∧
          ((Gs i).U = 1 → r = (Gs i).radius β e (cc E E' i) K →
            let bound := lossFactor K t (C15 i) (δ / 4) * ENNReal.ofReal F.U *
              loadedEnergy F.U t (𝓐 x) (m x) v 0 0 0 𝒰'
            ∫⁻ y in 𝒰, g y ≤ bound ∧
              ∑' z : {z : Fin d → ℤ | intVec z ∈ 𝒰}, g (intVec z) ≤ bound)}
    with hbad5
  set badP : Fin (N + 1) → Set (Sample d S) := fun i =>
    {x | ∃ k, (patch (Li i) k ∩ ellipsoid y₀ ((2 * K * F.U) ^ M14 • 1)).Nonempty ∧
      (lossFactor K F.U (CGP i) (δ / 4) < Z i k x ∨
        ∃ z' ∈ patchCells (Li i) ((2 * K) ^ GLL i) k, ∃ z ∈ latticeBox 0 z',
          lossFactor K F.U (CGP i) (δ / 4) < ENNReal.ofReal (V.weight (x z)) ^ cu)}
    with hbadP
  have q3 : ∀ i : Fin (N + 1), V.law (bad3 i) ≤ p := fun i =>
    (p14 i).trans (hsmall _ (hCmle i (Nat.lt_succ_iff.1 i.2)).1 _ htw (Real.rpow_nonneg ht0.le _))
  have q5 : ∀ i : Fin (N + 1), V.law (bad5 i) ≤ p := fun i =>
    (p15 i).trans (hsmall _ (hCmle i (Nat.lt_succ_iff.1 i.2)).2.1 _ htw
      (Real.rpow_nonneg ht0.le _))
  have qP : ∀ i : Fin (N + 1), V.law (badP i) ≤ p := fun i =>
    (pGP i).trans (hsmall _ (hCmle i (Nat.lt_succ_iff.1 i.2)).2.2 _ le_rfl
      (Real.rpow_nonneg hFU0.le _))
  set Bad : Set (Sample d S) := (⋃ i, (bad3 i ∪ bad5 i ∪ badP i)) ∪ bad with hBad
  refine ⟨(toMeasurable V.law Bad)ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, ?_⟩
  · rw [compl_compl, measure_toMeasurable]
    have h1 : V.law Bad ≤ ∑ _i : Fin (N + 1), (p + p + p) := by
      refine (measure_union_le _ _).trans ?_
      rw [hnull, add_zero]
      refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (measure_union_le _ _).trans (add_le_add ?_ (qP i))
      exact (measure_union_le _ _).trans (add_le_add (q3 i) (q5 i))
    refine h1.trans ?_
    have e : ∑ _i : Fin (N + 1), (p + p + p) =
        ENNReal.ofReal (((N + 1 : ℕ) : ℝ) * 3) * p := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
      ring
    rw [e, hp, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := hk2 (2 * K) h2K
    have h3 : (2 * K) ^ (k2 : ℝ) * (2 * K) ^ (Cm + M * wm) ≤ (2 * K) ^ (C + M * w₀) := by
      rw [← Real.rpow_add h2K0]
      refine Real.rpow_le_rpow_of_exponent_le h2K1 ?_
      have h4 : 0 ≤ Q * (4 * h + 4 : ℕ) := by positivity
      have h5 : 0 ≤ M * w₀ := mul_nonneg hM0 hw₀.le
      have h6 : (0 : ℝ) ≤ k1 := Nat.cast_nonneg _
      rw [hCdef]
      linarith
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right h2
      (Real.rpow_nonneg h2K0.le _)).trans h3) (Real.rpow_nonneg hT0.le _)
  -- the deterministic bound
  intro D hD D' x hx x' hx' side v f l k pv P A hsolve hP hsum a
  have hnot : ∀ x, x ∈ (toMeasurable V.law Bad)ᶜ → (∀ i, x ∉ bad3 i ∧ x ∉ bad5 i ∧ x ∉ badP i) ∧
      x ∉ bad := by
    intro x hx
    have h1 : x ∉ Bad := fun h' => hx (subset_toMeasurable _ _ h')
    refine ⟨fun i => ⟨fun h' => h1 ?_, fun h' => h1 ?_, fun h' => h1 ?_⟩, fun h' => h1 (Or.inr h')⟩
    · exact Or.inl (Set.mem_iUnion.2 ⟨i, Or.inl (Or.inl h')⟩)
    · exact Or.inl (Set.mem_iUnion.2 ⟨i, Or.inl (Or.inr h')⟩)
    · exact Or.inl (Set.mem_iUnion.2 ⟨i, Or.inr h'⟩)
  obtain ⟨hxb, hxa⟩ := hnot x hx
  obtain ⟨hxb', hxa'⟩ := hnot x' hx'
  have hax := not_not.1 hxa
  have hax' := not_not.1 hxa'
  -- the region and the cutoff
  have hrad0 : HasRadiusGE L 1 := hL0 ▸ hCF.radius 0 (Nat.zero_le _)
  have hLpd : L.PosDef := by
    have h1 : Li 0 = ρ 0 • (Gs 0).A := lin_eq _ _ _ _ _ _ _
    rw [← hL0, h1]
    exact (hCF.posDef 0 (Nat.zero_le _)).smul hρ00
  have hLdet : L.det ≠ 0 := hLpd.det_pos.ne'
  have hdet : ∀ i ≤ N, (Li i).det ≠ 0 := fun i hi => det_ne_zero_of_hasRadiusGE (hCF.radius i hi)
  set 𝒰 : Set (Vec d) := ⋃ z ∈ D, ellipsoid (intVec z) ((4 : ℝ) • L) with h𝒰
  have h𝒰o : IsOpen 𝒰 := by
    refine isOpen_biUnion fun z _ => ?_
    have e : ellipsoid (intVec z) ((4 : ℝ) • L) =
        (fun y => mclm L⁻¹ (y - intVec z)) ⁻¹' {w | eLen w < 4} := by
      ext y
      exact mem_ellipsoid_smul_iff hLdet (by norm_num) _ _
    rw [e]
    refine IsOpen.preimage ((mclm _).continuous.comp (continuous_id.sub continuous_const)) ?_
    exact isOpen_lt (continuous_norm.comp (PiLp.continuous_toLp 2 _)) continuous_const
  have htoprho : ρ 0 ≤ (Λ * F.U) ^ (10 : ℕ) := hCF.top_rho
  have hΛU : Λ * F.U ≤ B ^ (Q + 1) := by
    rw [Real.rpow_add hB0, Real.rpow_one]
    exact mul_le_mul (Real.rpow_le_rpow h2K0.le (le_mul_of_one_le_right h2K0.le hFU) hQ0) hUB
      hFU0.le (Real.rpow_nonneg hB0.le _)
  have hΛU10 : (Λ * F.U) ^ (10 : ℕ) ≤ B ^ (10 * Q + 10) := by
    refine (pow_le_pow_left₀ (mul_nonneg hΛ0.le hFU0.le) hΛU 10).trans_eq ?_
    rw [← Real.rpow_natCast (B ^ (Q + 1)), ← Real.rpow_mul hB0.le]
    congr 1
    push_cast
    ring
  have h𝒰far : ∀ q ∈ 𝒰, eLen (q - y₀) < B ^ M14 := by
    intro q hq
    obtain ⟨z₁, hz₁, hq₁⟩ := Set.mem_iUnion₂.1 hq
    have h1 : (latticeSize (z₁ - z₀) : ℝ) ≤ (B ^ M) ^ M' := hD hz₁
    refine eLen_region_lt hd1 hLdet hB2 hM0 hM' hQ0 (pow_nonneg (mul_nonneg hΛ0.le hFU0.le) _)
      hΛU10 (fun u => ?_) h1 hq₁
    rw [← hL0]
    exact hCF.top_reach u
  have hBt : B ^ M14 ≤ (2 * K * t) ^ M14 :=
    Real.rpow_le_rpow hB0.le (mul_le_mul_of_nonneg_left hUt h2K0.le) hM14p.le
  have h𝒰sub : 𝒰 ⊆ ellipsoid y₀ ((2 * K * t) ^ M14 • 1) := fun q hq =>
    mem_ellipsoid_one (lt_of_lt_of_le (Real.rpow_pos_of_pos hB0 _) hBt)
      ((h𝒰far q hq).trans_le hBt)
  have h𝒰subU : 𝒰 ⊆ ellipsoid y₀ ((2 * K * F.U) ^ M14 • 1) := fun q hq =>
    mem_ellipsoid_one (Real.rpow_pos_of_pos hB0 _) (h𝒰far q hq)
  have hρM : ∀ i ≤ N, ρ i ≤ (2 * K * t) ^ M14 := by
    intro i hi
    refine le_trans ?_ hBt
    have h1 : Λ ≤ B ^ Q :=
      Real.rpow_le_rpow h2K0.le (le_mul_of_one_le_right h2K0.le hFU) hQ0
    refine (hCF.rho_le i hi).trans ((mul_le_mul h1 (htoprho.trans hΛU10) hρ00.le
      (Real.rpow_nonneg hB0.le _)).trans ?_)
    rw [← Real.rpow_add hB0]
    refine Real.rpow_le_rpow_of_exponent_le hB1 ?_
    have := mul_nonneg hM0 hM'0
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    rw [hM14]
    linarith
  obtain ⟨hχs, hχj, hχsupp⟩ := hcut L hLpd D
  set χ : Vec d → ℝ := ellipsoidCut χ₀ L D with hχdef
  have hχ𝒰 : tsupport χ ⊆ 𝒰 := fun q hq => by
    obtain ⟨z, hz, h1⟩ := hχsupp q hq
    exact Set.mem_iUnion₂.2 ⟨z, hz, h1⟩
  have hχc : HasCompactSupport χ :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _)
      ((isBounded_of_eLen h𝒰far).subset hχ𝒰)
  set w : ℕ → Vec d → ℝ := fun i => kernelMean χ₀ (Li (min i N)) (cellStep v) with hw
  have hws : ∀ i, ContDiff ℝ ∞ (w i) := fun i =>
    CompactK10.contDiff_kernelMean hχ₀.contDiff (MeanPotential.hasCompactSupport_bump hχ₀)
      (hdet _ (min_le_right _ _)) (CompactK10.locallyIntegrable_cellStep v)
  have hwi : ∀ i ≤ N, w i = kernelMean χ₀ (Li i) (cellStep v) := fun i hi => by
    rw [hw]
    dsimp only
    rw [min_eq_left hi]
  have ha : a = cutSlope χ (w 0) v := by
    change cutSlope χ (kernelMean χ₀ L (cellStep v)) v = _
    rw [hwi 0 (Nat.zero_le _), hL0]
  -- the energy of the data
  have hA : A ∈ ({fun x => F.field x, fun x z => (F.field x z)ᵀ} :
      Set (Sample d S → (Fin d → ℤ) → CellMap d n)) := by
    cases side
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hreg := fun z => hax.2.1.regular z
  have hAx : ∀ z, IsNetwork (A x z) ∧ IsIrreducible (A x z)ᵀ ∧ IsNetwork (A x z)ᵀ := by
    intro z
    rcases hA with h1 | h1
    · rw [h1]
      exact ⟨(hreg z).isNetwork, (hreg z).isIrreducible.transpose, (hreg z).isNetwork.transpose⟩
    · rw [Set.mem_singleton_iff.1 h1]
      exact ⟨(hreg z).isNetwork.transpose, (hreg z).isIrreducible, (hreg z).isNetwork⟩
  have hmx : ∀ (x : Sample d S), IsSpeedMass s.c s.k (F.field x) (fun z => V.weight (x z)) (m x) →
      ∀ y, 0 ≤ m x y := fun x hs y => (contactArea_pos d n).le.trans (hs.area_le y)
  have hkz : ∀ z, IsZeroTotal (k z) := hsolve.1
  have hD' : D' = enlargeCells ((2 * K) ^ G • L) D := rfl
  -- the enlargement holds all cells that are used
  have hbig : ∀ G₀ : ℝ, 0 ≤ G₀ → G₀ ≤ Gm → Λ * ((2 * K) ^ G₀ + 2) + 4 + d ≤ (2 * K) ^ G := by
    intro G₀ h0 h1
    have h2 : (2 * K) ^ G₀ ≤ (2 * K) ^ Gm := Real.rpow_le_rpow_of_exponent_le h2K1 h1
    have h3 : 1 ≤ (2 * K) ^ Gm := Real.one_le_rpow h2K1 hGm00
    have h4 : ((d + 7 : ℕ) : ℝ) ≤ (2 * K) ^ ((d + 7 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      have h5 : ((d + 7 : ℕ) : ℝ) ≤ 2 ^ (d + 7) := by exact_mod_cast Nat.lt_two_pow_self.le
      exact h5.trans (pow_le_pow_left₀ zero_le_two h2K _)
    have h6 : 1 ≤ Λ * (2 * K) ^ Gm := one_le_mul_of_one_le_of_one_le hΛ1 h3
    have h7 : Λ * ((2 * K) ^ G₀ + 2) + 4 + d ≤ (Λ * (2 * K) ^ Gm) * (d + 7 : ℕ) := by
      have h8 : Λ * ((2 * K) ^ G₀ + 2) ≤ 3 * (Λ * (2 * K) ^ Gm) := by
        have h9 := mul_le_mul_of_nonneg_left (show (2 * K) ^ G₀ + 2 ≤ 3 * (2 * K) ^ Gm by
          linarith) hΛ0.le
        linarith
      have h10 : (4 + d : ℝ) ≤ (4 + d) * (Λ * (2 * K) ^ Gm) :=
        le_mul_of_one_le_right (by positivity) h6
      push_cast
      linarith
    refine h7.trans ((mul_le_mul_of_nonneg_left h4 (le_trans zero_le_one h6)).trans ?_)
    rw [hΛdef, ← Real.rpow_add h2K0, ← Real.rpow_add h2K0]
    refine Real.rpow_le_rpow_of_exponent_le h2K1 ?_
    rw [hGdef]
    push_cast
    linarith
  have hcells : ∀ i ≤ N, ∀ G₀ : ℝ, 0 ≤ G₀ → G₀ ≤ Gm →
      let O := enlarge 𝒰 (((2 * K) ^ G₀ * ρ i) • (Gs i).A)
      cellsMeeting O ⊆ D' ∧ ∀ z ∈ cellsMeeting O, ∀ i' : Fin d, z - Pi.single i' 1 ∈ D' := by
    intro i hi G₀ h0 h1 O
    have hΓ : 0 < (2 * K) ^ G₀ := Real.rpow_pos_of_pos h2K0 _
    have eO : ((2 * K) ^ G₀ * ρ i) • (Gs i).A = (2 * K) ^ G₀ • Li i := by
      rw [mul_smul]
      rfl
    set a1 : ℝ := Λ * (2 * K) ^ G₀ + 4 with ha1
    have ha10 : 0 < a1 := by positivity
    have hsub : cellsMeeting O ⊆ enlargeCells (a1 • L) D := by
      change cellsMeeting (enlarge 𝒰 (((2 * K) ^ G₀ * ρ i) • (Gs i).A)) ⊆ _
      rw [eO]
      exact cellsMeeting_enlarge_subset hLdet (hdet i hi) hΛ0 hΓ
        (fun u => hL0 ▸ hCF.lin_top i hi u) le_rfl
    have hle : a1 + (1 : ℕ) * d ≤ (2 * K) ^ G := by
      refine le_trans ?_ (hbig G₀ h0 h1)
      rw [ha1, mul_add]
      push_cast
      linarith [mul_nonneg hΛ0.le zero_le_two]
    refine ⟨?_, fun z hz i' => ?_⟩
    · refine hsub.trans (EllChange.enlargeCells_mono L D ha10.le (le_trans ?_ hle))
      exact le_add_of_nonneg_right (by positivity)
    · refine EllChange.enlargeCells_mono L D (by positivity) hle ?_
      exact EllChange.latticeBox_enlargeCells hLpd hrad0 D ha10 (hsub hz)
        (sub_single_mem_latticeBox z i')
  set H : ℝ≥0∞ := ((d + 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal P with hH
  have hload : ∀ i ≤ N, ∀ G₀ : ℝ, 0 ≤ G₀ → G₀ ≤ Gm →
      let O := enlarge 𝒰 (((2 * K) ^ G₀ * ρ i) • (Gs i).A)
      SolvesLoaded F.U (A x) (m x) v f l k O ∧
        loadedEnergy F.U t (A x) (m x) v f l k O ≤ H := by
    intro i hi G₀ h0 h1 O
    refine ⟨⟨hkz, fun z _ a => hsolve.2 z ?_ a⟩, ?_⟩
    · exact ⟨0, fun j => by rw [Pi.zero_apply, abs_zero]; norm_num, Set.mem_univ _⟩
    obtain ⟨hs1, hs2⟩ := hcells i hi G₀ h0 h1
    exact loadedEnergy_le ht0.le (hmx x hax.2.2) (fun z => (hAx z).1) (fun z => (hAx z).2.1)
      (fun z => (hAx z).2.2) hkz hs1 hs2 hsum
  -- the data of the sample of `v`
  set B₀ : ℝ≥0∞ := lossFactor K t Cm (δ / 4) * H with hB₀
  have hloss : ∀ C₁ : ℝ, C₁ ≤ Cm → lossFactor K t C₁ (δ / 4) ≤ lossFactor K t Cm (δ / 4) :=
    fun C₁ h1 => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le h2K1 h1) (Real.rpow_nonneg ht0.le _))
  have h14x : ∀ i ≤ N,
      (∀ j' ≤ h, ∀ j : Fin j' → Fin d, ∫⁻ y in 𝒰, ENNReal.ofReal (vecNormSq (coordDeriv (Li i) j
        (fun y => (Gs i).A *ᵥ vecGrad (w i) y) y)) ≤ ENNReal.ofReal F.U * B₀) := by
    intro i hi j' hj' j
    have h1 := not_not.1 (hxb ⟨i, Nat.lt_succ_of_le hi⟩).1 A hA (ρ i) 𝒰 v f l k le_rfl
      (hρM i hi) h𝒰o h𝒰sub
    obtain ⟨hs, hle⟩ := hload i hi (G14 i) (hG14 i) (hGmle i hi).1
    have h2 := (h1 hs j' hj' j).1
    rw [hwi i hi]
    refine h2.trans ?_
    rw [hB₀, mul_comm (lossFactor K t (C14 i) (δ / 4)), mul_assoc]
    exact mul_le_mul' le_rfl (mul_le_mul' (hloss _ (hCmle i hi).1) hle)
  have h15x : ∀ i ≤ N,
      ∫⁻ y in 𝒰, ENNReal.ofReal ((cellStep v y - w i y) ^ 2) ≤
          ENNReal.ofReal (ρ i ^ 2 * F.U) * B₀ ∧
        ∑' z : {z : Fin d → ℤ | intVec z ∈ 𝒰},
            ENNReal.ofReal ((cellStep v (intVec z.1) - w i (intVec z.1)) ^ 2) ≤
          ENNReal.ofReal (ρ i ^ 2 * F.U) * B₀ := by
    intro i hi
    have h1 := not_not.1 (hxb ⟨i, Nat.lt_succ_of_le hi⟩).2.1 A hA (ρ i) 𝒰 v f l k le_rfl
      (hρM i hi) h𝒰o h𝒰sub
    obtain ⟨hs, hle⟩ := hload i hi (G15 i) (hG15 i) (hGmle i hi).2.1
    have h2 := h1.1 hs
    have h3 : lossFactor K t (C15 i) (δ / 4) * ENNReal.ofReal (ρ i ^ 2 * F.U) *
        loadedEnergy F.U t (A x) (m x) v f l k
          (enlarge 𝒰 (((2 * K) ^ G15 i * ρ i) • (Gs i).A)) ≤
        ENNReal.ofReal (ρ i ^ 2 * F.U) * B₀ := by
      rw [hB₀, mul_comm (lossFactor K t (C15 i) (δ / 4)), mul_assoc]
      exact mul_le_mul' le_rfl (mul_le_mul' (hloss _ (hCmle i hi).2.1) hle)
    rw [hwi i hi]
    exact ⟨h2.1.trans h3, h2.2.trans h3⟩
  -- the data of the sample of the correction
  set Λz : ℝ≥0∞ := lossFactor K F.U Cm (δ / 4) with hΛz
  have hlossU : ∀ C₁ : ℝ, C₁ ≤ Cm → lossFactor K F.U C₁ (δ / 4) ≤ Λz :=
    fun C₁ h1 => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le h2K1 h1) (Real.rpow_nonneg hFU0.le _))
  have hmeet : ∀ i ≤ N, ∀ k, (patch (Li i) k ∩ 𝒰).Nonempty →
      (patch (Li i) k ∩ ellipsoid y₀ ((2 * K * F.U) ^ M14 • 1)).Nonempty :=
    fun i _ k hk => hk.mono (Set.inter_subset_inter_right _ h𝒰subU)
  have hnotP : ∀ (i : ℕ) (hi : i ≤ N) (k : Fin d → ℤ), (patch (Li i) k ∩ 𝒰).Nonempty →
      Z ⟨i, Nat.lt_succ_of_le hi⟩ k x' ≤ Λz ∧
        ∀ z' ∈ patchCells (Li i) ((2 * K) ^ GLL i) k, ∀ z ∈ latticeBox 0 z',
          ENNReal.ofReal (V.weight (x' z)) ^ cu ≤ Λz := by
    intro i hi k hk
    have h1 := (hxb' ⟨i, Nat.lt_succ_of_le hi⟩).2.2
    have h2 : ¬ (lossFactor K F.U (CGP i) (δ / 4) < Z ⟨i, Nat.lt_succ_of_le hi⟩ k x' ∨
        ∃ z' ∈ patchCells (Li i) ((2 * K) ^ GLL i) k, ∃ z ∈ latticeBox 0 z',
          lossFactor K F.U (CGP i) (δ / 4) < ENNReal.ofReal (V.weight (x' z)) ^ cu) :=
      fun h' => h1 ⟨k, hmeet i hi k hk, h'⟩
    rw [not_or] at h2
    have h3 := hlossU (CGP i) (hCmle i hi).2.2
    refine ⟨(not_lt.1 h2.1).trans h3, fun z' hz' z hz => le_trans (not_lt.1 fun h' => ?_) h3⟩
    exact h2.2 ⟨z', hz', z, hz, h'⟩
  have hgood : Good V F c c' β e E E' K Λ κf N h Gs (m x') t χ v w 𝒰 B₀ x' Λz D' := by
    refine ⟨h14x, fun i hi => (h15x i hi).1, (h15x N le_rfl).2, fun i hi => ?_⟩
    set j : Fin (N + 1) := ⟨i, Nat.lt_succ_of_le hi⟩ with hj
    obtain ⟨a1, a2, a3⟩ := hax'.1 j
    refine ⟨(2 * K) ^ GLL i, Y j, Z j, a1, a2, a3, fun k hk => (hnotP i hi k hk).1,
      fun k hk => ?_⟩
    obtain ⟨q, hq, hq𝒰⟩ := hk
    obtain ⟨z₁, hz₁, hq₁⟩ := Set.mem_iUnion₂.1 hq𝒰
    have hΓ : 0 < (2 * K) ^ GLL i := Real.rpow_pos_of_pos h2K0 _
    refine patchCells_subset hLdet (hdet i hi) hΛ0 hΓ (fun u => hL0 ▸ hCF.lin_top i hi u) hq
      hz₁ hq₁ ?_
    refine le_trans ?_ (hbig (GLL i) (hGLL i) (hGmle i hi).2.2)
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hwt : GoodWeight V F s.c cu (Li 0) 𝒰 x' Λz := by
    refine ⟨fun z => hax'.2.1.regular z, fun z => hax'.2.1.one_le_H z, (2 * K) ^ GLL 0,
      (Y 0).bump, Real.one_le_rpow h2K1 (hGLL 0), (hY 0).sum_bump, (hY 0).support_bump,
      fun k hk z hz => ?_⟩
    refine (hnotP 0 (Nat.zero_le _) k hk).2 z hz z ?_
    rw [latticeBox, Finset.mem_Icc]
    exact ⟨fun j => by simp, fun j => by simp⟩
  have hρtop : ∀ k ≤ h + 1, ∀ y, jet (Li 0) χ k y ≤ Cχ := fun k hk y => hL0 ▸ hχj k hk y
  obtain ⟨y, g, hcorr, hpr, hms⟩ := exists_correction hd1 hCF hβ hΛ1 hκf0 (hmx x' hax'.2.2)
    ht0 hχs hρtop hχc (fun i _ => hws i) hws hχ𝒰 hgood hcu
    (fun n U H hU hH A hA => (hprice n U H hU hH A hA).2.2.2) hwt
  -- the constant
  set X : ℝ := ((N + 2 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) * cZero d h Cχ κf cu *
    Λ ^ (4 * h + 4) * F.U ^ (10 / (N : ℝ)) with hX
  have hX0 : 0 ≤ X := by
    have := cZero_nonneg d h (Cχ := Cχ) hκf0 (le_trans zero_le_one hcu)
    positivity
  have hconst : ENNReal.ofReal X * Λz * B₀ ≤
      ENNReal.ofReal ((2 * K) ^ (C + M * w₀) * T ^ δ * P) := by
    have e : ENNReal.ofReal X * Λz * B₀ = ENNReal.ofReal
        (X * ((2 * K) ^ Cm * F.U ^ (δ / 4)) * ((2 * K) ^ Cm * t ^ (δ / 4)) *
          ((d + 2 : ℕ) : ℝ) * P) := by
      have p1 : 0 ≤ (2 * K) ^ Cm * F.U ^ (δ / 4) :=
        mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hFU0.le _)
      have p2 : 0 ≤ (2 * K) ^ Cm * t ^ (δ / 4) :=
        mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg ht0.le _)
      rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg hX0 p1) p2) (Nat.cast_nonneg _)),
        ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hX0 p1) p2),
        ENNReal.ofReal_mul (mul_nonneg hX0 p1), ENNReal.ofReal_mul hX0, ENNReal.ofReal_natCast,
        hB₀, hH, hΛz]
      unfold lossFactor
      ring
    rw [e]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hP)
    have hu : F.U ^ (10 / (N : ℝ)) ≤ T ^ (δ / 4) :=
      (Real.rpow_le_rpow_of_exponent_le hFU hNδ).trans (Real.rpow_le_rpow hFU0.le hUT hδ4.le)
    have hu1 : F.U ^ (δ / 4) ≤ T ^ (δ / 4) := Real.rpow_le_rpow hFU0.le hUT hδ4.le
    have hu2 : t ^ (δ / 4) ≤ T ^ (δ / 4) := Real.rpow_le_rpow ht0.le ht2 hδ4.le
    have hT1 : 1 ≤ T := hFU.trans hUT
    have h3 : (T ^ (δ / 4)) ^ 3 ≤ T ^ δ := by
      rw [← Real.rpow_natCast (T ^ (δ / 4)), ← Real.rpow_mul hT0.le]
      refine Real.rpow_le_rpow_of_exponent_le hT1 ?_
      push_cast
      linarith
    have hK1 := hk1 (2 * K) h2K
    have h4 : (2 * K) ^ (k1 : ℝ) * (Λ ^ (4 * h + 4) * ((2 * K) ^ Cm * (2 * K) ^ Cm)) ≤
        (2 * K) ^ (C + M * w₀) := by
      rw [hΛdef, ← Real.rpow_natCast ((2 * K) ^ Q), ← Real.rpow_mul h2K0.le,
        ← Real.rpow_add h2K0, ← Real.rpow_add h2K0, ← Real.rpow_add h2K0]
      refine Real.rpow_le_rpow_of_exponent_le h2K1 ?_
      have h5 : 0 ≤ M * w₀ := mul_nonneg hM0 hw₀.le
      have h6 : 0 ≤ M * wm := mul_nonneg hM0 hwm0.le
      have h7 : (0 : ℝ) ≤ k2 := Nat.cast_nonneg _
      rw [hCdef]
      linarith [hwm0]
    have e1 : X * ((2 * K) ^ Cm * F.U ^ (δ / 4)) * ((2 * K) ^ Cm * t ^ (δ / 4)) *
        ((d + 2 : ℕ) : ℝ) =
        (K0 * (Λ ^ (4 * h + 4) * ((2 * K) ^ Cm * (2 * K) ^ Cm))) *
          (F.U ^ (10 / (N : ℝ)) * F.U ^ (δ / 4) * t ^ (δ / 4)) := by
      rw [hX, hK0]
      ring
    have h8 : F.U ^ (10 / (N : ℝ)) * F.U ^ (δ / 4) * t ^ (δ / 4) ≤ T ^ δ := by
      refine le_trans ?_ h3
      rw [pow_succ, sq]
      exact mul_le_mul (mul_le_mul hu hu1 (Real.rpow_nonneg hFU0.le _)
        (Real.rpow_nonneg hT0.le _)) hu2 (Real.rpow_nonneg ht0.le _)
        (mul_nonneg (Real.rpow_nonneg hT0.le _) (Real.rpow_nonneg hT0.le _))
    have h9 : 0 ≤ Λ ^ (4 * h + 4) * ((2 * K) ^ Cm * (2 * K) ^ Cm) :=
      mul_nonneg (pow_nonneg hΛ0.le _)
        (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg h2K0.le _))
    rw [e1]
    exact mul_le_mul ((mul_le_mul_of_nonneg_right hK1 h9).trans h4) h8
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg hFU0.le _) (Real.rpow_nonneg hFU0.le _))
        (Real.rpow_nonneg ht0.le _)) (Real.rpow_nonneg h2K0.le _)
  -- the correction for the two orientations
  have hpr' := hpr.trans hconst
  have hms' := hms.trans hconst
  rw [ha]
  cases side
  · -- the maps are transposed: the current of the correction changes its sign
    have hneg : IsCorrection D' y (-g) := by
      refine ⟨⟨fun z => ?_, fun q => ?_⟩, fun z hz => ?_, hcorr.volt_eq_zero⟩
      · have h1 : ∑ b, g z b = 0 := hcorr.isCurrentField.1 z
        change ∑ b, -g z b = 0
        rw [Finset.sum_neg_distrib, h1, neg_zero]
      · have h1 := glueSum_smul_sum (Finset.univ : Finset Unit) (-1) (fun _ => g) q
        simpa [hcorr.isCurrentField.2 q] using h1
      · rw [Pi.neg_apply, hcorr.current_eq_zero z hz, neg_zero]
    refine ⟨y, -g, ⟨hneg, le_trans (le_of_eq (tsum_congr fun z => ?_)) hpr', hms'⟩⟩
    have e1 : flatCurrent (-(F.sideSkew false *ᵥ cutSlope χ (w 0) v z)) + (-g) z =
        -(flatCurrent (F.Km *ᵥ cutSlope χ (w 0) v z) + g z :
          Terminal d n → ℝ) := by
      funext b
      simp only [Level.sideSkew, flatCurrent, vecDot, Pi.add_apply, Pi.neg_apply, neg_mul,
        Finset.sum_neg_distrib, mul_neg]
      ring
    have e2 : A x' z = F.field x' z := rfl
    rw [e1, e2, unitPrice, unitPrice, PriceN2.price_transpose, smul_neg, neg_neg]
  · refine ⟨y, g, ⟨hcorr, le_trans (le_of_eq (tsum_congr fun z => ?_)) hpr', hms'⟩⟩
    have e1 : -(F.sideSkew true *ᵥ cutSlope χ (w 0) v z) = F.Km *ᵥ cutSlope χ (w 0) v z := by
      change -((-F.Km) *ᵥ _) = _
      rw [neg_mulVec, neg_neg]
    have e2 : (A x' z)ᵀ = F.field x' z := Matrix.transpose_transpose _
    rw [e1, e2]

end HDHC
