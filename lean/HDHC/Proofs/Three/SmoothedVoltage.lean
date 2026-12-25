module

public import HDHC.Statements.Three.SmoothedVoltage
public import HDHC.Proofs.Three.SmoothedVoltage.Numeric
public import HDHC.Proofs.Three.SmoothedVoltage.Det
public import HDHC.Proofs.Closing.Oscillation
public import HDHC.Proofs.Closing.Walk
public import HDHC.Proofs.Walk.Closing
public import HDHC.Proofs.Walk.LossMoments
public import HDHC.Proofs.Walk.ConstantMono
public import HDHC.Proofs.Compact.ListGeometry
public import HDHC.Proofs.Compact.SmoothedOscillation.Terms
public import HDHC.Proofs.Three.EllipsoidChange.Constants

/-!
# The smoothing of a voltage under a cutoff

Target `SmoothedVoltage.Stmt`: Theorem `th:ac17`, steps 2, 3 and 5, and the mass of the smoothing in
step 7.

The good event is where C14, C15 (for the level itself, with loss `δ / 2`) and the bound
`H ≤ T^η` of the weights near `D` hold, and the walk environment is regular.
-/

@[expose] public section

open MeasureTheory Matrix Set
open scoped ENNReal ContDiff

namespace HDHC

namespace H10

open CompactK2 CompactK10

variable {d n : ℕ} {L : Mat d} {D : Set (Fin d → ℤ)}

/-- The loaded energy of the enlarged region of C14 and C15, by the source energies on `D'`. -/
theorem load_le (hL : L.PosDef) (hr : HasRadiusGE L 1) {a b bm U c₁ κ₀ t P : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hbm : b ≤ bm) {A : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ}
    (hA : IsNetworkField U c₁ κ₀ A H) {m v f : Contact d n → ℝ} (hm : ∀ x, 0 ≤ m x)
    (ht : 0 < t) {l k : (Fin d → ℤ) → Terminal d n → ℝ} (hk : ∀ z, IsZeroTotal (k z))
    {p : Vec d} (hfin : (enlargeCells ((a + bm) • L) D).Finite) (D' : Finset (Fin d → ℤ))
    (hD' : ∀ z ∈ enlargeCells ((a + bm + d) • L) D, z ∈ D')
    (hP : ∑ z ∈ D', sourceEnergy U t A m v f l k p z ≤ P) :
    loadedEnergy U t A m v f l k (enlarge (nbhd L D a) (b • L)) ≤
      ENNReal.ofReal ((1 + 3 ^ d) * P) := by
  have hbm0 : 0 < a + bm := add_pos ha (hb.trans_le hbm)
  refine loadedEnergy_le_source (M := hfin.toFinset) (D' := D') hA hm ht hk ?_ ?_ hP
  · intro z hz
    refine hfin.coe_toFinset.symm ▸ ?_
    rw [enlargeCells_eq]
    obtain ⟨q, hq, hz⟩ := hz
    refine ⟨q, hq, ?_⟩
    have h1 := enlarge_nbhd_subset hL.det_pos.ne' ha hb hz
    obtain ⟨u, hu, hm⟩ := mem_iUnion₂.1 h1
    exact mem_iUnion₂.2 ⟨u, hu, ellipsoid_smul_subset _ L (add_pos ha hb).le
      (add_le_add le_rfl hbm) hm⟩
  · intro z hz w hw
    exact hD' w (box_mem hL hr hbm0 (hfin.mem_toFinset.1 hz) hw (by push_cast; ring))

/-- The room in the enlargement `G` of the statement. -/
theorem room {K Gm : ℝ} {d : ℕ} (hK : 1 < K) (hGm : 0 ≤ Gm) :
    (2 * K) ^ Gm + (4 + 3 * d) + 2 * d + 1 ≤ (2 * K) ^ (Gm + (4 * d + 8 : ℕ)) := by
  have h2K : 2 ≤ 2 * K := by linarith
  have h2K1 : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  rw [Real.rpow_add h2K0, Real.rpow_natCast]
  have h1 : 1 ≤ (2 * K) ^ Gm := Real.one_le_rpow h2K1 hGm
  have h2 : (2 : ℝ) ^ (4 * d + 8) ≤ (2 * K) ^ (4 * d + 8) := pow_le_pow_left₀ zero_le_two h2K _
  have h3 : (5 * d + 6 : ℝ) ≤ 2 ^ (4 * d + 8) := by
    have h4 : 5 * d + 6 ≤ 2 ^ (4 * d + 8) := by
      have h5 := (4 * d + 8).lt_two_pow_self
      have h6 : 2 ^ (4 * d + 8) = 2 * 2 ^ (4 * d + 7) := by rw [pow_succ']
      have h7 := (4 * d + 7).lt_two_pow_self
      omega
    exact_mod_cast h4
  have h8 := mul_le_mul_of_nonneg_left (h3.trans h2) (zero_le_one.trans h1)
  have h9 : (2 * K) ^ Gm + (4 + 3 * d) + 2 * d + 1 ≤ (2 * K) ^ Gm * (5 * d + 6) := by
    have h10 : (0 : ℝ) ≤ 5 * d + 5 := by positivity
    have h11 := mul_le_mul_of_nonneg_right h1 h10
    linarith
  exact h9.trans h8

end H10

open H10 CompactK2 CompactK10

theorem SmoothedVoltage.proof : SmoothedVoltage.Stmt := by
  intro d 𝔟 E₀ β e m₀ hd h𝔟 hE₀ hsh hm₀ hcb χ₀ hχ s c E M M' δ hc hE hM1 hM'1 hδ
  have hd1 : 1 ≤ d := by omega
  have hM0 : 0 ≤ M := by linarith
  have hM'0 : 0 ≤ M' := by linarith
  have hE0 : 0 ≤ E := (hE₀.nonneg e c).trans hE
  have hβ0 : 0 ≤ β := by linarith [hsh.half_lt]
  obtain ⟨C0, hC0, htwo⟩ := hE₀.two_levels e c 0 hsh.quarter_le hsh.le_half hc
  obtain ⟨κlev, hκlev, hlev⟩ :=
    TrialLoad.exists_level_bounds LevelDecay.proof MeanComparison.proof d 𝔟 c hd hc
  obtain ⟨G14, hG14, h14all⟩ :=
    SmoothedGradient.proof d 𝔟 E₀ β e m₀ hd h𝔟 hE₀ hsh hm₀ hcb c E hc hE
  obtain ⟨G15, hG15, h15all⟩ := SmoothedOscillation.proof d 𝔟 E₀ β e m₀ hd h𝔟 hE₀ hsh hm₀ hcb
    c E hc hE χ₀ hχ s 0 0 (δ / 2) le_rfl (half_pos hδ)
  obtain ⟨Gm, hGm⟩ : ∃ x : ℝ, x = max G14 G15 := ⟨_, rfl⟩
  have hG14m : G14 ≤ Gm := hGm ▸ le_max_left _ _
  have hG15m : G15 ≤ Gm := hGm ▸ le_max_right _ _
  have hGm0 : 0 ≤ Gm := hG14.trans hG14m
  refine ⟨Gm + (4 * d + 8 : ℕ), add_nonneg hGm0 (Nat.cast_nonneg _), fun w₀ hw₀ => ?_⟩
  obtain ⟨qL, hqL⟩ : ∃ x : ℝ, x = C0 + E + β + 1 := ⟨_, rfl⟩
  have hqL0 : 0 ≤ qL := by rw [hqL]; positivity
  obtain ⟨a, ha⟩ : ∃ x : ℝ, x = 4 + 3 * d := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  obtain ⟨M14, hM14⟩ : ∃ x : ℝ, x = qL + M * M' + d * a + d + 2 := ⟨_, rfl⟩
  have hM140 : 1 ≤ M14 := by
    have h1 : 0 ≤ M * M' := mul_nonneg hM0 hM'0
    have h2 : 0 ≤ (d : ℝ) * a := mul_nonneg (Nat.cast_nonneg d) ha0.le
    have h3 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    rw [hM14]
    linarith
  have hMw : 0 < M * w₀ := mul_pos (by linarith) hw₀
  obtain ⟨C14, hC14, h14⟩ := h14all χ₀ hχ s 0 (d + 1) 0 M14 (M * w₀) (δ / 2) le_rfl
    (by linarith) hMw (half_pos hδ)
  obtain ⟨C15, hC15, h15⟩ := h15all M14 (M * w₀) (by linarith) hMw
  obtain ⟨c₁, hc₁⟩ : ∃ x : ℝ, x = max s.c 1 := ⟨_, rfl⟩
  have hc₁1 : 1 ≤ c₁ := hc₁ ▸ le_max_right _ _
  obtain ⟨cA, hcA, hArea⟩ := AreaOscillation.proof d 4 c₁ hd1 hc₁1
  obtain ⟨-, -, -, -, hInt⟩ := InterpolationBounds.proof d hd1
  obtain ⟨cI, hcI, hI⟩ := hInt c₁ hc₁1
  have hcI0 : 0 ≤ cI := by linarith
  have hcA0 : 0 ≤ cA := by linarith
  obtain ⟨η, hη0, hηle⟩ := exists_eta (c₁ := c₁) hδ hcI0 hcA0 (zero_le_one.trans hc₁1)
  obtain ⟨qq, hqq⟩ : ∃ x : ℝ, x = max w₀ 1 := ⟨_, rfl⟩
  obtain ⟨bb, hbb⟩ : ∃ x : ℝ, x = max 1 (d * (M' + qL + 2 * (d + s.k) + 17)) := ⟨_, rfl⟩
  have hbb1 : 1 ≤ bb := hbb ▸ le_max_left _ _
  have hqq1 : 1 ≤ qq := hqq ▸ le_max_right _ _
  obtain ⟨cW, q', hLM⟩ :=
    LossMoments.proof d s 1 bb 2 qq η hd1 le_rfl hbb1 one_lt_two hqq1 hη0
  obtain ⟨C₁, hC₁, hder1⟩ := exists_cut_deriv_bound (d := d) hd1 hχ 1
  obtain ⟨C₂, hC₂, hder2⟩ := exists_cut_deriv_bound (d := d) hd1 hχ 2
  obtain ⟨Cms, hCms, hsup⟩ := exists_cell_sup (d := d) hd1 hχ
  obtain ⟨Nd, hNd⟩ : ∃ Nd : ℝ, Nd = ∑ m : Fin (d + 2), ∑ _I : Fin m → Fin d, (1 : ℝ) :=
    ⟨_, rfl⟩
  have hNd0 : 0 ≤ Nd :=
    hNd ▸ Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => zero_le_one
  obtain ⟨Qc, hQc⟩ : ∃ Qc : ℝ, Qc = oscQ d C₁ C₂ cI cA Nd := ⟨_, rfl⟩
  have hQc0 : 0 ≤ Qc := hQc ▸ oscQ_nonneg d hNd0
  have hmc0 : 0 ≤ massConst d Cms := massConst_nonneg d hCms
  obtain ⟨Cm, hCm⟩ : ∃ x : ℝ, x = C14 + C15 + |cW| + M * w₀ := ⟨_, rfl⟩
  have hCm0 : 0 ≤ Cm := by
    have := abs_nonneg cW
    rw [hCm]
    linarith
  obtain ⟨C, hC⟩ : ∃ x : ℝ, x = (Cm + 2) + d * C₁ + κlev + c₁ * massConst d Cms +
      (Qc + 6 * κlev + C14 + C15) := ⟨_, rfl⟩
  have hdC : 0 ≤ (d : ℝ) * C₁ := mul_nonneg (Nat.cast_nonneg d) hC₁
  have hmcC : 0 ≤ c₁ * massConst d Cms := mul_nonneg (by linarith) hmc0
  have hCnonneg : 0 ≤ C := by rw [hC]; linarith
  refine ⟨C, hCnonneg, ?_⟩
  intro n S _ _ V K hn hK F m κ₀ hMass T L t ht htT z₀
  have hV := hMass.cellEnv
  have hF := hMass.level
  have henv := hMass.environment
  have hU := hF.one_le
  have hU0 : 0 < F.U := by linarith
  obtain ⟨r, hr⟩ : ∃ x : ℝ, x = F.radius β e E K := ⟨_, rfl⟩
  have eL : r • F.A = L := by
    rw [hr]
    rfl
  rw [← hr] at ht
  obtain ⟨hr1, hrad, -⟩ := hE₀.one_level β e c E hsh hc hE n S V K hn hK hV F hF
  rw [← hr] at hr1
  obtain ⟨hLpd, hL1, hUr⟩ := EllChange.levelL_facts hd1 hE₀ hsh hc hE hn hK hV hF
  have hUβ : 1 ≤ F.U ^ β := Real.one_le_rpow hU hβ0
  have hrge : 1 ≤ r := hUβ.trans hr1
  have hr0 : 0 < r := by linarith
  have hUS : F.U ≤ r ^ 2 := by
    have h1 : F.U ^ (1 / 2 : ℝ) ≤ r :=
      (Real.rpow_le_rpow_of_exponent_le hU hsh.half_lt.le).trans hr1
    have h2 := pow_le_pow_left₀ (Real.rpow_nonneg hU0.le _) h1 2
    rwa [← Real.sqrt_eq_rpow, Real.sq_sqrt hU0.le] at h2
  have hr10 : HasRadiusGE L (10 * d) := by
    intro w
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (vecNormSq_nonneg w)) (hrad w)
    exact pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_right (by positivity) hUβ) 2
  have hUt : F.U ≤ t := hUr.trans (hr ▸ ht)
  have ht0 : 0 < t := by linarith
  have h2K : 2 ≤ 2 * K := by linarith
  have h2K1 : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  obtain ⟨X, hX⟩ : ∃ x : ℝ, x = 2 * K * F.U := ⟨_, rfl⟩
  have hX2 : 2 ≤ X := hX ▸ le_trans h2K (le_mul_of_one_le_right h2K0.le hU)
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hTX : T = X ^ M := by rw [hX]
  have hXT : X ≤ T := by
    rw [hTX]
    exact Real.self_le_rpow_of_one_le hX1 hM1
  have hT2 : 2 ≤ T := hX2.trans hXT
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have htT' : t ≤ T := htT
  -- the size of `L`
  have hNL : opNorm L ≤ X ^ qL := by
    have h1 := (htwo β E hsh hE n S V K hn hK hV F F hF rfl).2.2.2.2.2
    refine h1.trans ?_
    have h2 : 2 * K ≤ X := hX ▸ le_mul_of_one_le_right h2K0.le hU
    have h3 : F.U ≤ X := hX ▸ le_mul_of_one_le_left hU0.le h2K1
    have h4 : (2 * K) ^ (C0 + E) ≤ X ^ (C0 + E) :=
      Real.rpow_le_rpow h2K0.le h2 (add_nonneg hC0 hE0)
    have h5 : F.U ^ (β + 1 / 2) ≤ X ^ (β + 1 / 2) :=
      Real.rpow_le_rpow hU0.le h3 (by linarith)
    refine (mul_le_mul h4 h5 (Real.rpow_nonneg hU0.le _) (Real.rpow_nonneg hX0.le _)).trans ?_
    rw [← Real.rpow_add hX0, hqL]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hNL0 : 0 ≤ opNorm L := norm_nonneg _
  have hρ0 : 0 ≤ T ^ M' := Real.rpow_nonneg hT0.le _
  obtain ⟨R, hR⟩ : ∃ x : ℕ, x = ⌈T ^ M' + (3 + d) * opNorm L + s.k + 3⌉₊ := ⟨_, rfl⟩
  have hR0 : 0 ≤ T ^ M' + (3 + d) * opNorm L + s.k + 3 := by positivity
  have hRlo : T ^ M' + (3 + d) * opNorm L + s.k + 3 ≤ R := by
    rw [hR]
    exact Nat.le_ceil _
  have hRhi : (R : ℝ) ≤ T ^ M' + (3 + d) * opNorm L + s.k + 4 := by
    have := Nat.ceil_lt_add_one hR0
    rw [← hR] at this
    linarith
  have hcard : ((latticeBox R z₀).card : ℝ) ≤ (2 * K * T) ^ bb := hbb ▸
    card_region hT2 hK.le hM'0 hqL0 hRhi
      (hNL.trans (Real.rpow_le_rpow hX0.le hXT hqL0)) z₀
  -- the exceptional sets
  have hAt : (2 * K) ^ (-(0 : ℝ)) * (F.U * r ^ 2) ≤ t := by
    rw [neg_zero, Real.rpow_zero, one_mul]
    exact ht
  have hb14 := h14 n S V K hn hK F F m κ₀ t hMass hF rfl hUt (hr ▸ hAt) (intVec z₀)
  have hb15 := h15 n S V K hn hK F F m κ₀ t hMass hF rfl hUt (hr ▸ hAt) (intVec z₀)
  have hbW := (hLM n S (F.walkEnv V m κ₀) K F.U hK.le hU henv T (latticeBox R z₀) hT1 hcard).2.1
  rw [← hr] at hb14 hb15
  have hreg : ∀ᵐ x ∂V.law,
      IsNetworkField F.U s.c κ₀ (F.field x) (fun z => V.weight (x z)) ∧
        IsSpeedMass s.c s.k (F.field x) (fun z => V.weight (x z)) (m x) :=
    henv.isNetworkField.and henv.isSpeedMass
  obtain ⟨good, hgm, hgood, hprop⟩ := exists_good V.law hb14 hb15 hbW hreg
  refine ⟨good, hgm, hgood.trans (prob_le (q := qq) h2K hU hM0 hw₀.le hUt rfl hT1
    (show w₀ ≤ qq from hqq ▸ le_max_left _ _) hC14 hC15 (by rw [hC]; linarith)), ?_⟩
  intro D hD D' χ
  have hdet : L.det ≠ 0 := hLpd.det_pos.ne'
  have hfin : ∀ b : ℝ, (enlargeCells (b • L) D).Finite := fun b =>
    EllChange.finite_enlargeCells _ hρ0 hD
  have hGK : (2 * K) ^ Gm + a + 2 * d + 1 ≤ (2 * K) ^ (Gm + (4 * d + 8 : ℕ)) := by
    rw [ha]
    exact room hK hGm0
  have hGm1 : 1 ≤ (2 * K) ^ Gm := Real.one_le_rpow h2K1 hGm0
  have hD'sub : ∀ b : ℝ, 0 ≤ b → b ≤ (2 * K) ^ Gm + a + 2 * d + 1 →
      enlargeCells (b • L) D ⊆ D' := fun b hb hle =>
    EllChange.enlargeCells_mono L D hb (hle.trans hGK)
  have hda : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hχsmooth : ContDiff ℝ ∞ χ := contDiff_ellipsoidCut hχ hLpd D
  have hχ0le : ∀ y, 0 ≤ χ y := ellipsoidCut_nonneg hχ hLpd
  have hχ1le : ∀ y, χ y ≤ 1 := ellipsoidCut_le_one hχ hLpd
  have hAsym : (F.A)ᵀ = F.A := by
    have h := (CompactK12.posDef_levelA hF).isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  have hAdet : IsUnit (F.A).det := (CompactK12.posDef_levelA hF).det_pos.ne'.isUnit
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (2 * K) ^ κlev := ⟨_, rfl⟩
  have hκ1 : 1 ≤ κ := hκ ▸ Real.one_le_rpow h2K1 hκlev
  have hlevF := hlev n S V K hn hK hV F hF
  have hgeom : ∀ side : Bool, CutGeom d F.A (F.sideSkew side) L r κ C₁ C₂ χ := by
    intro side
    have hsk : ∀ b, eLen (F.sideSkew side *ᵥ b) ≤ κ * eLen (F.A *ᵥ b) := by
      intro b
      have h := (hlevF b).2.2
      rw [← hκ] at h
      cases side
      · exact h
      · change eLen ((-F.Km) *ᵥ b) ≤ _
        rwa [neg_mulVec, CompactK10.eLen_neg]
    exact ⟨hd1, hAsym, hAdet, eL.symm, hr0, hκ1, fun b => hκ ▸ (hlevF b).2.1, hsk, hχsmooth, hχ0le,
      hχ1le, hC₁, hC₂, fun j y => hder1 L D hLpd j y, fun j y => hder2 L D hLpd j y⟩
  have hbsqrt : 0 < √F.U := Real.sqrt_pos.2 hU0
  refine ⟨⟨hχsmooth, hχ0le, hχ1le, ?_, ?_, ?_⟩, ?_⟩
  · exact fun z hz y hy => ellipsoidCut_eq_one hd1 hχ hLpd hr10 hz hy
  · intro z hz y hy
    by_contra h
    refine hz (hD'sub 3 (by norm_num) ?_ (mem_of_cut_ne_zero hχ hLpd hy h))
    rw [ha]
    linarith
  · intro y y'
    have e1 : eucDist y y' = eLen (y - y') := by
      rw [eucDist, vecNormSq_eq_eLen_sq, Real.sqrt_sq (eLen_nonneg _)]
    rw [e1]
    refine ((hgeom false).abs_chi_sub y y').trans
      (mul_le_mul_of_nonneg_right ?_ (eLen_nonneg _))
    have h1 : √F.U ≤ r := by
      rw [show r = √(r ^ 2) by rw [Real.sqrt_sq hr0.le]]
      exact Real.sqrt_le_sqrt hUS
    have h2 : d * C₁ * κ ≤ (2 * K) ^ C := by
      have h3 : d * C₁ ≤ (2 * K) ^ (d * C₁ : ℝ) := self_le_rpow hdC h2K
      refine (mul_le_mul_of_nonneg_right h3 (zero_le_one.trans hκ1)).trans ?_
      rw [hκ, ← Real.rpow_add h2K0]
      refine Real.rpow_le_rpow_of_exponent_le h2K1 ?_
      rw [hC]
      linarith
    calc d * C₁ * κ / r ≤ d * C₁ * κ / √F.U :=
          div_le_div_of_nonneg_left (mul_nonneg hdC (zero_le_one.trans hκ1)) hbsqrt h1
      _ ≤ (2 * K) ^ C / √F.U := div_le_div_of_nonneg_right h2 hbsqrt.le
  intro x hx x' hx' side v f l k p P A hsol hP0 hsum
  obtain ⟨h14x, h15x, hWx, hNx, hSx⟩ := hprop x hx
  obtain ⟨-, -, hWx', -, hSx'⟩ := hprop x' hx'
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = T ^ η := ⟨_, rfl⟩
  have hh1 : 1 ≤ h := hh ▸ Real.one_le_rpow hT1 hη0.le
  have hh0 : 0 < h := by linarith
  have hweight : ∀ y : Sample d S,
      y ∉ {x : Sample d S | ENNReal.ofReal (T ^ η) < (latticeBox R z₀).sup fun z =>
        ENNReal.ofReal ((F.walkEnv V m κ₀).weights x z) ^ (1 : ℝ)} →
      ∀ w ∈ latticeBox R z₀, V.weight (y w) ≤ h := by
    intro y hy w hw
    have h1 := (Finset.le_sup (f := fun z =>
      ENNReal.ofReal ((F.walkEnv V m κ₀).weights y z) ^ (1 : ℝ)) hw).trans (not_lt.1 hy)
    rw [ENNReal.rpow_one, ← hh] at h1
    exact (ENNReal.ofReal_le_ofReal_iff hh0.le).1 h1
  have hAx : IsNetworkField F.U c₁ κ₀ A (fun z => V.weight (x z)) := by
    have h1 := hNx.mono_const (show s.c ≤ c₁ from hc₁ ▸ le_max_left _ _)
    cases side
    · exact h1
    · exact h1.transpose
  have hmx : ∀ y, contactArea d n ≤ m x y := hSx.area_le
  have hm0 : ∀ y, 0 ≤ m x y := fun y => (contactArea_pos d n).le.trans (hmx y)
  have hm0' : ∀ y, 0 ≤ m x' y := fun y => (contactArea_pos d n).le.trans (hSx'.area_le y)
  have hk : ∀ z, IsZeroTotal (k z) := hsol.1
  -- the energies on `D'`
  have hD'fin : D'.Finite := hfin _
  obtain ⟨D'f, hD'f⟩ : ∃ N : Finset (Fin d → ℤ), ∀ z, z ∈ N ↔ z ∈ D' :=
    ⟨hD'fin.toFinset, fun z => hD'fin.mem_toFinset⟩
  have hsrc0 : ∀ z, 0 ≤ sourceEnergy F.U t A (m x) v f l k p z := fun z =>
    sourceEnergy_nonneg hAx hm0 ht0 hk z
  have hPf : ∑ z ∈ D'f, sourceEnergy F.U t A (m x) v f l k p z ≤ P := by
    refine (ENNReal.ofReal_le_ofReal_iff hP0).1 ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun z _ => hsrc0 z]
    refine le_trans (le_of_eq ?_) hsum
    have e : (D'f : Set (Fin d → ℤ)) = D' := Set.ext hD'f
    rw [← Finset.tsum_subtype' D'f fun z => ENNReal.ofReal
      (sourceEnergy F.U t A (m x) v f l k p z), e]
  have hmemD' : ∀ b : ℝ, 0 ≤ b → b ≤ (2 * K) ^ Gm + a + 2 * d + 1 →
      ∀ z ∈ enlargeCells (b • L) D, z ∈ D'f := fun b hb hle z hz =>
    (hD'f z).2 (hD'sub b hb hle hz)
  -- the region of C14 and C15
  obtain ⟨𝒰, h𝒰⟩ : ∃ 𝒰, 𝒰 = nbhd L D a := ⟨_, rfl⟩
  have h𝒰open : IsOpen 𝒰 := h𝒰 ▸ isOpen_nbhd hdet ha0
  have htwoKt : X ≤ 2 * K * t := hX ▸ mul_le_mul_of_nonneg_left hUt h2K0.le
  have hXM : X ^ M14 ≤ (2 * K * t) ^ M14 := Real.rpow_le_rpow hX0.le htwoKt (by linarith)
  have h𝒰ball : 𝒰 ⊆ ellipsoid (intVec z₀) ((2 * K * t) ^ M14 • 1) := by
    rw [h𝒰]
    refine nbhd_subset_ball hρ0 ha0.le (Real.rpow_pos_of_pos (hX0.trans_le htwoKt) _) hD ?_
    refine lt_of_lt_of_le ?_ hXM
    rw [hTX, hM14]
    exact radius_lt hX2 hd1 hM0 hM'0 hqL0 ha0.le hNL
  have hrt : r ≤ (2 * K * t) ^ M14 := by
    have h1 : r ≤ t := by
      refine le_trans ?_ ht
      exact (le_self_pow₀ hrge two_ne_zero).trans (le_mul_of_one_le_left (sq_nonneg _) hU)
    exact (h1.trans (le_mul_of_one_le_left ht0.le h2K1)).trans
      (Real.self_le_rpow_of_one_le (hX1.trans htwoKt) hM140)
  -- the loaded energy
  have hload : ∀ G' : ℝ, 0 ≤ G' → G' ≤ Gm →
      SolvesLoaded F.U A (m x) v f l k (enlarge 𝒰 (((2 * K) ^ G' * r) • F.A)) ∧
      loadedEnergy F.U t A (m x) v f l k (enlarge 𝒰 (((2 * K) ^ G' * r) • F.A)) ≤
        ENNReal.ofReal ((1 + 3 ^ d) * P) := by
    intro G' _ hG'le
    refine ⟨solvesLoaded_mono (subset_univ _) hsol, ?_⟩
    have hb : 0 < (2 * K) ^ G' := Real.rpow_pos_of_pos h2K0 _
    have hbm : (2 * K) ^ G' ≤ (2 * K) ^ Gm := Real.rpow_le_rpow_of_exponent_le h2K1 hG'le
    have e : ((2 * K) ^ G' * r) • F.A = (2 * K) ^ G' • L := by
      rw [mul_smul, eL]
    rw [e, h𝒰]
    refine load_le hLpd hL1 ha0 hb hbm hAx hm0 ht0 hk (hfin _) D'f ?_ hPf
    exact hmemD' _ (add_nonneg (add_nonneg ha0.le (zero_le_one.trans hGm1)) hda) (by linarith)
  obtain ⟨𝓐, h𝓐⟩ : ∃ 𝓐 : Sample d S → (Fin d → ℤ) → CellMap d n,
      𝓐 = fun y => (F.sideEnv V m κ₀ side).field y := ⟨_, rfl⟩
  have h𝓐mem : 𝓐 ∈ ({fun x => F.field x, fun x z => (F.field x z)ᵀ} :
      Set (Sample d S → (Fin d → ℤ) → CellMap d n)) := by
    rw [h𝓐]
    cases side
    · exact Or.inl rfl
    · exact Or.inr rfl
  have h𝓐x : 𝓐 x = A := by rw [h𝓐]
  obtain ⟨sv, hsv⟩ : ∃ sv : Vec d → ℝ, sv = kernelMean χ₀ L (cellStep v) := ⟨_, rfl⟩
  have hsvc : ContDiff ℝ ∞ sv :=
    hsv ▸ MeanPotential.contDiff_kernelMean hχ hLpd (CompactK10.locallyIntegrable_cellStep v)
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = (1 + 3 ^ d) * P := ⟨_, rfl⟩
  have hH0 : 0 ≤ H := hH ▸ mul_nonneg (by positivity) hP0
  have hF14 : 0 ≤ (2 * K) ^ C14 * t ^ (δ / 2) :=
    mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg ht0.le _)
  have hF15 : 0 ≤ (2 * K) ^ C15 * t ^ (δ / 2) :=
    mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg ht0.le _)
  -- C14
  have h14s : ∀ i ≤ d + 1, ∀ j : Fin i → Fin d, ∀ y₁ : Vec d,
      ∑' z : {z : Fin d → ℤ | intVec z + y₁ ∈ nbhd L D (4 + 3 * d)},
        ENNReal.ofReal (vecNormSq (coordDeriv L j (fun y' => F.A *ᵥ vecGrad sv y')
          (intVec z + y₁))) ≤
        ENNReal.ofReal ((2 * K) ^ C14 * t ^ (δ / 2) * F.U * H) := by
    intro i hi j y₁
    obtain ⟨hsolv, hlo⟩ := hload G14 hG14 hG14m
    rw [← hH] at hlo
    rw [← h𝓐x] at hsolv hlo
    have h1 := h14x 𝓐 h𝓐mem r 𝒰 v f l k (hr ▸ le_rfl) hrt h𝒰open h𝒰ball hsolv i hi j
    have h2 := h1.2 y₁
    beta_reduce at h2
    rw [eL] at h2
    rw [← ha, ← h𝒰, hsv]
    refine h2.trans ((mul_le_mul' le_rfl hlo).trans (le_of_eq ?_))
    rw [lossFactor, ← ENNReal.ofReal_mul hF14, ← ENNReal.ofReal_mul (mul_nonneg hF14 hU0.le)]
  -- C15
  have h15s : ∑' z : {z : Fin d → ℤ | intVec z ∈ nbhd L D (4 + 3 * d)},
      ENNReal.ofReal ((cellStep v (intVec z) - sv (intVec z)) ^ 2) ≤
        ENNReal.ofReal ((2 * K) ^ C15 * t ^ (δ / 2) * (r ^ 2 * F.U) * H) := by
    obtain ⟨hsolv, hlo⟩ := hload G15 hG15 hG15m
    rw [← hH] at hlo
    rw [← h𝓐x] at hsolv hlo
    have h1 := ((h15x 𝓐 h𝓐mem r 𝒰 v f l k (hr ▸ le_rfl) hrt h𝒰open h𝒰ball).1 hsolv).2
    beta_reduce at h1
    rw [eL] at h1
    rw [← ha, ← h𝒰, hsv]
    have h0' : 0 ≤ r ^ 2 * F.U := mul_nonneg (sq_nonneg _) hU0.le
    refine h1.trans ((mul_le_mul' le_rfl hlo).trans (le_of_eq ?_))
    rw [lossFactor, ← ENNReal.ofReal_mul hF15, ← ENNReal.ofReal_mul (mul_nonneg hF15 h0')]
  -- the oscillations of the voltage
  have hPE : ∑ w ∈ D'f, cellE A w v ≤ P := by
    refine (Finset.sum_le_sum fun w _ => ?_).trans hPf
    obtain ⟨-, h2, h3, h4, h5⟩ := sourceEnergy_parts (v := v) (f := f) (l := l) (p := p)
      hAx hm0 hk w
    have h6 := inv_nonneg.2 ht0.le
    have := mul_nonneg ht0.le h3
    have := mul_nonneg h6 h4
    have := mul_nonneg h6 h5
    unfold sourceEnergy
    linarith
  have hD'c : ∀ b : ℝ, 0 ≤ b → b ≤ 3 + 3 * d → ∀ z ∈ enlargeCells (b • L) D, z ∈ D'f := by
    intro b hb hle
    refine hmemD' b hb (hle.trans ?_)
    rw [ha]
    linarith
  have hI' : ∀ (v : Contact d n → ℝ) (z : Fin d → ℤ),
      (∀ w ∈ latticeBox 2 z, V.weight (x w) ≤ h) →
      ∀ y, y - intVec z ∈ closedCell d → |interp v y - boxMean (latticeBox 2 z) v| ≤
        cI * h ^ cI * √(F.U * ∑ w ∈ latticeBox 2 z, cellE A w v) := fun v z hw y hy =>
    ((hI n F.U κ₀ A _ hAx v z h hw).1 y hy).1
  have hArea' : ∀ (v : Contact d n → ℝ) (z : Fin d → ℤ),
      (∀ w ∈ latticeBox 2 z, V.weight (x w) ≤ h) →
      ∑ w ∈ latticeBox 2 z, areaNormSq (fun a => cellVolt v w a - boxMean (latticeBox 2 z) v) ≤
        cA * h ^ cA * F.U * ∑ w ∈ latticeBox 2 z, cellE A w v := fun v z hw =>
    hArea n F.U κ₀ A _ hAx (fun i => z i - 2) (fun i => z i + 2) (latticeBox 2 z)
      (fun i => by omega) ⟨z, self_mem_latticeBox 2 z⟩ subset_rfl h hw v _ (Or.inl rfl)
  obtain ⟨ρ, hρnn, hρsum, hρcell⟩ := osc_det (K := F.sideSkew side) hd1 hχ hLpd hL1
    (hgeom side) hsvc hU hUS hAx hcI0 hcA0 hh0.le hI' hArea' v z₀ hρ0 hD hRlo (hweight x hWx)
    D'f hD'c hPE h14s h15s (mul_nonneg (mul_nonneg hF14 hU0.le) hH0)
    (mul_nonneg (mul_nonneg hF15 (mul_nonneg (sq_nonneg _) hU0.le)) hH0)
  rw [hsv] at hsvc hρcell
  refine ⟨hsvc, ?_, ρ, hρnn, hρsum.trans (ENNReal.ofReal_le_ofReal ?_), hρcell⟩
  swap
  · rw [hκ, hH, ← hNd]
    exact osc_num hK hT1 hδ ht0 htT hh hh1 hcI0 hcA0 (by linarith) hη0.le hηle hC14 hC15 hNd0
      hU0 hr0 hUS hP0 (by rw [hC, ← hQc]; linarith)
  -- the mass
  have hmb : ∀ z, latticeBox s.k z ⊆ latticeBox R z₀ → faceSum z (m x') ≤ c₁ * h ^ c₁ := by
    intro z hz
    have h1 : WeightBound (fun w => V.weight (x' w)) s.k z h := fun w hw =>
      hweight x' hWx' w (hz hw)
    refine (hSx'.mass_le z h h1).trans ?_
    have hsc : s.c ≤ c₁ := hc₁ ▸ le_max_left _ _
    exact mul_le_mul hsc (Real.rpow_le_rpow_of_exponent_le hh1 hsc) (Real.rpow_nonneg hh0.le _)
      (by linarith)
  have hD'm : ∀ b : ℝ, 0 ≤ b → b ≤ 5 + 2 * d → ∀ z ∈ enlargeCells (b • L) D, z ∈ D'f := by
    intro b hb hle
    refine hmemD' b hb (hle.trans ?_)
    rw [ha]
    linarith
  refine (mass_det hd1 hχ hLpd hL1 hCms (hsup n L hLpd hr10) ht0 hAx hk hmx hm0' z₀ hρ0 hD hRlo
    D'f hD'm hPf (mb := c₁ * h ^ c₁) (mul_nonneg (by linarith) (Real.rpow_nonneg hh0.le _))
    hmb).trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : c₁ * massConst d Cms ≤ (2 * K) ^ C := by
    refine (self_le_rpow hmcC h2K).trans (Real.rpow_le_rpow_of_exponent_le h2K1 ?_)
    rw [hC]
    linarith
  have h2 : h ^ c₁ ≤ T ^ δ := by
    rw [hh, ← Real.rpow_mul hT0.le]
    refine Real.rpow_le_rpow_of_exponent_le hT1 ?_
    have h3 : η * c₁ ≤ η * (2 * cI + cA + c₁) :=
      mul_le_mul_of_nonneg_left (by linarith) hη0.le
    linarith
  have e : c₁ * h ^ c₁ * massConst d Cms * P = c₁ * massConst d Cms * h ^ c₁ * P := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (Real.rpow_nonneg hh0.le _)
    (Real.rpow_nonneg h2K0.le _)) hP0

end HDHC
