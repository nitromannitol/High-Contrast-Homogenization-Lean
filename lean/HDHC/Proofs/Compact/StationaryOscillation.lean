module

public import HDHC.Proofs.Compact.SmoothedGradient
public import HDHC.Proofs.Compact.SmoothedOscillation
public import HDHC.Proofs.Compact.StationaryOscillation.Face
public import HDHC.Proofs.Compact.StationaryOscillation.Good
public import HDHC.Proofs.Compact.StationaryOscillation.Sizes
public import HDHC.Proofs.ThreeStart.CubeMeans
public import HDHC.Proofs.Walk.Closing
public import HDHC.Proofs.Walk.EnvironmentTranspose
public import HDHC.Statements.Compact.StationaryOscillation

/-!
# Oscillation of stationary solutions

Proof of `HDHC.StationaryOscillation.Stmt`. The statements `LowerLevelLoads`, `KernelDerivative` and
`ChainExistence`, which C14 and C15 use, are hypotheses.

C14 and C15, on the good event, bound the sums of `|A ∇P b|^2` and `(b - P b)^2` over the lattice
translates in a box; stationarity turns these sums into second moments, and on the exceptional event
the box sum of the differences of the area means and the area oscillation give a fixed power of
`2Kt`. The mass norm on the faces follows from (5.6) and an interpolation.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

open CompactK2 CompactK10 MeanPotential IsotropicT1

theorem StationaryOscillation.proof_of (hL : LowerLevelLoads.Stmt) (hKD : KernelDerivative.Stmt)
    (hCE : ChainExistence.Stmt) : StationaryOscillation.Stmt := by
  intro d 𝔟 E₀ β e m₀ hd h2000 hth hsh hm₀ hcb c E hc hE s N A M δ hA hM hδ
  have hd1 : 1 ≤ d := by omega
  have hsd : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  -- the constants of C14, C15 and of the lower levels
  obtain ⟨G14, hG14, h14⟩ :=
    SmoothedGradient.proof_of hL hKD d 𝔟 E₀ β e m₀ hd h2000 hth hsh hm₀ hcb c E hc hE
  obtain ⟨χ₀, hχ⟩ := exists_isBump d
  obtain ⟨Cχ, hCχ, hχK⟩ := kernel_bounds hχ
  obtain ⟨G15, hG15, h15⟩ := SmoothedOscillation.proof_of hL hKD hCE d 𝔟 E₀ β e m₀ hd h2000 hth
    hsh hm₀ hcb c E hc hE χ₀ hχ s N A (δ / 2) hA (half_pos hδ)
  obtain ⟨C0, _, hC0⟩ := hth.two_levels e c 0 hsh.quarter_le hsh.le_half hc
  set G : ℝ := G14 + G15 with hGdef
  set CA : ℝ := max (C0 + E) 0 with hCAdef
  have hCA : 0 ≤ CA := le_max_right _ _
  set M₁ : ℝ := 3 * √d + 3 + G + CA + M with hM₁def
  have hG : 0 ≤ G := add_nonneg hG14 hG15
  have hMM₁ : M ≤ M₁ := by linarith only [hM₁def, hsd, hG, hCA]
  have hM₁ : 0 ≤ M₁ := hM.trans hMM₁
  -- the constants of the area and mass oscillations
  set c₁ : ℝ := max s.c 1 with hc₁def
  have hc₁ : 1 ≤ c₁ := le_max_right _ _
  have hsc : s.c ≤ c₁ := le_max_left _ _
  obtain ⟨c_A, hc_A, hosc⟩ := AreaOscillation.proof d 1 c₁ hd1 hc₁
  obtain ⟨kM, hkM⟩ := MassOscillation.proof d hd1
  obtain ⟨c_M, hc_M, hMO⟩ := hkM 0 s.N c₁ hc₁
  obtain ⟨aD, bD, haD, hbD, hMbD, hsize⟩ := diff_size d s Cχ hc_A hM hCA
  set w : ℝ := 3 * bD + 3 with hwdef
  have hw : 0 < w := by linarith only [hwdef, hbD]
  obtain ⟨C14, hC14, h14'⟩ := h14 χ₀ hχ s N 0 A M₁ w (δ / 2) hA hM₁ hw (half_pos hδ)
  obtain ⟨C15, hC15, h15'⟩ := h15 M₁ w hM₁ hw
  set aN : ℕ := ⌈√(d : ℝ)⌉₊ + 5 with haN
  set aI : ℝ := C14 + C15 + 2 * (aN : ℝ) ^ d + (C14 + C15 + 1) / 3 + aD + 1 with haIdef
  set J1 : ℕ := max kM (max s.k 1) with hJ1
  set aw : ℝ := faceWeightExp d s c_A c_M J1 (faceEps δ M bD) with hawdef
  set cf : ℝ := faceFactor s c_A c_M with hcfdef
  set N2 : ℝ := (((2 * kM + 1) ^ d : ℕ) : ℝ) with hN2def
  set C1 : ℝ := cf + aw + M + 2 * N2 with hC1def
  set C2 : ℝ := cf + aw + (aD + 4) + (aI + 9) with hC2def
  set C : ℝ := max (aI + 9) (max (C1 + 1) (max (C2 + 1) 0)) with hCdef
  refine ⟨C, le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)), ?_⟩
  intro n S _ _ V K hn hK F W m κ₀ t hmass hW hchain hFt hAt 𝓦 h𝓦 v f p 𝓔 hv hf hvs hfs heq
    hen hlq r hr hrM z hz b bound
  have hK1 : (1 : ℝ) ≤ K := hK.le
  have h2K : (0 : ℝ) < 2 * K := by linarith only [hK1]
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith only [hK1]
  have hFU : 1 ≤ F.U := hmass.level.one_le
  have ht : 1 ≤ t := hFU.trans hFt
  have ht0 : (0 : ℝ) < t := by linarith only [ht]
  have hbase : (1 : ℝ) ≤ 2 * K * t :=
    one_le_mul_of_one_le_of_one_le h2K1 ht
  have hV := hmass.cellEnv
  -- the radius and the geometry of the lower level
  have hr1 : 1 ≤ r := by
    obtain ⟨h1, -, -⟩ := hth.one_level β e c E hsh hc hE n S V K hn hK hV W hW
    exact (Real.one_le_rpow hW.one_le (by linarith only [hsh.half_lt])).trans (h1.trans hr)
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr1
  have hgeo := lowerGeom hth (C₂ := C0) (K := K) hd hsh hc hE hn hK hV hW
    (fun F' G' hF' hch => (hC0 β E hsh hE n S V K hn hK hV F' G' hF' hch).2.2.2.2.2)
  have hbound : bound = pw K t C δ * ENNReal.ofReal (F.U * r ^ 2) * 𝓔 := rfl
  have hUr : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (F.U * r ^ 2) :=
    ENNReal.one_le_ofReal.2 (one_le_mul_of_one_le_of_one_le hFU (one_le_pow₀ hr1))
  rcases eq_or_ne 𝓔 ∞ with h𝓔 | h𝓔
  · have h1 : bound = ∞ := by
      rw [hbound, h𝓔]
      exact ENNReal.mul_top (mul_ne_zero (pw_ne_zero hK1 ht _ _)
        (lt_of_lt_of_le one_pos hUr).ne')
    rw [h1]
    exact ⟨le_top, le_top⟩
  have hA' : W.A.PosDef := hgeo.posDef
  have hAT : W.Aᵀ = W.A := hgeo.transpose_A
  set ρ : ℝ := (2 * K) ^ CA * √t * r with hρdef
  have h2KCA : (1 : ℝ) ≤ (2 * K) ^ CA := Real.one_le_rpow h2K1 hCA
  have hsqt : 1 ≤ √t := Real.one_le_sqrt.2 ht
  have hρ1 : 1 ≤ ρ :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2KCA hsqt) hr1
  have hρ0 : 0 ≤ ρ := zero_le_one.trans hρ1
  have hreachA : ∀ u : Vec d, eLen (W.A *ᵥ u) ≤ (2 * K) ^ CA * √t * eLen u := by
    intro u
    refine (hgeo.reach u).trans (mul_le_mul_of_nonneg_right ?_ (eLen_nonneg _))
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le h2K1 (le_max_left _ _))
      (Real.sqrt_le_sqrt ((chain_U_le hchain).trans hFt)) (Real.sqrt_nonneg _)
      (zero_le_one.trans h2KCA)
  have hreach : ∀ u : Vec d, eLen ((r • W.A) *ᵥ u) ≤ ρ * eLen u := by
    intro u
    rw [smul_mulVec, eLen_smul, abs_of_pos hr0, hρdef, mul_comm _ r, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hreachA u) hr0.le
  -- the environment
  have hEnv : 𝓦.IsEnvironment s K F.U ∧ 𝓦.HasAdmissibleMass s F.U ∧ 𝓦.law = V.law ∧
      𝓦.mass = m ∧ (fun x => 𝓦.field x) ∈ ({fun x => F.field x,
        fun x z => (F.field x z)ᵀ} : Set (Sample d S → (Fin d → ℤ) → CellMap d n)) := by
    rcases h𝓦 with h | h
    · rw [h]
      exact ⟨hmass.environment, hmass.admissible, rfl, rfl, Or.inl rfl⟩
    · rw [Set.mem_singleton_iff] at h
      rw [h]
      have hT := EnvironmentTranspose.proof d n s S (F.walkEnv V m κ₀) K F.U hmass.environment
      exact ⟨hT.1, hT.2 hmass.admissible, rfl, rfl, Or.inr rfl⟩
  obtain ⟨hEw, hD, hlaw, hmm', h𝓐⟩ := hEnv
  have hEm : 𝓦.mass = m := hmm'
  rw [← hlaw] at hvs hfs heq hlq ⊢
  rw [← hEm] at heq hlq ⊢
  have := hEw.isProbabilityMeasure
  have hvd : HasStationaryDiff 𝓦.law v := hasStationaryDiff_of_affine hvs
  have hlqm : lqNorm 2 (fun x => ENNReal.ofReal (cellE (𝓦.field x) 0 (v x))) 𝓦.law +
      ENNReal.ofReal t * lqNorm 2 (fun x => ENNReal.ofReal
        (faceSum 0 fun y => 𝓦.mass x y * f x y ^ 2)) 𝓦.law ≤ pw K t M M * 𝓔 := by
    refine hlq.trans_eq ?_
    rw [Real.mul_rpow h2K.le ht0.le]
    rfl
  -- the lattice boxes
  set R : ℕ := ⌈(2 * K) ^ G * ρ⌉₊ + 1 with hRdef
  set σ : ℝ := √d * R + 1 with hσdef
  set J : ℕ := ⌈2 * √d * ρ⌉₊ + 2 with hJdef
  set mm : ℕ := aN * R with hmmdef
  set Q := latticeBox R (0 : Fin d → ℤ) with hQdef
  have h2KG : (1 : ℝ) ≤ (2 * K) ^ G := Real.one_le_rpow h2K1 hG
  have hGρ : 1 ≤ (2 * K) ^ G * ρ := one_le_mul_of_one_le_of_one_le h2KG hρ1
  have hRge : (2 * K) ^ G * ρ + 1 ≤ (R : ℝ) := by
    rw [hRdef, Nat.cast_add, Nat.cast_one]
    exact add_le_add (Nat.le_ceil _) le_rfl
  have hRle : (R : ℝ) ≤ (2 * K) ^ G * ρ + 2 := by
    rw [hRdef, Nat.cast_add, Nat.cast_one]
    have := Nat.ceil_lt_add_one (zero_le_one.trans hGρ)
    linarith only [this]
  have hJge : 2 * √d * ρ + 1 ≤ (J : ℝ) := by
    rw [hJdef, Nat.cast_add, Nat.cast_ofNat]
    have := Nat.le_ceil (2 * √d * ρ)
    linarith only [this]
  have hJle : (J : ℝ) ≤ 2 * √d * ρ + 3 := by
    rw [hJdef, Nat.cast_add, Nat.cast_ofNat]
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * √d * ρ by positivity)
    linarith only [this]
  have hτ0 : 0 < (2 * K * t) ^ M₁ := Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos hbase) _
  have hrM₁ : r ≤ (2 * K * t) ^ M₁ := hrM.trans (Real.rpow_le_rpow_of_exponent_le hbase hMM₁)
  have hfit : ρ + σ ≤ (2 * K * t) ^ M₁ := by
    have h1 : σ ≤ (3 * √d + 1) * ((2 * K) ^ G * ρ) := by
      have h2 : (R : ℝ) ≤ 3 * ((2 * K) ^ G * ρ) := by linarith only [hRle, hGρ]
      have h3 := mul_le_mul_of_nonneg_left h2 hsd
      rw [hσdef]
      linarith only [h3, hGρ]
    have h2 : ρ ≤ (2 * K) ^ G * ρ := le_mul_of_one_le_left hρ0 h2KG
    have h3 : ρ + σ ≤ (3 * √d + 2) * ((2 * K) ^ G * ρ) := by linarith only [h1, h2]
    have h4 : 3 * √d + 2 ≤ (2 * K) ^ (3 * √d + 2) :=
      le_two_mul_rpow hK1 (by linarith only [hsd])
    have h5 : ρ ≤ (2 * K) ^ (CA + M) * t ^ M₁ := by
      have h6 : r ≤ (2 * K) ^ M * t ^ M := by rwa [← Real.mul_rpow h2K.le ht0.le]
      have h7 : √t * t ^ M ≤ t ^ M₁ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht0]
        exact Real.rpow_le_rpow_of_exponent_le ht
          (by linarith only [hM₁def, hsd, hG, hCA])
      have h8 : ρ ≤ (2 * K) ^ CA * √t * ((2 * K) ^ M * t ^ M) := by
        rw [hρdef]
        exact mul_le_mul_of_nonneg_left h6 (mul_nonneg (zero_le_one.trans h2KCA)
          (Real.sqrt_nonneg _))
      refine h8.trans ?_
      rw [Real.rpow_add h2K]
      have h9 := mul_le_mul_of_nonneg_left h7
        (mul_nonneg (Real.rpow_nonneg h2K.le CA) (Real.rpow_nonneg h2K.le M))
      linear_combination h9
    have h10 : (3 * √d + 2) * ((2 * K) ^ G * ρ) ≤
        (2 * K) ^ (3 * √d + 2) * ((2 * K) ^ G * ((2 * K) ^ (CA + M) * t ^ M₁)) :=
      mul_le_mul h4 (mul_le_mul_of_nonneg_left h5 (zero_le_one.trans h2KG))
        (zero_le_one.trans hGρ) (Real.rpow_nonneg h2K.le _)
    refine h3.trans (h10.trans ?_)
    rw [Real.mul_rpow h2K.le ht0.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add h2K,
      ← Real.rpow_add h2K]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h2K1
      (by linarith only [hM₁def, hsd])) (Real.rpow_nonneg ht0.le _)
  -- the loaded energy of the region about a point
  set H : ℝ → Vec d → Sample d S → ℝ≥0∞ := fun G' y x =>
    loadedEnergy F.U t (𝓦.field x) (𝓦.mass x) (v x) (f x) 0 0
      (enlarge (ellipsoid y (σ • (1 : Mat d))) (((2 * K) ^ G' * r) • W.A)) with hHdef
  have hσ0 : 0 < σ := by
    rw [hσdef]
    positivity
  have hmmR : ∀ G' : ℝ, G' ≤ G → σ + (2 * K) ^ G' * r * ((2 * K) ^ CA * √t) + 2 ≤ (mm : ℝ) := by
    intro G' hG'
    have h1 : (2 * K) ^ G' * r * ((2 * K) ^ CA * √t) ≤ (2 * K) ^ G * ρ := by
      have h2 : (2 * K) ^ G' * r * ((2 * K) ^ CA * √t) = (2 * K) ^ G' * ρ := by
        rw [hρdef]
        ring
      rw [h2]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h2K1 hG') hρ0
    have h3 : √d + 5 ≤ (aN : ℝ) := by
      rw [haN, Nat.cast_add, Nat.cast_ofNat]
      exact add_le_add (Nat.le_ceil _) le_rfl
    have h4 : (1 : ℝ) ≤ R := by linarith only [hRge, hGρ]
    have h5 := mul_le_mul_of_nonneg_right h3 (zero_le_one.trans h4)
    rw [hmmdef, Nat.cast_mul, hσdef]
    linarith only [h1, h4, h5, hRge]
  have hHint : ∀ G' : ℝ, G' ≤ G → ∀ y : Vec d, ∫⁻ x, H G' y x ∂𝓦.law ≤
      ENNReal.ofReal (2 * (aN : ℝ) ^ d) * 𝓔 * Q.card := by
    intro G' hG' y
    have h1 := cellsMeeting_ball_subset (L := W.A) (σ := σ) (q := (2 * K) ^ G' * r)
      (Λ := (2 * K) ^ CA * √t) hσ0 (mul_pos (Real.rpow_pos_of_pos h2K _) hr0) hreachA
      (mul_nonneg (zero_le_one.trans h2KCA) (Real.sqrt_nonneg _)) (y := y) (hmmR G' hG')
    refine (lintegral_loadedEnergy_le hEw ht hv hf hvd hfs hen _ mm (cellIndex y) h1).trans ?_
    have h2 := card_ratio_le (d := d) (mm := mm) (R := R) (a := aN) (by omega) le_rfl
      (cellIndex y)
    have h3 : ((latticeBox (mm + 1) (cellIndex y)).card : ℝ≥0∞) ≤
        ENNReal.ofReal ((aN : ℝ) ^ d) * Q.card := by
      rw [← Nat.cast_pow, ENNReal.ofReal_natCast]
      exact_mod_cast h2
    refine (mul_le_mul_left (mul_le_mul_right h3 2) 𝓔).trans_eq ?_
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    ring
  -- the exceptional set
  set bad : Set (Sample d S) :=
    {x | ¬ GradGood β e E K G14 t M₁ C14 (δ / 2) χ₀ 0 F W 𝓦.mass 0 x} ∪
      {x | ¬ OscGood β e E K t M₁ G15 C15 (δ / 2) χ₀ F W 𝓦.mass 0 x} with hbad
  have hbadμ : 𝓦.law bad ≤ pw K t (C14 + C15 + 1) (-w) := by
    have h1 : 𝓦.law {x | ¬ GradGood β e E K G14 t M₁ C14 (δ / 2) χ₀ 0 F W 𝓦.mass 0 x} ≤
        pw K t C14 (-w) := by
      rw [hlaw, hEm]
      exact h14' n S V K hn hK F W m κ₀ t hmass hW hchain hFt hAt 0
    have h2 : 𝓦.law {x | ¬ OscGood β e E K t M₁ G15 C15 (δ / 2) χ₀ F W 𝓦.mass 0 x} ≤
        pw K t C15 (-w) := by
      rw [hlaw, hEm]
      exact h15' n S V K hn hK F W m κ₀ t hmass hW hchain hFt hAt 0
    refine (measure_union_le _ _).trans ((add_le_add
      (h1.trans (pw_mono hK1 ht (le_add_of_nonneg_right hC15) le_rfl))
      (h2.trans (pw_mono hK1 ht (le_add_of_nonneg_left hC14) le_rfl))).trans ?_)
    rw [← two_mul]
    have h3 : pw K t (C14 + C15 + 1) (-w) = pw K t 1 0 * pw K t (C14 + C15) (-w) := by
      rw [pw_mul hK1 ht, zero_add, add_comm 1]
    rw [h3]
    refine mul_le_mul_left ?_ _
    have h4 : (2 : ℝ≥0∞) ≤ pw K t 1 0 := by
      unfold pw
      rw [Real.rpow_one, Real.rpow_zero, mul_one, ← ENNReal.ofReal_ofNat 2]
      exact ENNReal.ofReal_le_ofReal (by linarith only [hK1])
    exact h4
  -- the size on the exceptional set
  set Nb : ℝ≥0∞ := (((2 * J + 1) ^ d * d : ℕ) : ℝ≥0∞) *
    diffBound s K F.U c_A (pw K t M M * 𝓔) with hNbdef
  set cZ : ℝ := (1 + d * Cχ ^ 2) * ((d * (2 * J) : ℕ) : ℝ) with hcZdef
  have hcZ0 : 0 ≤ cZ := mul_nonneg (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _)
    (sq_nonneg _))) (Nat.cast_nonneg _)
  have hNb : ∀ u, lqNorm 3 (fun x => ENNReal.ofReal (boxDiff (areaVal v x) J u)) 𝓦.law ≤
      Nb := by
    intro u
    refine (lqNorm_boxDiff_le hd1 hc_A hosc hEw hK1 hsc hv hvd
      (le_self_add.trans hlqm) J u).trans_eq ?_
    rw [card_box_eq, hNbdef]
  have hND : (ENNReal.ofReal cZ * Nb) ^ 2 ≤ pw K t aD bD * 𝓔 :=
    hsize K t F.U r ρ J 𝓔 hK1 ht hFt hρ1 le_rfl hr0.le hrM hJle
  have hbadN : 𝓦.law bad ^ (1 / 3 : ℝ) * (ENNReal.ofReal cZ * Nb) ^ 2 ≤
      pw K t ((C14 + C15 + 1) / 3 + aD) 0 * 𝓔 := by
    have h1 : 𝓦.law bad ^ (1 / 3 : ℝ) ≤ pw K t ((C14 + C15 + 1) / 3) (-w / 3) := by
      refine (ENNReal.rpow_le_rpow hbadμ (by norm_num)).trans_eq ?_
      rw [pw_rpow hK1 ht _ _ (by norm_num : (0 : ℝ) ≤ 1 / 3), mul_one_div, mul_one_div]
    refine (mul_le_mul' h1 hND).trans ?_
    rw [← mul_assoc, pw_mul hK1 ht]
    exact mul_le_mul_left (pw_mono hK1 ht le_rfl (by linarith only [hwdef])) _
  have hsmall : ∀ (C' : ℝ) (X : ℝ≥0∞), 1 ≤ X → 0 ≤ C' → C' ≤ C14 + C15 →
      pw K t C' (δ / 2) * X * (ENNReal.ofReal (2 * (aN : ℝ) ^ d) * 𝓔) +
        pw K t ((C14 + C15 + 1) / 3 + aD) 0 * 𝓔 ≤ pw K t aI (δ / 2) * X * 𝓔 := by
    intro C' X hX hC'0 hC'
    have haN0 : (0 : ℝ) ≤ 2 * (aN : ℝ) ^ d := by positivity
    have h13 : 0 ≤ (C14 + C15 + 1) / 3 := by linarith only [hC14, hC15]
    have h1 : pw K t C' (δ / 2) * X * (ENNReal.ofReal (2 * (aN : ℝ) ^ d) * 𝓔) ≤
        pw K t (aI - 1) (δ / 2) * X * 𝓔 := by
      have h2 : pw K t C' (δ / 2) * X * (ENNReal.ofReal (2 * (aN : ℝ) ^ d) * 𝓔) =
          (pw K t C' (δ / 2) * ENNReal.ofReal (2 * (aN : ℝ) ^ d)) * X * 𝓔 := by ring
      rw [h2]
      refine mul_le_mul_left (mul_le_mul_left ?_ X) 𝓔
      refine (mul_le_mul_right (ofReal_le_pw (t := t) hK1 haN0) _).trans ?_
      rw [pw_mul hK1 ht, add_zero]
      exact pw_mono hK1 ht (by linarith only [haIdef, hC', h13, haD]) le_rfl
    have h3 : pw K t ((C14 + C15 + 1) / 3 + aD) 0 * 𝓔 ≤ pw K t (aI - 1) (δ / 2) * X * 𝓔 := by
      refine mul_le_mul_left ?_ 𝓔
      refine le_trans (pw_mono hK1 ht ?_ (by linarith only [hδ])) (le_mul_of_one_le_right' hX)
      linarith only [haIdef, hC14, hC15, haN0]
    refine (add_le_add h1 h3).trans ?_
    rw [← two_mul, ← mul_assoc, ← mul_assoc]
    refine mul_le_mul_left (mul_le_mul_left ?_ X) 𝓔
    have h4 : (2 : ℝ≥0∞) ≤ pw K t 1 0 := by
      unfold pw
      rw [Real.rpow_one, Real.rpow_zero, mul_one, ← ENNReal.ofReal_ofNat 2]
      exact ENNReal.ofReal_le_ofReal (by linarith only [hK1])
    refine (mul_le_mul_left h4 _).trans_eq ?_
    rw [pw_mul hK1 ht, zero_add, add_sub_cancel]
  -- the two second moments of the smoothed function
  have hdomR : ∀ x (y' : Vec d), ENNReal.ofReal (resid χ₀ (r • W.A) v x y' ^ 2) ≤
      ENNReal.ofReal ((cZ * boxDiff (areaVal v x) J (cellIndex y')) ^ 2) := by
    intro x y'
    refine ENNReal.ofReal_le_ofReal ?_
    have h := (resid_sq_le hχK hA' hAT hr1 hreach hρ0 hJge (v x) y').1
    refine h.trans_eq ?_
    rw [hcZdef, mul_assoc]
    rfl
  have hdomG : ∀ x (y' : Vec d), ENNReal.ofReal (vecNormSq
        (W.A *ᵥ vecGrad (kernelMean χ₀ (r • W.A) (cellStep (v x))) y')) ≤
      ENNReal.ofReal ((cZ * boxDiff (areaVal v x) J (cellIndex y')) ^ 2) := by
    intro x y'
    refine ENNReal.ofReal_le_ofReal ?_
    have h := (resid_sq_le hχK hA' hAT hr1 hreach hρ0 hJge (v x) y').2
    refine h.trans_eq ?_
    rw [hcZdef, mul_assoc]
    rfl
  have hB1 : ∀ z' : Fin d → ℤ, eLen (intVec z') ≤ ρ →
      ∫⁻ x, ENNReal.ofReal (resid χ₀ (r • W.A) v x (intVec z') ^ 2) ∂𝓦.law ≤
        pw K t aI (δ / 2) * ENNReal.ofReal (r ^ 2 * F.U) * 𝓔 := by
    intro z' hz'
    have hΦm : Measurable fun x => ENNReal.ofReal (resid χ₀ (r • W.A) v x (intVec z') ^ 2) :=
      (((measurable_cellStep_comp hv measurable_id measurable_const).sub
        (measurable_smoothed hχ _ hv _)).pow_const 2).ennreal_ofReal
    have hshift : ∀ k : Fin d → ℤ, ∀ᵐ x ∂𝓦.law,
        ENNReal.ofReal (resid χ₀ (r • W.A) v (shiftSample k x) (intVec z') ^ 2) =
          ENNReal.ofReal (resid χ₀ (r • W.A) v x (intVec z' + intVec k) ^ 2) := by
      intro k
      filter_upwards [ae_shift hd1 hχ (hA'.smul hr0) hvs k] with x hx
      rw [hx.1]
    have hgood : ∀ᵐ x ∂𝓦.law, x ∉ bad →
        ∑ k ∈ Q, ENNReal.ofReal (resid χ₀ (r • W.A) v x (intVec z' + intVec k) ^ 2) ≤
          (pw K t C15 (δ / 2) * ENNReal.ofReal (r ^ 2 * F.U)) * H G15 (intVec z') x := by
      filter_upwards [heq] with x hx hxb
      have hg : OscGood β e E K t M₁ G15 C15 (δ / 2) χ₀ F W 𝓦.mass 0 x := by
        by_contra h
        exact hxb (Or.inr h)
      exact sum_resid_le hg h𝓐 hx hr hrM₁ hσdef hτ0 z'
        ((add_le_add hz' le_rfl).trans hfit)
    have h := point_average hEw hv
      (Φ := fun x y => ENNReal.ofReal (resid χ₀ (r • W.A) v x y ^ 2)) (intVec z') hΦm hcZ0
      hshift hdomR hNb (bad := bad) (ENNReal.mul_ne_top (pw_ne_top _ _) ENNReal.ofReal_ne_top)
      hgood (hHint G15 (le_add_of_nonneg_left hG14) _)
    refine h.trans ((add_le_add le_rfl hbadN).trans ?_)
    exact hsmall C15 (ENNReal.ofReal (r ^ 2 * F.U))
      (ENNReal.one_le_ofReal.2 (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr1) hFU))
      hC15 (le_add_of_nonneg_left hC14)
  have hB2 : ∀ y : Vec d, eLen y ≤ ρ → ∫⁻ x, ENNReal.ofReal (vecNormSq
        (W.A *ᵥ vecGrad (kernelMean χ₀ (r • W.A) (cellStep (v x))) y)) ∂𝓦.law ≤
      pw K t aI (δ / 2) * ENNReal.ofReal F.U * 𝓔 := by
    intro y hy
    have hΦm : Measurable fun x => ENNReal.ofReal (vecNormSq
        (W.A *ᵥ vecGrad (kernelMean χ₀ (r • W.A) (cellStep (v x))) y)) :=
      (measurable_gradSq hχ (hA'.smul hr0) W.A hv y).ennreal_ofReal
    have hshift : ∀ k : Fin d → ℤ, ∀ᵐ x ∂𝓦.law, ENNReal.ofReal (vecNormSq (W.A *ᵥ
          vecGrad (kernelMean χ₀ (r • W.A) (cellStep (v (shiftSample k x)))) y)) =
        ENNReal.ofReal (vecNormSq
          (W.A *ᵥ vecGrad (kernelMean χ₀ (r • W.A) (cellStep (v x))) (y + intVec k))) := by
      intro k
      filter_upwards [ae_shift hd1 hχ (hA'.smul hr0) hvs k] with x hx
      rw [hx.2.1]
    have hgood : ∀ᵐ x ∂𝓦.law, x ∉ bad → ∑ k ∈ Q, ENNReal.ofReal (vecNormSq
          (W.A *ᵥ vecGrad (kernelMean χ₀ (r • W.A) (cellStep (v x))) (y + intVec k))) ≤
        (pw K t C14 (δ / 2) * ENNReal.ofReal F.U) * H G14 y x := by
      filter_upwards [heq] with x hx hxb
      have hg : GradGood β e E K G14 t M₁ C14 (δ / 2) χ₀ 0 F W 𝓦.mass 0 x := by
        by_contra h
        exact hxb (Or.inl h)
      exact sum_grad_le hg h𝓐 hx hr hrM₁ hσdef hτ0 y ((add_le_add hy le_rfl).trans hfit)
    have h := point_average hEw hv
      (Φ := fun x y => ENNReal.ofReal (vecNormSq
        (W.A *ᵥ vecGrad (kernelMean χ₀ (r • W.A) (cellStep (v x))) y))) y hΦm hcZ0
      hshift hdomG hNb (bad := bad) (ENNReal.mul_ne_top (pw_ne_top _ _) ENNReal.ofReal_ne_top)
      hgood (hHint G14 (le_add_of_nonneg_right hG15) _)
    refine h.trans ((add_le_add le_rfl hbadN).trans ?_)
    exact hsmall C14 (ENNReal.ofReal F.U) (ENNReal.one_le_ofReal.2 hFU) hC14
      (le_add_of_nonneg_right hC15)
  -- the point `z`
  have hzρ : eLen (intVec z) ≤ ρ := by
    obtain ⟨u, hu, h⟩ := hz
    rw [zero_add] at h
    have hu1 : eLen u < 1 := by
      rw [eLen_lt_iff zero_le_one, one_pow]
      exact hu
    rw [h]
    exact (hreach u).trans (mul_le_of_le_one_right hρ0 hu1.le)
  have h0ρ : eLen (intVec (0 : Fin d → ℤ)) ≤ ρ := by
    have h : intVec (0 : Fin d → ℤ) = (0 : ℝ) • intVec z := by
      funext i
      simp [intVec]
    rw [h, eLen_smul, abs_zero, zero_mul]
    exact hρ0
  have h00 : intVec (0 : Fin d → ℤ) = (0 : Vec d) := by
    funext i
    simp [intVec]
  set BX : ℝ≥0∞ := pw K t (aI + 9) (δ / 2) * ENNReal.ofReal (r ^ 2 * F.U) * 𝓔 with hBX
  have hX : ∫⁻ x, ENNReal.ofReal ((areaVal v x z - areaVal v x 0) ^ 2) ∂𝓦.law ≤ BX := by
    have h1 := second_moment_le hEw hχ hA' hAT hr0 hv z hz
      (B1 := pw K t aI (δ / 2) * ENNReal.ofReal (r ^ 2 * F.U) * 𝓔)
      (B2 := pw K t aI (δ / 2) * ENNReal.ofReal F.U * 𝓔)
      (by rw [← h00]; exact hB1 0 h0ρ) (hB1 z hzρ) (fun q hq => hB2 _ (by
        rw [eLen_smul, abs_of_nonneg hq.1]
        exact (mul_le_of_le_one_left (eLen_nonneg _) hq.2).trans hzρ))
    refine h1.trans ?_
    have h2 : ENNReal.ofReal (r ^ 2) * (pw K t aI (δ / 2) * ENNReal.ofReal F.U * 𝓔) =
        pw K t aI (δ / 2) * ENNReal.ofReal (r ^ 2 * F.U) * 𝓔 := by
      rw [ENNReal.ofReal_mul (sq_nonneg r)]
      ring
    rw [h2, hBX]
    set Y : ℝ≥0∞ := pw K t aI (δ / 2) * ENNReal.ofReal (r ^ 2 * F.U) * 𝓔 with hY
    have h3 : pw K t (aI + 9) (δ / 2) * ENNReal.ofReal (r ^ 2 * F.U) * 𝓔 = pw K t 9 0 * Y := by
      rw [hY, ← mul_assoc, ← mul_assoc, pw_mul hK1 ht, zero_add, add_comm 9]
    have h4 : 3 * (Y + Y + Y) = 9 * Y := by ring
    rw [h3, h4]
    refine mul_le_mul_left ?_ _
    rw [← ENNReal.ofReal_ofNat 9]
    exact ofReal_le_pw hK1 (by norm_num)
  have hBXtop : BX ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (pw_ne_top _ _) ENNReal.ofReal_ne_top) h𝓔
  have hmean := mean_areaVal_sub hd1 hEw hv hvs z (ne_top_of_le_ne_top hBXtop hX)
  set X : Sample d S → ℝ := fun x => areaVal v x z - areaVal v x 0 with hXdef
  have hXm : Measurable X := (measurable_areaVal hv z).sub (measurable_areaVal hv 0)
  have hfirst : ∫⁻ x, ENNReal.ofReal ((X x - vecDot p (intVec z)) ^ 2) ∂𝓦.law ≤ BX :=
    (lintegral_sq_sub_le hXm (ne_top_of_le_ne_top hBXtop hX) hmean).trans hX
  have hBXle : BX ≤ bound := by
    rw [hbound, hBX, mul_comm (r ^ 2)]
    exact mul_le_mul_left (mul_le_mul_left (pw_mono hK1 ht (le_max_left _ _)
      (by linarith only [hδ])) _) _
  refine ⟨hfirst.trans hBXle, ?_⟩
  -- the mass norm on the faces
  have hY2 : lqNorm (3 / 2) (fun x => ENNReal.ofReal
      ((X x - vecDot p (intVec z)) ^ 2)) 𝓦.law ≤ pw K t (aD + 4) bD * BX := by
    have hJmem : ∀ z' : Fin d → ℤ, eLen (intVec z') ≤ ρ → z' ∈ latticeBox J (0 : Fin d → ℤ) := by
      intro z' hz'
      have h1 : ∀ i, |intVec z' i - (0 : Vec d) i| ≤ ρ := fun i => by
        rw [Pi.zero_apply, sub_zero]
        exact (abs_apply_le_eLen _ i).trans hz'
      have h2 : ρ + 1 ≤ (J : ℝ) := by
        have h3 : 1 ≤ √(d : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hd1)
        have h4 := mul_le_mul_of_nonneg_right h3 hρ0
        linarith only [hJge, h4, hρ0]
      have h5 := cellIndex_mem_latticeBox h1 h2
      have h6 : cellIndex (0 : Vec d) = 0 := by
        rw [← h00, cellIndex_intVec]
      rwa [cellIndex_intVec, h6] at h5
    have hXle : ∀ x, |X x| ≤ cZ * boxDiff (areaVal v x) J 0 := by
      intro x
      refine (abs_sub_le_boxDiff (areaVal v x) (hJmem 0 h0ρ) (hJmem z hzρ)).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (boxDiff_nonneg _ _ _)
      rw [hcZdef]
      exact le_mul_of_one_le_left (Nat.cast_nonneg _) (le_add_of_nonneg_right
        (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
    have hXa : Measurable fun x => ENNReal.ofReal |X x| :=
      (continuous_abs.measurable.comp hXm).ennreal_ofReal
    have h3 : lqNorm 3 (fun x => ENNReal.ofReal |X x|) 𝓦.law ≤ ENNReal.ofReal cZ * Nb := by
      refine (lqNorm_mono_ae (Filter.Eventually.of_forall fun x =>
        ENNReal.ofReal_le_ofReal (hXle x)) (by norm_num : (0 : ℝ) ≤ 3)).trans ?_
      simp only [ENNReal.ofReal_mul hcZ0]
      rw [lqNorm_const_mul (measurable_boxDiff hv J 0).ennreal_ofReal _
        (by norm_num : (0 : ℝ) < 3)]
      exact mul_le_mul_right (hNb 0) _
    have h4 : ENNReal.ofReal |vecDot p (intVec z)| ≤ ENNReal.ofReal cZ * Nb := by
      refine le_trans ?_ h3
      refine le_trans ?_ (lintegral_le_lqNorm hXa (by norm_num : (1 : ℝ) ≤ 3))
      rw [← hmean, ← Real.norm_eq_abs, ofReal_norm]
      refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
      exact lintegral_congr fun x => (ofReal_norm (X x)).symm.trans (by rw [Real.norm_eq_abs])
    have h5 : lqNorm 3 (fun x => ENNReal.ofReal |X x - vecDot p (intVec z)|) 𝓦.law ≤
        2 * (ENNReal.ofReal cZ * Nb) := by
      have h6 : ∀ x, ENNReal.ofReal |X x - vecDot p (intVec z)| ≤
          ENNReal.ofReal |X x| + ENNReal.ofReal |vecDot p (intVec z)| := by
        intro x
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (abs_sub _ _)
      refine (lqNorm_mono_ae (Filter.Eventually.of_forall h6)
        (by norm_num : (0 : ℝ) ≤ 3)).trans ?_
      refine (lqNorm_add_le hXa measurable_const (by norm_num : (1 : ℝ) ≤ 3)).trans ?_
      rw [lqNorm_const _ (by norm_num : (0 : ℝ) < 3), two_mul]
      exact add_le_add h3 h4
    have h7 := lqNorm_ofReal_sq 𝓦.law 1 zero_le_one
      (f := fun x => |X x - vecDot p (intVec z)|)
      (continuous_abs.measurable.comp (hXm.sub_const _)) (fun x => abs_nonneg _)
    simp only [one_mul, sq_abs, ENNReal.ofReal_one] at h7
    rw [h7]
    refine (pow_le_pow_left' h5 2).trans ?_
    rw [mul_pow]
    have h8 : (2 : ℝ≥0∞) ^ 2 ≤ pw K t 4 0 := by
      have h9 := ofReal_le_pw (t := t) hK1 (show (0 : ℝ) ≤ 4 by norm_num)
      rw [ENNReal.ofReal_ofNat] at h9
      refine le_trans (le_of_eq ?_) h9
      norm_num
    refine (mul_le_mul' h8 hND).trans ?_
    have h10 : pw K t 4 0 * (pw K t aD bD * 𝓔) = pw K t (aD + 4) bD * 𝓔 := by
      rw [← mul_assoc, pw_mul hK1 ht, zero_add, add_comm 4]
    rw [h10, hBX]
    refine mul_le_mul_right ?_ _
    refine le_mul_of_one_le_left' (one_le_mul_of_one_le_of_one_le
      (one_le_pw hK1 ht ?_ (by linarith only [hδ]))
      (ENNReal.one_le_ofReal.2 (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr1) hFU)))
    have h11 : (0 : ℝ) ≤ 2 * (aN : ℝ) ^ d := by positivity
    linarith only [haIdef, hC14, hC15, h11, haD]
  have hface := face_moment hd1 hEw hD hK ht hsc hc_A hc_M hosc hMO (J1 := J1)
    (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)) hv hf hvd hfs heq z p hen
    (aT := M) (bT := M) (aT' := aD + 4) (bT' := bD) (δ := δ) hM hM
    (add_nonneg haD (by norm_num)) hbD hδ hlqm hfirst hY2
  refine hface.trans ?_
  rw [← hawdef, ← hcfdef, ← hN2def, ← hC1def]
  have h1 : pw K t C1 (δ / 2) * (ENNReal.ofReal F.U * 𝓔) ≤
      pw K t C1 δ * ENNReal.ofReal (F.U * r ^ 2) * 𝓔 := by
    rw [← mul_assoc]
    refine mul_le_mul_left (mul_le_mul' (pw_mono hK1 ht le_rfl (by linarith only [hδ]))
      (ENNReal.ofReal_le_ofReal ?_)) _
    exact le_mul_of_one_le_right (zero_le_one.trans hFU) (one_le_pow₀ hr1)
  have h2 : pw K t (cf + aw + (aD + 4)) (δ / 2) * BX =
      pw K t C2 δ * ENNReal.ofReal (F.U * r ^ 2) * 𝓔 := by
    rw [hBX, ← mul_assoc, ← mul_assoc, pw_mul hK1 ht, ← hC2def, add_halves, mul_comm (r ^ 2)]
  rw [h2, hbound]
  refine (add_le_add h1 le_rfl).trans ?_
  have h3 : ∀ C' : ℝ, C' + 1 ≤ C → pw K t C' δ * ENNReal.ofReal (F.U * r ^ 2) * 𝓔 +
      pw K t C' δ * ENNReal.ofReal (F.U * r ^ 2) * 𝓔 ≤
      pw K t (C' + 1) δ * ENNReal.ofReal (F.U * r ^ 2) * 𝓔 := by
    intro C' _
    rw [← two_mul, ← mul_assoc, ← mul_assoc]
    refine mul_le_mul_left (mul_le_mul_left ?_ _) _
    have h4 : (2 : ℝ≥0∞) ≤ pw K t 1 0 := by
      unfold pw
      rw [Real.rpow_one, Real.rpow_zero, mul_one, ← ENNReal.ofReal_ofNat 2]
      exact ENNReal.ofReal_le_ofReal (by linarith only [hK1])
    refine (mul_le_mul_left h4 _).trans_eq ?_
    rw [pw_mul hK1 ht, zero_add, add_comm 1]
  have hC1C : max C1 C2 + 1 ≤ C := by
    have h4 : C1 + 1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have h5 : C2 + 1 ≤ C :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    rcases le_total C1 C2 with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  refine (add_le_add
    (mul_le_mul_left (mul_le_mul_left (pw_mono hK1 ht (le_max_left C1 C2) le_rfl) _) _)
    (mul_le_mul_left (mul_le_mul_left (pw_mono hK1 ht (le_max_right C1 C2) le_rfl) _) _)).trans
    ((h3 _ hC1C).trans ?_)
  exact mul_le_mul_left (mul_le_mul_left (pw_mono hK1 ht hC1C le_rfl) _) _

end HDHC
