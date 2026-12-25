module

public import HDHC.Proofs.Three.SlopeCorrection.Slopes

/-!
# The integrals of the pieces of the slope

Helpers for `SlopeCorrection.Stmt`: the integrals over `𝒰` of the squared derivatives of `A ∇` times
the top piece `χ∇w_0` and times a difference `(w_j - w_{j+1})∇χ`.
-/

public section

open MeasureTheory Matrix HDHC.CompactK2
open scoped ENNReal ContDiff

namespace HDHC.H11

variable {d : ℕ}

/-- The number of the squares of derivatives of one smoothed gradient. -/
@[expose] def cM (d h : ℕ) : ℕ := ∑ l ∈ Finset.range (h + 1), d ^ (2 * l)

/-- The constant of the integral of one piece of the slope. -/
@[expose] noncomputable def cI (d h : ℕ) (Cχ : ℝ) : ℝ :=
  ((h + 1 : ℕ) : ℝ) ^ 2 * Cχ ^ 2 * d ^ (2 * h) * 4 ^ h *
    (4 * (1 + d ^ (2 * h + 2) * (cM d h : ℝ)))

theorem cI_nonneg (d h : ℕ) (Cχ : ℝ) : 0 ≤ cI d h Cχ := by
  unfold cI
  positivity

theorem one_le_cM (d h : ℕ) : 1 ≤ cM d h := by
  have h1 := Finset.single_le_sum (f := fun l => d ^ (2 * l))
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.succ_pos h))
  rwa [mul_zero, pow_zero] at h1

theorem cM_le (d h : ℕ) (hd : 1 ≤ d) :
    (cM d h : ℝ) ≤ d ^ (2 * h) * (4 * (1 + d ^ (2 * h + 2) * (cM d h : ℝ))) := by
  have h2 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h3 : (1 : ℝ) ≤ d ^ (2 * h) := one_le_pow₀ h2
  have h4 : (1 : ℝ) ≤ d ^ (2 * h + 2) := one_le_pow₀ h2
  have h5 : (0 : ℝ) ≤ cM d h := Nat.cast_nonneg _
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) h3)
  nlinarith [mul_le_mul_of_nonneg_right h4 h5]

/-- The top piece `χ∇w_0`. -/
theorem lintegral_top (hd : 1 ≤ d) {χ : Vec d → ℝ} (hχ : ContDiff ℝ ∞ χ) {s : Vec d → ℝ}
    (hs : ContDiff ℝ ∞ s) (A L : Mat d) {h : ℕ} {Cχ : ℝ} (hC : ∀ k ≤ h, ∀ x, jet L χ k x ≤ Cχ)
    {𝒰 : Set (Vec d)} {X : ℝ≥0∞}
    (hsq : ∫⁻ y in 𝒰, ENNReal.ofReal (sqJets L h (fun y => A *ᵥ vecGrad s y) y) ≤
      (cM d h : ℝ≥0∞) * X) {c : ℝ} (hc : 1 ≤ c) :
    ∫⁻ y in 𝒰, ENNReal.ofReal (sqJets L h (fun y => A *ᵥ (χ y • vecGrad s y)) y) ≤
      ENNReal.ofReal (cI d h Cχ * c) * X := by
  have hc0 : 0 ≤ ((h + 1 : ℕ) : ℝ) ^ 2 * (Cχ * 2 ^ h) ^ 2 := by positivity
  refine (lintegral_mono fun y => (ENNReal.ofReal_le_ofReal
    (sqJets_top_le hχ hs A L y fun k hk => hC k hk y)).trans_eq
    (ENNReal.ofReal_mul hc0)).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' le_rfl hsq).trans ?_
  rw [← ENNReal.ofReal_natCast (cM d h), ← mul_assoc, ← ENNReal.ofReal_mul hc0]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  have e1 : (Cχ * 2 ^ h) ^ 2 = Cχ ^ 2 * 4 ^ h := by
    rw [mul_pow, ← pow_mul, mul_comm h 2, pow_mul]
    norm_num
  calc ((h + 1 : ℕ) : ℝ) ^ 2 * (Cχ * 2 ^ h) ^ 2 * (cM d h : ℝ)
      = ((h + 1 : ℕ) : ℝ) ^ 2 * Cχ ^ 2 * 4 ^ h * (cM d h : ℝ) := by
        rw [e1]
        ring
    _ ≤ ((h + 1 : ℕ) : ℝ) ^ 2 * Cχ ^ 2 * 4 ^ h *
          (d ^ (2 * h) * (4 * (1 + d ^ (2 * h + 2) * (cM d h : ℝ)))) :=
        mul_le_mul_of_nonneg_left (cM_le d h hd) (by positivity)
    _ = cI d h Cχ := by
        rw [cI]
        ring
    _ ≤ cI d h Cχ * c := le_mul_of_one_le_right (cI_nonneg _ _ _) hc

/-- The arithmetic of the constants of one difference. -/
theorem diff_coef_le (hd : 1 ≤ d) (h : ℕ) {Cχ Λ u r1 r2 r0 : ℝ} (hΛ : 1 ≤ Λ) (hu : 1 ≤ u)
    (hr0 : 0 < r0) (hstep : r1 ^ 2 ≤ Λ ^ 2 * u * r2 ^ 2) :
    ((h + 1 : ℕ) : ℝ) ^ 2 * (r0⁻¹ * Cχ * (Λ * d) ^ h * 2 ^ h) ^ 2 *
        (2 * r1 ^ 2 + 2 * r2 ^ 2 +
          (2 * d ^ 2 * ((Λ * d) ^ (2 * h) * r1 ^ 2) * cM d h +
            2 * d ^ 2 * r2 ^ 2 * cM d h)) ≤
      cI d h Cχ * Λ ^ (4 * h + 2) * u * (r2 / r0) ^ 2 := by
  have h2 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set P : ℝ := (d : ℝ) ^ (2 * h) with hP
  have hP1 : 1 ≤ P := one_le_pow₀ h2
  set Q : ℝ := Λ ^ (2 * h) with hQ
  have hQ1 : 1 ≤ Q := one_le_pow₀ hΛ
  set M : ℝ := (cM d h : ℝ) with hM
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  have hΛ2 : 1 ≤ Λ ^ 2 := one_le_pow₀ hΛ
  set W : ℝ := Q * Λ ^ 2 * u * r2 ^ 2 with hW
  have hW0 : 0 ≤ W := by
    have := le_trans zero_le_one hu
    have := le_trans zero_le_one hQ1
    positivity
  have e0 : (Λ * d) ^ (2 * h) = Q * P := by rw [mul_pow, hQ, hP]
  have a1 : r1 ^ 2 ≤ W := by
    refine hstep.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    refine mul_le_mul_of_nonneg_right ?_ (le_trans zero_le_one hu)
    exact le_mul_of_one_le_left (sq_nonneg _) hQ1
  have a2 : r2 ^ 2 ≤ W := le_mul_of_one_le_left (sq_nonneg _)
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hQ1 hΛ2) hu)
  have a3 : 2 * d ^ 2 * ((Λ * d) ^ (2 * h) * r1 ^ 2) * M ≤ 2 * d ^ 2 * P * M * W := by
    have e : 2 * (d : ℝ) ^ 2 * ((Λ * d) ^ (2 * h) * r1 ^ 2) * M =
        2 * d ^ 2 * P * M * (Q * r1 ^ 2) := by
      rw [e0]
      ring
    have h3 : Q * r1 ^ 2 ≤ Q * (Λ ^ 2 * u * r2 ^ 2) :=
      mul_le_mul_of_nonneg_left hstep (le_trans zero_le_one hQ1)
    rw [e]
    refine mul_le_mul_of_nonneg_left (h3.trans_eq ?_) (by positivity)
    rw [hW]
    ring
  have a4 : 2 * (d : ℝ) ^ 2 * r2 ^ 2 * M ≤ 2 * d ^ 2 * P * M * W := by
    have e : 2 * (d : ℝ) ^ 2 * P * M * W = 2 * d ^ 2 * M * (P * W) := by ring
    have e' : 2 * (d : ℝ) ^ 2 * r2 ^ 2 * M = 2 * d ^ 2 * M * r2 ^ 2 := by ring
    rw [e, e']
    exact mul_le_mul_of_nonneg_left (a2.trans (le_mul_of_one_le_left hW0 hP1)) (by positivity)
  have hinner : 2 * r1 ^ 2 + 2 * r2 ^ 2 +
      (2 * d ^ 2 * ((Λ * d) ^ (2 * h) * r1 ^ 2) * M + 2 * d ^ 2 * r2 ^ 2 * M) ≤
      4 * (1 + d ^ 2 * P * M) * W := by
    linarith
  have eA : (r0⁻¹ * Cχ * (Λ * d) ^ h * 2 ^ h) ^ 2 = Cχ ^ 2 * P * Q * 4 ^ h / r0 ^ 2 := by
    have e1 : ((Λ * d) ^ h) ^ 2 = Q * P := by rw [← pow_mul, mul_comm h 2, e0]
    have e2 : ((2 : ℝ) ^ h) ^ 2 = 4 ^ h := by
      rw [← pow_mul, mul_comm h 2, pow_mul]
      norm_num
    rw [mul_pow, mul_pow, mul_pow, e1, e2, inv_pow]
    ring
  have eI : cI d h Cχ * Λ ^ (4 * h + 2) * u * (r2 / r0) ^ 2 =
      (((h + 1 : ℕ) : ℝ) ^ 2 * (Cχ ^ 2 * P * Q * 4 ^ h / r0 ^ 2)) *
        (4 * (1 + d ^ 2 * P * M) * W) := by
    have e1 : Λ ^ (4 * h + 2) = Q * Q * Λ ^ 2 := by
      rw [hQ, ← pow_add, ← pow_add]
      congr 1
      ring
    have e2 : (d : ℝ) ^ (2 * h + 2) = d ^ 2 * P := by rw [hP, pow_add, mul_comm]
    rw [cI, ← hM, ← hP, e1, e2, hW]
    ring
  rw [eA, eI]
  refine mul_le_mul_of_nonneg_left hinner ?_
  have := le_trans zero_le_one hQ1
  positivity

/-- A difference `(w_j - w_{j+1}) V`, where `V = A∇χ`. -/
theorem lintegral_diff (hd : 1 ≤ d) {s₁ s₂ : Vec d → ℝ} (h₁ : ContDiff ℝ ∞ s₁)
    (h₂ : ContDiff ℝ ∞ s₂) {A₁ A₂ : Mat d} (hA₁ : A₁ᵀ = A₁) (hA₂ : A₂ᵀ = A₂) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hdet : (r₁ • A₁).det ≠ 0) {Λ u r₀ Cχ : ℝ} (hΛ : 1 ≤ Λ)
    (hu : 1 ≤ u) (hr₀ : 0 < r₀)
    (hstep : ∀ u : Vec d, eLen ((r₁ • A₁)⁻¹ *ᵥ ((r₂ • A₂) *ᵥ u)) ≤ Λ * eLen u)
    (hrat : r₁ ^ 2 ≤ Λ ^ 2 * u * r₂ ^ 2) {h : ℕ} {V : Vec d → Vec d} (hV : ContDiff ℝ ∞ V)
    (hVj : ∀ l ≤ h, ∀ y, jet (r₂ • A₂) V l y ≤ r₀⁻¹ * Cχ * (Λ * d) ^ h)
    {b : Vec d → ℝ} (hb : Measurable b) {𝒰 : Set (Vec d)} {U : ℝ} {B : ℝ≥0∞}
    (hosc₁ : ∫⁻ y in 𝒰, ENNReal.ofReal ((b y - s₁ y) ^ 2) ≤ ENNReal.ofReal (r₁ ^ 2 * U) * B)
    (hosc₂ : ∫⁻ y in 𝒰, ENNReal.ofReal ((b y - s₂ y) ^ 2) ≤ ENNReal.ofReal (r₂ ^ 2 * U) * B)
    (hsq₁ : ∫⁻ y in 𝒰,
        ENNReal.ofReal (sqJets (r₁ • A₁) h (fun y => A₁ *ᵥ vecGrad s₁ y) y) ≤
      (cM d h : ℝ≥0∞) * (ENNReal.ofReal U * B))
    (hsq₂ : ∫⁻ y in 𝒰,
        ENNReal.ofReal (sqJets (r₂ • A₂) h (fun y => A₂ *ᵥ vecGrad s₂ y) y) ≤
      (cM d h : ℝ≥0∞) * (ENNReal.ofReal U * B)) :
    ∫⁻ y in 𝒰, ENNReal.ofReal (sqJets (r₂ • A₂) h (fun y => (s₁ y - s₂ y) • V y) y) ≤
      ENNReal.ofReal (cI d h Cχ * Λ ^ (4 * h + 2) * u * (r₂ / r₀) ^ 2) *
        (ENNReal.ofReal U * B) := by
  have hΛd : 1 ≤ Λ * d := one_le_mul_of_one_le_of_one_le hΛ (by exact_mod_cast hd)
  have hΛd0 : 0 ≤ Λ * d := le_trans zero_le_one hΛd
  set Bv : ℝ := r₀⁻¹ * Cχ * (Λ * d) ^ h with hBv
  set S1 : Vec d → ℝ := fun y => sqJets (r₁ • A₁) h (fun y => A₁ *ᵥ vecGrad s₁ y) y with hS1
  set S2 : Vec d → ℝ := fun y => sqJets (r₂ • A₂) h (fun y => A₂ *ᵥ vecGrad s₂ y) y with hS2
  set cA : ℝ := ((h + 1 : ℕ) : ℝ) ^ 2 * (Bv * 2 ^ h) ^ 2 with hcA
  set c3 : ℝ := 2 * d ^ 2 * ((Λ * d) ^ (2 * h) * r₁ ^ 2) with hc3
  set c4 : ℝ := 2 * d ^ 2 * r₂ ^ 2 with hc4
  have hcA0 : 0 ≤ cA := by positivity
  have hc30 : 0 ≤ c3 := by positivity
  have hc40 : 0 ≤ c4 := by positivity
  have hpt : ∀ y, sqJets (r₂ • A₂) h (fun y => (s₁ y - s₂ y) • V y) y ≤
      cA * (2 * (b y - s₁ y) ^ 2 + 2 * (b y - s₂ y) ^ 2 + (c3 * S1 y + c4 * S2 y)) := by
    intro y
    have e1 := sqJets_le_of_jets (h := h) (L := r₂ • A₂) (x := y)
      (G := fun y => (s₁ y - s₂ y) • V y) (B := Bv * 2 ^ h)
      (q := fun l => jet (r₂ • A₂) (fun y => s₁ y - s₂ y) l y)
      fun k hk => jet_smul_le_of_bound' (h₁.sub h₂) hV _ hk y fun l hl => hVj l hl y
    refine e1.trans (mul_le_mul_of_nonneg_left ?_ hcA0)
    have e2 := sum_sq_jet_diff_le hd h₁ h₂ hA₁ hA₂ hr₁ hr₂ hdet hΛ hstep h y (b y)
    refine e2.trans (add_le_add le_rfl (le_of_eq ?_))
    rw [hc3, hc4, hS1, hS2]
    ring
  have m1 : Measurable fun y => ENNReal.ofReal ((b y - s₁ y) ^ 2) :=
    ENNReal.measurable_ofReal.comp ((hb.sub h₁.continuous.measurable).pow_const 2)
  have m2 : Measurable fun y => ENNReal.ofReal ((b y - s₂ y) ^ 2) :=
    ENNReal.measurable_ofReal.comp ((hb.sub h₂.continuous.measurable).pow_const 2)
  have m3 : Measurable fun y => ENNReal.ofReal (S1 y) := by
    refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
    exact continuous_finsetSum _ fun l _ => (continuous_jet ((mclm A₁).contDiff.comp
      (TrialLoad.contDiff_vecGrad_of_smooth h₁)) _ l).pow 2
  have hpt' : ∀ y, ENNReal.ofReal (sqJets (r₂ • A₂) h (fun y => (s₁ y - s₂ y) • V y) y) ≤
      ENNReal.ofReal cA *
        (2 * ENNReal.ofReal ((b y - s₁ y) ^ 2) + 2 * ENNReal.ofReal ((b y - s₂ y) ^ 2) +
          (ENNReal.ofReal c3 * ENNReal.ofReal (S1 y) +
            ENNReal.ofReal c4 * ENNReal.ofReal (S2 y))) := by
    intro y
    have s1 : 0 ≤ S1 y := sqJets_nonneg _ _ _ _
    have s2 : 0 ≤ S2 y := sqJets_nonneg _ _ _ _
    refine (ENNReal.ofReal_le_ofReal (hpt y)).trans_eq ?_
    have two : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
    rw [two, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_mul hc30, ← ENNReal.ofReal_mul hc40,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (mul_nonneg hc30 s1) (mul_nonneg hc40 s2),
      ← ENNReal.ofReal_add (by positivity) (add_nonneg (mul_nonneg hc30 s1)
        (mul_nonneg hc40 s2)), ← ENNReal.ofReal_mul hcA0]
  refine (lintegral_mono hpt').trans ?_
  have split : ∫⁻ y in 𝒰,
      (2 * ENNReal.ofReal ((b y - s₁ y) ^ 2) + 2 * ENNReal.ofReal ((b y - s₂ y) ^ 2) +
        (ENNReal.ofReal c3 * ENNReal.ofReal (S1 y) +
          ENNReal.ofReal c4 * ENNReal.ofReal (S2 y))) =
      2 * (∫⁻ y in 𝒰, ENNReal.ofReal ((b y - s₁ y) ^ 2)) +
        2 * (∫⁻ y in 𝒰, ENNReal.ofReal ((b y - s₂ y) ^ 2)) +
      (ENNReal.ofReal c3 * (∫⁻ y in 𝒰, ENNReal.ofReal (S1 y)) +
        ENNReal.ofReal c4 * (∫⁻ y in 𝒰, ENNReal.ofReal (S2 y))) := by
    rw [lintegral_add_left (show Measurable fun y =>
        2 * ENNReal.ofReal ((b y - s₁ y) ^ 2) + 2 * ENNReal.ofReal ((b y - s₂ y) ^ 2) from
        (m1.const_mul 2).add (m2.const_mul 2)),
      lintegral_add_left (show Measurable fun y => 2 * ENNReal.ofReal ((b y - s₁ y) ^ 2) from
        m1.const_mul 2),
      lintegral_const_mul _ m1, lintegral_const_mul _ m2,
      lintegral_add_left (show Measurable fun y => ENNReal.ofReal c3 * ENNReal.ofReal (S1 y) from
        m3.const_mul _),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, split]
  refine (mul_le_mul' le_rfl (add_le_add (add_le_add (mul_le_mul' le_rfl hosc₁)
    (mul_le_mul' le_rfl hosc₂)) (add_le_add (mul_le_mul' le_rfl hsq₁)
    (mul_le_mul' le_rfl hsq₂)))).trans ?_
  have hM0 : (0 : ℝ) ≤ cM d h := Nat.cast_nonneg _
  have e : ENNReal.ofReal cA *
      (2 * (ENNReal.ofReal (r₁ ^ 2 * U) * B) + 2 * (ENNReal.ofReal (r₂ ^ 2 * U) * B) +
        (ENNReal.ofReal c3 * ((cM d h : ℝ≥0∞) * (ENNReal.ofReal U * B)) +
          ENNReal.ofReal c4 * ((cM d h : ℝ≥0∞) * (ENNReal.ofReal U * B)))) =
      ENNReal.ofReal (cA * (2 * r₁ ^ 2 + 2 * r₂ ^ 2 + (c3 * cM d h + c4 * cM d h))) *
        (ENNReal.ofReal U * B) := by
    have two : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
    rw [ENNReal.ofReal_mul hcA0, ENNReal.ofReal_add (by positivity)
        (add_nonneg (mul_nonneg hc30 hM0) (mul_nonneg hc40 hM0)),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (mul_nonneg hc30 hM0) (mul_nonneg hc40 hM0),
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_mul hc30, ENNReal.ofReal_mul hc40, ← two, ENNReal.ofReal_natCast,
      ENNReal.ofReal_mul (sq_nonneg r₁), ENNReal.ofReal_mul (sq_nonneg r₂)]
    ring
  rw [e]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  rw [hcA, hBv, hc3, hc4]
  exact diff_coef_le hd h hΛ hu hr₀ hrat

end HDHC.H11
