module

public import HDHC.Proofs.Compact.SmoothedOscillation.Bounds

/-!
# The bound of the oscillation on the good event

Helper for `SmoothedOscillation.Stmt`: at a sample outside the exceptional events, the bound of `b -
P_{r A_W} b` by the loaded energy.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.CompactK10

open CompactK2 MeanPotential

variable {d n : ℕ} {S : Type} [MeasurableSpace S]

/-- The bound of C15 at one sample. -/
def OscGood (β e E K t M G C δ : ℝ) (χ₀ : Vec d → ℝ) (F W : Level d n S)
    (m : Sample d S → Contact d n → ℝ) (y₀ : Vec d) (x : Sample d S) : Prop :=
  ∀ 𝓐 ∈ ({fun x => F.field x, fun x z => (F.field x z)ᵀ} :
      Set (Sample d S → (Fin d → ℤ) → CellMap d n)),
    ∀ (r : ℝ) (𝒰 : Set (Vec d)) (v f : Contact d n → ℝ)
      (l k₁ : (Fin d → ℤ) → Terminal d n → ℝ),
      W.radius β e E K ≤ r → r ≤ (2 * K * t) ^ M → IsOpen 𝒰 →
      𝒰 ⊆ ellipsoid y₀ ((2 * K * t) ^ M • 1) →
      let 𝒰' := enlarge 𝒰 (((2 * K) ^ G * r) • W.A)
      let g : Vec d → ℝ≥0∞ := fun y =>
        ENNReal.ofReal ((cellStep v y - kernelMean χ₀ (r • W.A) (cellStep v) y) ^ 2)
      (SolvesLoaded F.U (𝓐 x) (m x) v f l k₁ 𝒰' →
        let bound := lossFactor K t C δ * ENNReal.ofReal (r ^ 2 * F.U) *
          loadedEnergy F.U t (𝓐 x) (m x) v f l k₁ 𝒰'
        ∫⁻ y in 𝒰, g y ≤ bound ∧
          ∑' z : {z : Fin d → ℤ | intVec z ∈ 𝒰}, g (intVec z) ≤ bound) ∧
      (W.U = 1 → r = W.radius β e E K →
        let bound := lossFactor K t C δ * ENNReal.ofReal F.U *
          loadedEnergy F.U t (𝓐 x) (m x) v 0 0 0 𝒰'
        ∫⁻ y in 𝒰, g y ≤ bound ∧
          ∑' z : {z : Fin d → ℤ | intVec z ∈ 𝒰}, g (intVec z) ≤ bound)

/-- `b - P_L b` for a length `L` of level one, on the good event of `GoodPatches`. -/
theorem level_one_sample (hd : 1 ≤ d) {χ₀ : Vec d → ℝ} (hχ : IsBump χ₀) {c₁ c_A : ℝ}
    (hc_A : 1 ≤ c_A)
    (hosc : ∀ (n : ℕ) (U κ₀ : ℝ) (A : (Fin d → ℤ) → CellMap d n) (H : (Fin d → ℤ) → ℝ),
      IsNetworkField U c₁ κ₀ A H →
      ∀ (lo hi : Fin d → ℤ) (B : Finset (Fin d → ℤ)), (∀ i, hi i - lo i ≤ (1 : ℕ)) →
        B.Nonempty → B ⊆ Finset.Icc lo hi → ∀ h : ℝ, (∀ z ∈ Finset.Icc lo hi, H z ≤ h) →
        ∀ (v : Contact d n → ℝ) (b : ℝ),
          (b = boxMean B v ∨ ∃ z ∈ Finset.Icc lo hi, b = areaMean (cellVolt v z)) →
          ∑ z ∈ Finset.Icc lo hi, areaNormSq (fun a => cellVolt v z a - b) ≤
            c_A * h ^ c_A * U * ∑ z ∈ Finset.Icc lo hi, cellE A z v)
    {β e E K t M G C_G Q δ U κ₁ r : ℝ} (hK : 1 < K) (ht : 1 ≤ t) (hQ : 0 ≤ Q)
    (hG : Q + 5 * √d ≤ G) {W : Level d n S} {V : CellEnv d S} {x : Sample d S}
    {A : (Fin d → ℤ) → CellMap d n}
    (hA : IsNetworkField U c₁ κ₁ A (fun z => V.weight (x z))) {y₀ : Vec d}
    (hgW : ¬ ∃ k, (patch (W.L β e E K) k ∩
        ellipsoid y₀ ((2 * K * t) ^ (M + 1) • 1)).Nonempty ∧
      (lossFactor K t C_G (δ / 2) < (1 : ℝ≥0∞) ∨
        ∃ z' ∈ patchCells (W.L β e E K) ((2 * K) ^ (Q + 5 * √d + 3)) k,
        ∃ z ∈ latticeBox 0 z', lossFactor K t C_G (δ / 2) <
          ENNReal.ofReal (V.weight (x z)) ^ c_A))
    (hS0 : 0 < W.radius β e E K) (hWA : W.A.PosDef)
    (hrad : ∀ r, W.radius β e E K ≤ r → HasRadiusGE (r • W.A) 1)
    (hr : W.radius β e E K ≤ r) {𝒰 : Set (Vec d)}
    (h𝒰 : 𝒰 ⊆ ellipsoid y₀ ((2 * K * t) ^ M • 1)) (v : Contact d n → ℝ)
    {Lm : Mat d} (hLm : Lm.PosDef) (hLR : ∀ u : Vec d, eLen (Lm *ᵥ u) ≤ (2 * K) ^ Q * eLen u)
    {E2 : ℝ≥0∞} (hE2 : ∑' z : cellsMeeting (enlarge 𝒰 (((2 * K) ^ G * r) • W.A)),
      ENNReal.ofReal (cellE A z v) ≤ E2) :
    BothBounds 𝒰 (fun y => cellStep v y - kernelMean χ₀ Lm (cellStep v) y)
      (ENNReal.ofReal ((2 * K) ^ (((d : ℝ) + 2) * Q + C_G +
        9 * d ^ 2 * c_A * (7 * √d) ^ d * ballVol d) * t ^ (δ / 2) * U) * E2) := by
  have hK1 : 1 ≤ K := hK.le
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  have hc_A0 : 0 < c_A := lt_of_lt_of_le one_pos hc_A
  have hsd : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  have hU0 : 0 ≤ U := zero_le_one.trans hA.one_le_U
  set Λ := (2 * K) ^ Q with hΛ
  have hΛ1 : 1 ≤ Λ := Real.one_le_rpow h2K hQ
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ1
  have hr0 : 0 < r := hS0.trans_le hr
  set Q₀ : ℝ := 9 * d ^ 2 * c_A * (7 * √d) ^ d * ballVol d with hQ₀
  have hQ₀0 : 0 ≤ Q₀ := by
    have := ballVol_nonneg d
    positivity
  set mb : ℕ := ⌈Λ⌉₊ + 1 with hmb
  set Γ : ℝ := √d * (mb + 2) with hΓ
  have hmbR : (mb : ℝ) ≤ 3 * Λ := by
    have h1 := Nat.ceil_lt_add_one (zero_le_one.trans hΛ1)
    rw [hmb]
    push_cast
    linarith
  have hΓb : Γ ≤ (2 * K) ^ (Q + 5 * √d) := by
    have h1 : Γ ≤ 5 * √d * Λ := by
      have h2 : (mb : ℝ) + 2 ≤ 5 * Λ := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2 hsd
      rw [hΓ]
      linear_combination h3
    rw [Real.rpow_add h2K0, mul_comm ((2 * K) ^ Q)]
    exact h1.trans (mul_le_mul_of_nonneg_right
      (le_two_mul_rpow hK1 (by positivity)) hΛ0.le)
  have hHbase : 0 ≤ (2 * K) ^ C_G * t ^ (δ / 2) :=
    mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg ht0.le _)
  set hH : ℝ := ((2 * K) ^ C_G * t ^ (δ / 2)) ^ c_A⁻¹ with hhH
  have hH0 : 0 ≤ hH := Real.rpow_nonneg hHbase _
  have hHpow : hH ^ c_A = (2 * K) ^ C_G * t ^ (δ / 2) := by
    rw [hhH, ← Real.rpow_mul hHbase, inv_mul_cancel₀ hc_A0.ne', Real.rpow_one]
  have hLdet : (W.L β e E K).det ≠ 0 := (hWA.smul hS0).det_pos.ne'
  have hL1 : HasRadiusGE (W.L β e E K) 1 :=
    hrad _ le_rfl
  have hGGb : √d * (mb + 1) + 1 < (2 * K) ^ (Q + 5 * √d + 3) := by
    have h1 : √d * (mb + 1) ≤ Γ := by
      rw [hΓ]
      exact mul_le_mul_of_nonneg_left (by linarith) hsd
    have h17 : (2 * K) ^ (Q + 5 * √d + 3) = (2 * K) ^ (Q + 5 * √d) * (2 * K) ^ 3 := by
      rw [← Real.rpow_natCast (2 * K) 3, ← Real.rpow_add h2K0]
      norm_num
    have h18 : (8 : ℝ) ≤ (2 * K) ^ 3 :=
      le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two (by linarith : 2 ≤ 2 * K) 3)
    have h19 : 1 ≤ (2 * K) ^ (Q + 5 * √d) := Real.one_le_rpow h2K (by positivity)
    have h20 := mul_le_mul_of_nonneg_left h18 (zero_le_one.trans h19)
    linarith
  have hweight : ∀ y ∈ 𝒰, ∀ u ∈ latticeBox mb (cellIndex y), V.weight (x u) ≤ hH :=
    weight_le_of_good hd hLdet hL1 hK ht hc_A0 hgW hA.one_le_H hGGb h𝒰
  -- the cells near `𝒰` are in the region
  have hO : ∀ y ∈ 𝒰, ∀ u : Fin d → ℤ,
      u ∈ cellsMeeting (ellipsoid y (Γ • (1 : Mat d))) →
          u ∈ cellsMeeting (enlarge 𝒰 (((2 * K) ^ G * r) • W.A)) := by
    have h1 : Γ ≤ (2 * K) ^ G :=
      hΓb.trans (Real.rpow_le_rpow_of_exponent_le h2K hG)
    have hΓ0 : 0 < Γ := by
      have : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
      positivity
    exact fun y hy u hu => cellsMeeting_near_subset hWA hr0
      (hrad r hr) hΓ0 h1
      (Real.rpow_pos_of_pos h2K0 _) hy u hu
  have h1 := levelOne_bounds hd hχ hc_A hosc hA hH0 hLm hLR hΛ1
    (v := v) (𝒰 := 𝒰) (O := cellsMeeting (enlarge 𝒰 (((2 * K) ^ G * r) • W.A))) hweight hO
  have h2 : ENNReal.ofReal (9 * d ^ 2 * c_A * (7 * √d) ^ d * ballVol d * Λ ^ (d + 2) *
        hH ^ c_A * U) *
      ∑' z : cellsMeeting (enlarge 𝒰 (((2 * K) ^ G * r) • W.A)),
        ENNReal.ofReal (cellE A z v) ≤
      ENNReal.ofReal ((2 * K) ^ (((d : ℝ) + 2) * Q + C_G + Q₀) * t ^ (δ / 2) * U) * E2 := by
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) hE2
    rw [hHpow, ← hQ₀]
    exact levelOne_const (d := d) hK1 ht0.le hU0 hQ₀0
  exact ⟨h1.1.trans h2, h1.2.trans h2⟩

omit [MeasurableSpace S] in
/-- One comparison `(I - P_{L'}) P_L b`, on the good event of C14 at the level of `L`. -/
theorem step_sample {χ₀ : Vec d → ℝ} (hχ : IsBump χ₀) {β e K t M M₁₄ Q G Cm δ r : ℝ}
    (hK : 1 < K) (ht : 1 ≤ t) (hQ : 0 ≤ Q) (hM14 : M + 3 * Q + 2 ≤ M₁₄) (hδ : 0 ≤ δ)
    {F W : Level d n S} {m : Sample d S → Contact d n → ℝ} {y₀ : Vec d} {x : Sample d S}
    (hF : 0 ≤ F.U) (hWA : W.A.PosDef)
    (hreach : ∀ u : Vec d, eLen (W.A *ᵥ u) ≤ (2 * K) ^ Q * √t * eLen u)
    (hr0 : 0 < r) (hrM : r ≤ (2 * K * t) ^ M) {𝒰 : Set (Vec d)} (h𝒰 : IsOpen 𝒰)
    (h𝒰y : 𝒰 ⊆ ellipsoid y₀ ((2 * K * t) ^ M • 1)) {𝓐}
    (h𝓐 : 𝓐 ∈ ({fun x => F.field x, fun x z => (F.field x z)ᵀ} :
      Set (Sample d S → (Fin d → ℤ) → CellMap d n)))
    {v f : Contact d n → ℝ} {l k₁ : (Fin d → ℤ) → Terminal d n → ℝ}
    (hsol : SolvesLoaded F.U (𝓐 x) (m x) v f l k₁ (enlarge 𝒰 (((2 * K) ^ G * r) • W.A)))
    (Z : Level d n S) (E2 Gx C14 ρi ρ' : ℝ) (A' : Mat d)
    (hg14 : GradGood β e E2 K Gx t M₁₄ C14 (δ / 2) χ₀ 0 F Z m y₀ x) (hC14 : C14 ≤ Cm - 4 * Q)
    (hGx0 : 0 ≤ Gx) (hGx : Gx + 2 * Q + 2 ≤ G) (hZA : Z.A.PosDef)
    (hZW : ∀ u : Vec d, eLen (W.A⁻¹ *ᵥ (Z.A *ᵥ u)) ≤ (2 * K) ^ Q * eLen u)
    (hρi0 : 0 < ρi) (hρi1 : Z.radius β e E2 K ≤ ρi) (hρi2 : ρi ≤ (2 * K) ^ Q * r)
    (hρ'0 : 0 < ρ') (hρ'2 : ρ' ≤ (2 * K) ^ Q * r) (hA' : A'.PosDef)
    (hA'W : ∀ u : Vec d, eLen (W.A⁻¹ *ᵥ (A' *ᵥ u)) ≤ (2 * K) ^ Q * eLen u)
    (hA'Z : ∀ u : Vec d, eLen (Z.A⁻¹ *ᵥ (A' *ᵥ u)) ≤ (2 * K) ^ Q * t ^ (δ / 4) * eLen u) :
    BothBounds 𝒰 (fun y => kernelMean χ₀ (ρi • Z.A) (cellStep v) y -
        kernelMean χ₀ (ρ' • A') (kernelMean χ₀ (ρi • Z.A) (cellStep v)) y)
      (ENNReal.ofReal ((2 * K) ^ Cm * t ^ δ * (r ^ 2 * F.U)) *
        loadedEnergy F.U t (𝓐 x) (m x) v f l k₁ (enlarge 𝒰 (((2 * K) ^ G * r) • W.A))) := by
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  set Λ := (2 * K) ^ Q with hΛ
  have hΛ1 : 1 ≤ Λ := Real.one_le_rpow h2K hQ
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ1
  set τ : ℝ := t ^ (δ / 4) with hτ
  have hτ1 : 1 ≤ τ := Real.one_le_rpow ht (by positivity)
  set H₁ := loadedEnergy F.U t (𝓐 x) (m x) v f l k₁ (enlarge 𝒰 (((2 * K) ^ G * r) • W.A))
    with hH₁
  have hχs : HasCompactSupport χ₀ := hasCompactSupport_bump hχ
  have hPs : ∀ Lm : Mat d, Lm.PosDef → ContDiff ℝ ∞ (kernelMean χ₀ Lm (cellStep v)) :=
    fun Lm hLm => CompactK10.contDiff_kernelMean hχ.contDiff hχs hLm.det_pos.ne'
      (locallyIntegrable_cellStep v)
  have hsh14 := shift_bound (M := M) (Q := Q) (W := W) (ρ := ρi) (ρ' := ρ') (A' := A')
    (Gt := G) hg14 h𝓐 hK ht hQ hreach hWA hZW hr0 hrM hρi0 hρi1 hρi2 hρ'0 hρ'2 hA'W
    hM14 hGx hGx0 h𝒰 h𝒰y hsol
  have hlam : 0 ≤ Λ * τ * (Λ * r) := by
    have := zero_le_one.trans hτ1
    positivity
  have haL : ∀ q : Vec d, vecNormSq q < 1 →
      √(vecNormSq (Z.A⁻¹ *ᵥ ((ρ' • A') *ᵥ q))) ≤ Λ * τ * (Λ * r) := by
    intro q hq
    have hq1 : eLen q < 1 := by rw [eLen_lt_iff zero_le_one, one_pow]; exact hq
    rw [vecNormSq_eq_eLen_sq, Real.sqrt_sq (eLen_nonneg _), smul_mulVec, mulVec_smul,
      eLen_smul, abs_of_pos hρ'0, mul_comm (Λ * τ)]
    have h1 : eLen (Z.A⁻¹ *ᵥ (A' *ᵥ q)) ≤ Λ * τ := by
      refine (hA'Z q).trans (mul_le_of_le_one_right ?_ hq1.le)
      exact mul_nonneg hΛ0.le (zero_le_one.trans hτ1)
    exact mul_le_mul hρ'2 h1 (eLen_nonneg _) (by positivity)
  have h1 := smoothing_le hχ (hA'.smul hρ'0) (hPs _ (hZA.smul hρi0))
    (show Z.Aᵀ = Z.A from psdSqrt_transpose _) hZA.det_pos.ne' hlam haL 𝒰 hsh14
  have h2 : ENNReal.ofReal ((Λ * τ * (Λ * r)) ^ 2) *
      (lossFactor K t C14 (δ / 2) * ENNReal.ofReal F.U * H₁) ≤
      ENNReal.ofReal ((2 * K) ^ Cm * t ^ δ * (r ^ 2 * F.U)) * H₁ := by
    rw [← mul_assoc]
    refine mul_le_mul_left ?_ _
    rw [lossFactor, ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h2K0.le _)
      (Real.rpow_nonneg ht0.le _)), ← ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (step_const hK.le ht hF hC14)
  exact ⟨h1.1.trans h2, h1.2.trans h2⟩

/-- The bound of C15 at a sample outside the exceptional events. -/
theorem osc_of_good (hd : 1 ≤ d) {χ₀ : Vec d → ℝ} (hχ : IsBump χ₀) {c₁ c_A : ℝ}
    (hc_A : 1 ≤ c_A)
    (hosc : ∀ (n : ℕ) (U κ₀ : ℝ) (A : (Fin d → ℤ) → CellMap d n) (H : (Fin d → ℤ) → ℝ),
      IsNetworkField U c₁ κ₀ A H →
      ∀ (lo hi : Fin d → ℤ) (B : Finset (Fin d → ℤ)), (∀ i, hi i - lo i ≤ (1 : ℕ)) →
        B.Nonempty → B ⊆ Finset.Icc lo hi → ∀ h : ℝ, (∀ z ∈ Finset.Icc lo hi, H z ≤ h) →
        ∀ (v : Contact d n → ℝ) (b : ℝ),
          (b = boxMean B v ∨ ∃ z ∈ Finset.Icc lo hi, b = areaMean (cellVolt v z)) →
          ∑ z ∈ Finset.Icc lo hi, areaNormSq (fun a => cellVolt v z a - b) ≤
            c_A * h ^ c_A * U * ∑ z ∈ Finset.Icc lo hi, cellE A z v)
    {β e E E' K t M M₁₄ Q G Ga Gb Ca Cm C C_G δ κ₁ κ c' : ℝ} {N N' : ℕ} {Cb : ℕ → ℝ}
    (hK : 1 < K) (ht : 1 ≤ t) (hQ : 0 ≤ Q) (hδ : 0 ≤ δ)
    (hM14 : M + 3 * Q + 2 ≤ M₁₄) (hQG : Q + 5 * √d ≤ G)
    (hGa0 : 0 ≤ Ga) (hGa : Ga + 2 * Q + 2 ≤ G) (hGb0 : 0 ≤ Gb) (hGb : Gb + 2 * Q + 2 ≤ G)
    (hCa : Ca ≤ Cm - 4 * Q) (hCb : ∀ j ∈ Finset.Icc 1 N', Cb (N + j) ≤ Cm - 4 * Q)
    (hC1 : ((d : ℝ) + 2) * Q + C_G + 9 * d ^ 2 * c_A * (7 * √d) ^ d * ballVol d ≤ Cm)
    (hC : Cm + (2 * (N' + 1 : ℕ) + 2) * (2 * (N' + 1 : ℕ) + 1) ≤ C)
    {V : CellEnv d S} {F W : Level d n S} {Gs : ℕ → Level d n S} {ρ : ℕ → ℝ}
    (haux : AuxChain V κ c' β e E' K (W.radius β e E K) ((2 * K) ^ Q) (t ^ (δ / 4)) N' W Gs ρ)
    (hF : 0 < F.U) (hS1 : 1 ≤ W.radius β e E K) (hWA : W.A.PosDef)
    (hrad : ∀ r, W.radius β e E K ≤ r → HasRadiusGE (r • W.A) 1)
    (hreach : ∀ u : Vec d, eLen (W.A *ᵥ u) ≤ (2 * K) ^ Q * √t * eLen u)
    (hWlast : W.U = 1 → ∀ u : Vec d,
      eLen ((W.radius β e E K • W.A) *ᵥ u) ≤ (2 * K) ^ Q * eLen u)
    {m : Sample d S → Contact d n → ℝ} {y₀ : Vec d} {x : Sample d S}
    (hA : IsNetworkField F.U c₁ κ₁ (F.field x) (fun z => V.weight (x z)))
    (hmx : ∀ y, 0 ≤ m x y)
    (hga : GradGood β e E K Ga t M₁₄ Ca (δ / 2) χ₀ 0 F W m y₀ x)
    (hgb : ∀ j ∈ Finset.Icc 1 N',
      GradGood β e E' K Gb t M₁₄ (Cb (N + j)) (δ / 2) χ₀ 0 F (Gs j) m y₀ x)
    (hgW : ¬ ∃ k, (patch (W.L β e E K) k ∩
        ellipsoid y₀ ((2 * K * t) ^ (M + 1) • 1)).Nonempty ∧
      (lossFactor K t C_G (δ / 2) < (1 : ℝ≥0∞) ∨
        ∃ z' ∈ patchCells (W.L β e E K) ((2 * K) ^ (Q + 5 * √d + 3)) k,
        ∃ z ∈ latticeBox 0 z', lossFactor K t C_G (δ / 2) <
          ENNReal.ofReal (V.weight (x z)) ^ c_A)) :
    OscGood β e E K t M G C δ χ₀ F W m y₀ x := by
  intro 𝓐 h𝓐 r 𝒰 v f l k₁ hr hrM h𝒰 h𝒰y 𝒰' g
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  set S₀ := W.radius β e E K with hS₀
  have hS0 : 0 < S₀ := lt_of_lt_of_le one_pos hS1
  have hr0 : 0 < r := hS0.trans_le hr
  set Λ := (2 * K) ^ Q with hΛ
  have hΛ1 : 1 ≤ Λ := Real.one_le_rpow h2K hQ
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ1
  set τ : ℝ := t ^ (δ / 4) with hτ
  have hτ1 : 1 ≤ τ := Real.one_le_rpow ht (by positivity)
  set cnt : ℝ := (2 * (N' + 1 : ℕ) + 2) * (2 * (N' + 1 : ℕ) + 1) with hcnt
  have hcnt0 : 0 ≤ cnt := by positivity
  have hcC : Cm ≤ C := by linarith
  -- the orientation
  have hn0 : ∀ z, IsNetwork (F.field x z) := fun z => (hA.regular z).isNetwork
  have hi0 : ∀ z, IsIrreducible (F.field x z) := fun z => (hA.regular z).isIrreducible
  have hor : (∀ z, IsNetwork (𝓐 x z)) ∧ (∀ z, IsIrreducible (𝓐 x z)) := by
    rcases h𝓐 with h | h
    · subst h
      exact ⟨hn0, hi0⟩
    · rw [Set.mem_singleton_iff] at h
      subst h
      exact ⟨fun z => (hn0 z).transpose, fun z => (hi0 z).transpose⟩
  have hEle : ∀ (l' k' : (Fin d → ℤ) → Terminal d n → ℝ) (f' : Contact d n → ℝ),
      (∀ z, IsZeroTotal (k' z)) → ∑' z : cellsMeeting 𝒰',
        ENNReal.ofReal (cellE (F.field x) z v) ≤
          loadedEnergy F.U t (𝓐 x) (m x) v f' l' k' 𝒰' := by
    intro l' k' f' hk'
    have h1 : ∀ z, cellE (F.field x) z v = cellE (𝓐 x) z v := by
      intro z
      rcases h𝓐 with h | h
      · subst h
        rfl
      · rw [Set.mem_singleton_iff] at h
        subst h
        exact (energy_transpose _ _).symm
    simp only [h1]
    exact tsum_cellE_le_loadedEnergy hor.1 hor.2 ht0.le hmx hk' 𝒰'
  have hlev1 : ∀ (Lm : Mat d), Lm.PosDef → (∀ u : Vec d, eLen (Lm *ᵥ u) ≤ Λ * eLen u) →
      ∀ (E2 : ℝ≥0∞), ∑' z : cellsMeeting 𝒰', ENNReal.ofReal (cellE (F.field x) z v) ≤ E2 →
      BothBounds 𝒰 (fun y => cellStep v y - kernelMean χ₀ Lm (cellStep v) y)
        (ENNReal.ofReal ((2 * K) ^ (((d : ℝ) + 2) * Q + C_G +
          9 * d ^ 2 * c_A * (7 * √d) ^ d * ballVol d) * t ^ (δ / 2) * F.U) * E2) :=
    fun Lm hLm hLR E2 hE2 => level_one_sample hd hχ hc_A hosc hK ht hQ hQG hA hgW hS0 hWA
      hrad hr h𝒰y v hLm hLR hE2
  constructor
  swap
  · -- the case `Z = 1`, `l = S_1`
    intro hWU hrS bound
    have hlr : ∀ u : Vec d, eLen ((r • W.A) *ᵥ u) ≤ Λ * eLen u := by
      rw [hrS]
      exact hWlast hWU
    have h1 := hlev1 (r • W.A) (hWA.smul hr0) hlr _
      (hEle 0 0 0 fun z => by simp [IsZeroTotal])
    have h2 : ENNReal.ofReal ((2 * K) ^ (((d : ℝ) + 2) * Q + C_G +
          9 * d ^ 2 * c_A * (7 * √d) ^ d * ballVol d) * t ^ (δ / 2) * F.U) *
        loadedEnergy F.U t (𝓐 x) (m x) v 0 0 0 𝒰' ≤ bound := by
      change _ ≤ lossFactor K t C δ * ENNReal.ofReal F.U *
        loadedEnergy F.U t (𝓐 x) (m x) v 0 0 0 𝒰'
      refine mul_le_mul_left ?_ _
      rw [lossFactor, ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h2K0.le _)
        (Real.rpow_nonneg ht0.le _))]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul
        (Real.rpow_le_rpow_of_exponent_le h2K (hC1.trans hcC))
        (Real.rpow_le_rpow_of_exponent_le ht (by linarith)) (Real.rpow_nonneg ht0.le _)
        (Real.rpow_nonneg h2K0.le _)) hF.le)
    exact ⟨h1.1.trans h2, h1.2.trans h2⟩
  · intro hsol bound
    set H₁ := loadedEnergy F.U t (𝓐 x) (m x) v f l k₁ 𝒰' with hH₁
    set Bm := ENNReal.ofReal ((2 * K) ^ Cm * t ^ δ * (r ^ 2 * F.U)) * H₁ with hBm
    have hdatum : ∀ j ≤ N', (ρ j • (Gs j).A).PosDef := fun j hj =>
      (haux.posDef j hj).smul (haux.rho_pos j hj)
    set b := cellStep v with hb
    set P : Mat d → Vec d → ℝ := fun Lm => kernelMean χ₀ Lm b with hP
    -- the level one term
    have hlast : BothBounds 𝒰 (fun y => b y - P (ρ N' • (Gs N').A) y) Bm := by
      have h1 := hlev1 _ (hdatum N' le_rfl) haux.last H₁ (hEle l k₁ f hsol.1)
      have h2 : ENNReal.ofReal ((2 * K) ^ (((d : ℝ) + 2) * Q + C_G +
          9 * d ^ 2 * c_A * (7 * √d) ^ d * ballVol d) * t ^ (δ / 2) * F.U) * H₁ ≤ Bm := by
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        have hr1 : 1 ≤ r ^ 2 := one_le_pow₀ (hS1.trans hr)
        refine mul_le_mul (mul_le_mul
          (Real.rpow_le_rpow_of_exponent_le h2K hC1)
          (Real.rpow_le_rpow_of_exponent_le ht (by linarith)) (Real.rpow_nonneg ht0.le _)
          (Real.rpow_nonneg h2K0.le _)) (le_mul_of_one_le_left hF.le hr1) hF.le
          (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg ht0.le _))
      exact ⟨h1.1.trans h2, h1.2.trans h2⟩
    have hρr : ∀ j ≤ N', ρ j ≤ Λ * r := fun j hj =>
      (haux.rho_le j hj).trans (mul_le_mul_of_nonneg_left hr hΛ0.le)
    have hrr : r ≤ Λ * r := le_mul_of_one_le_left hr0.le hΛ1
    have hWW : ∀ u : Vec d, eLen (W.A⁻¹ *ᵥ (W.A *ᵥ u)) ≤ Λ * eLen u := by
      intro u
      rw [inv_mulVec_mulVec hWA.det_pos.ne']
      exact le_mul_of_one_le_left (eLen_nonneg u) hΛ1
    have hWτ : ∀ u : Vec d, eLen (W.A⁻¹ *ᵥ (W.A *ᵥ u)) ≤ Λ * τ * eLen u := fun u =>
      (hWW u).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hΛ0.le hτ1)
        (eLen_nonneg u))
    have hρ0 : ρ 0 = S₀ := haux.rho_zero
    have hA0 : (Gs 0).A = W.A := by rw [haux.zero]
    have hL0 : ρ 0 • (Gs 0).A = S₀ • W.A := by rw [hρ0, hA0]
    have hterm := step_sample hχ (β := β) (e := e) (M := M) (M₁₄ := M₁₄) (Q := Q) (G := G)
      (Cm := Cm) (δ := δ) (W := W) (F := F) (m := m) (y₀ := y₀) (x := x) (r := r)
      hK ht hQ hM14 hδ hF.le hWA hreach hr0 hrM h𝒰 h𝒰y h𝓐 (v := v) (f := f) (l := l)
      (k₁ := k₁) hsol
    have h0 : BothBounds 𝒰 (fun y => P (ρ 0 • (Gs 0).A) y -
        kernelMean χ₀ (r • W.A) (P (ρ 0 • (Gs 0).A)) y) Bm := by
      rw [hL0]
      exact hterm W E Ga Ca S₀ r W.A hga hCa hGa0 hGa hWA hWW hS0 le_rfl
        (hρ0 ▸ hρr 0 (Nat.zero_le _)) hr0 hrr hWA hWW hWτ
    have h0' : BothBounds 𝒰 (fun y => P (r • W.A) y -
        kernelMean χ₀ (ρ 0 • (Gs 0).A) (P (r • W.A)) y) Bm := by
      rw [hL0]
      exact hterm W E Ga Ca r S₀ W.A hga hCa hGa0 hGa hWA hWW hr0 hr hrr hS0
        (hρ0 ▸ hρr 0 (Nat.zero_le _)) hWA hWW hWτ
    have hstep : ∀ i < N',
        BothBounds 𝒰 (fun y => P (ρ (i + 1) • (Gs (i + 1)).A) y -
          kernelMean χ₀ (ρ i • (Gs i).A) (P (ρ (i + 1) • (Gs (i + 1)).A)) y) Bm ∧
        BothBounds 𝒰 (fun y => P (ρ i • (Gs i).A) y -
          kernelMean χ₀ (ρ (i + 1) • (Gs (i + 1)).A) (P (ρ i • (Gs i).A)) y) Bm := by
      intro i hi
      have hi1 : i + 1 ∈ Finset.Icc 1 N' := Finset.mem_Icc.2 ⟨by omega, hi⟩
      have hrad : (Gs (i + 1)).radius β e E' K = ρ (i + 1) :=
        (haux.rho_ne (i + 1) (by omega)).symm
      constructor
      · exact hterm (Gs (i + 1)) E' Gb (Cb (N + (i + 1))) (ρ (i + 1)) (ρ i) (Gs i).A
          (hgb _ hi1) (hCb _ hi1) hGb0 hGb (haux.posDef _ hi)
          (haux.rel _ hi) (haux.rho_pos _ hi) hrad.le (hρr _ hi) (haux.rho_pos _ hi.le)
          (hρr _ hi.le) (haux.posDef _ hi.le) (haux.rel _ hi.le) (haux.up i hi)
      · by_cases h : i = 0
        · have hZW0 : ∀ u : Vec d,
              eLen (W.A⁻¹ *ᵥ ((Gs (i + 1)).A *ᵥ u)) ≤ Λ * τ * eLen u := by
            have h1 := haux.down i hi
            rw [show (Gs i).A = W.A by rw [h, hA0]] at h1
            exact h1
          have hρi : ρ i = S₀ := by rw [h, hρ0]
          have h2 := hterm W E Ga Ca (ρ i) (ρ (i + 1)) (Gs (i + 1)).A hga hCa hGa0 hGa
            hWA hWW (haux.rho_pos _ hi.le) (by rw [hρi]) (hρr _ hi.le)
            (haux.rho_pos _ hi) (hρr _ hi) (haux.posDef _ hi) (haux.rel _ hi) hZW0
          rw [show (Gs i).A = W.A by rw [h, hA0]]
          exact h2
        · have hi0 : i ∈ Finset.Icc 1 N' := Finset.mem_Icc.2 ⟨by omega, hi.le⟩
          have hrad' : (Gs i).radius β e E' K = ρ i := (haux.rho_ne i h).symm
          exact hterm (Gs i) E' Gb (Cb (N + i)) (ρ i) (ρ (i + 1)) (Gs (i + 1)).A
            (hgb _ hi0) (hCb _ hi0) hGb0 hGb (haux.posDef _ hi.le)
            (haux.rel _ hi.le) (haux.rho_pos _ hi.le) hrad'.le (hρr _ hi.le)
            (haux.rho_pos _ hi) (hρr _ hi) (haux.posDef _ hi) (haux.rel _ hi) (haux.down i hi)
    have hfin := chain_bounds hχ (measurable_cellStep v) (locallyIntegrable_cellStep v)
      (N := N') (L := fun j => ρ j • (Gs j).A) hdatum (hWA.smul hr0) hlast hstep h0 h0'
    have hle : ENNReal.ofReal cnt * Bm ≤ bound := by
      change _ ≤ lossFactor K t C δ * ENNReal.ofReal (r ^ 2 * F.U) * H₁
      rw [hBm, ← mul_assoc, lossFactor, ← ENNReal.ofReal_mul hcnt0]
      refine mul_le_mul_left ?_ _
      rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h2K0.le _)
        (Real.rpow_nonneg ht0.le _))]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : cnt * (2 * K) ^ Cm ≤ (2 * K) ^ C := by
        refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le h2K hC)
        rw [Real.rpow_add h2K0, mul_comm ((2 * K) ^ Cm)]
        exact mul_le_mul_of_nonneg_right (le_two_mul_rpow hK.le hcnt0)
          (Real.rpow_nonneg h2K0.le _)
      have h2 : 0 ≤ t ^ δ * (r ^ 2 * F.U) :=
        mul_nonneg (Real.rpow_nonneg ht0.le _) (mul_nonneg (sq_nonneg _) hF.le)
      have h3 := mul_le_mul_of_nonneg_right h1 h2
      linear_combination h3
    exact ⟨hfin.1.trans hle, hfin.2.trans hle⟩

end HDHC.CompactK10
