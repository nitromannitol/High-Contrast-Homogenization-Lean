module

public import HDHC.Defs.Compact.Oscillation
public import HDHC.Proofs.Compact.SmoothedOscillation.Lengths
public import HDHC.Proofs.Compact.SmoothedOscillation.Assembly
public import HDHC.Proofs.Compact.SmoothedOscillation.Terms

/-!
# The two bounds at one sample

Helper for `SmoothedOscillation.Stmt`: the bound of `A ∇P b` on the shifts of the region, and the
bound of `b - P_L b` at the lengths of level one.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.CompactK10

open CompactK2 MeanPotential

variable {d n : ℕ} {S : Type} [MeasurableSpace S]

/-- The good event of C14 at one sample. -/
def GradGood (β e E K G t M C δ : ℝ) (χ₀ : Vec d → ℝ) (k : ℕ) (F W : Level d n S)
    (m : Sample d S → Contact d n → ℝ) (y₀ : Vec d) (x : Sample d S) : Prop :=
  ∀ 𝓐 ∈ ({fun x => F.field x, fun x z => (F.field x z)ᵀ} :
      Set (Sample d S → (Fin d → ℤ) → CellMap d n)),
    ∀ (r : ℝ) (𝒰 : Set (Vec d)) (v f : Contact d n → ℝ)
      (l k₁ : (Fin d → ℤ) → Terminal d n → ℝ),
      W.radius β e E K ≤ r → r ≤ (2 * K * t) ^ M → IsOpen 𝒰 →
      𝒰 ⊆ ellipsoid y₀ ((2 * K * t) ^ M • 1) →
      let 𝒰' := enlarge 𝒰 (((2 * K) ^ G * r) • W.A)
      SolvesLoaded F.U (𝓐 x) (m x) v f l k₁ 𝒰' →
      ∀ i ≤ k, ∀ j : Fin i → Fin d,
        let L := r • W.A
        let g : Vec d → ℝ≥0∞ := fun y => ENNReal.ofReal (vecNormSq (coordDeriv L j
          (fun y' => W.A *ᵥ vecGrad (kernelMean χ₀ L (cellStep v)) y') y))
        let bound := lossFactor K t C δ * ENNReal.ofReal F.U *
          loadedEnergy F.U t (𝓐 x) (m x) v f l k₁ 𝒰'
        ∫⁻ y in 𝒰, g y ≤ bound ∧
          ∀ y₁ : Vec d, ∑' z : {z : Fin d → ℤ | intVec z + y₁ ∈ 𝒰}, g (intVec z + y₁) ≤ bound

omit [MeasurableSpace S] in
/-- The bound for `A ∇P b` on every shift of the region, from the good event of C14 at the level
`Z`. The outer length of the shift is `ρ' A'`. -/
theorem shift_bound {β e E K G t M M₁₄ C δ Q Gt : ℝ} {χ₀ : Vec d → ℝ} {F W Z : Level d n S}
    {m : Sample d S → Contact d n → ℝ} {y₀ : Vec d} {x : Sample d S}
    (hgood : GradGood β e E K G t M₁₄ C δ χ₀ 0 F Z m y₀ x) {𝓐}
    (h𝓐 : 𝓐 ∈ ({fun x => F.field x, fun x z => (F.field x z)ᵀ} :
      Set (Sample d S → (Fin d → ℤ) → CellMap d n)))
    (hK : 1 < K) (ht : 1 ≤ t) (hQ : 0 ≤ Q)
    (hreach : ∀ u : Vec d, eLen (W.A *ᵥ u) ≤ (2 * K) ^ Q * √t * eLen u)
    (hWA : W.A.PosDef)
    (hZW : ∀ u : Vec d, eLen (W.A⁻¹ *ᵥ (Z.A *ᵥ u)) ≤ (2 * K) ^ Q * eLen u)
    {r ρ ρ' : ℝ} (hr : 0 < r) (hrM : r ≤ (2 * K * t) ^ M) (hρ0 : 0 < ρ)
    (hρ1 : Z.radius β e E K ≤ ρ) (hρ2 : ρ ≤ (2 * K) ^ Q * r)
    (hρ'0 : 0 < ρ') (hρ'2 : ρ' ≤ (2 * K) ^ Q * r)
    {A' : Mat d} (hA' : ∀ u : Vec d, eLen (W.A⁻¹ *ᵥ (A' *ᵥ u)) ≤ (2 * K) ^ Q * eLen u)
    (hM₁₄ : M + 3 * Q + 2 ≤ M₁₄) (hGt : G + 2 * Q + 2 ≤ Gt) (hG : 0 ≤ G)
    {𝒰 : Set (Vec d)} (h𝒰 : IsOpen 𝒰) (h𝒰y : 𝒰 ⊆ ellipsoid y₀ ((2 * K * t) ^ M • 1))
    {v f : Contact d n → ℝ} {l k₁ : (Fin d → ℤ) → Terminal d n → ℝ}
    (hsol : SolvesLoaded F.U (𝓐 x) (m x) v f l k₁ (enlarge 𝒰 (((2 * K) ^ Gt * r) • W.A))) :
    let Gr : Vec d → ℝ≥0∞ := fun y => ENNReal.ofReal
      (vecNormSq (Z.A *ᵥ vecGrad (kernelMean χ₀ (ρ • Z.A) (cellStep v)) y))
    let B := lossFactor K t C δ * ENNReal.ofReal F.U * loadedEnergy F.U t (𝓐 x) (m x) v f l k₁
      (enlarge 𝒰 (((2 * K) ^ Gt * r) • W.A))
    ∀ h ∈ ellipsoid 0 (ρ' • A'), ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∫⁻ y in 𝒰, Gr (y - s • h) ≤ B ∧
        ∑' z : {z : Fin d → ℤ | intVec z ∈ 𝒰}, Gr (intVec z - s • h) ≤ B := by
  intro Gr B h hh s hs
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  set Λ := (2 * K) ^ Q with hΛ
  have hΛ1 : 1 ≤ Λ := Real.one_le_rpow h2K hQ
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ1
  set T := 2 * K * t with hT
  have hT2 : 2 ≤ T := by nlinarith
  have hT1 : 1 ≤ T := one_le_two.trans hT2
  have hT0 : 0 < T := lt_of_lt_of_le one_pos hT1
  have hWdet : W.A.det ≠ 0 := hWA.det_pos.ne'
  have hrdet : (r • W.A).det ≠ 0 := (hWA.smul hr).det_pos.ne'
  obtain ⟨w, hw, hhw⟩ := hh
  have hw1 : eLen w < 1 := by
    rw [eLen_lt_iff zero_le_one, one_pow]; exact hw
  rw [zero_add, smul_mulVec] at hhw
  have hsh : eLen (s • h) ≤ eLen h := by
    rw [eLen_smul, abs_of_nonneg hs.1]
    exact mul_le_of_le_one_left (eLen_nonneg _) hs.2
  -- the shift in the two norms
  have hAw : eLen (W.A⁻¹ *ᵥ (A' *ᵥ w)) ≤ Λ :=
    (hA' w).trans (mul_le_of_le_one_right hΛ0.le hw1.le)
  have hhr : eLen ((r • W.A)⁻¹ *ᵥ h) ≤ Λ * Λ := by
    have h1 : (r • W.A)⁻¹ *ᵥ h = (ρ' / r) • (W.A⁻¹ *ᵥ (A' *ᵥ w)) := by
      have h2 : (r • W.A) *ᵥ ((ρ' / r) • (W.A⁻¹ *ᵥ (A' *ᵥ w))) = h := by
        rw [mulVec_smul, smul_mulVec, smul_smul, div_mul_cancel₀ ρ' hr.ne',
          mulVec_inv_mulVec hWdet, hhw]
      conv_lhs => rw [← h2]
      rw [inv_mulVec_mulVec hrdet]
    rw [h1, eLen_smul, abs_of_nonneg (by positivity)]
    exact mul_le_mul ((div_le_iff₀ hr).2 hρ'2) hAw (eLen_nonneg _) hΛ0.le
  have hhe : eLen h ≤ Λ * r * (Λ * √t * Λ) := by
    have h1 : h = ρ' • (W.A *ᵥ (W.A⁻¹ *ᵥ (A' *ᵥ w))) := by
      rw [mulVec_inv_mulVec hWdet, hhw]
    rw [h1, eLen_smul, abs_of_pos hρ'0]
    refine mul_le_mul hρ'2 ((hreach _).trans ?_) (eLen_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_left hAw (by positivity)
  set 𝒱 := (fun y => y + s • h) ⁻¹' 𝒰 with h𝒱
  have h𝒱o : IsOpen 𝒱 := h𝒰.preimage (continuous_add_const _)
  have h𝒱y : 𝒱 ⊆ ellipsoid y₀ (T ^ M₁₄ • 1) := by
    intro y hy
    have h1 : (1 : Mat d).det ≠ 0 := by simp
    have h2 := h𝒰y hy
    rw [mem_ellipsoid_smul_iff h1 (Real.rpow_pos_of_pos hT0 _), inv_one, one_mulVec] at h2 ⊢
    have h3 : y - y₀ = (y + s • h - y₀) + -(s • h) := by abel
    rw [h3]
    refine (eLen_add_le _ _).trans_lt ?_
    rw [eLen_neg]
    have h4 : eLen (s • h) ≤ Λ * Λ * Λ * √t * T ^ M := by
      refine hsh.trans (hhe.trans ?_)
      have : Λ * r * (Λ * √t * Λ) = Λ * Λ * Λ * √t * r := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hrM (by positivity)
    have h5 : 2 * (Λ * Λ * Λ * √t) ≤ T ^ (3 * Q + 1) := by
      have h6 : Λ * Λ * Λ ≤ T ^ (3 * Q) := by
        have h7 : Λ * Λ * Λ = (2 * K) ^ (3 * Q) := by
          rw [hΛ, ← Real.rpow_add h2K0, ← Real.rpow_add h2K0]
          congr 1
          ring
        rw [h7]
        exact Real.rpow_le_rpow h2K0.le (le_mul_of_one_le_right h2K0.le ht) (by positivity)
      have h8 : 2 * √t ≤ T := by
        have h9 : √t ≤ t := Real.sqrt_le_iff.2
          ⟨by linarith, le_self_pow₀ ht two_ne_zero⟩
        nlinarith [Real.sqrt_nonneg t]
      rw [Real.rpow_add hT0, Real.rpow_one]
      have h10 := mul_le_mul h6 h8 (by positivity) (Real.rpow_nonneg hT0.le _)
      linarith [h10]
    have h11 : T ^ M + Λ * Λ * Λ * √t * T ^ M ≤ T ^ (M + 3 * Q + 1) := by
      have h12 : 1 ≤ Λ * Λ * Λ * √t :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le hΛ1 hΛ1) hΛ1) (Real.one_le_sqrt.2 ht)
      have h13 : T ^ (M + 3 * Q + 1) = T ^ (3 * Q + 1) * T ^ M := by
        rw [← Real.rpow_add hT0]
        congr 1
        ring
      rw [h13]
      have h14 := mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg hT0.le M)
      have h15 := mul_le_mul_of_nonneg_right h12 (Real.rpow_nonneg hT0.le M)
      linarith
    have h16 : T ^ (M + 3 * Q + 1) ≤ T ^ M₁₄ :=
      Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
    linarith
  have hρM : ρ ≤ T ^ M₁₄ := by
    have h1 : Λ ≤ T ^ Q := Real.rpow_le_rpow h2K0.le (le_mul_of_one_le_right h2K0.le ht) hQ
    refine hρ2.trans ((mul_le_mul h1 hrM hr.le (Real.rpow_nonneg hT0.le _)).trans ?_)
    rw [← Real.rpow_add hT0]
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  have hsub : enlarge 𝒱 (((2 * K) ^ G * ρ) • Z.A) ⊆ enlarge 𝒰 (((2 * K) ^ Gt * r) • W.A) := by
    rintro q ⟨u, hu, w', hw', hq⟩
    refine ⟨u + s • h, hu, ?_⟩
    have hw'1 : eLen w' < 1 := by
      rw [eLen_lt_iff zero_le_one, one_pow]; exact hw'
    have hG0 : 0 < (2 * K) ^ G := Real.rpow_pos_of_pos h2K0 _
    have hGt0 : 0 < (2 * K) ^ Gt := Real.rpow_pos_of_pos h2K0 _
    have h1 : ((2 * K) ^ Gt * r) • W.A = (2 * K) ^ Gt • (r • W.A) := (smul_smul _ _ _).symm
    rw [h1, mem_ellipsoid_smul_iff hrdet hGt0]
    have h2 : q - (u + s • h) = (((2 * K) ^ G * ρ) • Z.A) *ᵥ w' - s • h := by
      rw [hq]; abel
    have h3 : (r • W.A)⁻¹ *ᵥ ((((2 * K) ^ G * ρ) • Z.A) *ᵥ w') =
        ((2 * K) ^ G * ρ / r) • (W.A⁻¹ *ᵥ (Z.A *ᵥ w')) := by
      have h4 : (r • W.A) *ᵥ (((2 * K) ^ G * ρ / r) • (W.A⁻¹ *ᵥ (Z.A *ᵥ w'))) =
          (((2 * K) ^ G * ρ) • Z.A) *ᵥ w' := by
        rw [mulVec_smul, smul_mulVec, smul_smul, div_mul_cancel₀ _ hr.ne',
          mulVec_inv_mulVec hWdet, smul_mulVec]
      conv_lhs => rw [← h4]
      rw [inv_mulVec_mulVec hrdet]
    have h5 : eLen (((2 * K) ^ G * ρ / r) • (W.A⁻¹ *ᵥ (Z.A *ᵥ w'))) ≤ (2 * K) ^ G * Λ * Λ := by
      rw [eLen_smul, abs_of_nonneg (by positivity)]
      refine mul_le_mul ?_ ((hZW w').trans (mul_le_of_le_one_right hΛ0.le hw'1.le))
        (eLen_nonneg _) (by positivity)
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hr).2 hρ2) hG0.le
    have h6 : eLen ((r • W.A)⁻¹ *ᵥ (s • h)) ≤ Λ * Λ := by
      rw [mulVec_smul, eLen_smul, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (eLen_nonneg _) hs.2).trans hhr
    rw [h2, mulVec_sub, h3, sub_eq_add_neg]
    refine (eLen_add_le _ _).trans_lt ?_
    rw [eLen_neg]
    have h7 : (2 * K) ^ G * Λ * Λ + Λ * Λ < (2 * K) ^ Gt := by
      have h8 : (2 * K) ^ (G + 2 * Q + 2) ≤ (2 * K) ^ Gt :=
        Real.rpow_le_rpow_of_exponent_le h2K hGt
      have h9 : (2 * K) ^ (G + 2 * Q + 2) = (2 * K) ^ G * Λ * Λ * (2 * K) ^ 2 := by
        rw [hΛ, ← Real.rpow_add h2K0, ← Real.rpow_add h2K0, ← Real.rpow_natCast (2 * K) 2,
          ← Real.rpow_add h2K0]
        congr 1
        push_cast
        ring
      have h10 : 4 ≤ (2 * K) ^ 2 := by nlinarith
      have h11 : 1 ≤ (2 * K) ^ G := Real.one_le_rpow h2K hG
      have h12 : Λ * Λ ≤ (2 * K) ^ G * Λ * Λ := by
        rw [mul_assoc]
        exact le_mul_of_one_le_left (by positivity) h11
      have h13 : 0 < (2 * K) ^ G * Λ * Λ := by positivity
      have h14 := mul_le_mul_of_nonneg_left h10 h13.le
      linarith
    linarith
  have hsol' := solvesLoaded_mono hsub hsol
  have h1 := hgood 𝓐 h𝓐 ρ 𝒱 v f l k₁ hρ1 hρM h𝒱o h𝒱y hsol' 0 le_rfl Fin.elim0
  simp only [coordDeriv_zero] at h1
  have hmono : lossFactor K t C δ * ENNReal.ofReal F.U * loadedEnergy F.U t (𝓐 x) (m x) v f l k₁
      (enlarge 𝒱 (((2 * K) ^ G * ρ) • Z.A)) ≤ B :=
    mul_le_mul_right (loadedEnergy_mono hsub) _
  exact shifted_bounds Gr 𝒰 (s • h)
    ⟨h1.1.trans hmono, fun y₁ => (h1.2 y₁).trans hmono⟩

/-- The bound at the lengths of level one, in both norms. -/
theorem levelOne_bounds (hd : 1 ≤ d) {χ₀ : Vec d → ℝ} (hχ : IsBump χ₀) {c₁ c_A : ℝ}
    (hc_A : 1 ≤ c_A)
    (hosc : ∀ (n : ℕ) (U κ₀ : ℝ) (A : (Fin d → ℤ) → CellMap d n) (H : (Fin d → ℤ) → ℝ),
      IsNetworkField U c₁ κ₀ A H →
      ∀ (lo hi : Fin d → ℤ) (B : Finset (Fin d → ℤ)), (∀ i, hi i - lo i ≤ (1 : ℕ)) →
        B.Nonempty → B ⊆ Finset.Icc lo hi → ∀ h : ℝ, (∀ z ∈ Finset.Icc lo hi, H z ≤ h) →
        ∀ (v : Contact d n → ℝ) (b : ℝ),
          (b = boxMean B v ∨ ∃ z ∈ Finset.Icc lo hi, b = areaMean (cellVolt v z)) →
          ∑ z ∈ Finset.Icc lo hi, areaNormSq (fun a => cellVolt v z a - b) ≤
            c_A * h ^ c_A * U * ∑ z ∈ Finset.Icc lo hi, cellE A z v)
    {U κ₀ h R₀ : ℝ} {A : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ}
    (hA : IsNetworkField U c₁ κ₀ A H) (hh : 0 ≤ h) {L : Mat d} (hL : L.PosDef)
    (hR : ∀ w : Vec d, eLen (L *ᵥ w) ≤ R₀ * eLen w) (hR1 : 1 ≤ R₀) {v : Contact d n → ℝ}
    {𝒰 : Set (Vec d)} {O : Set (Fin d → ℤ)}
    (hH : ∀ y ∈ 𝒰, ∀ u ∈ latticeBox (⌈R₀⌉₊ + 1) (cellIndex y), H u ≤ h)
    (hO : ∀ y ∈ 𝒰, ∀ u : Fin d → ℤ,
      u ∈ cellsMeeting (ellipsoid y ((√d * ((⌈R₀⌉₊ + 1 : ℕ) + 2)) • (1 : Mat d))) → u ∈ O) :
    let T : Vec d → ℝ := fun y => cellStep v y - kernelMean χ₀ L (cellStep v) y
    let B := ENNReal.ofReal (9 * d ^ 2 * c_A * (7 * √d) ^ d * ballVol d * R₀ ^ (d + 2) *
      h ^ c_A * U) * ∑' z : O, ENNReal.ofReal (cellE A z v)
    ∫⁻ y in 𝒰, ENNReal.ofReal (T y ^ 2) ≤ B ∧
      ∑' z : {z : Fin d → ℤ | intVec z ∈ 𝒰}, ENNReal.ofReal (T (intVec z) ^ 2) ≤ B := by
  intro T B
  set m : ℕ := ⌈R₀⌉₊ + 1 with hm
  have hs : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  set Γ : ℝ := √d * (m + 2) with hΓ
  have hΓ0 : 0 < Γ := by positivity
  have h1d : (1 : Mat d).det ≠ 0 := by simp
  have h1L : HasRadiusGE (1 : Mat d) 1 := fun w => by rw [one_mulVec, one_pow, one_mul]
  have hfin : ∀ y : Vec d, (cellsMeeting (ellipsoid y (Γ • (1 : Mat d)))).Finite := fun y =>
    finite_cellsMeeting (isBounded_ellipsoid _ _)
  set Nx : Vec d → Finset (Fin d → ℤ) := fun y => (hfin y).toFinset with hNx
  have hNmem : ∀ y z, z ∈ Nx y ↔ z ∈ cellsMeeting (ellipsoid y (Γ • (1 : Mat d))) :=
    fun y z => (hfin y).mem_toFinset
  have hbox : ∀ y : Vec d, latticeBox m (cellIndex y) ⊆ Nx y := by
    intro y u hu
    refine (hNmem y u).2 ⟨0, fun i => by simp, ?_⟩
    rw [add_zero, mem_ellipsoid_smul_iff h1d hΓ0, inv_one, one_mulVec]
    exact (eLen_intVec_sub_le hu).trans_lt (mul_lt_mul_of_pos_left (by linarith) hs)
  set K₀ : ℝ := c_A * h ^ c_A * U with hK₀
  have hU0 : 0 ≤ U := zero_le_one.trans hA.one_le_U
  have hK0 : 0 ≤ K₀ := by
    have := Real.rpow_nonneg hh c_A
    have : 0 ≤ c_A := zero_le_one.trans hc_A
    positivity
  have hE0 : ∀ z, 0 ≤ cellE A z v := fun z =>
    cellE_nonneg (fun z => (hA.regular z).isNetwork) z v
  set a₀ : ℝ := (d * m) ^ 2 * K₀ with ha₀
  have ha₀0 : 0 ≤ a₀ := by positivity
  have hpt : ∀ y ∈ 𝒰, ENNReal.ofReal (T y ^ 2) ≤
      ENNReal.ofReal a₀ * ∑ z ∈ Nx y, ENNReal.ofReal (cellE A z v) := by
    intro y hy
    set box := latticeBox m (cellIndex y) with hbx
    set Sb := ∑ z ∈ box, cellE A z v with hSb
    have hSb0 : 0 ≤ Sb := Finset.sum_nonneg fun z _ => hE0 z
    have h1 : T y ^ 2 ≤ (d * m) ^ 2 * (K₀ * Sb) := by
      refine sq_cellStep_sub_kernelMean_le hχ hL hR (zero_le_one.trans hR1)
        (mul_nonneg hK0 hSb0) fun u i hu hu' => ?_
      refine sq_areaMean_step_le hd hc_A hosc hA v u i box (fun z hz => ?_) (hH y hy)
      have h2 := Finset.mem_Icc.1 hz
      have h3 := Finset.mem_Icc.1 hu
      have h4 := Finset.mem_Icc.1 hu'
      exact Finset.mem_Icc.2 ⟨h3.1.trans h2.1, h2.2.trans h4.2⟩
    have h5 : Sb ≤ ∑ z ∈ Nx y, cellE A z v :=
      Finset.sum_le_sum_of_subset_of_nonneg (hbox y) fun z _ _ => hE0 z
    rw [← ENNReal.ofReal_sum_of_nonneg fun z _ => hE0 z, ← ENNReal.ofReal_mul ha₀0]
    refine ENNReal.ofReal_le_ofReal (h1.trans ?_)
    rw [ha₀, mul_assoc ((d * m : ℝ) ^ 2)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hK0) (sq_nonneg _)
  have h1 := lintegral_lattice_le h1L (by simp : 0 < (1 : Mat d).det) (Γ := Γ) hΓ0 (O := O) Nx
    hNmem (fun y hy z hz => hO y hy z ((hNmem y z).1 hz)) hpt
  simp only [det_one, mul_one] at h1
  have hle : ENNReal.ofReal a₀ * ENNReal.ofReal ((Γ + 2 * √d) ^ d * ballVol d) *
      (∑' z : O, ENNReal.ofReal (cellE A z v)) ≤ B := by
    refine mul_le_mul_left ?_ _
    rw [← ENNReal.ofReal_mul ha₀0]
    refine ENNReal.ofReal_le_ofReal ?_
    have hR0 : 0 ≤ R₀ := zero_le_one.trans hR1
    have hmR : (m : ℝ) ≤ 3 * R₀ := by
      have h2 := Nat.ceil_lt_add_one hR0
      rw [hm]
      push_cast
      linarith
    have h3 : Γ + 2 * √d ≤ 7 * √d * R₀ := by
      have h4 : (m : ℝ) + 2 + 2 ≤ 7 * R₀ := by linarith
      have h5 := mul_le_mul_of_nonneg_left h4 hs.le
      rw [hΓ]
      linear_combination h5
    have h6 : (d * m : ℝ) ^ 2 ≤ 9 * d ^ 2 * R₀ ^ 2 := by
      have h7 := pow_le_pow_left₀ (Nat.cast_nonneg m) hmR 2
      have h8 := mul_le_mul_of_nonneg_left h7 (sq_nonneg (d : ℝ))
      linear_combination h8
    have h9 := pow_le_pow_left₀ (by positivity) h3 d
    have hbv := ballVol_nonneg d
    have h10 := mul_le_mul (mul_le_mul_of_nonneg_right h6 hK0)
      (mul_le_mul_of_nonneg_right h9 hbv) (by positivity) (by positivity)
    refine h10.trans_eq ?_
    rw [hK₀, mul_pow, pow_add]
    ring
  refine ⟨h1.1.trans hle, ?_⟩
  have hset : {z : Fin d → ℤ | intVec z + 0 ∈ 𝒰} = {z : Fin d → ℤ | intVec z ∈ 𝒰} := by
    simp only [add_zero]
  have h2 := (h1.2 0).trans hle
  rw [tsum_congr_set_coe (fun z => ENNReal.ofReal (T (intVec z + 0) ^ 2)) hset] at h2
  simpa only [add_zero] using h2

end HDHC.CompactK10
