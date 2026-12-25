module

public import HDHC.Proofs.Compact.SmoothedGradient
public import HDHC.Proofs.Compact.SmoothedOscillation.Chain
public import HDHC.Proofs.Compact.SmoothedOscillation.LevelOne

/-!
# The lengths of the auxiliary chain

Helper for `SmoothedOscillation.Stmt`: the levels `Z_j = U_W^{(N' - j)/N'}` below `W`, their lengths
`L_j = ρ_j A_{Z_j}`, and the comparisons of these lengths that `IsThreshold.two_levels` gives.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.CompactK10

open CompactK2

variable {d n : ℕ} {S : Type} [MeasurableSpace S]

/-- An auxiliary chain of `N'` steps from `W` down to level one, with the lengths `ρ j • A`. The
number `Λ` bounds all the ratios of the lengths, and `τ` the loss of one step upwards. -/
structure AuxChain (V : CellEnv d S) (κ c' β e E' K S₀ Λ τ : ℝ) (N' : ℕ) (W : Level d n S)
    (Gs : ℕ → Level d n S) (ρ : ℕ → ℝ) : Prop where
  zero : Gs 0 = W
  level : ∀ j ≤ N', IsLevel V c' (Gs j)
  chain : ∀ j ≤ N', IsChainBelow V κ c' j W (Gs j)
  rho_zero : ρ 0 = S₀
  rho_ne : ∀ j, j ≠ 0 → ρ j = (Gs j).radius β e E' K
  rho_pos : ∀ j ≤ N', 0 < ρ j
  rho_le : ∀ j ≤ N', ρ j ≤ Λ * S₀
  posDef : ∀ j ≤ N', (Gs j).A.PosDef
  rel : ∀ j ≤ N', ∀ u : Vec d, eLen (W.A⁻¹ *ᵥ ((Gs j).A *ᵥ u)) ≤ Λ * eLen u
  down : ∀ j < N', ∀ u : Vec d,
    eLen ((Gs j).A⁻¹ *ᵥ ((Gs (j + 1)).A *ᵥ u)) ≤ Λ * τ * eLen u
  up : ∀ j < N', ∀ u : Vec d,
    eLen ((Gs (j + 1)).A⁻¹ *ᵥ ((Gs j).A *ᵥ u)) ≤ Λ * τ * eLen u
  last : ∀ u : Vec d, eLen ((ρ N' • (Gs N').A) *ᵥ u) ≤ Λ * eLen u

theorem exists_auxChain {𝔟 : CompactBase} {E₀ : ℝ → ℝ → ℝ} (hth : IsThreshold d 𝔟 E₀)
    {cN : ℝ → ℕ → ℝ} (hcN : IsChainConst d 𝔟 cN) {β e c E E' CT K t δ : ℝ} (hd : 3 ≤ d)
    (hsh : IsShape β e) (hc : 1 ≤ c) {N' : ℕ} (hN' : 1 ≤ N') (hN'δ : (N' : ℝ)⁻¹ ≤ δ / 2)
    (hδ : 0 < δ) (hcc' : c ≤ cN c N') (hE' : E₀ e (cN c N') ≤ E') (hE : E₀ e c ≤ E)
    (hE0 : 0 ≤ E) (hE'0 : 0 ≤ E') (hCT0 : 0 ≤ CT)
    (htwo : ∀ k ≤ N' + 1, ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S]
      (V : CellEnv d S) (K : ℝ), 1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F G : Level d n S,
      IsLevel V (cN c N') F → IsChainBelow V 𝔟.compare (cN c N') k F G →
      G.radius β e E' K / F.radius β e E' K ≤ (2 * K) ^ CT * (G.U / F.U) ^ β ∧
      opNorm (F.A⁻¹ * G.A) ≤ (2 * K) ^ CT ∧
      opNorm (G.A⁻¹ * F.A) ≤ (2 * K) ^ CT * √(F.U / G.U) ∧
      opNorm (F.L β e E' K) ≤ (2 * K) ^ (CT + E') * F.U ^ (β + 1 / 2))
    [StandardBorelSpace S] {V : CellEnv d S} (hn : 1 ≤ n) (hK : 1 < K) (hV : IsCellEnv 𝔟 K V)
    {W : Level d n S} (hW : IsLevel V c W) (hWt : W.U ≤ t) (ht : 1 ≤ t) :
    ∃ (Gs : ℕ → Level d n S) (ρ : ℕ → ℝ), AuxChain V 𝔟.compare (cN c N') β e E' K
      (W.radius β e E K) ((2 * K) ^ (CT + E')) (t ^ (δ / 4)) N' W Gs ρ := by
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  set c' := cN c N' with hc'
  have hc'1 : 1 ≤ c' := hc.trans hcc'
  have hW1 := hW.one_le
  have hU0 : 0 < W.U := lt_of_lt_of_le one_pos hW1
  have hβ : 0 ≤ β := by linarith [hsh.half_lt]
  have hN'0 : (0 : ℝ) < N' := by exact_mod_cast hN'
  have hW' : IsLevel V c' W := level_mono hV hc hcc' hW
  set Zs : ℕ → ℝ := fun j => W.U ^ (((N' - min j N' : ℕ) : ℝ) / N') with hZs
  have hZ0 : Zs 0 = W.U := by
    simp only [hZs, Nat.zero_min, Nat.sub_zero, div_self hN'0.ne', Real.rpow_one]
  have hZa : Antitone Zs := by
    intro i j hij
    refine Real.rpow_le_rpow_of_exponent_le hW1 (div_le_div_of_nonneg_right ?_ hN'0.le)
    exact_mod_cast Nat.sub_le_sub_left (min_le_min_right N' hij) N'
  have hZ1 : ∀ j, 1 ≤ Zs j := fun j => Real.one_le_rpow hW1 (by positivity)
  obtain ⟨Gs, hGs0, hGsj, hGsr⟩ := hcN.chain c N' hc n S V K hn hK hV W hW Zs hZ0 hZa hZ1
  have hlev : ∀ j ≤ N', IsLevel V c' (Gs j) := fun j hj => (hGsj j hj).2
  have hUj : ∀ j ≤ N', (Gs j).U = Zs j := fun j hj => (hGsj j hj).1
  have hchW : ∀ j ≤ N', IsChainBelow V 𝔟.compare c' j W (Gs j) := by
    intro j hj
    have h1 := chain_of_steps (V := V) (κ := 𝔟.compare) (c := c') Gs j 0
      (fun i hi => hlev i (by omega)) (fun i hi => hGsr i (by omega))
    rwa [hGs0, zero_add] at h1
  have hchS : ∀ j < N', IsChainBelow V 𝔟.compare c' 1 (Gs j) (Gs (j + 1)) := by
    intro j hj
    exact chain_of_steps (V := V) (κ := 𝔟.compare) (c := c') Gs 1 j
      (fun i hi => hlev i (by omega)) (fun i hi => hGsr i (by omega))
  set Q : ℝ := CT + E' with hQ
  have hQ0 : 0 ≤ Q := add_nonneg hCT0 hE'0
  set Λ := (2 * K) ^ Q with hΛ
  have hΛ1 : 1 ≤ Λ := Real.one_le_rpow h2K hQ0
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ1
  have hCTΛ : (2 * K) ^ CT ≤ Λ := Real.rpow_le_rpow_of_exponent_le h2K (by linarith)
  set S₀ := W.radius β e E K with hS₀
  have hS₀0 : 0 < S₀ :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hU0 _)
      (hth.one_level β e c E hsh hc hE n S V K hn hK hV W hW).1
  have hrad' : W.radius β e E' K = (2 * K) ^ (E' - E) * S₀ := by
    rw [hS₀]
    unfold Level.radius
    have h1 : (2 * K) ^ E' = (2 * K) ^ (E' - E) * (2 * K) ^ E := by
      rw [← Real.rpow_add h2K0, sub_add_cancel]
    rw [h1]
    ring
  set ρ : ℕ → ℝ := fun j => if j = 0 then S₀ else (Gs j).radius β e E' K with hρ
  have hρ0 : ρ 0 = S₀ := by simp [hρ]
  have hρne : ∀ j, j ≠ 0 → ρ j = (Gs j).radius β e E' K := fun j hj => by
    simp only [hρ, ite_eq_right hj]
  have hρj : ∀ j ≤ N', 0 < ρ j ∧ ρ j ≤ Λ * S₀ := by
    intro j hj
    by_cases h0 : j = 0
    · rw [h0, hρ0]
      exact ⟨hS₀0, le_mul_of_one_le_left hS₀0.le hΛ1⟩
    · rw [hρne j h0]
      have h1 := (hth.one_level β e c' E' hsh hc'1 hE' n S V K hn hK hV (Gs j) (hlev j hj)).1
      refine ⟨lt_of_lt_of_le (Real.rpow_pos_of_pos
        (lt_of_lt_of_le one_pos (hlev j hj).one_le) _) h1, ?_⟩
      have h3 := (htwo j (by omega) n S V K hn hK hV W (Gs j) hW' (hchW j hj)).1
      have hW'0 : 0 < W.radius β e E' K := by
        rw [hrad']
        exact mul_pos (Real.rpow_pos_of_pos h2K0 _) hS₀0
      have h4 : ((Gs j).U / W.U) ^ β ≤ 1 := by
        refine Real.rpow_le_one (div_nonneg (zero_le_one.trans (hlev j hj).one_le) hU0.le)
          ((div_le_one hU0).2 ?_) hβ
        rw [hUj j hj, ← hZ0]
        exact hZa (Nat.zero_le j)
      have h5 : (Gs j).radius β e E' K ≤ (2 * K) ^ CT * W.radius β e E' K := by
        have h6 := (div_le_iff₀ hW'0).1 h3
        refine h6.trans (mul_le_mul_of_nonneg_right ?_ hW'0.le)
        exact mul_le_of_le_one_right (Real.rpow_nonneg h2K0.le _) h4
      rw [hrad', ← mul_assoc, ← Real.rpow_add h2K0] at h5
      exact h5.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le h2K (by linarith)) hS₀0.le)
  have hop : ∀ X : Mat d, opNorm X ≤ (2 * K) ^ CT → ∀ u : Vec d, eLen (X *ᵥ u) ≤ Λ * eLen u :=
    fun X hX u =>
      (eLen_mulVec_le X u).trans (mul_le_mul_of_nonneg_right (hX.trans hCTΛ) (eLen_nonneg u))
  have hA : ∀ j ≤ N', (Gs j).A.PosDef := by
    intro j hj
    have h1 := (hth.one_level β e c' E' hsh hc'1 hE' n S V K hn hK hV (Gs j) (hlev j hj)).2.1
    have h2 : (1 : ℝ) ≤ 10 * d * (Gs j).U ^ β := by
      have h3 : 1 ≤ (Gs j).U ^ β := Real.one_le_rpow (hlev j hj).one_le hβ
      have h4 : (3 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith
    exact posDef_of_hasRadiusGE (Gs j) (hasRadiusGE_mono h1 zero_le_one h2)
  have hτ1 : 1 ≤ t ^ (δ / 4) := Real.one_le_rpow ht (by positivity)
  refine ⟨Gs, ρ, hGs0, hlev, hchW, hρ0, hρne, fun j hj => (hρj j hj).1,
    fun j hj => (hρj j hj).2, hA, ?_, ?_, ?_, ?_⟩
  · intro j hj u
    rw [mulVec_mulVec]
    exact hop _ (htwo j (by omega) n S V K hn hK hV W (Gs j) hW' (hchW j hj)).2.1 u
  · intro j hj u
    rw [mulVec_mulVec]
    refine (hop _ (htwo 1 (by omega) n S V K hn hK hV (Gs j) (Gs (j + 1)) (hlev j hj.le)
      (hchS j hj)).2.1 u).trans ?_
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hΛ0.le hτ1) (eLen_nonneg u)
  · intro j hj u
    rw [mulVec_mulVec]
    have h1 := (htwo 1 (by omega) n S V K hn hK hV (Gs j) (Gs (j + 1)) (hlev j hj.le)
      (hchS j hj)).2.2.1
    have hratio : (Gs j).U / (Gs (j + 1)).U = W.U ^ (N' : ℝ)⁻¹ := by
      rw [hUj j hj.le, hUj (j + 1) hj]
      simp only [hZs, min_eq_left hj.le, min_eq_left (Nat.succ_le_of_lt hj)]
      rw [← Real.rpow_sub hU0]
      congr 1
      rw [Nat.cast_sub hj.le, Nat.cast_sub (Nat.succ_le_of_lt hj)]
      push_cast
      field_simp
      ring
    have h2 : √((Gs j).U / (Gs (j + 1)).U) ≤ t ^ (δ / 4) := by
      rw [hratio, Real.sqrt_eq_rpow, ← Real.rpow_mul (zero_le_one.trans hW1)]
      refine (Real.rpow_le_rpow (zero_le_one.trans hW1) hWt (by positivity)).trans ?_
      exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)
    refine (eLen_mulVec_le _ u).trans (mul_le_mul_of_nonneg_right (h1.trans ?_) (eLen_nonneg u))
    exact mul_le_mul hCTΛ h2 (Real.sqrt_nonneg _) hΛ0.le
  · intro u
    have h0 : N' ≠ 0 := by omega
    have h1 := (htwo 0 (by omega) n S V K hn hK hV (Gs N') (Gs N') (hlev N' le_rfl) rfl).2.2.2
    have h2 : (Gs N').U = 1 := by
      rw [hUj N' le_rfl]
      simp only [hZs, min_self, Nat.sub_self, Nat.cast_zero, zero_div, Real.rpow_zero]
    rw [h2, Real.one_rpow, mul_one] at h1
    have h3 : (Gs N').L β e E' K = ρ N' • (Gs N').A := by
      rw [hρne N' h0]
      rfl
    rw [h3] at h1
    exact (eLen_mulVec_le _ u).trans (mul_le_mul_of_nonneg_right h1 (eLen_nonneg u))

/-- The weights near the points of a region, on the good event of `GoodPatches`. -/
theorem weight_le_of_good {V : CellEnv d S} {L : Mat d} (hd : 1 ≤ d) (hL : L.det ≠ 0)
    (hL1 : HasRadiusGE L 1) {K t M δ C_G c_A GG : ℝ} (hK : 1 < K) (ht : 1 ≤ t)
    (hc_A : 0 < c_A) {y₀ : Vec d} {x : Sample d S}
    (hgood : ¬ ∃ k, (patch L k ∩ ellipsoid y₀ ((2 * K * t) ^ (M + 1) • 1)).Nonempty ∧
      (lossFactor K t C_G δ < (1 : ℝ≥0∞) ∨ ∃ z' ∈ patchCells L ((2 * K) ^ GG) k,
        ∃ z ∈ latticeBox 0 z', lossFactor K t C_G δ < ENNReal.ofReal (V.weight (x z)) ^ c_A))
    (hH1 : ∀ z, 1 ≤ V.weight (x z)) {mb : ℕ} (hGG : √d * (mb + 1) + 1 < (2 * K) ^ GG)
    {𝒰 : Set (Vec d)} (h𝒰 : 𝒰 ⊆ ellipsoid y₀ ((2 * K * t) ^ M • 1)) :
    ∀ y ∈ 𝒰, ∀ u ∈ latticeBox mb (cellIndex y),
      V.weight (x u) ≤ ((2 * K) ^ C_G * t ^ δ) ^ c_A⁻¹ := by
  intro y hy u hu
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  have hs : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  have hHbase : 0 ≤ (2 * K) ^ C_G * t ^ δ :=
    mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg ht0.le _)
  obtain ⟨k, hk⟩ := exists_mem_patch hd hL y
  have hk2 : y ∈ patch L k := ellipsoid_smul_subset _ _ zero_le_one one_le_two hk
  have hball : y ∈ ellipsoid y₀ ((2 * K * t) ^ (M + 1) • 1) := by
    have h1 : 1 ≤ 2 * K * t := one_le_mul_of_one_le_of_one_le h2K ht
    exact ellipsoid_smul_subset _ _ (Real.rpow_nonneg (zero_le_one.trans h1) _)
      (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) (h𝒰 hy)
  have hcell : u ∈ patchCells L ((2 * K) ^ GG) k := by
    refine ⟨0, fun i => by simp, ?_⟩
    rw [add_zero, mem_ellipsoid_smul_iff hL (Real.rpow_pos_of_pos h2K0 _)]
    rw [mem_ellipsoid_smul_iff hL one_pos] at hk
    have h9 := eLen_intVec_sub_le hu
    have h13 : eLen (L⁻¹ *ᵥ (intVec u - y)) ≤ √d * (mb + 1) := by
      have h14 := eLen_inv_mulVec_le_div one_pos hL1 hL (intVec u - y)
      rw [div_one] at h14
      exact h14.trans h9
    have h15 : intVec u - patchCenter L k = (intVec u - y) + (y - patchCenter L k) := by abel
    rw [h15, mulVec_add]
    refine (eLen_add_le _ _).trans_lt ?_
    linarith
  have h1 : ¬ lossFactor K t C_G δ < ENNReal.ofReal (V.weight (x u)) ^ c_A := fun h =>
    hgood ⟨k, ⟨y, hk2, hball⟩, Or.inr ⟨u, hcell, u,
      Finset.mem_Icc.2 ⟨fun a => by simp, fun a => by simp⟩, h⟩⟩
  have h2 := le_of_not_gt h1
  have h3 := hH1 u
  rw [ENNReal.ofReal_rpow_of_pos (lt_of_lt_of_le one_pos h3), lossFactor,
    ENNReal.ofReal_le_ofReal_iff hHbase] at h2
  have h4 := Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans h3) _) h2 (inv_nonneg.2 hc_A.le)
  rwa [← Real.rpow_mul (zero_le_one.trans h3), mul_inv_cancel₀ hc_A.ne', Real.rpow_one] at h4

end HDHC.CompactK10
