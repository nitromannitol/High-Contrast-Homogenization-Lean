module

public import HDHC.Proofs.Compact.SmoothedGradient.Loads
public import HDHC.Proofs.Compact.SmoothedGradient.Pointwise

/-!
# The smoothed gradient at one point

Helper for `SmoothedGradient.Stmt`: the geometry of the lower level `W`, and the bound of `|∂^α_{rA}
A ∇P b (x)|²` by the local energies of the cells near `x`, for a sample on the good event.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.CompactK10

open CompactK2

variable {d n : ℕ} {S : Type} [MeasurableSpace S]

theorem chain_U_le {V : CellEnv d S} {κ c : ℝ} : ∀ {N : ℕ} {F G : Level d n S},
    IsChainBelow V κ c N F G → G.U ≤ F.U
  | 0, F, G, h => by
    have h' : G = F := h
    rw [h']
  | _ + 1, _, _, ⟨_, _, h1, h2⟩ => (chain_U_le h2).trans h1.le

theorem hasRadiusGE_mono {L : Mat d} {ρ ρ' : ℝ} (h : HasRadiusGE L ρ) (h0 : 0 ≤ ρ')
    (h1 : ρ' ≤ ρ) : HasRadiusGE L ρ' := fun w =>
  (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 2)
    (by rw [vecNormSq_eq_eLen_sq]; positivity)).trans (h w)

theorem hasRadiusGE_smul {L : Mat d} {ρ a : ℝ} (h : HasRadiusGE L ρ) (ha : 1 ≤ a) :
    HasRadiusGE (a • L) ρ := by
  intro w
  refine (h w).trans ?_
  rw [smul_mulVec, vecNormSq_eq_eLen_sq, vecNormSq_eq_eLen_sq, eLen_smul,
    abs_of_nonneg (zero_le_one.trans ha)]
  exact pow_le_pow_left₀ (eLen_nonneg _) (le_mul_of_one_le_left (eLen_nonneg _) ha) 2

omit [MeasurableSpace S] in
/-- The form of a level on `(0, q A e_i)` is `q²`. -/
theorem form_A_single (W : Level d n S) (hU : 1 ≤ W.U) (hT : W.T.PosDef) (hA : W.A.PosDef)
    (e : Fin d) (q : ℝ) : W.form (0, q • (W.A *ᵥ Pi.single e 1)) = q ^ 2 := by
  have hU0 : 0 < √W.U := Real.sqrt_pos.2 (lt_of_lt_of_le one_pos hU)
  have hM : W.M.PosSemidef := hT.posSemidef.smul hU0.le
  have hAA : W.A * W.A = W.M := psdSqrt_mul_self hM
  have hdet : IsUnit W.A.det := isUnit_iff_ne_zero.2 hA.det_pos.ne'
  have hTeq : W.T = (√W.U)⁻¹ • (W.A * W.A) := by
    rw [hAA, Level.M, smul_smul, inv_mul_cancel₀ hU0.ne', one_smul]
  have hTinv : W.T⁻¹ = √W.U • (W.A⁻¹ * W.A⁻¹) := by
    refine inv_eq_left_inv ?_
    rw [hTeq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hU0.ne', one_smul,
      Matrix.mul_assoc, ← Matrix.mul_assoc W.A⁻¹ W.A W.A, nonsing_inv_mul _ hdet, Matrix.one_mul,
      nonsing_inv_mul _ hdet]
  have hAs : W.Aᵀ = W.A := psdSqrt_transpose _
  set a : Vec d := W.A *ᵥ Pi.single e 1 with ha
  have h1 : (W.A⁻¹ * W.A⁻¹) *ᵥ a = W.A⁻¹ *ᵥ Pi.single e 1 := by
    rw [ha, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.mul_one]
  have h2 : a ⬝ᵥ (W.A⁻¹ *ᵥ Pi.single e 1) = 1 := by
    have h3 : a = (Pi.single e 1 : Vec d) ᵥ* W.A := by
      rw [ha]
      conv_lhs => rw [← hAs]
      rw [mulVec_transpose]
    rw [h3, ← dotProduct_mulVec, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec,
      single_dotProduct, one_mul, Pi.single_eq_same]
  unfold Level.form meanForm
  simp only [mulVec_zero, dotProduct_zero, sub_zero, zero_add]
  rw [hTinv, smul_mulVec, mulVec_smul, h1, smul_dotProduct, dotProduct_smul, dotProduct_smul, h2]
  simp only [smul_eq_mul, mul_one]
  field_simp

/-- The geometry of the lower level. -/
structure LowerGeom (W : Level d n S) (S₀ ρ Λc : ℝ) : Prop where
  radius_pos : 0 < S₀
  one_le_rho : 1 ≤ ρ
  posDef : W.A.PosDef
  transpose_A : W.Aᵀ = W.A
  radius : ∀ r, S₀ ≤ r → HasRadiusGE (r • W.A) ρ
  column : ∀ e : Fin d, eLen (W.A *ᵥ Pi.single e 1) / ρ ≤ Λc
  reach : ∀ u : Vec d, eLen (W.A *ᵥ u) ≤ Λc * √W.U * eLen u

theorem lowerGeom {𝔟 : CompactBase} {E₀ : ℝ → ℝ → ℝ} (hth : IsThreshold d 𝔟 E₀) {β e c E C₂ K : ℝ}
    (hd : 3 ≤ d) (hsh : IsShape β e) (hc : 1 ≤ c) (hE : E₀ e c ≤ E)
    {V : CellEnv d S} [StandardBorelSpace S] (hn : 1 ≤ n) (hK : 1 < K) (hV : IsCellEnv 𝔟 K V)
    {W : Level d n S} (hW : IsLevel V c W)
    (hC₂ : ∀ F G : Level d n S, IsLevel V c F → IsChainBelow V 𝔟.compare c 0 F G →
      opNorm (F.L β e E K) ≤ (2 * K) ^ (C₂ + E) * F.U ^ (β + 1 / 2)) :
    LowerGeom W (W.radius β e E K) (10 * d * W.U ^ β) ((2 * K) ^ (C₂ + E)) := by
  obtain ⟨h1, h2, -⟩ := hth.one_level β e c E hsh hc hE n S V K hn hK hV W hW
  have hU := hW.one_le
  have hU0 : 0 < W.U := lt_of_lt_of_le one_pos hU
  have hβ : 0 ≤ β := by linarith [hsh.half_lt]
  have hUβ : 1 ≤ W.U ^ β := Real.one_le_rpow hU hβ
  have hUβ0 : 0 < W.U ^ β := lt_of_lt_of_le one_pos hUβ
  set S₀ := W.radius β e E K with hS₀
  have hS₀0 : 0 < S₀ := lt_of_lt_of_le hUβ0 h1
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hρ1 : 1 ≤ 10 * d * W.U ^ β := by nlinarith
  have h3 : HasRadiusGE (S₀ • W.A) (10 * d * W.U ^ β) := h2
  have hA : W.A.PosDef := posDef_of_hasRadiusGE W (hasRadiusGE_mono h3 zero_le_one hρ1)
  have hsqrt : √W.U ≤ W.U ^ β := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hU hsh.half_lt.le
  have h4 := hC₂ W W hW rfl
  have hreach : ∀ u : Vec d, eLen (W.A *ᵥ u) ≤ (2 * K) ^ (C₂ + E) * √W.U * eLen u := by
    intro u
    have h5 := eLen_mulVec_le (W.L β e E K) u
    have h6 : W.L β e E K = S₀ • W.A := rfl
    rw [h6, smul_mulVec, eLen_smul, abs_of_pos hS₀0, ← h6] at h5
    have h7 : W.U ^ (β + 1 / 2) = W.U ^ β * √W.U := by
      rw [Real.rpow_add hU0, Real.sqrt_eq_rpow]
    have h8 : S₀ * eLen (W.A *ᵥ u) ≤ W.U ^ β * ((2 * K) ^ (C₂ + E) * √W.U * eLen u) := by
      refine h5.trans ((mul_le_mul_of_nonneg_right h4 (eLen_nonneg u)).trans_eq ?_)
      rw [h7]
      ring
    have h9 : W.U ^ β * eLen (W.A *ᵥ u) ≤ S₀ * eLen (W.A *ᵥ u) :=
      mul_le_mul_of_nonneg_right h1 (eLen_nonneg _)
    exact le_of_mul_le_mul_left (h9.trans h8) hUβ0
  refine ⟨hS₀0, hρ1, hA, psdSqrt_transpose _, fun r hr => ?_, fun i => ?_, hreach⟩
  · have h5 : r • W.A = (r / S₀) • (S₀ • W.A) := by
      rw [smul_smul, div_mul_cancel₀ r hS₀0.ne']
    rw [h5]
    exact hasRadiusGE_smul h3 ((one_le_div hS₀0).2 hr)
  · have h5 := hreach (Pi.single i 1)
    rw [eLen_single, mul_one] at h5
    rw [div_le_iff₀ (lt_of_lt_of_le one_pos hρ1)]
    refine h5.trans (mul_le_mul_of_nonneg_left (hsqrt.trans ?_)
      (Real.rpow_nonneg (by linarith) _))
    exact le_mul_of_one_le_left hUβ0.le (by linarith)

/-- The bound at one point, for a sample on the good event. -/
theorem vecNormSq_smoothed_le (hKD : KernelDerivative.Stmt) (hd : 1 ≤ d) {χ₀ : Vec d → ℝ}
    (hχ : IsBump χ₀) (hχs : HasCompactSupport χ₀) {V : CellEnv d S} {F W : Level d n S}
    {m : Sample d S → Contact d n → ℝ} {x : Sample d S} {t : ℝ} (ht : 0 < t) (hF0 : 0 < F.U)
    (hW1 : 1 ≤ W.U) (hWT : W.T.PosDef) {S₀ ρ Λc : ℝ} (hgeo : LowerGeom W S₀ ρ Λc)
    (hΛc1 : 1 ≤ Λc) {r : ℝ} (hr : S₀ ≤ r) {Γ Λz c₁ Mφ σ : ℝ} (hΓ : 1 ≤ Γ) (hΛz : 0 ≤ Λz)
    (hc₁ : 0 ≤ c₁) {A : (Fin d → ℤ) → CellMap d n} (hm : ∀ y, 0 ≤ m x y)
    (hn0 : ∀ z, IsNetwork (F.field x z)) (hi0 : ∀ z, IsIrreducible (F.field x z))
    (hAn : ∀ z, IsNetwork (A z)) (hAi : ∀ z, IsIrreducible (A z)) (hσ : σ = 1 ∨ σ = -1)
    (hQ : ∀ z (f' k' : Terminal d n → ℝ),
      unitPrice F.U (A z) f' k' = unitPrice F.U (F.field x z) f' (σ • k'))
    (hEn : ∀ z (v' : Contact d n → ℝ), cellE A z v' = cellE (F.field x) z v')
    {h : ℕ} (h1h : 1 ≤ h) {Y : LoadFamily d n S} {Z : (Fin d → ℤ) → Sample d S → ℝ≥0∞}
    (hcorr : ∀ k b, IsLoadField h b →
      IsCorrection (patchCells (S₀ • W.A) Γ k) (Y.volt k b x) (Y.current k b x))
    (hzero : ∀ k b, IsLoadField h b → Disjoint (patch (S₀ • W.A) k) (tsupport b) →
      Y.volt k b x = 0 ∧ Y.current k b x = 0)
    (hload : ∀ b, IsLoadField h b →
      massCost V F (m x) t 0 x b (Y.sumVolt b x) (Y.sumCurrent b x) ≤
        ∑' k, Z k x * patchIntegral W.form (S₀ • W.A) h b k)
    (x' : Vec d)
    (hZ : ∀ k, (∃ y ∈ patch (S₀ • W.A) k, y ∈ ellipsoid x' ((1 : ℝ) • (r • W.A))) →
      Z k x ≤ ENNReal.ofReal Λz)
    (hmean : ∀ z ∈ cellsMeeting (ellipsoid x' ((1 : ℝ) • (r • W.A))),
      ∀ g' : Terminal d n → ℝ, areaNormSq (fun a => g' a - areaMean g') ≤
        c₁ * Λz * F.U * energy (F.field x z) g')
    {k : ℕ} (j : Fin k → Fin d)
    (hMφ : ∀ i' ≤ h, ∀ u, ‖iteratedFDeriv ℝ i' (coordDeriv 1 j χ₀) u‖ ≤ Mφ)
    {v f : Contact d n → ℝ} {l k₁ : (Fin d → ℤ) → Terminal d n → ℝ} {O : Set (Vec d)}
    (hsol : SolvesLoaded F.U A (m x) v f l k₁ O) (N : Finset (Fin d → ℤ))
    (hN : ∀ z, z ∈ N ↔ z ∈ cellsMeeting (ellipsoid x' ((Γ + 3) • (r • W.A))))
    (hNO : ∀ z ∈ N, z ∈ cellsMeeting O) :
    vecNormSq (coordDeriv (r • W.A) j
        (fun y' => W.A *ᵥ vecGrad (kernelMean χ₀ (r • W.A) (cellStep v)) y') x') ≤
      d * (Mφ ^ 2 * (32 * costConst d h + 2 * errConst d * c₁)) * Λc ^ 2 * Λz * F.U /
        (r • W.A).det * ∑ z ∈ N, cellData F.U t A (m x) v f l k₁ z := by
  have hr0 : 0 < r := hgeo.radius_pos.trans_le hr
  have hLρ : HasRadiusGE (r • W.A) ρ := hgeo.radius r hr
  have hL1 : HasRadiusGE (r • W.A) 1 := hasRadiusGE_mono hLρ zero_le_one hgeo.one_le_rho
  have hLp : (r • W.A).PosDef := hgeo.posDef.smul hr0
  have hdet : 0 < (r • W.A).det := hLp.det_pos
  have hρ0 : 0 < ρ := lt_of_lt_of_le one_pos hgeo.one_le_rho
  set φ := coordDeriv 1 j χ₀ with hφdef
  have hφ : ContDiff ℝ ∞ φ := contDiff_coordDeriv_one' hχ.contDiff j
  have hφs : tsupport φ ⊆ ellipsoid 0 1 := (tsupport_coordDeriv_one_subset j).trans hχ.support
  have hφ1 : ∀ u, ‖fderiv ℝ φ u‖ ≤ Mφ := by
    intro u
    rw [← norm_iteratedFDeriv_one]
    exact hMφ 1 h1h u
  set H := ∑ z ∈ N, cellData F.U t A (m x) v f l k₁ z with hH
  have hH0 : 0 ≤ H := Finset.sum_nonneg fun z _ => cellData_nonneg hAn hAi ht.le hm hsol.1 z
  set Q : ℝ := Mφ ^ 2 * (32 * costConst d h + 2 * errConst d * c₁) with hQdef
  have h1sub : ∀ z ∈ cellsMeeting (ellipsoid x' ((1 : ℝ) • (r • W.A))), z ∈ N := by
    rintro z ⟨q, hq, hz⟩
    exact (hN z).2 ⟨q, hq, ellipsoid_smul_subset x' _ zero_le_one (by linarith) hz⟩
  have hcomp : ∀ e : Fin d,
      (coordDeriv (r • W.A) j
          (fun y' => W.A *ᵥ vecGrad (kernelMean χ₀ (r • W.A) (cellStep v)) y') x' e) ^ 2
        ≤ Q * Λc ^ 2 * Λz * F.U / (r • W.A).det * H := by
    intro e
    have hrep := coordDeriv_smoothed hKD hd hχ hχs hgeo.transpose_A hr0.ne' hLp v j x' e
    have hcost := sum_cost_le (h := h) (F := F) (W := W) (V := V) (m := m) (Y := Y)
      (Z := Z) (x := x) (t := t) (Γ := Γ) (a := S₀) (r := r) (Λz := Λz) (Mφ := Mφ) (σ := σ)
      (w := W.A *ᵥ Pi.single e 1) hd ht hΓ hgeo.radius_pos hr hΛz hσ hm hn0 hi0
      hdet (hgeo.posDef.smul hgeo.radius_pos).det_pos.ne' hcorr hzero hload x' hZ hφ hφs hMφ
      (fun q => form_A_single W hW1 hWT hgeo.posDef e q) N (fun z hz => (hN z).2 hz)
    have hp := sq_integral_testFun_le (U := F.U) (t := t) (Λw := c₁ * Λz) (Λc := Λc)
      (A₀ := F.field x) (A := A) (L := r • W.A) (w := W.A *ᵥ Pi.single e 1) (x := x') (σ := σ)
      (ρ := ρ) hF0 ht (mul_nonneg hc₁ hΛz) hn0 hAn hAi hσ hQ hEn hL1 hdet hρ0 hLρ
      (hgeo.column e) hφ hφs hφ1 hm hsol N hNO h1sub hmean hcost.1 hcost.2
    rw [hrep, neg_sq]
    refine hp.trans ?_
    rw [← hH]
    have hC0 := costConst_nonneg hd h
    have h1 : 32 * (Λz * costConst d h * Mφ ^ 2 / (r • W.A).det) +
        2 * errConst d * Mφ ^ 2 * Λc ^ 2 * (c₁ * Λz) / (r • W.A).det ≤
          Q * Λc ^ 2 * Λz / (r • W.A).det := by
      have h2 : 0 ≤ 32 * Λz * costConst d h * Mφ ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hΛz) hC0) (sq_nonneg _)
      have h3 := mul_le_mul_of_nonneg_left (one_le_pow₀ hΛc1 (n := 2)) h2
      rw [← mul_div_assoc, ← add_div]
      refine div_le_div_of_nonneg_right ?_ hdet.le
      rw [hQdef]
      linear_combination h3
    refine (mul_le_mul_of_nonneg_left h1 (mul_nonneg hF0.le hH0)).trans_eq ?_
    ring
  set F' := coordDeriv (r • W.A) j
    (fun y' => W.A *ᵥ vecGrad (kernelMean χ₀ (r • W.A) (cellStep v)) y') x'
  have h2 : vecNormSq F' = ∑ e, F' e ^ 2 := by
    unfold vecNormSq vecDot
    exact Finset.sum_congr rfl fun e _ => (sq (F' e)).symm
  rw [h2]
  refine (Finset.sum_le_sum fun e _ => hcomp e).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end HDHC.CompactK10
