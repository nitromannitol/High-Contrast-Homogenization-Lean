module

public import HDHC.Defs.Compact.FirstList
public import HDHC.Proofs.Compact.CutoffDerivatives
public import HDHC.Proofs.Compact.FieldMeasurable
public import HDHC.Proofs.Compact.ListGeometry
public import HDHC.Proofs.Compact.MeanPotential
public import HDHC.Proofs.Compact.PointwiseLoads
public import HDHC.Statements.Compact.FieldRegularity

/-!
# The loads of the chain: smoothness, measurability, and the cutoff
-/

@[expose] public section

open MeasureTheory Matrix HDHC.CompactK2 HDHC.MeanPotential
open scoped ENNReal ContDiff

namespace HDHC

namespace TrialLoad

variable {d n : ℕ} {S : Type*}

theorem form_neg (F : Level d n S) (b : BlockVec d) : F.form (-b) = F.form b := by
  have h1 : (-b).2 - F.Km *ᵥ (-b).1 = -(b.2 - F.Km *ᵥ b.1) := by
    rw [Prod.fst_neg, Prod.snd_neg, mulVec_neg]; abel
  simp only [Level.form, meanForm, h1]
  simp only [Prod.fst_neg, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]

theorem chainTerm_sign_sq {m : ℕ} (L : Fin (m + 1) → Mat d) (K : Fin m → Bool → Mat d)
    (k : Option (Fin m × Bool)) : (chainTerm L K k).sign = 1 ∨ (chainTerm L K k).sign = -1 := by
  rcases k with _ | ⟨i, _ | _⟩ <;> simp [chainTerm]

/-- A sign does not change the price of a derivative. -/
theorem form_coordDeriv_sign (F : Level d n S) (L : Mat d) {k : ℕ} (j : Fin k → Fin d) {t : ℝ}
    (ht : t = 1 ∨ t = -1) {g : Vec d → BlockVec d} (hg : ContDiff ℝ ∞ g) (y : Vec d) :
    F.form (coordDeriv L j (fun y => t • g y) y) = F.form (coordDeriv L j g y) := by
  have h : coordDeriv L j (fun y => t • g y) y = t • coordDeriv L j g y :=
    coordDeriv_clm L j hg (t • ContinuousLinearMap.id ℝ (BlockVec d)) y
  rw [h]
  rcases ht with rfl | rfl
  · rw [one_smul]
  · rw [neg_one_smul, form_neg]

/-- The functions `φ` and `σ` of one difference `(I - P') P` are smooth for every sample. -/
theorem contDiff_term (hFR : FieldRegularity.Stmt) (hd : 1 ≤ d) {ρ χ : Vec d → ℝ} (hρ : IsBump ρ)
    (hχ : IsBump χ) {L L' : Mat d} (hL : L.PosDef) (hL' : L'.PosDef) (K' : Mat d) (a c : Vec d)
    (v : Contact d n → ℝ) (H : (Fin d → ℤ) → Terminal d n → ℝ) :
    ContDiff ℝ ∞ (meanDiff χ (some L) L' (potential a v)) ∧
      ContDiff ℝ ∞ (driftField χ (some L) K' (vecGrad (potential a v)) (fluxField ρ c H)) ∧
      ∀ i j, ContDiff ℝ ∞ fun y => skewPotential χ L'
        (driftField χ (some L) K' (vecGrad (potential a v)) (fluxField ρ c H)) y i j := by
  obtain ⟨h1, h2⟩ := hFR d n ρ hd hρ
  obtain ⟨hΦ, hF⟩ := h1 a v
  have hJ := (h2 c H).1
  have hP : ContDiff ℝ ∞ (kernelMean χ L (potential a v)) :=
    contDiff_kernelMean hχ hL hΦ.continuous.locallyIntegrable
  have hKF : LocallyIntegrable fun y => K' *ᵥ vecGrad (potential a v) y := by
    let T : Vec d →L[ℝ] Vec d := LinearMap.toContinuousLinearMap (Matrix.toLin' K')
    intro x
    obtain ⟨U, hU, hi⟩ := hF x
    exact ⟨U, hU, T.integrable_comp hi⟩
  have hD : ContDiff ℝ ∞ (driftField χ (some L) K' (vecGrad (potential a v)) (fluxField ρ c H)) :=
    contDiff_kernelMean hχ hL (hJ.continuous.locallyIntegrable.sub hKF)
  exact ⟨hP.sub (contDiff_kernelMean hχ hL' hP.continuous.locallyIntegrable), hD,
    fun i j => contDiff_skewPotential hχ hL' hD i j⟩

/-- The load of one term, for smooth `φ`, `σ` and `θ`. -/
theorem contDiff_load {φ θ : Vec d → ℝ} {σ : Vec d → Mat d} (K' : Mat d) (hφ : ContDiff ℝ ∞ φ)
    (hσ : ∀ i j, ContDiff ℝ ∞ fun y => σ y i j) (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ fun y => ((φ y • vecGrad θ y,
      φ y • (K' *ᵥ vecGrad θ y) + σ y *ᵥ vecGrad θ y) : BlockVec d) := by
  have h1 : ContDiff ℝ ∞ (vecGrad θ) := contDiff_vecGrad_of_smooth hθ
  have h2 : ContDiff ℝ ∞ fun y => K' *ᵥ vecGrad θ y :=
    (LinearMap.toContinuousLinearMap (Matrix.toLin' K')).contDiff.comp h1
  have h3 : ContDiff ℝ ∞ fun y => σ y *ᵥ vecGrad θ y :=
    contDiff_pi.2 fun i => by
      simp only [mulVec, dotProduct]
      exact ContDiff.sum fun j _ => (hσ i j).mul (contDiff_pi.1 h1 j)
  exact (hφ.smul h1).prodMk ((hφ.smul h2).add h3)

theorem eLen_single (i : Fin d) : eLen (Pi.single i (1 : ℝ) : Vec d) = 1 := by
  have h : eLen (Pi.single i (1 : ℝ) : Vec d) ^ 2 = 1 := by
    rw [← vecNormSq_eq_eLen_sq]
    simp [vecNormSq, vecDot, Pi.single_apply]
  nlinarith [eLen_nonneg (Pi.single i (1 : ℝ) : Vec d)]

/-- The hypothesis of `PotentialPrice` on the cutoff `θ`, for a level of the first list. -/
theorem cutoff_bounds {F Z : Level d n S} {β e E K R A : ℝ} {x₀ : Vec d} {m₀ : ℕ} {θ : Vec d → ℝ}
    (hd : 1 ≤ d) (hK : 1 < K) (hA : 0 ≤ A) (hR : 0 < R) (hF : F.A.PosDef)
    (hθ : IsCutoff (R • F.A) x₀ (m₀ + d + 3) θ)
    (hL : ∀ v, eLen ((R • F.A)⁻¹ *ᵥ (Z.L β e E K *ᵥ v)) ≤ (2 * K) ^ A * eLen v)
    (hZ : ∀ v, eLen (F.A⁻¹ *ᵥ (Z.A *ᵥ v)) ≤ (2 * K) ^ A * eLen v)
    (h1 : ∀ v, eLen (F.A⁻¹ *ᵥ v) ≤ (2 * K) ^ A * eLen v) (y : Vec d) {k : ℕ}
    (hk : k ≤ m₀ + d + 1) (j : Fin k → Fin d) :
    √(vecNormSq (coordDeriv (Z.L β e E K) j (fun y' => Z.A *ᵥ vecGrad θ y') y)) ≤
        (2 * K) ^ (d + (d + A) * ((m₀ + d + 3 : ℕ) : ℝ)) / R ∧
      ∀ i, √(vecNormSq (coordDeriv (Z.L β e E K) j (fun y' => Z.A *ᵥ hessCol θ i y') y)) ≤
        (2 * K) ^ (d + (d + A) * ((m₀ + d + 3 : ℕ) : ℝ)) / (R * R) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hK0 : 0 < 2 * K := by linarith
  set P : ℝ := d * (2 * K) ^ A with hP
  have hP1 : 1 ≤ P := one_le_mul_of_one_le_of_one_le hd1 (Real.one_le_rpow (by linarith) hA)
  have hinv : ∀ v, eLen ((R • F.A)⁻¹ *ᵥ v) = eLen (F.A⁻¹ *ᵥ v) / R := fun v => by
    rw [inv_smul_mat hR.ne' hF.det_pos.ne'.isUnit, smul_mulVec, eLen_smul,
      abs_of_pos (inv_pos.2 hR), div_eq_inv_mul]
  have hdet : (R • F.A).det ≠ 0 := (hF.smul hR).det_pos.ne'
  have hPR : ∀ {t : ℝ}, t ≤ (2 * K) ^ A → d * (t / R) ≤ P / R := fun {t} ht => by
    rw [hP, mul_div_assoc]; gcongr
  obtain ⟨g1, g2⟩ := hθ.potential_bounds (L := Z.L β e E K) (A := Z.A) (h := m₀ + d + 1) (P := P)
    hdet (by omega) (psdSqrt_transpose _) hR hP1
    (fun i => by have h := hL (Pi.single i 1); rw [eLen_single, mul_one] at h; rw [hP]; gcongr)
    (fun i => by
      have h := hZ (Pi.single i 1); rw [eLen_single, mul_one] at h; rw [hinv]; exact hPR h)
    (fun i => by
      have h := h1 (Pi.single i 1); rw [eLen_single, mul_one] at h; rw [hinv]; exact hPR h) y hk j
  have hΘ : d * P ^ (m₀ + d + 1 + 2) ≤ (2 * K) ^ (d + (d + A) * ((m₀ + d + 3 : ℕ) : ℝ)) := by
    have h2 : (d : ℝ) ≤ (2 * K) ^ (d : ℝ) := HDHC.le_two_mul_rpow hK hd1
    have h3 : P ≤ (2 * K) ^ (d + A) := by rw [hP, Real.rpow_add hK0]; gcongr
    rw [Real.rpow_add hK0, Real.rpow_mul hK0.le,
      Real.rpow_natCast _ (m₀ + d + 3)]
    gcongr
  exact ⟨g1.trans (by gcongr), fun i => (g2 i).trans (by gcongr)⟩

end TrialLoad

end HDHC
