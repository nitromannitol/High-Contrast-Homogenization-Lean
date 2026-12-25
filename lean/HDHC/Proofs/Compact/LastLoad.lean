module

public import HDHC.Proofs.Compact.ChainMoments
public import HDHC.Proofs.Compact.Leibniz

/-!
# The last load: price and moment

The load `-θ (PF, PJ)` at the last level `W = U^{1-η}` of the first list: its mean price comes from
GAIN, its higher moment from the first two clauses of `PotentialMoments`.
-/

@[expose] public section

open MeasureTheory Matrix HDHC.CompactK2 HDHC.MeanPotential
open scoped ENNReal ContDiff

namespace HDHC

namespace TrialLoad

variable {d n : ℕ} {S : Type*}

/-- The means `(PF, PJ)`. -/
noncomputable def lastField (F : Level d n S) (ρ χ : Vec d → ℝ) (L : Mat d) (b : BlockVec d)
    (u₁ u₂ : Sample d S → Contact d n → ℝ) (x : Sample d S) (y : Vec d) : BlockVec d :=
  (kernelMean χ L (minGrad b u₁ u₂ x) y, kernelMean χ L (minFlux F ρ b u₁ u₂ x) y)

theorem load_none (hFR : FieldRegularity.Stmt) (hd : 1 ≤ d) (F : Level d n S) (β e E K : ℝ)
    (N₁ : ℕ) (G : ℕ → Level d n S) {ρ χ : Vec d → ℝ} (hρ : IsBump ρ) (hχ : IsBump χ)
    (θ : Vec d → ℝ) (b : BlockVec d) (u₁ u₂ : Sample d S → Contact d n → ℝ)
    (hL : ((G N₁).L β e E K).PosDef) (x : Sample d S) :
    (listCut F β e E K N₁ G ρ χ θ b u₁ u₂ x).load none = fun y => (-1 : ℝ) •
      (θ y • lastField F ρ χ ((G N₁).L β e E K) b u₁ u₂ x y) := by
  funext y
  have hΦ := ((hFR d n ρ hd hρ).1 b.1 (u₁ x + u₂ x)).1
  have h1 : vecGrad (kernelMean χ ((G N₁).L β e E K) (potential b.1 (u₁ x + u₂ x))) y =
      kernelMean χ ((G N₁).L β e E K) (minGrad b u₁ u₂ x) y :=
    congrFun (vecGrad_kernelMean hχ hL hΦ) y
  have h2 : (listCut F β e E K N₁ G ρ χ θ b u₁ u₂ x).load none y = -θ y •
      (vecGrad (kernelMean χ ((G N₁).L β e E K) (potential b.1 (u₁ x + u₂ x))) y,
        kernelMean χ ((G N₁).L β e E K) (minFlux F ρ b u₁ u₂ x) y) := rfl
  rw [h2, h1, smul_smul, neg_one_mul]
  rfl

section
variable [MeasurableSpace S] {ρ χ : Vec d → ℝ} {L : Mat d}

omit [MeasurableSpace S] in
theorem locallyIntegrable_fields (hFR : FieldRegularity.Stmt) (hd : 1 ≤ d) (F : Level d n S)
    (hρ : IsBump ρ) (b : BlockVec d) (u₁ u₂ : Sample d S → Contact d n → ℝ) (x : Sample d S) :
    LocallyIntegrable (minGrad b u₁ u₂ x) ∧ LocallyIntegrable (minFlux F ρ b u₁ u₂ x) :=
  ⟨((hFR d n ρ hd hρ).1 b.1 (u₁ x + u₂ x)).2,
    ((hFR d n ρ hd hρ).2 b.2 _).1.continuous.locallyIntegrable⟩

omit [MeasurableSpace S] in
theorem contDiff_lastField (hFR : FieldRegularity.Stmt) (hd : 1 ≤ d) (F : Level d n S)
    (hρ : IsBump ρ) (hχ : IsBump χ) (hL : L.PosDef) (b : BlockVec d)
    (u₁ u₂ : Sample d S → Contact d n → ℝ) (x : Sample d S) :
    ContDiff ℝ ∞ (lastField F ρ χ L b u₁ u₂ x) := by
  obtain ⟨h1, h2⟩ := locallyIntegrable_fields hFR hd F hρ b u₁ u₂ x
  exact (contDiff_kernelMean hχ hL h1).prodMk (contDiff_kernelMean hχ hL h2)

theorem measurable_lastField (hFR : FieldRegularity.Stmt) (hd : 1 ≤ d) (F : Level d n S)
    (hρ : IsBump ρ) (hχ : IsBump χ) (L : Mat d) {b : BlockVec d}
    {u₁ u₂ : Sample d S → Contact d n → ℝ} (hJm : ∀ y, Measurable fun x => minFlux F ρ b u₁ u₂ x y)
    (hFm : Measurable (fun q : Sample d S × Vec d => minGrad b u₁ u₂ q.1 q.2)) (y : Vec d) :
    Measurable fun x => lastField F ρ χ L b u₁ u₂ x y := by
  have hreg := hFR d n ρ hd hρ
  have hJm' : Measurable (Function.uncurry (minFlux F ρ b u₁ u₂)) :=
    measurable_uncurry_of_continuous (fun x => (hreg.2 _ _).1.continuous) hJm
  have hχm : Measurable χ := hχ.contDiff.continuous.measurable
  exact (measurable_kernelMean hχm L hFm).of_uncurry_right.prodMk
    (measurable_kernelMean hχm L hJm').of_uncurry_right

/-- The price of a derivative of `(PF, PJ)` in terms of `PF` and `P(J - KF)`. -/
theorem form_lastField (hFR : FieldRegularity.Stmt) (hd : 1 ≤ d) (F : Level d n S)
    {V : CellEnv d S} {c : ℝ} {W : Level d n S} (hW : IsLevel V c W) (hρ : IsBump ρ)
    (hχ : IsBump χ) (hL : L.PosDef) (b : BlockVec d) (u₁ u₂ : Sample d S → Contact d n → ℝ)
    (x : Sample d S) {k : ℕ} (J : Fin k → Fin d) (y : Vec d) :
    W.form (coordDeriv L J (lastField F ρ χ L b u₁ u₂ x) y) =
      vecNormSq (W.A *ᵥ coordDeriv L J (kernelMean χ L (minGrad b u₁ u₂ x)) y) / W.U +
        vecNormSq (W.A⁻¹ *ᵥ coordDeriv L J (kernelMean χ L
          fun y => minFlux F ρ b u₁ u₂ x y - W.Km *ᵥ minGrad b u₁ u₂ x y) y) := by
  obtain ⟨h1, h2⟩ := locallyIntegrable_fields hFR hd F hρ b u₁ u₂ x
  have hs := contDiff_lastField hFR hd F hρ hχ hL b u₁ u₂ x
  let T : Vec d →L[ℝ] Vec d := LinearMap.toContinuousLinearMap (Matrix.toLin' W.Km)
  let D : BlockVec d →L[ℝ] Vec d :=
    ContinuousLinearMap.snd ℝ (Vec d) (Vec d) - T.comp (ContinuousLinearMap.fst ℝ (Vec d) (Vec d))
  have hT : LocallyIntegrable fun y => T (minGrad b u₁ u₂ x y) := by
    intro z
    obtain ⟨U, hU, hi⟩ := h1 z
    exact ⟨U, hU, T.integrable_comp hi⟩
  have e1 : (coordDeriv L J (lastField F ρ χ L b u₁ u₂ x) y).1 =
      coordDeriv L J (kernelMean χ L (minGrad b u₁ u₂ x)) y :=
    (coordDeriv_clm L J hs (ContinuousLinearMap.fst ℝ (Vec d) (Vec d)) y).symm
  have e3 : (fun y => D (lastField F ρ χ L b u₁ u₂ x y)) = kernelMean χ L
      fun y => minFlux F ρ b u₁ u₂ x y - W.Km *ᵥ minGrad b u₁ u₂ x y := by
    funext z
    have h3 := kernelMean_sub hχ hL h2 hT z
    have h4 := clm_kernelMean T hχ hL h1 z
    change kernelMean χ L (minFlux F ρ b u₁ u₂ x) z - T (kernelMean χ L (minGrad b u₁ u₂ x) z) = _
    rw [h4]
    exact h3.symm
  have e2 := coordDeriv_clm L J hs D y
  rw [e3] at e2
  rw [form_eq_sq hW, e1, e2]
  congr 3
  change _ = (coordDeriv L J (lastField F ρ χ L b u₁ u₂ x) y).2 -
    W.Km *ᵥ (coordDeriv L J (lastField F ρ χ L b u₁ u₂ x) y).1
  rw [e1]

end

/-- The derivatives of the cutoff in the coordinates of a level of the first list. -/
theorem cutoff_deriv_le {F Z : Level d n S} {β e E K R A : ℝ} {x₀ : Vec d} {m₀ : ℕ}
    {θ : Vec d → ℝ} (hd : 1 ≤ d) (hK : 1 < K) (hA : 0 ≤ A) (hR : 0 < R) (hF : F.A.PosDef)
    (hθ : IsCutoff (R • F.A) x₀ (m₀ + d + 3) θ)
    (hL : ∀ v, eLen ((R • F.A)⁻¹ *ᵥ (Z.L β e E K *ᵥ v)) ≤ (2 * K) ^ A * eLen v) (y : Vec d)
    {k : ℕ} (hk : k ≤ m₀ + d + 1) (j : Fin k → Fin d) :
    |coordDeriv (Z.L β e E K) j θ y| ≤ (2 * K) ^ (d + (d + A) * ((m₀ + d + 3 : ℕ) : ℝ)) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hK0 : 0 < 2 * K := by linarith
  have hdet : (R • F.A).det ≠ 0 := (hF.smul hR).det_pos.ne'
  rw [coordDeriv_eq_apply _ j hθ.contDiff]
  refine (hθ.abs_iteratedFDeriv_le hdet (by omega) y _).trans ?_
  have h1 : ∀ i, d * eLen ((R • F.A)⁻¹ *ᵥ (Z.L β e E K *ᵥ Pi.single (j i) 1)) ≤
      (2 * K) ^ (d + A) := fun i => by
    have h := hL (Pi.single (j i) 1)
    rw [eLen_single, mul_one] at h
    have h2 : (d : ℝ) ≤ (2 * K) ^ (d : ℝ) := HDHC.le_two_mul_rpow hK hd1
    rw [Real.rpow_add hK0]
    exact mul_le_mul h2 h (eLen_nonneg _) (Real.rpow_nonneg hK0.le _)
  calc _ ≤ ∏ _i : Fin k, (2 * K) ^ (d + A) := Finset.prod_le_prod₀
        (fun i _ => mul_nonneg (Nat.cast_nonneg d) (eLen_nonneg _)) fun i _ => h1 i
    _ = (2 * K) ^ ((d + A) * (k : ℝ)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.rpow_mul hK0.le,
          Real.rpow_natCast _ k]
    _ ≤ _ := by
        refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
        have h3 : (k : ℝ) ≤ ((m₀ + d + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega)
        have h4 : (d + A) * (k : ℝ) ≤ (d + A) * ((m₀ + d + 3 : ℕ) : ℝ) := by gcongr
        linarith

end TrialLoad

end HDHC
