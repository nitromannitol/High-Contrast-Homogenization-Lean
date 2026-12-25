module

public import HDHC.Proofs.Walk.ObservationDifference.Identity
public import HDHC.Proofs.Walk.ObservationDifference.FluxAlgebra
public import HDHC.Statements.Walk.ObservationDifference
public import HDHC.Statements.Walk.GlobalNetwork
public import HDHC.Statements.Walk.AdjointSolution
public import HDHC.Statements.Walk.AdjointObservation
public import HDHC.Statements.Walk.AffineResolvent

/-!
# `ObservationDifference.Stmt`: the exact difference of an observation

Hypotheses (statements of other packets): `GlobalNetwork.Stmt`, `AdjointSolution.Stmt` (the equation
for `w`), `AdjointObservation.Stmt` (the moments of `w`) and `AffineResolvent.Stmt` (the equation
for `u_t` and the bound of `φ_t`).
-/

public section

open Matrix
open scoped ENNReal

namespace HDHC

namespace Change

variable {d n : ℕ}

/-- The solution `w = t R*_t (m⁻¹ g)` for a source of finite support: all moments and the
equation. -/
theorem adjoint_facts (hG : GlobalNetwork.Stmt) (hS : AdjointSolution.Stmt)
    (hM : AdjointObservation.Stmt) (hd : 1 ≤ d) {k : ℕ} {U κ₀ c₁ t : ℝ}
    {A : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ} {m g : Contact d n → ℝ} (ht : 1 ≤ t)
    (f : IsNetworkField U c₁ κ₀ A H) (s : IsSpeedMass c₁ k A H m) (hg : g.support.Finite) :
    let w := fun x =>
      t * (fieldWalk κ₀ (fun z => (A z)ᵀ) m t).resolvent (fun y => g y / m y) x
    IsRapid m w ∧
      ∀ x, glueSum (fun z => (A z)ᵀ *ᵥ cellVolt w z) x + t⁻¹ * m x * w x = g x := by
  intro w
  have hA : ∀ z, IsNetwork (A z) := fun z => (f.regular z).isNetwork
  have hAT : ∀ z, IsNetwork (A z)ᵀ := fun z => (hA z).transpose
  have G1 := hG d n hd A hA
  have G2 := hG d n hd (fun z => (A z)ᵀ) hAT
  have ht0 : (0 : ℝ) < t := zero_lt_one.trans_le ht
  have hfw := (G1.2.2.2.2.2.2 U c₁ κ₀ t H m f ht0 s.area_le).1
  have hW : (fieldWalk κ₀ (fun z => (A z)ᵀ) m t).IsAdmissible := by
    refine ⟨G2.1, hfw.mass_pos, hfw.clock_pos, hfw.time_pos, fun x => ?_⟩
    have e : (fieldWalk κ₀ (fun z => (A z)ᵀ) m t).net = (globalNet A).transpose := G1.2.1.symm
    rw [e]
    exact ((G1.1.balance x).symm.le).trans (hfw.rate_le x)
  have hm0 : ∀ x, 0 ≤ m x := fun x => (contactArea_pos d n).le.trans (s.area_le x)
  constructor
  · intro q
    have h := (hM d n k U κ₀ c₁ c₁ t A H m hd ht f s).1 g q hg
    have h0 : ∀ x, 0 ≤ m x * (1 + ‖x.point‖) ^ q * |w x| := fun x =>
      mul_nonneg (mul_nonneg (hm0 x) (by positivity)) (abs_nonneg _)
    have hs : Summable fun x => m x * (1 + ‖x.point‖) ^ q * |w x| :=
      (ENNReal.summable_toReal h.ne).congr fun x => ENNReal.toReal_ofReal (h0 x)
    refine Summable.of_nonneg_of_le (fun x => mul_nonneg (mul_nonneg (hm0 x)
      (pow_nonneg (rho_pos _).le _)) (abs_nonneg _)) (fun x => ?_) (hs.mul_left (2 ^ q))
    have h1 : rho x.1 ^ q ≤ 2 ^ q * (1 + ‖x.point‖) ^ q := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (rho_pos _).le (rho_le_point x) q
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (hm0 x))
      (abs_nonneg _)).trans_eq ?_
    ring
  · intro x
    have h := (hS (Fin d → ℤ) (Contact d n) _ hW g hg).1 x
    rw [← G2.2.2.1, ← one_div]
    exact h

/-- The massive equation for the affine datum, over the cells, and the bound of `φ_t`. -/
theorem affine_facts (hG : GlobalNetwork.Stmt) (hR : AffineResolvent.Stmt) (hd : 1 ≤ d) :
    ∃ c : ℝ, ∀ (n k : ℕ) (U κ₀ c₁ t : ℝ) (A : (Fin d → ℤ) → CellMap d n)
      (H : (Fin d → ℤ) → ℝ) (m : Contact d n → ℝ), IsNetworkField U c₁ κ₀ A H →
      IsSpeedMass c₁ k A H m → 1 ≤ t → ∀ p : Vec d,
        (∀ x, glueSum (fun z => A z *ᵥ cellVolt (affineVolt κ₀ t A m p) z) x +
          t⁻¹ * m x * affineVolt κ₀ t A m p x = t⁻¹ * m x * vecDot p x.point) ∧
        ∀ x, |affineCorr κ₀ t A m p x| ≤ c * t * √(vecNormSq p) := by
  obtain ⟨c, hc⟩ := (hR d hd).1 1
  refine ⟨c, fun n k U κ₀ c₁ t A H m f s ht p => ?_⟩
  have h := (hc n k U κ₀ c₁ c₁ A H m f s t ht).2 p
  refine ⟨fun x => ?_, fun x => (h x).2 rfl⟩
  have e := (hG d n hd A fun z => (f.regular z).isNetwork).2.2.1 (affineVolt κ₀ t A m p) x
  rw [← e, (h x).1, affineCorr]
  ring

end Change

open Change in
theorem ObservationDifference.proof_of (hG : GlobalNetwork.Stmt) (hS : AdjointSolution.Stmt)
    (hM : AdjointObservation.Stmt) (hR : AffineResolvent.Stmt) : ObservationDifference.Stmt := by
  intro d n k₂ U κ₀ c₁ t A₁ A₂ H₁ H₂ m₁ m₂ hd ht f₁ f₂ s₁ s₂ O hO hgrow p B hB u₁ u₂ φ₁ φ₂
  obtain ⟨cR, hRc⟩ := affine_facts hG hR hd
  have hA₁ : ∀ z, IsNetwork (A₁ z) := fun z => (f₁.regular z).isNetwork
  have hA₂ : ∀ z, IsNetwork (A₂ z) := fun z => (f₂.regular z).isNetwork
  have hμ : (0 : ℝ) ≤ t⁻¹ := inv_nonneg.2 (zero_le_one.trans ht)
  set f : Contact d n → ℝ := fun x => vecDot p x.point with hf
  have hfT : transfer O f = f := by
    have h := Interp.transfer_affine (n := n) hd O p 0
    simpa only [add_zero] using h
  obtain ⟨he₁, hφ₁⟩ := hRc n k₂ U κ₀ c₁ t A₁ H₁ m₁ f₁ s₁ ht p
  obtain ⟨he₂, hφ₂⟩ := hRc n k₂ U κ₀ c₁ t A₂ H₂ m₂ f₂ s₂ ht p
  have hu₁ : u₁ = fun x => f x + φ₁ x := by
    funext x; simp only [u₁, φ₁, hf, affineCorr]; ring
  have hu₂ : u₂ = fun x => f x + φ₂ x := by
    funext x; simp only [u₂, φ₂, hf, affineCorr]; ring
  have hTu : transfer O u₂ = fun x => f x + transfer O φ₂ x := by
    have h : φ₂ = fun x => u₂ x - f x := by
      funext x; simp only [hu₂]; ring
    funext x
    have h2 : transfer O φ₂ x = transfer O u₂ x - transfer O f x := by
      rw [h]; exact congrFun (Interp.transfer_sub O u₂ f) x
    rw [h2, hfT]; ring
  have glf : IsLinGrowth f := isLinGrowth_linear p
  have glφ₁ : IsLinGrowth φ₁ := .of_bounded hφ₁
  have glφ₂ : IsLinGrowth φ₂ := .of_bounded hφ₂
  have glu₁ : IsLinGrowth u₁ := hu₁ ▸ glf.add glφ₁
  have glu₂ : IsLinGrowth u₂ := hu₂ ▸ glf.add glφ₂
  have glTu : IsLinGrowth (transfer O u₂) :=
    hTu ▸ glf.add (.of_bounded (abs_transfer_le hd O hφ₂))
  have p₁ : ∀ x, 0 ≤ m₁ x := fun x => (contactArea_pos d n).le.trans (s₁.area_le x)
  have p₂ : ∀ x, 0 ≤ m₂ x := fun x => (contactArea_pos d n).le.trans (s₂.area_le x)
  -- everything that does not depend on the kind of observation
  have main : ∀ g : Contact d n → ℝ, g.support.Finite →
      let w := fun x =>
        t * (fieldWalk κ₀ (fun z => (A₁ z)ᵀ) m₁ t).resolvent (fun y => g y / m₁ y) x
      Summable (fun z => transferCell O A₁ A₂ z u₂ w) ∧
        Summable (fun z => transferMass O m₁ m₂ z φ₂ w) ∧
        ∑' x, g x * (transfer O u₂ x - u₁ x) =
          ∑' z, transferCell O A₁ A₂ z u₂ w +
            t⁻¹ * ∑' z, transferMass O m₁ m₂ z φ₂ w := by
    intro g hg w
    obtain ⟨hw, hwe⟩ := adjoint_facts hG hS hM hd ht f₁ s₁ hg
    have hTw : IsRapid m₂ (transfer O w) := isRapid_transfer hd s₁.area_le s₂.area_le
      (fun z hz => (hO z hz).2) hgrow hw
    obtain ⟨sC, sM, e⟩ := change_identity hA₁ hA₂ f₁.rate_le f₂.rate_le s₁.area_le s₂.area_le
      (μ := t⁻¹) (O := O) (f := f) hw hTw hwe he₁ he₂ glu₁ glu₂ glTu glf
    have sa := (summable_prod_face (hw.summable_mul p₁ glf)).1
    have sb := (summable_prod_face (hTw.summable_mul p₂ glf)).1
    have hM2 : ∀ z, transferMass O m₁ m₂ z φ₂ w = transferMass O m₁ m₂ z u₂ w -
        (faceSum z (fun x => m₁ x * f x * w x) -
          faceSum z fun x => m₂ x * f x * transfer O w x) := by
      intro z
      have h1 : ∀ x, transfer O φ₂ x = transfer O u₂ x - f x := fun x => by
        rw [congrFun hTu x]; ring
      have h2 : ∀ x, φ₂ x = u₂ x - f x := fun x => by rw [congrFun hu₂ x]; ring
      simp only [transferMass, faceSum, h1, h2, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have eM : ∑' z, transferMass O m₁ m₂ z φ₂ w = ∑' z, transferMass O m₁ m₂ z u₂ w -
        (∑' x, m₁ x * f x * w x - ∑' x, m₂ x * f x * transfer O w x) := by
      rw [← (summable_prod_face (hw.summable_mul p₁ glf)).2,
        ← (summable_prod_face (hTw.summable_mul p₂ glf)).2, ← sa.tsum_sub sb, ← sM.tsum_sub]
      · exact tsum_congr hM2
      · exact sa.sub sb
    refine ⟨sC, (sM.sub (sa.sub sb)).congr fun z => (hM2 z).symm, ?_⟩
    rw [e, eM]; ring
  refine ⟨fun a c hsupp => ?_, fun r hr => ?_⟩
  · -- the flux observation
    intro w S₁ S₂
    have ha : ∀ z ∉ B, a z = 0 := fun z hz => (hsupp z hz).1
    have hc : ∀ z ∉ B, c z = 0 := fun z hz => (hsupp z hz).2
    obtain ⟨sC, sM, e⟩ := main (glueSum (fluxSource U A₁ a c))
      (support_glueSum_finite hB fun z hz => fluxSource_eq_zero (ha z hz) (hc z hz))
    have hwdef : w = fun x => t * (fieldWalk κ₀ (fun z => (A₁ z)ᵀ) m₁ t).resolvent
        (fun y => glueSum (fluxSource U A₁ a c) y / m₁ y) x := rfl
    rw [← hwdef] at sC sM e
    obtain ⟨s1, hv⟩ := flux_difference hd hB ha hc sC e
    exact ⟨s1, sM, hv⟩
  · -- the mass observation
    intro w S₁ S₂
    set g : Contact d n → ℝ := fun x => m₁ x * r x.1 with hg
    have hr0 : ∀ z ∉ B, r z = 0 := hr
    have hgfin : g.support.Finite := by
      refine (hB.prod (Set.finite_univ (α := FacePlace d n))).subset fun x hx => ?_
      refine Set.mem_prod.2 ⟨by_contra fun h => hx ?_, Set.mem_univ _⟩
      simp only [hg, hr0 _ h, mul_zero]
    obtain ⟨sC, sM, e⟩ := main g hgfin
    have hwdef : w = fun x => t * (fieldWalk κ₀ (fun z => (A₁ z)ᵀ) m₁ t).resolvent
        (fun y => g y / m₁ y) x := rfl
    rw [← hwdef] at sC sM e
    refine ⟨sC, sM, ?_⟩
    have hsum : ∀ h : Contact d n → ℝ, ∑' z, r z * faceSum z h =
        ∑ z ∈ hB.toFinset, r z * faceSum z h := fun h =>
      (summable_of_zero_off hB fun z hz => by rw [hr0 z hz, zero_mul]).2
    have hpair : ∑' x, g x * (transfer O u₂ x - u₁ x) =
        (∑' z, r z * faceSum z fun x => m₁ x * transfer O φ₂ x) -
          ∑' z, r z * faceSum z fun x => m₁ x * φ₁ x := by
      have h0 : ∀ z ∉ hB.toFinset,
          faceSum z (fun x => g x * (transfer O u₂ x - u₁ x)) = 0 := fun z hz =>
        Finset.sum_eq_zero fun s _ => by
          simp only [hg, hr0 z (by simpa using hz), mul_zero, zero_mul]
      have hs : Summable fun x => g x * (transfer O u₂ x - u₁ x) :=
        summable_of_hasFiniteSupport (hgfin.subset (Function.support_mul_subset_left _ _))
      rw [← (summable_prod_face hs).2, tsum_eq_sum h0, hsum, hsum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [faceSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [congrFun hTu (z, s), congrFun hu₁ (z, s)]
      simp only [hg]; ring
    change (∑' z, r z * faceSum z fun x => m₂ x * φ₂ x) -
        (∑' z, r z * faceSum z fun x => m₁ x * φ₁ x) =
      ∑' z, S₁ z + t⁻¹ * ∑' z, S₂ z +
        ((∑' z, r z * faceSum z fun x => m₂ x * φ₂ x) -
          ∑' z, r z * faceSum z fun x => m₁ x * transfer O φ₂ x)
    have eS1 : ∑' z, S₁ z = ∑' z, transferCell O A₁ A₂ z u₂ w := rfl
    have eS2 : ∑' z, S₂ z = ∑' z, transferMass O m₁ m₂ z φ₂ w := rfl
    rw [eS1, eS2, ← e, hpair]
    ring

end HDHC
