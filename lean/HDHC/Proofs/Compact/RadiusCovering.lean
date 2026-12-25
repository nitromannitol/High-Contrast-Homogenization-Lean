module

public import HDHC.Proofs.Compact.RadiusCovering.Cost
public import HDHC.Statements.Compact.RadiusCovering
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Change of the radius

Target `RadiusCovering.Stmt`.

Part 1: in the coordinates `ξ = (r A_U)⁻¹ (x - x₀)` a partition of unity on the lattice `ϱ ℤ^d`
cuts a cutoff at the radius `s r` into cutoffs at the radius `r`, and only `C (Γ + 1)^d` of the
corrections act on one cell. Part 2 is homogeneity.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

open CompactK2

namespace CompactK2

variable {d : ℕ}

/-- Derivatives in the coordinates `s L` are `s^k` times those in the coordinates `L`. -/
theorem coordDeriv_smul (L : Mat d) (s : ℝ) {k : ℕ} (j : Fin k → Fin d) {θ : Vec d → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (x : Vec d) :
    coordDeriv (s • L) j θ x = s ^ k * coordDeriv L j θ x := by
  have hg : ContDiff ℝ ∞ fun w : Vec d => θ (x + L *ᵥ w) :=
    hθ.comp (contDiff_const.add (Matrix.mulVecLin L).toContinuousLinearMap.contDiff)
  set e : Vec d →L[ℝ] Vec d := s • ContinuousLinearMap.id ℝ (Vec d) with he
  have h1 : (fun w : Vec d => θ (x + (s • L) *ᵥ w)) = (fun w => θ (x + L *ᵥ w)) ∘ e := by
    funext w
    simp [he, smul_mulVec, mulVec_smul]
  unfold coordDeriv
  rw [h1, e.iteratedFDeriv_comp_right hg 0 (by exact_mod_cast le_top), map_zero,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have h2 := (iteratedFDeriv ℝ k (fun w : Vec d => θ (x + L *ᵥ w)) 0).toMultilinearMap.map_smul_univ
    (fun _ => s) fun i => (Pi.single (j i) 1 : Vec d)
  simpa [he] using h2

/-- A constant times a cutoff. -/
theorem coordDeriv_const_mul (L : Mat d) {k : ℕ} (j : Fin k → Fin d) (a : ℝ) {θ : Vec d → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (x : Vec d) :
    coordDeriv L j (fun y => a * θ y) x = a * coordDeriv L j θ x := by
  have hg : ContDiff ℝ ∞ fun w : Vec d => θ (x + L *ᵥ w) :=
    hθ.comp (contDiff_const.add (Matrix.mulVecLin L).toContinuousLinearMap.contDiff)
  have h1 : (fun w : Vec d => a * θ (x + L *ᵥ w)) = a • fun w => θ (x + L *ᵥ w) := rfl
  unfold coordDeriv
  rw [h1, iteratedFDeriv_const_smul_apply (hg.of_le (by exact_mod_cast le_top)).contDiffAt]
  rfl

/-- A cutoff at the radius `L / σ`, divided by `σ^m`, is a cutoff at the radius `L`. -/
theorem isCutoff_of_shrunk {L : Mat d} {σ : ℝ} (hσ : 1 ≤ σ) {x₀ : Vec d} {m : ℕ}
    {θ : Vec d → ℝ} (h : IsCutoff (σ⁻¹ • L) x₀ m θ) :
    IsCutoff L x₀ m fun x => (σ ^ m)⁻¹ * θ x := by
  have hσ0 : 0 < σ := by linarith
  have hsm : (0 : ℝ) < σ ^ m := by positivity
  refine ⟨contDiff_const.mul h.contDiff, h.hasCompactSupport.mul_left, ?_, fun k hk j x => ?_⟩
  · have h1 := ellipsoid_smul_subset x₀ L (inv_nonneg.2 hσ0.le) (inv_le_one_of_one_le₀ hσ)
    rw [one_smul] at h1
    exact (tsupport_mul_subset_right (f := fun _ => (σ ^ m)⁻¹)).trans (h.support.trans h1)
  · rw [coordDeriv_const_mul L j _ h.contDiff, abs_mul, abs_of_nonneg (inv_nonneg.2 hsm.le),
      inv_mul_le_one₀ hsm]
    have h1 := h.deriv_le k hk j x
    rw [coordDeriv_smul L σ⁻¹ j h.contDiff, abs_mul, abs_of_nonneg (by positivity), inv_pow,
      inv_mul_le_one₀ (by positivity)] at h1
    exact h1.trans (pow_le_pow_right₀ hσ hk)

/-- The localized piece `C⁻¹ χ(ξ - ϱ k) θ` of a cutoff at the radius `s L` is a cutoff at the
radius `L`. -/
theorem isCutoff_piece {m : ℕ} {C : ℝ} (hd : 1 ≤ d) (hC : 1 ≤ C)
    (hχ : ∀ (η : Vec d) (g : Vec d → ℝ), ContDiff ℝ ∞ g →
      (∀ k ≤ m, ∀ j : Fin k → Fin d, |iteratedFDeriv ℝ k g 0 fun i => Pi.single (j i) 1| ≤ 1) →
      ∀ k ≤ m, ∀ j : Fin k → Fin d,
        |iteratedFDeriv ℝ k (fun w => latChi (η + w) * g w) 0 fun i => Pi.single (j i) 1| ≤ C)
    {L : Mat d} (hL : L.det ≠ 0) {s : ℝ} (hs : 1 ≤ s) {x₀ x₁ : Vec d} {θ : Vec d → ℝ}
    (hθ : IsCutoff (s • L) x₀ m θ) :
    IsCutoff L x₁ m fun x => C⁻¹ * (latChi (L⁻¹ *ᵥ (x - x₁)) * θ x) := by
  have hC0 : 0 < C := by linarith
  have haff : ContDiff ℝ ∞ fun x : Vec d => L⁻¹ *ᵥ (x - x₁) :=
    (Matrix.mulVecLin L⁻¹).toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)
  have hχa : ContDiff ℝ ∞ fun x : Vec d => latChi (L⁻¹ *ᵥ (x - x₁)) :=
    (contDiff_latChi hd).comp haff
  have hprod : ContDiff ℝ ∞ fun x : Vec d => latChi (L⁻¹ *ᵥ (x - x₁)) * θ x := hχa.mul hθ.contDiff
  refine ⟨contDiff_const.mul hprod, hθ.hasCompactSupport.mul_left.mul_left, ?_, fun k hk j x => ?_⟩
  · refine (tsupport_mul_subset_right (f := fun _ => C⁻¹)).trans ?_
    refine (tsupport_mul_subset_left (g := θ)).trans ?_
    refine (tsupport_comp_subset_preimage latChi haff.continuous).trans fun x hx => ?_
    have h1 := vecNormSq_le_of_mem_tsupport_latChi hx
    have h2 : eLen (L⁻¹ *ᵥ (x - x₁)) < 1 := by
      rw [eLen_lt_iff zero_le_one]
      linarith
    rw [← one_smul ℝ L, mem_ellipsoid_smul_iff hL one_pos]
    exact h2
  · rw [coordDeriv_const_mul L j _ hprod, abs_mul, abs_of_nonneg (inv_nonneg.2 hC0.le),
      inv_mul_le_one₀ hC0]
    have h1 : (fun w : Vec d => latChi (L⁻¹ *ᵥ (x + L *ᵥ w - x₁)) * θ (x + L *ᵥ w)) =
        fun w => latChi (L⁻¹ *ᵥ (x - x₁) + w) * θ (x + L *ᵥ w) := by
      funext w
      rw [add_sub_right_comm, mulVec_add, inv_mulVec_mulVec hL]
    unfold coordDeriv
    rw [h1]
    refine hχ _ _ (hθ.contDiff.comp
      (contDiff_const.add (Matrix.mulVecLin L).toContinuousLinearMap.contDiff)) ?_ k hk j
    intro i hi l
    have h2 := hθ.deriv_le i hi l x
    rw [coordDeriv_smul L s l hθ.contDiff, abs_mul, abs_of_nonneg (by positivity)] at h2
    exact (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hs)).trans h2

end CompactK2

theorem RadiusCovering.proof : RadiusCovering.Stmt := by
  intro d m hd
  obtain ⟨C₁, hC₁, hχ⟩ := exists_latChi_mul_bound hd m
  have hϱ := latMesh_pos hd
  set ϱ : ℝ := (4 * √d)⁻¹ with hϱdef
  set a : ℝ := 2 * (1 + √d) / ϱ + 1 with ha
  set A : ℝ := 3 / ϱ + 1 with hA
  have ha0 : 0 ≤ a := by positivity
  have hA0 : 0 ≤ A := by positivity
  refine ⟨max (A ^ d) (C₁ ^ 2 * a ^ d), le_max_of_le_left (pow_nonneg hA0 d), ?_⟩
  intro n S F r Γ x₀ θ hU hr hrad hΓ
  set C : ℝ := max (A ^ d) (C₁ ^ 2 * a ^ d) with hCdef
  set L : Mat d := r • F.A with hLdef
  have hdet : L.det ≠ 0 := det_ne_zero_of_hasRadiusGE hrad
  have hU0 : 0 < F.U := lt_of_lt_of_le one_pos hU
  have hΓ0 : 0 < Γ := lt_of_lt_of_le one_pos hΓ
  constructor
  · intro s hs hθ
    have hs0 : 0 < s := lt_of_lt_of_le one_pos hs
    have hsL : (s * r) • F.A = s • L := by rw [hLdef, smul_smul]
    rw [hsL] at hθ
    set R : ℝ := s + 1 / 2 with hR
    have hR0 : 0 ≤ R := by positivity
    have hcoord : ∀ (k : Fin d → ℤ) (i : Fin d), latPoint k i = ϱ * k i := fun k i => by
      simp [latPoint, intVec, hϱdef]
    set T : Finset (Fin d → ℤ) :=
      (Fintype.piFinset fun _ => Finset.Icc (-⌈R / ϱ⌉) ⌈R / ϱ⌉).filter
        fun k => eLen (latPoint k) < R with hT
    have hmemT : ∀ k, eLen (latPoint k) < R → k ∈ T := by
      intro k hk
      refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => ?_, hk⟩
      have h1 := (abs_apply_le_eLen (latPoint k) i).trans hk.le
      rw [hcoord, abs_mul, abs_of_pos hϱ, mul_comm, ← le_div_iff₀ hϱ] at h1
      have h2 : |k i| ≤ ⌈R / ϱ⌉ := by exact_mod_cast h1.trans (Int.le_ceil _)
      exact Finset.mem_Icc.2 (abs_le.1 h2)
    set k : Fin T.card → Fin d → ℤ := fun i => (T.equivFin.symm i).1 with hk
    have hkinj : Function.Injective k :=
      Subtype.val_injective.comp T.equivFin.symm.injective
    have hkR : ∀ i, eLen (latPoint (k i)) < R := fun i =>
      (Finset.mem_filter.1 (T.equivFin.symm i).2).2
    set xs : Fin T.card → Vec d := fun i => x₀ + L *ᵥ latPoint (k i) with hxs
    have hxs' : ∀ i, x₀ + (ϱ * r) • (F.A *ᵥ intVec (k i)) = xs i := by
      intro i
      simp only [hxs, hLdef, latPoint, smul_mulVec, mulVec_smul, smul_smul, ← hϱdef]
    set θs : Fin T.card → Vec d → ℝ :=
      fun i x => C₁⁻¹ * (latChi (L⁻¹ *ᵥ (x - xs i)) * θ x) with hθs
    set ξ : Vec d → Vec d := fun x => L⁻¹ *ᵥ (x - x₀) with hξ
    have hξs : ∀ i x, L⁻¹ *ᵥ (x - xs i) = ξ x - latPoint (k i) := by
      intro i x
      simp only [hxs, hξ]
      rw [← sub_sub, mulVec_sub, inv_mulVec_mulVec hdet]
    have hcount : (T.card : ℝ) ≤ C * s ^ d := by
      have h1 := card_le_of_forall_abs_le hϱ hR0 (0 : Vec d) T fun k hk i => by
        rw [Pi.zero_apply, sub_zero, ← hcoord]
        exact (abs_apply_le_eLen _ i).trans (Finset.mem_filter.1 hk).2.le
      have h2 : 2 * R / ϱ + 1 ≤ A * s := by
        have h3 : 2 * R / ϱ ≤ 3 / ϱ * s := by
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (by linarith) hϱ.le
        rw [hA, add_mul, one_mul]
        exact add_le_add h3 hs
      refine h1.trans ((pow_le_pow_left₀ (by positivity) h2 d).trans ?_)
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    refine ⟨T.card, k, θs, hkinj, ?_⟩
    simp only [hxs']
    refine ⟨hcount, fun i => isCutoff_piece hd hC₁ hχ hdet hs hθ, fun x hx b => ?_⟩
    set M : ℝ := a ^ d * (Γ + 1) ^ d with hM
    have hM0 : 0 ≤ M := by positivity
    have hZsub : ∀ i, cellsMeeting (ellipsoid (xs i) ((Γ * r) • F.A)) ⊆
        cellsMeeting (ellipsoid x₀ (((Γ + 2) * (s * r)) • F.A)) := by
      rintro i z ⟨y, hy, hz⟩
      refine ⟨y, hy, ?_⟩
      rw [← smul_smul, ← hLdef, mem_ellipsoid_smul_iff hdet hΓ0] at hz
      have h1 : ((Γ + 2) * (s * r)) • F.A = ((Γ + 2) * s) • L := by
        rw [hLdef, smul_smul, mul_assoc]
      rw [h1, mem_ellipsoid_smul_iff hdet (by positivity)]
      have h2 := hξs i (intVec z + y)
      have h3 := eLen_add_le (ξ (intVec z + y) - latPoint (k i)) (latPoint (k i))
      rw [sub_add_cancel] at h3
      rw [h2] at hz
      have h4 : Γ + R ≤ (Γ + 2) * s := by
        have h5 : Γ ≤ Γ * s := le_mul_of_one_le_right hΓ0.le hs
        rw [hR, add_mul]
        linarith
      exact h3.trans_lt ((add_lt_add hz (hkR i)).trans_le h4)
    have hmain : corrInf F x (F.U * (s * r) ^ 2)⁻¹ (fun z => θ z • b)
          (cellsMeeting (ellipsoid x₀ (((Γ + 2) * (s * r)) • F.A))) ≤
        ENNReal.ofReal (C₁ ^ 2 * M * 1) *
          ∑ i, corrInf F x (F.U * r ^ 2)⁻¹ (fun z => θs i z • b)
            (cellsMeeting (ellipsoid (xs i) ((Γ * r) • F.A))) := by
      refine corrInf_le_sum F x (F.U * r ^ 2)⁻¹ (fun i z => θs i z • b) _
        ENNReal.ofReal_ne_top fun y h hyh => ?_
      refine ⟨C₁ • ∑ i, y i, C₁ • ∑ i, h i,
        isCorrection_smul_sum _ _ fun i _ => (hyh i).mono (hZsub i), ?_⟩
      refine loadCost_smul_sum_le F hU x hx b θ θs y h
        (fun i z => (hyh i).isCurrentField.1 z) hM0 le_rfl ?_ (fun z => ?_) fun z => ?_
      · rw [one_mul]
        have h1 : r ≤ s * r := le_mul_of_one_le_left hr.le hs
        exact inv_anti₀ (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le h1 2) hU0.le)
      · have hC₁0 : C₁ ≠ 0 := (lt_of_lt_of_le one_pos hC₁).ne'
        simp only [hθs, hξs, ← Finset.mul_sum, ← Finset.sum_mul, mul_inv_cancel_left₀ hC₁0]
        by_cases hz : θ (intVec z) = 0
        · rw [hz, mul_zero]
        have hξz : eLen (ξ (intVec z)) < s := eLen_lt_of_cutoff_ne_zero hdet hs0 hθ hz
        have h1 : ∑ i, latChi (ξ (intVec z) - latPoint (k i)) =
            ∑ k' ∈ T, latChi (ξ (intVec z) - latPoint k') := by
          rw [← Finset.sum_coe_sort T]
          exact T.equivFin.symm.sum_comp fun k' : T => latChi (ξ (intVec z) - latPoint k'.1)
        rw [h1, sum_latChi hd _ T fun k' hk' => hmemT k' ?_, one_mul]
        have h2 : eLen (ξ (intVec z) - latPoint k') < 1 / 2 := by
          rw [eLen_lt_iff (by norm_num)]
          have h3 := vecNormSq_lt_of_latChi_ne_zero hk'
          linarith
        have h4 := eLen_add_le (latPoint k' - ξ (intVec z)) (ξ (intVec z))
        rw [sub_add_cancel, eLen_sub_comm] at h4
        linarith
      · refine ⟨Finset.univ.filter fun i => ∀ l, |ϱ * k i l - ξ (intVec z) l| ≤ Γ + √d,
          ?_, fun i hi => ?_⟩
        · set t := Finset.univ.filter fun i => ∀ l, |ϱ * k i l - ξ (intVec z) l| ≤ Γ + √d with ht
          rw [← Finset.card_image_of_injective t hkinj]
          have h1 := card_le_of_forall_abs_le hϱ (R := Γ + √d) (by positivity) (ξ (intVec z))
            (t.image k) fun k' hk' l => by
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk'
              exact (Finset.mem_filter.1 hi).2 l
          refine h1.trans ?_
          rw [hM, ← mul_pow]
          refine pow_le_pow_left₀ (by positivity) ?_ d
          have h2 : Γ + √d ≤ (1 + √d) * (Γ + 1) := by
            have h3 : 0 ≤ √d * Γ := mul_nonneg (Real.sqrt_nonneg _) hΓ0.le
            nlinarith
          have h4 : 2 * (Γ + √d) / ϱ ≤ 2 * (1 + √d) / ϱ * (Γ + 1) := by
            rw [div_mul_eq_mul_div]
            exact div_le_div_of_nonneg_right (by linarith) hϱ.le
          rw [ha, add_mul, one_mul]
          exact add_le_add h4 (by linarith)
        · have hfar : ¬eLen (ξ (intVec z) - latPoint (k i)) ≤ Γ + √d := by
            intro hle
            refine hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun l => ?_⟩)
            have h1 := (abs_apply_le_eLen (ξ (intVec z) - latPoint (k i)) l).trans hle
            rwa [Pi.sub_apply, hcoord, abs_sub_comm] at h1
          have hsd : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
          have hZ : z ∉ cellsMeeting (ellipsoid (xs i) ((Γ * r) • F.A)) := by
            intro hz
            rw [← smul_smul, ← hLdef] at hz
            have h1 := eLen_lt_of_mem_cellsMeeting hrad hΓ0 hz
            rw [hξs] at h1
            exact hfar (by linarith)
          refine ⟨?_, (hyh i).volt_eq_zero z hZ, (hyh i).current_eq_zero z hZ⟩
          have h1 : latChi (ξ (intVec z) - latPoint (k i)) = 0 := by
            by_contra hne
            have h2 : eLen (ξ (intVec z) - latPoint (k i)) < 1 / 2 := by
              rw [eLen_lt_iff (by norm_num)]
              have h3 := vecNormSq_lt_of_latChi_ne_zero hne
              linarith
            exact hfar (by linarith)
          simp only [hθs, hξs, h1, zero_mul, mul_zero]
    set W : ℝ≥0∞ := volume (ellipsoid x₀ L) with hW
    have hV : ∀ i, volume (ellipsoid (xs i) (r • F.A)) = W := by
      intro i
      have h1 := volume_ellipsoid_smul (xs i) x₀ L zero_le_one
      rwa [one_smul, one_pow, ENNReal.ofReal_one, one_mul] at h1
    have hVs : volume (ellipsoid x₀ ((s * r) • F.A)) = ENNReal.ofReal (s ^ d) * W := by
      rw [hsL]
      exact volume_ellipsoid_smul x₀ x₀ L hs0.le
    have hsd0 : (0 : ℝ) < s ^ d := by positivity
    simp only [localMin_eq_corrInf, hV, hVs]
    rw [ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.2 hsd0).ne') (Or.inl ENNReal.ofReal_ne_top)]
    refine (mul_le_mul_right hmain _).trans ?_
    rw [← Finset.mul_sum]
    have h1 : C₁ ^ 2 * M * 1 ≤ C * (Γ + 1) ^ d := by
      rw [mul_one, hM, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have h2 : ENNReal.ofReal (C * (Γ + 1) ^ d * (s ^ d)⁻¹) =
        ENNReal.ofReal (C * (Γ + 1) ^ d) * (ENNReal.ofReal (s ^ d))⁻¹ := by
      rw [ENNReal.ofReal_mul' (inv_nonneg.2 hsd0.le), ENNReal.ofReal_inv_of_pos hsd0]
    rw [h2]
    calc _ = ENNReal.ofReal (C₁ ^ 2 * M * 1) * (ENNReal.ofReal (s ^ d))⁻¹ *
          (W⁻¹ * ∑ i, corrInf F x (F.U * r ^ 2)⁻¹ (fun z => θs i z • b)
            (cellsMeeting (ellipsoid (xs i) ((Γ * r) • F.A)))) := by ring
      _ ≤ _ := mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal h1) _) _
  · intro σ hσ hθ
    have hσ0 : 0 < σ := lt_of_lt_of_le one_pos hσ
    have hσL : (r / σ) • F.A = σ⁻¹ • L := by rw [hLdef, smul_smul, div_eq_inv_mul]
    rw [hσL] at hθ
    refine ⟨isCutoff_of_shrunk hσ hθ, fun x hx b => ?_⟩
    have hΓr : σ * Γ * (r / σ) = Γ * r := by
      field_simp
    rw [localMin_eq_corrInf, localMin_eq_corrInf, hΓr]
    set Z := cellsMeeting (ellipsoid x₀ ((Γ * r) • F.A))
    have hmain : corrInf F x (F.U * (r / σ) ^ 2)⁻¹ (fun z => θ z • b) Z ≤
        ENNReal.ofReal ((σ ^ m) ^ 2 * 1 * σ ^ 2) *
          ∑ _i : Unit, corrInf F x (F.U * r ^ 2)⁻¹ (fun z => ((σ ^ m)⁻¹ * θ z) • b) Z := by
      refine corrInf_le_sum F x (F.U * r ^ 2)⁻¹
        (fun (_ : Unit) z => ((σ ^ m)⁻¹ * θ z) • b) (fun _ => Z)
        ENNReal.ofReal_ne_top fun y h hyh => ?_
      refine ⟨σ ^ m • ∑ i, y i, σ ^ m • ∑ i, h i,
        isCorrection_smul_sum _ _ fun i _ => hyh i, ?_⟩
      refine loadCost_smul_sum_le F hU x hx b θ (fun (_ : Unit) z => (σ ^ m)⁻¹ * θ z) y h
        (fun i z => (hyh i).isCurrentField.1 z) zero_le_one (one_le_pow₀ hσ) ?_ (fun z => ?_)
        fun z => ⟨Finset.univ, by simp, fun i hi => absurd (Finset.mem_univ i) hi⟩
      · refine le_of_eq ?_
        field_simp
      · rw [Fintype.sum_unique, mul_inv_cancel_left₀ (by positivity)]
    rw [Fintype.sum_unique] at hmain
    have hV : volume (ellipsoid x₀ ((r / σ) • F.A)) =
        ENNReal.ofReal (σ⁻¹ ^ d) * volume (ellipsoid x₀ (r • F.A)) := by
      rw [hσL]
      exact volume_ellipsoid_smul x₀ x₀ L (inv_nonneg.2 hσ0.le)
    have hsd0 : (0 : ℝ) < σ⁻¹ ^ d := by positivity
    rw [hV, ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.2 hsd0).ne')
      (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_inv_of_pos hsd0]
    refine (mul_le_mul_right hmain _).trans (le_of_eq ?_)
    have h1 : σ ^ (2 * m + d + 2) = (σ⁻¹ ^ d)⁻¹ * ((σ ^ m) ^ 2 * 1 * σ ^ 2) := by
      rw [inv_pow, inv_inv]
      ring
    rw [h1, ENNReal.ofReal_mul (inv_nonneg.2 hsd0.le)]
    ring

end HDHC
