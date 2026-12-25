import HDHCPlane.Statements.Boundary.BoundaryTerms
import HDHCPlane.Proofs.Boundary.BoundaryTerms.One
import HDHCPlane.Proofs.Boundary.BoundaryTerms.Probability

/-!
# Lemma `l:bdry`: proof of `BoundaryTerms.Stmt` from `Growth.Stmt`

Only the cells of the two outer rings of `Q_L` meet the support of `1 - η` and of `∇η`. On each of
them `DualCube.Stmt` and `ProductCube.Stmt` bound the integrand by `C Λ^m H_n 𝒳(n)² ⟨Z_v⟩_{C_n}`.
-/

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace HDHC.Plane

open P12 in
/-- S32, `l:bdry`, from `Growth.Stmt`. -/
theorem BoundaryTerms.proof_of (hG : Growth.Stmt) : BoundaryTerms.Stmt := by
  intro c hc
  obtain ⟨Cd, hCd1, hCd⟩ := DualCube.proof c.γ hc.γ_nonneg hc.γ_lt_one
  obtain ⟨Cp, hCp1, hCp⟩ := ProductCube.proof c.γ hc.γ_nonneg hc.γ_lt_one
  obtain ⟨mg, Cg, hCg, hgr⟩ := hG c hc
  obtain ⟨S₀, hS₀, htail⟩ := exists_heat_tail
  set N := mg + c.m + 1 with hN
  refine ⟨2 * (N + 1) + 4 * c.m, fun M C₀ => ?_⟩
  set D₀ := max C₀ 0 with hD₀
  have hD0 : 0 ≤ D₀ := le_max_right _ _
  have hCd0 : 0 ≤ Cd := zero_le_one.trans hCd1
  have hCp0 : 0 ≤ Cp := zero_le_one.trans hCp1
  have hcC : 0 ≤ c.C := zero_le_one.trans hc.one_le_C
  set G₀ := √Cg with hG₀
  have hG0 : 0 ≤ G₀ := Real.sqrt_nonneg _
  set K₁ := 2 * Cd * (1 + 2 * D₀) with hK₁
  set K₃ := D₀ * (5 * Cd * S₀ * G₀ + Cp * (4 * G₀ + (2 * c.C + 1))) with hK₃
  have hK10 : 0 ≤ K₁ := by positivity
  have hK30 : 0 ≤ K₃ := by positivity
  set K := K₁ + 4 * K₃ with hK
  have hK0 : 0 ≤ K := by positivity
  set MH := max (M 4) 0 with hMH
  set MX := max (M 8) 0 with hMX
  refine ⟨max 1 (64 * K ^ 2 * MH ^ 2 * MX ^ 4), le_max_left _ _, ?_⟩
  intro Λ P D hD L t η p hodd hL5 hcut hp
  have hP := hD.isProbabilityMeasure
  obtain ⟨a₀, ha₀⟩ := hD.ae_mem.exists
  have hΛ1 : 1 ≤ Λ := (hD.isHomSample a₀ ha₀).isHomMatrix.one_le
  have hΛ : 0 ≤ Λ := zero_le_one.trans hΛ1
  obtain ⟨M₀, hM₀⟩ := hodd
  have hM2 : 2 ≤ M₀ := by omega
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  set S := idx M₀ \ idx (M₀ - 2) with hS
  set k := K * Λ ^ (N + 1) with hk
  have hk0 : 0 ≤ k := mul_nonneg hK0 (pow_nonneg hΛ _)
  refine ⟨fun a => 2 * (k * √2 * √(boundaryWeight D S a) / L), ?_, fun a => by positivity, ?_, ?_⟩
  · exact ((((measurable_boundaryWeight hD S).sqrt).const_mul _).div_const _).const_mul _
  · -- the second moment
    have hcard : S.card ≤ 8 * L := by
      have hsub : idx (M₀ - 2) ⊆ idx M₀ := idx_mono (by omega)
      rw [hS, Finset.card_sdiff_of_subset hsub, card_idx, card_idx]
      obtain ⟨j, hj⟩ : ∃ j, M₀ = j + 2 := ⟨M₀ - 2, by omega⟩
      rw [hM₀, hj, show j + 2 - 2 = j by omega]
      refine Nat.sub_le_iff_le_add.2 ?_
      nlinarith
    refine (lintegral_boundaryVariable_le hD hΛ S (by omega) hcard k).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [← hMH, ← hMX]
    calc 64 * k ^ 2 * (MH ^ 2 * (MX * Λ ^ c.m) ^ 4) / L
        = 64 * K ^ 2 * MH ^ 2 * MX ^ 4 * Λ ^ (2 * (N + 1) + 4 * c.m) / L := by
          rw [hk]
          ring
      _ ≤ max 1 (64 * K ^ 2 * MH ^ 2 * MX ^ 4) * Λ ^ (2 * (N + 1) + 4 * c.m) / L :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hΛ _)) hL0.le
  · -- the bound, for one sample
    intro a ha v hv
    have hs := hD.isHomSample a ha
    set X : (Fin 2 → ℤ) → ℝ := fun n => D.X (translateCoeff n a) with hX
    set H : (Fin 2 → ℤ) → ℝ := fun n => D.H (translateCoeff n a) with hH
    have hq : IsShape D.q Λ := hs.isHomMatrix.isShape
    obtain ⟨gφ, gσ⟩ := hasGrowth_of hG hc hs
    change HasGrowth D.q (D.phi a) at gφ
    change HasGrowth D.q (D.sig a) at gσ
    set φ := (D.phi a).valAt p with hφ
    set σ := (D.sig a).valAt p with hσ
    have mφ : P7.Moderate φ := P7.moderate_valAt hq gφ p
    have mσ : P7.Moderate σ := P7.moderate_valAt hq gσ p
    let Q : Cube 2 := centeredCube 2 (L : ℝ)
    have hQs : 0 < Q.side := hL0
    have hUm : MeasurableSet Q.toSet := Q.measurableSet
    have hUb : Bornology.IsBounded Q.toSet := Q.isBounded
    have hfin := isFiniteMeasure_restrict_of_isBounded hUb
    set g := v.grad with hg
    have gm : MemLp g 2 (volume.restrict Q.toSet) := v.memLp_grad
    set B := (transposeCoeff a).field with hB
    set b : Vec 2 → Vec 2 := fun x => matVecMul (B x) (g x) with hb
    have bm : MemLp b 2 (volume.restrict Q.toSet) :=
      (P3.energy_of_subset_cube (transposeCoeff a) Q hQs hUm subset_rfl gm).1
    have sη : ContDiff ℝ ∞ η := hcut.contDiff_η
    have sφ : ContDiff ℝ ∞ (heat D.q 4 φ) := contDiff_heat hq mφ (by norm_num)
    have sσ : ContDiff ℝ ∞ (heat D.q 4 σ) := contDiff_heat hq mσ (by norm_num)
    have hφH := isH1Loc_valAt hs.isH1Loc p
    have hσH := isH1Loc_valAt hs.stream_isH1Loc p
    have mem : ∀ {u : Vec 2 → ℝ} {du : Vec 2 → Vec 2}, IsH1Loc univ u du →
        ∀ {U : Set (Vec 2)}, Bornology.IsBounded U → MemLp u 2 (volume.restrict U) :=
      fun hu _ hU => (hu.memL2 _ hU.isCompact_closure (subset_univ _)).mono_measure
        (Measure.restrict_mono subset_closure le_rfl)
    set Xf : Vec 2 → ℝ := fun x => vecDot (matVecMul D.sbar p) (g x) - vecDot p (b x) with hXf
    have iX : Integrable Xf (volume.restrict Q.toSet) :=
      (P2.integrable_vecDot_of_memLp (memLp_const _) gm).sub
        (P2.integrable_vecDot_of_memLp (memLp_const _) bm)
    set F₁ : Vec 2 → ℝ := fun x => (1 - η x) * Xf x with hF₁
    set F₃a : Vec 2 → ℝ := fun x => (φ x - heat D.q 4 φ x) * vecDot (b x) (grad η x) with hF₃a
    set F₃b : Vec 2 → ℝ := fun x =>
      (σ x - heat D.q 4 σ x) * vecDot (g x) (matVecMul rot (grad η x)) with hF₃b
    have i1 : Integrable F₁ (volume.restrict Q.toSet) :=
      integrable_cont_mul hUb hUm (continuous_const.sub sη.continuous) iX
    have cη : ∀ j, Continuous fun x => grad η x j := fun j =>
      (contDiff_grad_apply sη j).continuous
    have i3 : Integrable F₃a (volume.restrict Q.toSet) := by
      have h1 : MemLp (fun x => φ x - heat D.q 4 φ x) 2 (volume.restrict Q.toSet) :=
        (mem hφH hUb).sub (memLp_two_of_continuous hUb hUm sφ.continuous)
      have h2 : MemLp (fun x => vecDot (b x) (grad η x)) 2 (volume.restrict Q.toSet) := by
        have : (fun x => vecDot (b x) (grad η x)) =
            fun x => grad η x 0 * b x 0 + grad η x 1 * b x 1 := by
          funext x
          simp only [vecDot, Fin.sum_univ_two]
          ring
        rw [this]
        exact (memLp_cont_mul hUb hUm (cη 0) (bm.eval 0)).add
          (memLp_cont_mul hUb hUm (cη 1) (bm.eval 1))
      exact h1.integrable_mul h2
    have i4 : Integrable F₃b (volume.restrict Q.toSet) := by
      have h1 : MemLp (fun x => σ x - heat D.q 4 σ x) 2 (volume.restrict Q.toSet) :=
        (mem hσH hUb).sub (memLp_two_of_continuous hUb hUm sσ.continuous)
      have h2 : MemLp (fun x => vecDot (g x) (matVecMul rot (grad η x))) 2
          (volume.restrict Q.toSet) := by
        have : (fun x => vecDot (g x) (matVecMul rot (grad η x))) =
            fun x => grad η x 0 * g x 1 - grad η x 1 * g x 0 := by
          funext x
          simp [vecDot, matVecMul, rot, Fin.sum_univ_two]
          ring
        rw [this]
        exact (memLp_cont_mul hUb hUm (cη 0) (gm.eval 1)).sub
          (memLp_cont_mul hUb hUm (cη 1) (gm.eval 0))
      exact h1.integrable_mul h2
    have e1 : ellOne L B D.sbar η p g = volumeAverage Q.toSet F₁ := rfl
    have e3 : ellThree L B D.q η φ σ g =
        volumeAverage Q.toSet fun x => F₃b x - F₃a x := by
      have h1 : ellThree L B D.q η φ σ g =
          -volumeAverage Q.toSet F₃a + volumeAverage Q.toSet F₃b := rfl
      rw [h1]
      simp only [volumeAverage]
      rw [integral_sub i4 i3]
      ring
    -- the cells inside are not seen
    have inner : ∀ n ∈ idx M₀, n ∉ S → ∀ x ∈ (unitCell n).toSet,
        η x = 1 ∧ grad η x = 0 := by
      intro n hn hnS x hx
      have hn' : n ∈ idx (M₀ - 2) := by
        by_contra h
        exact hnS (Finset.mem_sdiff.2 ⟨hn, h⟩)
      have h1 := norm_lt_of_mem_cell hn' hx
      have h2 : 3 / 2 < bdryDist L x := by
        have h3 : ((M₀ - 2 : ℕ) : ℝ) = M₀ - 2 := by
          rw [Nat.cast_sub hM2]
          norm_num
        have h4 : (L : ℝ) = 2 * M₀ + 1 := by exact_mod_cast hM₀
        refine lt_of_lt_of_le ?_ (le_max_right _ _)
        rw [h3] at h1
        linarith
      refine ⟨hcut.η_eq_one x h2.le, ?_⟩
      by_contra h
      exact absurd (bdryDist_le_of_grad_η_ne_zero hcut h) (not_le.2 h2)
    have zero1 : ∀ n ∈ idx M₀, n ∉ S → ∫ x in (unitCell n).toSet, F₁ x = 0 := by
      intro n hn hnS
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
      simp [hF₁, (inner n hn hnS x hx).1]
    have zero3 : ∀ n ∈ idx M₀, n ∉ S →
        ∫ x in (unitCell n).toSet, F₃b x - F₃a x = 0 := by
      intro n hn hnS
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
      simp [hF₃a, hF₃b, (inner n hn hnS x hx).2, vecDot, matVecMul]
    -- one cell
    have cell : ∀ n ∈ S,
        |∫ x in (unitCell n).toSet, F₁ x| ≤
            k * (H n * X n ^ 2) * pairNorm B (unitCell n).toSet (solPair B g) ∧
          |∫ x in (unitCell n).toSet, F₃b x - F₃a x| ≤
            k * (H n * X n ^ 2) * pairNorm B (unitCell n).toSet (solPair B g) := by
      intro n hn
      have hnM : n ∈ idx M₀ := (Finset.mem_sdiff.1 hn).1
      have hCQ : (unitCell n).toSet ⊆ Q.toSet := cell_subset hM₀ hnM
      let C : Cube 2 := unitCell n
      have hCb : Bornology.IsBounded C.toSet := C.isBounded
      have hCm : MeasurableSet C.toSet := C.measurableSet
      have hfinC := isFiniteMeasure_restrict_of_isBounded hCb
      have hH1 : 1 ≤ H n := hs.one_le_H n
      have hX1 : 1 ≤ X n := hs.one_le_X n
      have hX2 : 1 ≤ X n ^ 2 := one_le_pow₀ hX1
      set w : H1Function C.toSet := P3.restrictH1 v C.isOpen hCQ with hw
      have hwsol : IsWeakSol (transposeCoeff a).field C.toSet w.grad :=
        P3.isWeakSol_mono hv hCQ
      have hwg : w.grad = g := rfl
      set z := pairNorm B C.toSet (solPair B g) with hz
      have hz0 : 0 ≤ z := Real.sqrt_nonneg _
      have hzw : pairNorm (transposeCoeff a).field C.toSet
          (solPair (transposeCoeff a).field w.grad) = z := rfl
      have hpow : Λ ^ 2 ≤ Λ ^ (N + 1) := pow_le_pow_right₀ hΛ1 (by omega)
      have hHX : H n ≤ H n * X n ^ 2 :=
        le_mul_of_one_le_right (zero_le_one.trans hH1) hX2
      have hηg : ∀ x i, |grad η x i| ≤ D₀ := by
        intro x i
        refine (abs_apply_le_vecLen _ i).trans (le_trans ?_ (le_max_left C₀ 0))
        have h := hcut.deriv_η_le x
        have : 0 ≤ opNorm (hess η x) := norm_nonneg _
        linarith
      have hηh : ∀ x i j, |hess η x i j| ≤ D₀ := by
        intro x i j
        refine (abs_apply_le_opNorm _ i j).trans (le_trans ?_ (le_max_left C₀ 0))
        have h := hcut.deriv_η_le x
        have : 0 ≤ vecLen (grad η x) := Real.sqrt_nonneg _
        linarith
      constructor
      · -- `ℓ_1`
        have h := abs_integral_cell_one hCd hCd0 hs n hp hD0 sη hcut.η_nonneg hcut.η_le_one
          hηg w hwsol
        refine h.trans (mul_le_mul_of_nonneg_right ?_ hz0)
        have hK1K : 2 * Cd * (1 + 2 * D₀) ≤ K :=
          le_add_of_nonneg_right (mul_nonneg (by norm_num) hK30)
        rw [hk]
        exact mul_le_mul (mul_le_mul hK1K hpow (pow_nonneg hΛ _) hK0) hHX
          (zero_le_one.trans hH1) (mul_nonneg hK0 (pow_nonneg hΛ _))
      · -- `ℓ_3`
        obtain ⟨c₁, c₂, hcc⟩ := hgr Λ D.sbar a (D.phi a) (D.sig a) X H hs (intVec n) p
        rw [nearest_intVec] at hcc
        have h := abs_integral_cell_three hc hCd hCd0 hCp hCp0 hCg hS₀ htail hs n hp gφ gσ
          hcc hD0 sη hηg hηh w hwsol
        refine h.trans (mul_le_mul_of_nonneg_right ?_ hz0)
        refine mul_le_mul_of_nonneg_right ?_
          (mul_nonneg (zero_le_one.trans hH1) (sq_nonneg _))
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK10) (pow_nonneg hΛ _)
    -- sum over the cells
    have hSM : S ⊆ idx M₀ := Finset.sdiff_subset
    have r1 := abs_volumeAverage_le_of_cells hM₀ (transposeCoeff a) gm i1 hSM hk0
      (c := fun n => H n * X n ^ 2) (fun n hn => (cell n hn).1) zero1
    have i43 : IntegrableOn (fun x => F₃b x - F₃a x) Q.toSet := i4.sub i3
    have r3 := abs_volumeAverage_le_of_cells hM₀ (transposeCoeff a) gm i43 hSM hk0
      (c := fun n => H n * X n ^ 2) (fun n hn => (cell n hn).2) zero3
    rw [e1, e3]
    refine (add_le_add r1 r3).trans (le_of_eq ?_)
    change _ = energyNorm B Q.toSet g * (2 * (k * √2 * √(∑ n ∈ S, (H n * X n ^ 2) ^ 2) / L))
    ring

end HDHC.Plane
