module

public import HDHC.Proofs.CellFour.LayerMass.Cubes
public import HDHC.Proofs.Cell.Closing
public import HDHC.Proofs.Cell.PatchPairing.Restrict

/-!
# The mass of a solution on one cube along the boundary of the cell

Helper file of `HDHC.LayerMass.proof` ((3.15)): the trace Poincaré inequality on the cube controls
the distance to the mean on the cube, and the trace on the face in the boundary of the cell then
controls the mean.
-/

@[expose] public section

open MeasureTheory Set Matrix

namespace HDHC

namespace CellC.LayerMass

theorem cube_bound {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) :
    ∃ c : ℝ, 1 ≤ c ∧
      ∀ (ρ H : ℝ), 1 ≤ ρ → 1 ≤ H → ∀ a : CoeffSpace d,
        HasDescendantBound γ ρ H (unitCell 0) a →
          ∀ (u : H1Function (unitCell (0 : Fin d → ℤ)).toBox.toSet) (g : Vec d → ℝ),
            IsTrace (unitCell 0).toBox u g →
              (∀ w : H10Function (unitCell (0 : Fin d → ℤ)).toBox.toSet,
                ∫ x in (unitCell (0 : Fin d → ℤ)).toBox.toSet,
                  vecDot (matVecMul (a.field x) (u.grad x)) (w.grad x) = 0) →
                ∀ (k : ℕ), ∀ j ∈ grid d k, ∀ (i : Fin d) (s : Bool),
                  j ∈ BoxPoincare.slabIdx (fun _ => 3 ^ k) i s →
                    ∫ x in (cube k j).toSet, u.toFun x ^ 2 ≤
                      c * ρ * H * mesh k ^ (2 - γ) *
                          (∫ x in (cube k j).toSet,
                            vecDot (u.grad x) (matVecMul (a.field x) (u.grad x))) +
                        4 * mesh k *
                          ∫ x, g x ^ 2 ∂BoxPoincare.boxFace (cube k j).toBox i s := by
  obtain ⟨c, hc, hB⟩ := BoxPoincare.proof d hd γ h0 h1 1 le_rfl
  refine ⟨8 * c, by linarith, ?_⟩
  intro ρ H hρ hH a hBd
  set Q := (unitCell (0 : Fin d → ℤ)).toBox with hQdef
  intro u g hg hsol k j hj i s hs
  set B := (cube k j).toBox with hBdef
  set t := mesh k with ht
  have htpos : 0 < t := mesh_pos k
  have hQ : Q.IsNondegenerate := cell_nondegenerate
  have hBnd : B.IsNondegenerate := BoxPoincare.cube_nondegenerate htpos
  have hBset : B.toSet = (cube k j).toSet := Cube.toBox_toSet _
  have hsub : B.toSet ⊆ Q.toSet := by
    rw [hBset, hQdef, Cube.toBox_toSet]; exact cube_subset hj
  have haQ := RobinMean.ellipticOn_unitCell a (0 : Fin d → ℤ)
  have haB : IsEllipticOn B.toSet a.field := by
    obtain ⟨hm, lam, Lam, hell⟩ := haQ
    exact ⟨fun p q => (hm p q).mono_measure (Measure.restrict_mono hsub le_rfl), lam, Lam,
      ae_mono (Measure.restrict_mono hsub le_rfl) hell⟩
  set v : H1Function B.toSet := C6.restrictH1 hsub u with hv
  obtain ⟨h, htr⟩ := (TraceExists.proof d B hBnd).1 v
  -- the pair on the small cube
  have hgrad : MemLp v.grad 2 (volume.restrict B.toSet) := memLp_pi_iff.2 v.gradMemL2
  have hpair : IsCompatiblePair B.toSet
      (fun x => (v.grad x, matVecMul (a.field x) (v.grad x))) := by
    refine ⟨⟨v, Filter.EventuallyEq.rfl⟩, (haB.memLp_flux hgrad).1, fun w => ?_⟩
    have hBm : MeasurableSet B.toSet := B.measurableSet_toSet
    set W := H10Function.ofLib (w.toLib.extendByZeroToOpenSuperset hBm
      Q.isOpen_toSet hsub) with hW
    have h2 := hsol W
    have h3 : ∀ x, vecDot (matVecMul (a.field x) (u.grad x)) (W.grad x) =
        B.toSet.indicator
          (fun x => vecDot (matVecMul (a.field x) (v.grad x)) (w.grad x)) x := fun x => by
      have e : W.grad x = B.toSet.indicator w.grad x := rfl
      rw [e]
      by_cases hx : x ∈ B.toSet
      · rw [indicator_of_mem hx, indicator_of_mem hx]; rfl
      · rw [indicator_of_notMem hx, indicator_of_notMem hx]; simp [vecDot]
    simp only [h3] at h2
    rwa [setIntegral_indicator hBm, inter_eq_self_of_subset_right hsub] at h2
  have hunion : IsCellUnion (unitCell 0) t 1 B := by
    refine ⟨{cube k j}, by simp, fun R hR => ?_, by simp [B]⟩
    rw [Finset.mem_singleton.1 hR]
    exact ⟨isDesc_cube k j hj, cube_side k j⟩
  set m := volumeAverage B.toSet v.toFun with hm
  have hP := hB ρ H hρ hH 0 a hBd k B hBnd hunion v h _ htr hpair m (Or.inl rfl)
  -- the energy of the pair
  set D := ∫ x in B.toSet, vecDot (v.grad x) (matVecMul (a.field x) (v.grad x)) with hD
  have hEn : ∫ x in B.toSet, pairEnergy (a.field x) (v.grad x, matVecMul (a.field x) (v.grad x))
      = 2 * D := by
    rw [hD, ← integral_const_mul]
    obtain ⟨-, lam, Lam, hell⟩ := id haB
    refine integral_congr_ae (hell.mono fun x hx => ?_)
    have := pairEnergy_exchange hx (θ := 1) (by norm_num) (v.grad x) 0
    have e0 : matVecMul (a.field x)ᵀ 0 = 0 := by funext i; simp [matVecMul]
    rw [one_smul, one_smul, add_zero, e0, sub_zero] at this
    have e1 : vecDot (0 : Vec d) (matVecMul (a.field x) 0) = 0 := by simp [vecDot]
    show pairEnergy _ _ = 2 * _
    rw [this, e1]; ring
  rw [hEn] at hP
  -- the trace on the face in the boundary of the cell
  set F := BoxPoincare.boxFace B i s with hF
  have hFB : F ≤ B.surface := BoxPoincare.boxFace_le_surface B i s
  have hFQ : F ≤ Q.surface := by
    have h := BoxPoincare.boxFace_gridCube_le (c := corner d) htpos (n := fun _ => 3 ^ k)
      (fun _ => Nat.one_le_pow _ _ (by norm_num)) hs
    rw [gridBox_eq] at h
    exact h.trans (BoxPoincare.boxFace_le_surface Q i s)
  have haeF : h =ᵐ[F] g := by
    have h2 := (TraceSubBox.proof d B Q hBnd hQ hsub).2.1 u g hg v h htr Filter.EventuallyEq.rfl
    have e : F.restrict Q.boundary = F :=
      Measure.restrict_eq_self_of_ae_mem (ae_mono hFQ (Box.ae_surface_mem_boundary hQ))
    have hle : F ≤ B.surface.restrict Q.boundary := e ▸ Measure.restrict_mono le_rfl hFB
    exact ae_mono hle h2
  have hgF : MemLp g 2 F := hg.memL2.mono_measure hFQ
  have hhm : MemLp (fun x => h x - m) 2 B.surface := htr.memL2.sub (memLp_const m)
  set A := ∫ x in B.toSet, (v.toFun x - m) ^ 2 with hA
  set E := ∫ x, (h x - m) ^ 2 ∂B.surface with hE
  set G := ∫ x, g x ^ 2 ∂F with hG
  have hFvol : F.real univ = t ^ (d - 1) := BoxPoincare.boxFace_real_univ (cube k j) htpos.le i s
  have htd : t ^ d = t * t ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hm2 : t ^ (d - 1) * m ^ 2 ≤ 2 * E + 2 * G := by
    have i1 : Integrable (fun x => (g x - m) ^ 2) F :=
      (hgF.sub (memLp_const m)).integrable_sq
    have i2 := hgF.integrable_sq
    have e1 : t ^ (d - 1) * m ^ 2 = ∫ _, m ^ 2 ∂F := by
      rw [integral_const, smul_eq_mul, hFvol]
    have e2 : ∫ x, (g x - m) ^ 2 ∂F ≤ E := by
      have e3 : ∫ x, (g x - m) ^ 2 ∂F = ∫ x, (h x - m) ^ 2 ∂F :=
        integral_congr_ae (haeF.mono fun x hx => by simp only [hx])
      rw [e3]
      exact integral_mono_measure hFB (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        hhm.integrable_sq
    have e4 : ∫ _, m ^ 2 ∂F ≤ 2 * (∫ x, (g x - m) ^ 2 ∂F) + 2 * G := by
      rw [hG, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (i1.const_mul 2) (i2.const_mul 2)]
      refine integral_mono (integrable_const _) ((i1.const_mul 2).add (i2.const_mul 2)) fun x => ?_
      dsimp only
      nlinarith [sq_nonneg (2 * g x - m)]
    linarith
  have hfin : volume B.toSet ≠ ⊤ := B.volume_ne_top
  have : IsFiniteMeasure (volume.restrict B.toSet) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
  have hu2 : ∫ x in B.toSet, v.toFun x ^ 2 ≤ 2 * A + 2 * (t ^ d * m ^ 2) := by
    have i1 : IntegrableOn (fun x => (v.toFun x - m) ^ 2) B.toSet :=
      (v.memL2.sub (memLp_const m)).integrable_sq
    have i2 : IntegrableOn (fun x => v.toFun x ^ 2) B.toSet := v.memL2.integrable_sq
    have hvol : volume.real B.toSet = t ^ d := by
      rw [hBset]; exact BoxPoincare.volume_real_cube (Q := cube k j) htpos
    have e1 : t ^ d * m ^ 2 = ∫ _ in B.toSet, m ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, hvol]
    rw [e1, hA, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (i1.const_mul 2) (integrable_const _)]
    refine integral_mono i2 ((i1.const_mul 2).add (integrable_const _)) fun x => ?_
    dsimp only
    nlinarith [sq_nonneg (v.toFun x - 2 * m)]
  have hA0 : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hE0 : 0 ≤ E := integral_nonneg fun _ => sq_nonneg _
  have hmain : ∫ x in B.toSet, v.toFun x ^ 2 ≤ 4 * (A + t * E) + 4 * t * G := by
    have h2 : t ^ d * m ^ 2 ≤ t * (2 * E + 2 * G) := by
      rw [htd, mul_assoc]; exact mul_le_mul_of_nonneg_left hm2 htpos.le
    have h3 : 0 ≤ t * E := mul_nonneg htpos.le hE0
    linarith
  rw [← hBset]
  change ∫ x in B.toSet, v.toFun x ^ 2 ≤ 8 * c * ρ * H * t ^ (2 - γ) * D + 4 * t * G
  refine hmain.trans ?_
  have h4 : 4 * (A + t * E) ≤ 4 * (c * ρ * H * t ^ (2 - γ) * (2 * D)) :=
    mul_le_mul_of_nonneg_left hP (by norm_num)
  linarith

end CellC.LayerMass

end HDHC
