module

public import HDHC.Proofs.Compact.GeneralLoads.Geometry
public import HDHC.Proofs.Compact.LocalMeasurement.Sample
public import HDHC.Proofs.Compact.LocalMinimizer.Space
public import HDHC.Proofs.Cube.Admissible
public import HDHC.Proofs.Three.UnitTestSize.Energy

/-!
# The energy of the adjoint solution by the corrected load

Helpers for `UnitTestSize.Stmt`: the correction of a smooth load by a load family is finitely
supported, and `B ≤ 6` times its cost.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.H7

open W8

variable {d n : ℕ} {S : Type} [MeasurableSpace S]

omit [MeasurableSpace S] in
/-- The sum of the corrections of a compactly supported load is a correction of finitely many
cells. -/
theorem exists_sum_correction (hd : 1 ≤ d) {L : Mat d} (hL : IsUnit L.det) {Γ : ℝ}
    {Y : LoadFamily d n S} {x : Sample d S} {b : Vec d → BlockVec d} (hb : HasCompactSupport b)
    (hcor : ∀ k, IsCorrection (patchCells L Γ k) (Y.volt k b x) (Y.current k b x))
    (hzero : ∀ k, Disjoint (patch L k) (tsupport b) →
      Y.volt k b x = 0 ∧ Y.current k b x = 0) :
    ∃ Z : Finset (Fin d → ℤ), IsCorrection (Z : Set (Fin d → ℤ)) (Y.sumVolt b x)
      (Y.sumCurrent b x) := by
  classical
  have hfin := K11.finite_patches hd hL hb
  set T := hfin.toFinset with hT
  have hcells : (⋃ k ∈ T, patchCells L Γ k).Finite :=
    T.finite_toSet.biUnion fun k _ => LoadK6.finite_patchCells L Γ k
  set Z := hcells.toFinset with hZ
  have hout : ∀ k ∉ T, Y.volt k b x = 0 ∧ Y.current k b x = 0 := by
    intro k hk
    refine hzero k (Set.disjoint_iff_inter_eq_empty.2 ?_)
    refine Set.not_nonempty_iff_eq_empty.1 fun h => hk ?_
    rw [hT, Set.Finite.mem_toFinset]
    exact h
  have hmem : ∑ k ∈ T, (Y.volt k b x, Y.current k b x) ∈ LocalMin.corrections Z n := by
    refine Submodule.sum_mem _ fun k hk => ?_
    refine (hcor k).mono fun z hz => ?_
    rw [hZ, Set.Finite.coe_toFinset]
    exact Set.mem_biUnion hk hz
  have hv : Y.sumVolt b x = ∑ k ∈ T, Y.volt k b x := by
    funext y
    rw [Finset.sum_apply, LoadFamily.sumVolt, tsum_eq_sum (s := T) fun k hk => ?_]
    rw [(hout k hk).1, Pi.zero_apply]
  have hc : Y.sumCurrent b x = ∑ k ∈ T, Y.current k b x := by
    funext z a
    rw [Finset.sum_apply, Finset.sum_apply, LoadFamily.sumCurrent,
      tsum_eq_sum (s := T) fun k hk => ?_]
    rw [(hout k hk).2, Pi.zero_apply, Pi.zero_apply]
  have h : IsCorrection (Z : Set (Fin d → ℤ))
      (∑ k ∈ T, (Y.volt k b x, Y.current k b x)).1
      (∑ k ∈ T, (Y.volt k b x, Y.current k b x)).2 := hmem
  rw [Prod.fst_sum, Prod.snd_sum] at h
  refine ⟨Z, ?_⟩
  rw [hv, hc]
  exact h

/-- (6.3) with a smooth load whose values at the cells are the data: the energy and the mass norm of
the adjoint solution are at most six times the cost of the corrected load. -/
theorem energyTerm_le [StandardBorelSpace S] {E : WalkEnv d n S} {s : WalkConst} {U t σ : ℝ}
    (hd : 1 ≤ d) (ht : 1 ≤ t) {a c : (Fin d → ℤ) → Vec d} {B : Finset (Fin d → ℤ)}
    (hac : ∀ z ∉ B, a z = 0 ∧ c z = 0) {x : Sample d S} (hx : W8.GoodSample E s U x)
    (V : CellEnv d S) (F : Level d n S) (hσ : σ = 1 ∨ σ = -1)
    (hprice : ∀ z (v k : Terminal d n → ℝ),
      unitPrice U (E.field x z) v k = unitPrice F.U (F.field x z) v (σ • k))
    {b : Vec d → BlockVec d} (hb : ∀ z, b (intVec z) = (a z, σ • c z))
    {y : Contact d n → ℝ} {J : (Fin d → ℤ) → Terminal d n → ℝ} {Z : Finset (Fin d → ℤ)}
    (hcor : IsCorrection (Z : Set (Fin d → ℤ)) y J) :
    energyTerm E U t a c x ≤ 6 * massCost V F (E.mass x) t 0 x b y J := by
  classical
  have ht0 : 0 < t := by linarith
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  set l : (Fin d → ℤ) → Terminal d n → ℝ := fun z => cellFlatVolt (a z) with hl
  set kc : (Fin d → ℤ) → Terminal d n → ℝ := fun z => flatCurrent (c z) with hkc
  have hlfin : l.support.Finite := by
    refine B.finite_toSet.subset fun z hz => ?_
    by_contra h
    refine hz ?_
    funext q
    simp [hl, cellFlatVolt, (hac z h).1, vecDot]
  have hkfin : kc.support.Finite := by
    refine B.finite_toSet.subset fun z hz => ?_
    by_contra h
    refine hz ?_
    funext q
    simp [hkc, flatCurrent, (hac z h).2, vecDot]
  have hneg : IsCorrection (Z : Set (Fin d → ℤ)) (σ • y) (σ • J) := by
    have h1 : (y, J) ∈ LocalMin.corrections Z n := hcor
    exact Submodule.smul_mem _ σ h1
  have hjfin : (σ • J).support.Finite := by
    refine Z.finite_toSet.subset fun z hz => ?_
    by_contra h
    exact hz (hneg.current_eq_zero z h)
  have hyfin : y.support.Finite := by
    refine ((Z.finite_toSet.prod (Set.finite_univ (α := FacePlace d n)))).subset fun v hv => ?_
    refine ⟨?_, Set.mem_univ _⟩
    by_contra h
    exact hv (congrFun (hcor.volt_eq_zero v.1 h) ⟨v.2.1, true, v.2.2⟩)
  have hmain := CorrectionPrice.proof d n s.k U E.rateBound (max s.c 1) (max s.c 1) t
    (E.field x) (E.weights x) (E.mass x) hd ht hx.field hx.mass l kc (σ • J) hlfin hkfin hjfin
    (fun z => isZeroTotal_flatCurrent (c z)) hneg.isCurrentField y hyfin
  -- the left side
  have hleft : energyTerm E U t a c x =
      ∑' z, ENNReal.ofReal (energy (E.field x z)
          (cellVolt (E.adjoint U t (.flux a c) x) z - l z)) +
        ENNReal.ofReal t⁻¹ * massNormSq (E.mass x) (E.adjoint U t (.flux a c) x) := by
    have h1 : ∀ z, cellE (E.field x) z (E.adjoint U t (.flux a c) x - slopeData a z) =
        energy (E.field x z) (cellVolt (E.adjoint U t (.flux a c) x) z - l z) := by
      intro z
      have h2 : cellVolt (E.adjoint U t (.flux a c) x - slopeData a z) z =
          cellVolt (E.adjoint U t (.flux a c) x) z - l z := by
        funext q
        simp only [cellVolt, Pi.sub_apply, hl, slopeData_glue]
      rw [cellE, h2]
    rw [energyTerm, one_div]
    exact congrArg (· + _) (tsum_congr fun z => by rw [h1])
  rw [hleft]
  refine hmain.trans (mul_le_mul' le_rfl (le_of_eq ?_))
  -- the right side
  have hm0 : ∀ v, 0 ≤ E.mass x v := hx.mass_nonneg
  have hf0 : ∀ z, 0 ≤ faceSum z fun v => E.mass x v * y v ^ 2 := fun z =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (hm0 _) (sq_nonneg _)
  have hnorm : massNormSq (E.mass x) y =
      ∑' z, ENNReal.ofReal (faceSum z fun v => E.mass x v * y v ^ 2) := by
    rw [massNormSq, ENNReal.tsum_prod' (f := fun v : Contact d n =>
      ENNReal.ofReal (E.mass x v * y v ^ 2))]
    exact tsum_congr fun z => by
      rw [tsum_fintype, faceSum, ENNReal.ofReal_sum_of_nonneg fun _ _ =>
        mul_nonneg (hm0 _) (sq_nonneg _)]
  have hprice' : ∀ z, ENNReal.ofReal (unitPrice U (E.field x z) (l z + cellVolt y z)
      (kc z + (σ • J) z)) = loadPrice F x b y J z := by
    intro z
    have h1 : σ • (kc z + (σ • J) z) = flatCurrent (σ • c z) + J z := by
      funext q
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hkc, CubeQ1.flatCurrent_smul]
      linear_combination (J z q) * hσ2
    rw [hprice, h1, loadPrice, hb]
  rw [massCost, hnorm, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine tsum_congr fun z => ?_
  rw [Real.rpow_zero, ENNReal.ofReal_one, one_mul, hprice', ENNReal.ofReal_mul (by positivity)]

end HDHC.H7
