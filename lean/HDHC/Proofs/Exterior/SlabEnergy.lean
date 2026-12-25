module

public import HDHC.Statements.Exterior.SlabEnergy
public import HDHC.Statements.Exterior.LocalEnergy
import HDHC.Proofs.Exterior.GoodPhase
import HDHC.Proofs.Exterior.LocalEnergy.Proof
import HDHC.Proofs.Exterior.MaxWeightMoments
import HDHC.Proofs.Exterior.ThinScales
import HDHC.Proofs.Exterior.SlabEnergy.Crude
import HDHC.Proofs.Exterior.SlabEnergy.Mass
import HDHC.Proofs.Exterior.SlabEnergy.Tame
import HDHC.Proofs.Three.DeterminantRatio.LevelComparison

/-!
# The energy in a thin slab

Target `SlabEnergy.Stmt`. The local energies `LocalEnergy.Stmt` are a hypothesis; the scales of the
thin setting and the moments of the maximal weight are proved.

In a level below a power of `2K` the energy identity and the moments of the mass give the bound.
In a larger level each energy is split into the energy of its cell and the mass terms. The first
part is bounded by the averaged local energies of shifted boxes, the second by the maximal weight.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

open ExtF

/-- E41 from the local energies. -/
theorem SlabEnergy.proof_of (hloc : LocalEnergy.Stmt) : SlabEnergy.Stmt := by
  intro q hq k ρ
  obtain ⟨profC, hprofC, hcrude⟩ := exists_crude_bound ThinScales.proof q hq ρ k
  obtain ⟨AL, profL, hAL, hlocal⟩ := exists_local_term hloc ThinScales.proof q hq ρ
  obtain ⟨Am, hAm, hball⟩ := exists_slab_near_ball ThinScales.proof q hq ρ
  obtain ⟨Ac, hAc, hcard⟩ := card_slab_le ThinScales.proof q hq ρ
  obtain ⟨Cs, -, hsc⟩ := ThinScales.proof q hq
  obtain ⟨profW, hW⟩ := MaxWeightMoments.proof q hq |q.s.c| (abs_nonneg _)
  set c : ℝ := |q.s.c| with hc
  have hc0 : 0 ≤ c := abs_nonneg _
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (1 + 4 * (1 + 2 * c)) one_lt_two
  set A : ℝ := AL + Am + Ac with hA
  refine ⟨fun p δ => A + profC p + N + |profL p δ| + |profW p δ|,
    fun n S _ _ D h lam p δ hp hδ => ?_⟩
  change lqNorm p (slabEnergy D k ρ lam) D.V.law ≤ _
  beta_reduce
  have h2K : (2 : ℝ) ≤ 2 * D.K := by linarith [h.one_lt]
  have h2K0 : (0 : ℝ) < 2 * D.K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * D.K := by linarith
  have hm := h.level.massLevel
  have hU1 : 1 ≤ D.F.U := hm.level.one_le
  have hU0 : 0 < D.F.U := zero_lt_one.trans_le hU1
  have hUd : 1 ≤ D.F.U ^ δ := Real.one_le_rpow hU1 hδ.le
  have hUm : 0 ≤ D.F.U ^ (-(1 / 40) : ℝ) := Real.rpow_nonneg hU0.le _
  have hA0 : 0 ≤ A := by positivity
  have hpC := hprofC p
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hL0 := abs_nonneg (profL p δ)
  have hW0 := abs_nonneg (profW p δ)
  set Q : ℝ := A + profC p + N + |profL p δ| + |profW p δ| with hQ
  rw [lossFactor, ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h2K0.le _)
    (Real.rpow_nonneg hU0.le _))]
  rcases le_or_gt ((2 * D.K) ^ A) D.F.U with hbig | hsmall
  swap
  · -- a level below a power of `2K`
    refine (hcrude n S D h lam p hp).trans (ENNReal.ofReal_le_ofReal ?_)
    have he : (0 : ℝ) ≤ 12 * Exterior.tau + 1 / 40 := by
      norm_num [Exterior.tau, Exterior.alp]
    have h1 : D.F.U ^ (12 * Exterior.tau + 1 / 40) ≤ (2 * D.K) ^ A := by
      refine (Real.rpow_le_rpow hU0.le hsmall.le he).trans ?_
      rw [← Real.rpow_mul h2K0.le]
      refine Real.rpow_le_rpow_of_exponent_le h2K1 (mul_le_of_le_one_right hA0 ?_)
      norm_num [Exterior.tau, Exterior.alp]
    have h2 : D.F.U ^ (12 * Exterior.tau) ≤ (2 * D.K) ^ A * D.F.U ^ (-(1 / 40) : ℝ) := by
      have h3 : D.F.U ^ (12 * Exterior.tau) =
          D.F.U ^ (12 * Exterior.tau + 1 / 40) * D.F.U ^ (-(1 / 40) : ℝ) := by
        rw [← Real.rpow_add hU0]; congr 1; ring
      rw [h3]
      exact mul_le_mul_of_nonneg_right h1 hUm
    have h4 : (2 * D.K) ^ profC p * (2 * D.K) ^ A ≤ (2 * D.K) ^ Q := by
      rw [← Real.rpow_add h2K0]
      exact Real.rpow_le_rpow_of_exponent_le h2K1 (by linarith only [hQ, hN0, hL0, hW0])
    refine (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg h2K0.le _)).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right (h4.trans ?_) hUm
    exact le_mul_of_one_le_right (Real.rpow_nonneg h2K0.le _) hUd
  -- a large level
  have hbig' : ∀ r : ℝ, r ≤ A → (2 * D.K) ^ r ≤ D.F.U := fun r hr =>
    (Real.rpow_le_rpow_of_exponent_le h2K1 hr).trans hbig
  have ht : 0 < D.t := (Real.rpow_pos_of_pos hU0 _).trans_le h.le_time
  obtain ⟨-, hV, -, -, -, -, -, -, -, hf, hv⟩ := hsc n S D h
  have hMF : D.F.M.PosDef := ThreeRatio.posDef_M hm.level
  have : IsProbabilityMeasure D.V.law := hm.cellEnv.isProbabilityMeasure
  obtain ⟨Z, hZm, hZ, hZp⟩ := hlocal n S D h (hbig' AL (by linarith only [hA, hAm, hAc])) lam
  have hmass := ae_massTerm_le D h ht hV hf hv
    (hball n S D h (hbig' Am (by linarith only [hA, hAL, hAc])))
    (fun lam j => finite_slabCells D hMF.posSemidef h.orthonormal h.eigenvector hU0.le ρ lam j)
    (hcard n S D h (hbig' Ac (by linarith only [hA, hAL, hAm])) hMF.posSemidef)
  set a : ℝ := 4 * (1 + 2 * c) * D.F.U ^ (-(1 / 40) : ℝ) with ha
  have ha0 : 0 ≤ a := mul_nonneg (by positivity) hUm
  have hsplit : ∀ᵐ x ∂D.V.law,
      slabEnergy D k ρ lam x ≤ Z x + ENNReal.ofReal a * D.maxWeight x ^ c := by
    filter_upwards [ae_energy_bounds D h ht hf hv, hZ, hmass] with x hx hxZ hxM
    obtain ⟨-, -, -, henergy⟩ := hx
    refine le_trans ?_ (add_le_add hxZ (hxM lam))
    unfold slabEnergy
    rw [← mul_add]
    refine mul_le_mul' le_rfl (iSup_le fun j => ?_)
    refine le_trans ?_ (add_le_add (le_iSup _ j) (le_iSup _ j))
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun z => ?_
    exact (ENNReal.ofReal_le_ofReal (henergy k z.1)).trans ENNReal.ofReal_add_le
  have hwm : Measurable fun x => D.maxWeight x ^ c :=
    (ThinData.measurable_maxWeight hm.cellEnv.measurable_weight).pow_const c
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine (lqNorm_mono_ae hp0.le hsplit).trans ?_
  refine (lqNorm_add_le hp hZm.aemeasurable (hwm.const_mul _).aemeasurable).trans ?_
  rw [lqNorm_const_mul hp0 ENNReal.ofReal_ne_top]
  have h1 := hZp p δ hp hδ
  have h2 := hW n S D h p δ hp hδ
  rw [mul_one, lossFactor] at h2
  refine (add_le_add h1 (mul_le_mul' le_rfl h2)).trans ?_
  have hKL : 0 ≤ (2 * D.K) ^ profL p δ * D.F.U ^ δ * D.F.U ^ (-(1 / 40) : ℝ) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg h2K0.le _) (zero_le_one.trans hUd)) hUm
  have hKW : 0 ≤ (2 * D.K) ^ profW p δ * D.F.U ^ δ :=
    mul_nonneg (Real.rpow_nonneg h2K0.le _) (zero_le_one.trans hUd)
  rw [← ENNReal.ofReal_mul ha0, ← ENNReal.ofReal_add hKL (mul_nonneg ha0 hKW)]
  refine ENNReal.ofReal_le_ofReal ?_
  set M : ℝ := (2 * D.K) ^ (|profL p δ| + |profW p δ|) with hM
  have hM0 : 0 ≤ M := Real.rpow_nonneg h2K0.le _
  have hML : (2 * D.K) ^ profL p δ ≤ M :=
    Real.rpow_le_rpow_of_exponent_le h2K1
      (by linarith only [le_abs_self (profL p δ), hW0])
  have hMW : (2 * D.K) ^ profW p δ ≤ M :=
    Real.rpow_le_rpow_of_exponent_le h2K1
      (by linarith only [le_abs_self (profW p δ), hL0])
  have hNM : (1 + 4 * (1 + 2 * c)) * M ≤ (2 * D.K) ^ Q := by
    have h3 : 1 + 4 * (1 + 2 * c) ≤ (2 * D.K) ^ (N : ℝ) := by
      rw [Real.rpow_natCast]
      exact hN.le.trans (pow_le_pow_left₀ zero_le_two h2K _)
    refine (mul_le_mul_of_nonneg_right h3 hM0).trans ?_
    rw [hM, ← Real.rpow_add h2K0]
    exact Real.rpow_le_rpow_of_exponent_le h2K1 (by linarith only [hQ, hA0, hpC])
  have h4 : (2 * D.K) ^ profL p δ * D.F.U ^ δ * D.F.U ^ (-(1 / 40) : ℝ) +
        a * ((2 * D.K) ^ profW p δ * D.F.U ^ δ) ≤
      (1 + 4 * (1 + 2 * c)) * M * (D.F.U ^ δ * D.F.U ^ (-(1 / 40) : ℝ)) := by
    have h5 : 0 ≤ D.F.U ^ δ * D.F.U ^ (-(1 / 40) : ℝ) :=
      mul_nonneg (zero_le_one.trans hUd) hUm
    have h6 := mul_le_mul_of_nonneg_right hML h5
    have h7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMW h5)
      (by positivity : (0 : ℝ) ≤ 4 * (1 + 2 * c))
    rw [ha]
    linear_combination h6 + h7
  refine h4.trans ?_
  rw [mul_assoc ((2 * D.K) ^ Q)]
  exact mul_le_mul_of_nonneg_right hNM (mul_nonneg (zero_le_one.trans hUd) hUm)

/-- The energy of the resolvent in a thin slab. -/
theorem SlabEnergy.proof : SlabEnergy.Stmt :=
  SlabEnergy.proof_of LocalEnergy.proof

end HDHC

end
