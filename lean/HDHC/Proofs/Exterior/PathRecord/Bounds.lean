module

public import HDHC.Proofs.Exterior.PathRecord.Reading
public import HDHC.Proofs.Exterior.PathRecord.Geometry
import HDHC.Proofs.Compact.ShapeAxioms.Forms
import HDHC.Proofs.Three.DeterminantRatio.LevelComparison

/-!
# The shape, the weights and the bounds for one array

The bounds for the level matrices make the region `x₀ + 2 U^{2τ} 𝓑` large compared with one cell and
small compared with `U^15`. For a fixed array the mark has `𝔼 Y² ≤ 8 U^{4τ} N max_z m'(P_z) e`, with
`e` at most the sum of the costs, and cutting at the exit changes the mean by at most that times the
probability of the exit.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal NNReal

namespace HDHC.ExtG

noncomputable section

variable {n : ℕ} {S : Type} [MeasurableSpace S] {D : ThinData n S} {C : ThinCut D}

/-! ## The shape -/

/-- With `2K` small compared with `U`, the matrix of the region is large, and it is bounded above by
`(2K)^κ t`. -/
theorem shape_bounds {q : ThinConst} (h : IsThinSetting q D) {κ : ℝ}
    (hform : ∀ a : Vec 4, (2 * D.K) ^ (-κ) * vecNormSq a ≤ a ⬝ᵥ (D.F.M *ᵥ a) ∧
      a ⬝ᵥ (D.F.M *ᵥ a) ≤ (2 * D.K) ^ κ * D.F.U * vecNormSq a)
    (hU : (2 * D.K) ^ (2 * κ) ≤ D.F.U) (h16 : 16 ≤ D.F.U) (hvol : 0 < D.vol) :
    ShapeBig D ∧ ∀ u : Vec 4, vecNormSq (shapeMap D *ᵥ u) ≤ (2 * D.K) ^ κ * D.t * vecNormSq u := by
  have h2K : (0 : ℝ) < 2 * D.K := by linarith [h.one_lt]
  have hU0 : 0 < D.F.U := by linarith
  have hM : D.F.M.PosSemidef := (ThreeRatio.posDef_M h.level.massLevel.level).posSemidef
  have ht : D.F.U ^ (2 : ℕ) ≤ D.t := by
    refine le_trans ?_ h.le_time
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    have : (0 : ℝ) ≤ Exterior.alp := by norm_num [Exterior.alp]
    push_cast
    linarith
  have ht0 : 0 ≤ D.t := le_trans (by positivity) ht
  have hT : D.F.U ≤ D.t / D.F.U := by
    rw [le_div_iff₀ hU0, ← pow_two]
    exact ht
  have heq : ∀ u : Vec 4, vecNormSq (shapeMap D *ᵥ u) =
      D.t / D.F.U * (u ⬝ᵥ (D.F.M *ᵥ u)) := by
    intro u
    have h1 : shapeMap D *ᵥ u = D.timeLength • (psdSqrt D.F.M *ᵥ u) :=
      smul_mulVec D.timeLength (psdSqrt D.F.M) u
    rw [h1, CompactK1.vecNormSq_smul, CompactK1.vecNormSq_psdSqrt hM, ThinData.timeLength,
      Real.sq_sqrt (div_nonneg ht0 hU0.le)]
  have hsq : (2 * D.K) ^ κ ≤ √D.F.U := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2K.le, mul_comm κ]
    exact_mod_cast hU
  have hpos : 0 < (2 * D.K) ^ κ := Real.rpow_pos_of_pos h2K _
  refine ⟨⟨hvol, fun u => ?_⟩, fun u => ?_⟩
  · have hn : 0 ≤ vecNormSq u := by
      unfold vecNormSq vecDot
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
    have h4 : 4 ≤ √D.F.U := by
      refine Real.le_sqrt_of_sq_le ?_
      linarith
    have h5 : √D.F.U ≤ D.F.U * (2 * D.K) ^ (-κ) := by
      rw [Real.rpow_neg h2K.le, ← div_eq_mul_inv, le_div_iff₀ hpos]
      calc √D.F.U * (2 * D.K) ^ κ ≤ √D.F.U * √D.F.U :=
            mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
        _ = D.F.U := Real.mul_self_sqrt hU0.le
    rw [heq]
    calc 4 * vecNormSq u ≤ D.F.U * (2 * D.K) ^ (-κ) * vecNormSq u :=
          mul_le_mul_of_nonneg_right (h4.trans h5) hn
      _ = D.F.U * ((2 * D.K) ^ (-κ) * vecNormSq u) := mul_assoc _ _ _
      _ ≤ D.t / D.F.U * (u ⬝ᵥ (D.F.M *ᵥ u)) :=
          mul_le_mul hT (hform u).1 (mul_nonneg (Real.rpow_nonneg h2K.le _) hn)
            (div_nonneg ht0 hU0.le)
  · rw [heq]
    calc D.t / D.F.U * (u ⬝ᵥ (D.F.M *ᵥ u))
        ≤ D.t / D.F.U * ((2 * D.K) ^ κ * D.F.U * vecNormSq u) :=
          mul_le_mul_of_nonneg_left (hform u).2 (div_nonneg ht0 hU0.le)
      _ = (2 * D.K) ^ κ * D.t * vecNormSq u := by
          field_simp

/-! ## The weights near a cell -/

theorem norm_intVec_sub_le_of_mem_latticeBox {k : ℕ} {z z' : Fin 4 → ℤ}
    (h : z' ∈ latticeBox k z) : ‖intVec z' - intVec z‖ ≤ k := by
  rw [mem_latticeBox_iff] at h
  refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg k)).2 fun i => ?_
  obtain ⟨h1, h2⟩ := h i
  have h3 : |z' i - z i| ≤ (k : ℤ) := abs_le.2 ⟨by omega, by omega⟩
  rw [Pi.sub_apply, Real.norm_eq_abs]
  simp only [intVec]
  exact_mod_cast h3

theorem localWeight_le_maxWeight (x : Sample 4 S) {k : ℕ} {z : Fin 4 → ℤ}
    (hz : ‖intVec z - D.x₀‖ + k ≤ D.F.U ^ 16) :
    C.localWeight k (C.restrict x) z ≤ D.maxWeight x := by
  refine max_le (le_max_left _ _) (Finset.sup_le fun z' hz' => ?_)
  unfold ThinCut.weights
  split_ifs with h
  · rw [ENNReal.ofReal_one]
    exact le_max_left _ _
  refine le_trans ?_ (le_max_right _ _)
  have hb : z' ∈ D.ball (D.F.U ^ 16) := by
    change ‖intVec z' - D.x₀‖ ≤ D.F.U ^ 16
    have h1 := norm_sub_le_norm_sub_add_norm_sub (intVec z') (intVec z) D.x₀
    have h2 := norm_intVec_sub_le_of_mem_latticeBox hz'
    linarith
  exact le_iSup₂ (f := fun w (_ : w ∈ D.ball (D.F.U ^ 16)) => ENNReal.ofReal (D.V.weight (x w)))
    z' hb

theorem localWeight_ne_top (k : ℕ) (X : C.Input) (z : Fin 4 → ℤ) : C.localWeight k X z ≠ ∞ := by
  refine (max_lt ENNReal.one_lt_top ?_).ne
  exact (Finset.sup_lt_iff ENNReal.zero_lt_top).2 fun _ _ => ENNReal.ofReal_lt_top

theorem one_le_toReal_localWeight (k : ℕ) (X : C.Input) (z : Fin 4 → ℤ) :
    1 ≤ (C.localWeight k X z).toReal := by
  have := ENNReal.toReal_mono (localWeight_ne_top k X z)
    (show (1 : ℝ≥0∞) ≤ C.localWeight k X z from le_max_left _ _)
  rwa [ENNReal.toReal_one] at this

theorem weights_le_toReal {k : ℕ} {X : C.Input} {z z' : Fin 4 → ℤ} (h : z' ∈ latticeBox k z)
    {W : ℝ≥0∞} (hW : C.localWeight k X z ≤ W) (hW' : W ≠ ∞) : C.weights X z' ≤ W.toReal := by
  have h1 : ENNReal.ofReal (C.weights X z') ≤ W :=
    le_trans (le_trans (Finset.le_sup (f := fun w => ENNReal.ofReal (C.weights X w)) h)
      (le_max_right _ _)) hW
  exact (ENNReal.ofReal_le_iff_le_toReal hW').1 h1

/-- The maximum of the local weights over the starting cells. -/
def topWeight (C : ThinCut D) (k : ℕ) (Z : Finset (Fin 4 → ℤ)) (X : C.Input) : ℝ≥0∞ :=
  Z.sup fun z => C.localWeight k X z

theorem topWeight_ne_top (k : ℕ) (Z : Finset (Fin 4 → ℤ)) (X : C.Input) :
    topWeight C k Z X ≠ ∞ :=
  ((Finset.sup_lt_iff ENNReal.zero_lt_top).2 fun z _ =>
    (localWeight_ne_top k X z).lt_top).ne

theorem one_le_faceSum {c : ℝ} {k : ℕ} {X : C.Input} (h : ArrayOK C X c k) (z : Fin 4 → ℤ) :
    1 ≤ faceSum z (C.mass X) := by
  have hcard : Fintype.card (FacePlace 4 n) = 4 * (3 ^ n) ^ 3 := by
    simp [Fintype.card_sigma, Fintype.card_subtype_compl]
  have harea : contactArea 4 n = (((3 : ℝ) ^ n) ^ 3)⁻¹ := by
    rw [contactArea, mesh, inv_pow]
  have h1 : ∑ _s : FacePlace 4 n, contactArea 4 n ≤ faceSum z (C.mass X) :=
    Finset.sum_le_sum fun s _ => h.mass.area_le (z, s)
  refine le_trans ?_ h1
  rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, harea]
  push_cast
  rw [mul_assoc, mul_inv_cancel₀ (by positivity)]
  norm_num

/-! ## The bounds for one array -/

/-- The second moment of the mark and the error of its mean, for one array. -/
theorem array_bounds {q : ThinConst} (hs : IsThinSetting q D) {c : ℝ} {k : ℕ} {X : C.Input}
    (h : ArrayOK C X c k) (hc : 0 ≤ c) (Z : Finset (Fin 4 → ℤ)) (hZ : Z.Nonempty)
    (hZd : ∀ x : Contact 4 n, D.datum x ≠ 0 → x.1 ∈ Z) (Dx : Set (Contact 4 n))
    (hDf : ∀ x : Contact 4 n, |D.datum x| ≤ D.datumBound) {M : ℝ}
    (hM : M = 8 * D.F.U ^ (4 * Exterior.tau) * Z.card *
      (c * (topWeight C k Z X).toReal ^ c)) :
    0 ≤ M ∧ ∃ e : ℝ, 0 ≤ e ∧ ENNReal.ofReal e ≤ ∑' z, ENNReal.ofReal (C.cost X z) ∧
      ∑' x, startWeight C Z X x * (pathWalk C X).lexpect x
        (fun l => ENNReal.ofReal (stayValue Dx Z.card X x l ^ 2)) ≤ ENNReal.ofReal (M * e) ∧
      ∀ p : ℝ, 0 ≤ p → (∀ x : Contact 4 n, x.1 ∈ Z → (pathWalk C X).lexpect x
          (Set.indicator {l | ∃ y ∈ WalkPath.positions x l, y ∉ Dx} 1) ≤ ENNReal.ofReal p) →
        (C.value X - ∑ x ∈ Z ×ˢ Finset.univ, (startWeight C Z X x).toReal *
          (pathWalk C X).expect x (stayValue Dx Z.card X x)) ^ 2 ≤ M * e * p := by
  have hU0 : 0 < D.F.U := zero_lt_one.trans_le hs.level.massLevel.level.one_le
  have ht0 : 0 < D.t := h.time
  set W : ℝ := (topWeight C k Z X).toReal with hW
  have hW0 : 0 ≤ W := ENNReal.toReal_nonneg
  have hMb : ∀ z ∈ Z, faceSum z (C.mass X) ≤ c * W ^ c := by
    intro z hz
    refine h.mass.mass_le z W fun z' hz' => ?_
    exact weights_le_toReal hz' (Finset.le_sup (f := fun w => C.localWeight k X w) hz)
      (topWeight_ne_top k Z X)
  have hMb0 : 0 ≤ c * W ^ c := mul_nonneg hc (Real.rpow_nonneg hW0 _)
  have hDf2 : D.datumBound ^ 2 = 4 * D.F.U ^ (4 * Exterior.tau) * D.t := by
    have h1 : (D.F.U ^ (2 * Exterior.tau)) ^ 2 = D.F.U ^ (4 * Exterior.tau) := by
      rw [sq, ← Real.rpow_add hU0]
      ring_nf
    rw [ThinData.datumBound, mul_pow, mul_pow, Real.sq_sqrt ht0.le, h1]
    ring
  have hid : ∀ e : ℝ, Z.card * (c * W ^ c) * D.datumBound ^ 2 * (D.t⁻¹) ^ 2 * (2 * D.t * e) =
      M * e := by
    intro e
    rw [hDf2, hM]
    have := ht0.ne'
    field_simp
    ring
  have hM0 : 0 ≤ M := by
    rw [hM]
    have := Real.rpow_nonneg hU0.le (4 * Exterior.tau)
    positivity
  obtain ⟨F, hF⟩ := exists_dataSupport hs
  obtain ⟨-, e, he0, hecost, he⟩ := mark_moments h hF
  refine ⟨hM0, e, he0, hecost, ?_, fun p hp0 hp => ?_⟩
  · have := second_moment h Dx Z hZ hMb hMb0 hDf he
    rwa [hid] at this
  · have := mean_error h hF Dx Z hZ hZd hMb hDf he0 he hp0 hp
    rwa [hid] at this

end

end HDHC.ExtG
