module

public import HDHC.Proofs.ThreeStart.SeparateMoments.Fields

/-!
# The functions of a solution are stationary

Helper for `SeparateMoments.Stmt`: shift invariance of the law, stationarity, measurability and the
bounds by `cellSize` of the quantities of one cell.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.T4

theorem sq_sum_mul_le {ι : Type*} (D : Finset ι) (c f : ι → ℝ) :
    (∑ i ∈ D, c i * f i) ^ 2 ≤ (∑ i ∈ D, |c i|) * ∑ i ∈ D, |c i| * f i ^ 2 := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul D (fun i _ => abs_nonneg _)
    (fun i _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)) fun i _ => ?_
  refine le_of_eq ?_
  rw [mul_pow, ← sq_abs (c i)]
  ring

variable {n : ℕ} {S : Type*} [MeasurableSpace S]

theorem cornerMoment_shift {h h' : (Fin 3 → ℤ) → Terminal 3 n → ℝ} {a : Fin 3 → ℤ}
    (hh : ∀ z b, h' z b = h (z + a) b) (A : Finset (Fin 3)) (z : Fin 3 → ℤ) :
    cornerMoment h' A z = cornerMoment h A (z + a) := by
  simp only [cornerMoment, hh]

theorem solMoment_shift {h h' : (Fin 3 → ℤ) → Terminal 3 n → ℝ} {a : Fin 3 → ℤ}
    (hh : ∀ z b, h' z b = h (z + a) b) (i : Fin 3) (z : Fin 3 → ℤ) :
    solMoment h' i z = solMoment h i (z + a) := by
  have h1 : h' z = h (z + a) := funext (hh z)
  simp only [solMoment, corr01, cornerMoment_shift hh, h1, sub_add_eq_add_sub]

variable {E : WalkEnv 3 n S} {s : WalkConst} {K U κ : ℝ} {p : Vec 3}
  {u : Sample 3 S → Contact 3 n → ℝ}

theorem shiftInvariant_law (hE : E.IsEnvironment s K U) : ShiftInvariant E.law :=
  fun a => ⟨Measurable.of_eval fun _ => measurable_pi_apply _, hE.stationary a⟩

theorem measurable_cellSize (hE : E.IsEnvironment s K U) (hu : ∀ y, Measurable fun x => u x y)
    (z : Fin 3 → ℤ) : Measurable fun x => cellSize E U κ p u x z := by
  refine (Measurable.mul (Measurable.const_mul ?_ U) ?_).add_const _
  · exact (hE.measurable_weight.comp (measurable_pi_apply z)).pow_const κ
  · simp only [cellE, energy, pairing_eq_dotProduct, dotProduct, mulVec, cellVolt,
      WalkEnv.field]
    refine Finset.measurable_sum _ fun a _ => Measurable.mul (hu _) ?_
    refine Finset.measurable_sum _ fun b _ => Measurable.mul ?_ (hu _)
    exact (hE.measurable_map a b).comp (measurable_pi_apply z)

theorem cellSize_shift (hE : E.IsEnvironment s K U) (hu : HasStationaryDiff E.law u)
    (a : Fin 3 → ℤ) :
    ∀ᵐ x ∂E.law, ∀ z,
      cellSize E U κ p u (shiftSample a x) z = cellSize E U κ p u x (z + a) := by
  filter_upwards [hu a, hE.isNetworkField] with x hx hN z
  have h1 : cellE (E.field (shiftSample a x)) z (u (shiftSample a x)) =
      cellE (E.field x) (z + a) (u x) := by
    refine energy_congr_of_sub (hN.regular (z + a)).isNetwork fun b c => ?_
    simp only [cellVolt]
    rw [hx, shiftContact_glue, shiftContact_glue]
  unfold cellSize
  rw [h1]
  rfl

theorem cellSize_nonneg (hU : 0 ≤ U) {x : Sample 3 S}
    (hN : IsNetworkField U s.c E.rateBound (E.field x) (E.weights x)) (z : Fin 3 → ℤ) :
    0 ≤ cellSize E U κ p u x z := by
  have h1 : 0 ≤ E.weights x z := zero_le_one.trans (hN.one_le_H z)
  exact add_nonneg (mul_nonneg (mul_nonneg hU (Real.rpow_nonneg h1 _))
    ((hN.regular z).isNetwork.energy_nonneg _)) (vecNormSq_nonneg p)

theorem vecNormSq_le_cellSize (hU : 0 ≤ U) {x : Sample 3 S}
    (hN : IsNetworkField U s.c E.rateBound (E.field x) (E.weights x)) (z : Fin 3 → ℤ) :
    vecNormSq p ≤ cellSize E U κ p u x z := by
  have h1 : 0 ≤ E.weights x z := zero_le_one.trans (hN.one_le_H z)
  exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg hU (Real.rpow_nonneg h1 _))
    ((hN.regular z).isNetwork.energy_nonneg _))

theorem areaNormSq_cen_le (hU : 0 ≤ U) (hκ : 1 ≤ κ) (hc : s.c ≤ κ) {x : Sample 3 S}
    (hN : IsNetworkField U s.c E.rateBound (E.field x) (E.weights x)) (z : Fin 3 → ℤ) :
    areaNormSq (cen u p x z) ≤ (2 * κ + 9) * cellSize E U κ p u x z := by
  have h := areaNormSq_centered_le (hN.regular z) hU (hN.one_le_H z) hc hκ (cellVolt (u x) z) p
  refine h.trans ?_
  have h1 : 0 ≤ E.weights x z := zero_le_one.trans (hN.one_le_H z)
  have h2 : 0 ≤ U * E.weights x z ^ κ * energy (E.field x z) (cellVolt (u x) z) :=
    mul_nonneg (mul_nonneg hU (Real.rpow_nonneg h1 _))
      ((hN.regular z).isNetwork.energy_nonneg _)
  have h3 := vecNormSq_nonneg p
  unfold cellSize cellE
  nlinarith only [h2, h3, hκ]

theorem sq_cornerMoment_le (hκ : 1 ≤ κ) {cU : ℝ} (hcU1 : 1 ≤ cU) (hcU : cU ≤ κ) (hU : 1 ≤ U)
    (hprice : ∀ (H : ℝ), 1 ≤ H → ∀ A : CellMap 3 n, IsRegularCellMap U s.c H A →
      (∀ v h v' h' : Terminal 3 n → ℝ, IsZeroTotal h → IsZeroTotal h' →
        |pairPairing v h v' h'| / √U ≤ √(unitPrice U A v h * unitPrice U A v' h')) ∧
      (∀ v, unitPrice U A v (√U • A *ᵥ v) = 2 * energy A v) ∧
      (∀ v h : Terminal 3 n → ℝ, IsZeroTotal h → energy A v ≤ unitPrice U A v h) ∧
      ∀ (ℓ h : Terminal 3 n → ℝ) (b : ℝ), 0 ≤ b → HasLipBound ℓ b → IsZeroTotal h →
        unitPrice U A ℓ h ≤ cU * H ^ cU * (b ^ 2 + currentNormSq h))
    {x : Sample 3 S} (hN : IsNetworkField U s.c E.rateBound (E.field x) (E.weights x))
    (A : Finset (Fin 3)) (z : Fin 3 → ℤ) :
    cornerMoment (E.physCurrent U u x) A z ^ 2 ≤ 18 * κ * cellSize E U κ p u x z := by
  obtain ⟨hpair, hsol, -, hlip⟩ := hprice _ (hN.one_le_H z) _ (hN.regular z)
  have h := sq_corner_le (hN.regular z) hU (hN.one_le_H z) hκ hcU1 hcU hpair hsol hlip
    (cellVolt (u x) z) A (isZeroTotal_current (hN.regular z).isNetwork U _)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact le_add_of_nonneg_right (vecNormSq_nonneg p)

/-! ## Stationary functions -/

theorem latStat_cornerMoment (hu : E.IsSolution U p u) (A : Finset (Fin 3)) :
    LatStat E.law fun x => cornerMoment (E.physCurrent U u x) A := by
  refine ⟨?_, fun a => (hu.current_stationary a).mono fun x hx => cornerMoment_shift hx A⟩
  unfold cornerMoment
  exact memLp_finsetSum _ fun b _ => (hu.current_sq b).mul_const _

theorem latStat_solMoment (hE : E.IsEnvironment s K U) (hu : E.IsSolution U p u) (i : Fin 3) :
    LatStat E.law fun x => solMoment (E.physCurrent U u x) i := by
  have hQ := shiftInvariant_law hE
  have hW := fun (A : Finset (Fin 3)) (z : Fin 3 → ℤ) =>
    (latStat_cornerMoment hu A).memLp hQ z
  have hC : ∀ z, MemLp (fun x => corr01 (E.physCurrent U u x) z) 2 E.law := fun z =>
    (hW _ _).add ((hW _ _).sub (hW _ _))
  have hM : MemLp (fun x => cellMoment (E.physCurrent U u x 0) i) 2 E.law := by
    unfold cellMoment
    exact memLp_finsetSum _ fun b _ => (hu.current_sq b).const_mul _
  refine ⟨?_, fun a => (hu.current_stationary a).mono fun x hx => solMoment_shift hx i⟩
  unfold solMoment
  refine hM.add ?_
  fin_cases i
  · exact ((hC _).sub (hC _)).add ((hW _ _).sub (hW _ _))
  · exact (hW _ _).sub (hW _ _)
  · exact MemLp.zero

end HDHC.T4
