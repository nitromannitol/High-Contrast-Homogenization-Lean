module

public import HDHC.Proofs.Exterior.FarCosts
public import HDHC.Proofs.Exterior.SlabEnergy
public import HDHC.Proofs.Exterior.TotalCosts
public import HDHC.Statements.Exterior.SlabCosts
import HDHC.Proofs.Exterior.BlockProjection
import HDHC.Proofs.Exterior.CutRegularity
import HDHC.Proofs.Exterior.GoodPhase
import HDHC.Proofs.Exterior.MaxWeightMoments
import HDHC.Proofs.Exterior.SampleRegularity
import HDHC.Proofs.Exterior.SlabCosts.Excess
import HDHC.Proofs.Exterior.SlabCosts.Numbers
import HDHC.Proofs.Exterior.SlabLaw
import HDHC.Proofs.Exterior.ThinProposition
import HDHC.Proofs.Exterior.ThinScales

/-!
# The four costs

`SlabCosts.Stmt` from `TotalCosts`, `FarCosts` and `SlabEnergy`.

In `B_E` the energy of the merged array is separated from the local weight; for the near cells the
energies of a slab are cut at a level, above which they are independent of the block.
-/
@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace HDHC

open ExtG in
/-- E50, (11.12), from the totals, the costs far from the data and the energy of a slab. -/
theorem SlabCosts.proof_of (hT : TotalCosts.Stmt) (hF : FarCosts.Stmt) (hE : SlabEnergy.Stmt) :
    SlabCosts.Stmt := by
  intro q hq c k' k w hc hw
  refine ⟨k, 2 * w, by positivity, fun r₀ r₁ w' B δ hr₀ hkr hw' hB hδ => ?_⟩
  set δ₀ : ℝ := δ / 4 with hδ₀
  have hδ₀0 : 0 < δ₀ := by positivity
  set p : ℝ := max 1 (100 / δ₀) with hp
  have hp1 : 1 ≤ p := le_max_left _ _
  have hpδ : 100 ≤ δ₀ * p := by
    have h1 : 100 / δ₀ ≤ p := le_max_right _ _
    rw [div_le_iff₀ hδ₀0] at h1
    linarith only [h1]
  obtain ⟨CS, hCS, hsc⟩ := ThinScales.proof q hq
  obtain ⟨Cn, hCn, hnear⟩ := near_bounds q hq
  obtain ⟨CF, hCF, hfar⟩ := hF q hq k (2 * w) 1 1 (by positivity) le_rfl zero_le_one
  obtain ⟨pT, htotc⟩ := hT q hq k (2 * w) (by positivity)
  obtain ⟨pE, htote⟩ := hT q hq k w hw
  obtain ⟨pZ, hslabE⟩ := hE q hq k (2 * k)
  obtain ⟨pM, hmw⟩ := MaxWeightMoments.proof q hq w hw
  set N : ℕ := (latticeBox k (0 : Fin 4 → ℤ)).card with hN
  set M : ℕ := ⌈B⌉₊ + N + k + 1 with hM
  set A : ℝ := CS + Cn + CF + |pT 1 δ| + |pE 1 δ| + |pE 2 δ₀| + |pM 1 δ| + |pM 2 δ₀| +
    2 * |pM p δ₀| + |pZ p δ₀| + |B| + 4 * (M : ℝ) + 100 with hA
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have habs : 0 ≤ |pT 1 δ| ∧ 0 ≤ |pE 1 δ| ∧ 0 ≤ |pE 2 δ₀| ∧ 0 ≤ |pM 1 δ| ∧ 0 ≤ |pM 2 δ₀| ∧
      0 ≤ |pM p δ₀| ∧ 0 ≤ |pZ p δ₀| ∧ 0 ≤ |B| :=
    ⟨abs_nonneg _, abs_nonneg _, abs_nonneg _, abs_nonneg _, abs_nonneg _, abs_nonneg _,
      abs_nonneg _, abs_nonneg _⟩
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := habs
  have hA100 : 100 ≤ A := by linarith only [hA, hCS, hCn, hCF, n1, n2, n3, n4, n5, n6, n7, n8, hM0]
  refine ⟨A, by linarith only [hA100], ?_⟩
  intro n S _ _ D hset hUA C hCr₀ hCr₁ hcut hgood hlam0 hlam1 G hG hGb D₀ I A' B' loss
  have h2K : (2 : ℝ) ≤ 2 * D.K := by linarith [hset.one_lt]
  have h1K : (1 : ℝ) ≤ 2 * D.K := by linarith
  have h0K : (0 : ℝ) < 2 * D.K := by linarith
  have hUbig : 1 + A ≤ D.F.U := by
    refine le_trans ?_ hUA
    have h1 : 1 + A * 1 ≤ (1 + 1 : ℝ) ^ A :=
      one_add_mul_self_le_rpow_one_add (by norm_num) (by linarith only [hA100])
    rw [mul_one] at h1
    refine h1.trans (Real.rpow_le_rpow (by norm_num) (by linarith only [h2K]) ?_)
    linarith only [hA100]
  have hU1 : 1 ≤ D.F.U := by linarith only [hUbig, hA100]
  have hU2 : 2 ≤ D.F.U := by linarith only [hUbig, hA100]
  have hU0 : 0 < D.F.U := by linarith only [hU1]
  have hkU : (k : ℝ) + 4 ≤ D.F.U := by
    have h1 : (k : ℝ) ≤ M := by exact_mod_cast (show k ≤ M by omega)
    linarith only [h1, hUbig, hA, hCS, hCn, hCF, n1, n2, n3, n4, n5, n6, n7, n8, hM0]
  have hpowA : ∀ e, e ≤ A → (2 * D.K) ^ e ≤ D.F.U := fun e he =>
    (Real.rpow_le_rpow_of_exponent_le h1K he).trans hUA
  have hVlaw := hset.level.massLevel.cellEnv.isProbabilityMeasure
  have hwm := hset.level.massLevel.cellEnv.measurable_weight
  have hrm' : Measurable C.restrict := C.measurable_restrict
  have hlaw : IsProbabilityMeasure C.law :=
    (Measure.isProbabilityMeasure_map_iff hrm'.aemeasurable).2 hVlaw
  obtain ⟨-, -, hcostm, henm⟩ := CutRegularity.proof q hq c k' hc n S D hset C hcut
  obtain ⟨-, -, hdc, hde⟩ := SampleRegularity.proof q hq n S D hset
  obtain ⟨hsame, hblock⟩ := SlabLaw.proof q hq n S D hset C (hCr₀ ▸ hr₀)
  have hkr₀ : k ≤ C.r₀ := hCr₀ ▸ hkr
  obtain ⟨hV0, hV, hVV0, -⟩ := hsc n S D hset
  have hratio : D.vol * D.testVol⁻¹ ≤
      (2 * D.K) ^ CS * D.F.U ^ (2 * Exterior.alp + 4 * Exterior.eta) := by
    rw [← div_eq_mul_inv, div_le_iff₀ hV0]; exact hVV0
  -- measurability
  have hlwm : ∀ z, Measurable fun X => C.localWeight k X z := C.measurable_localWeight hwm k
  have hepm : ∀ z, Measurable fun X => C.energyPart k w X z :=
    measurable_energyPart C hwm (henm k) w
  have hmaxm : ∀ v : ℝ, Measurable fun x => D.maxWeight x ^ v := fun v =>
    (ThinData.measurable_maxWeight hwm).pow_const v
  -- the cells
  have hnearb := hnear n S D hset (hpowA Cn (by
    linarith only [hA, hCS, hCF, n1, n2, n3, n4, n5, n6, n7, n8, hM0]))
  have h5U : 5 ≤ D.F.U := by linarith only [hUbig, hA100]
  have hball : ∀ E (z : D.CutIndex C.lam C.r₀), z ∈ C.part E →
      ∀ z' ∈ latticeBox k z.1, z' ∈ D.ball (D.F.U ^ 16) :=
    mem_ball_of_mem_part C h5U hkU fun z hz => (hnearb z hz).2
  -- the good cut
  obtain ⟨s, hsm, hsae, hsi⟩ := hgood.costs
  obtain ⟨r, hrm, hrae, hri⟩ := hgood.energies
  -- sums over a set of cells
  have hinj : ∀ E, Function.Injective fun z : I E => z.1.1 := fun E a b h =>
    Subtype.ext (Subtype.ext h)
  have hBE : ∀ E, ∑' z : I E, ∫⁻ X, C.energyPart k w X z.1.1 ∂C.law ≤
      ENNReal.ofReal D.vol⁻¹ * (ENNReal.ofReal B *
          (∫⁻ x, ∑' y, D.nearEnergy k w x y ∂D.V.law) +
        (N : ℝ≥0∞) * ∫⁻ x, D.maxWeight x ^ w' * ∑' z, r z x ∂D.V.law) := fun E =>
    sum_energyPart_le C (fun z : I E => z.1) (hinj E) hw
      (le_trans (by linarith only [hw]) hw') hB (fun z => hball E z.1 z.2.1) hwm (henm k) (hde k)
      r hrm hrae
  -- the profiles
  have htot := (htotc n S D hset).1
  have htotE := (htote n S D hset).2
  have hmax := hmw n S D hset
  have hN' : (N : ℝ≥0∞) = ENNReal.ofReal (N : ℝ) := (ENNReal.ofReal_natCast _).symm
  have hBM : B ≤ (M : ℝ) := (Nat.le_ceil B).trans (by
    exact_mod_cast (show ⌈B⌉₊ ≤ M by omega))
  have hB1M : B + 1 ≤ (M : ℝ) := by
    have h1 : ⌈B⌉₊ + 1 ≤ M := by omega
    have h2 : ((⌈B⌉₊ : ℝ)) + 1 ≤ M := by exact_mod_cast h1
    linarith only [h2, Nat.le_ceil B]
  have hNM : (N : ℝ) ≤ M := by exact_mod_cast (show N ≤ M by omega)
  have hn0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hα : Exterior.alp = 1 / 10 ^ 8 := rfl
  have hη : Exterior.eta = 1 / 10 ^ 14 := rfl
  have hτ : Exterior.tau = Exterior.alp / 1000 := rfl
  have hk0 : ∀ e : ℝ, 0 ≤ (2 * D.K) ^ e := fun e => Real.rpow_nonneg h0K.le e
  have hu0 : ∀ e : ℝ, 0 ≤ D.F.U ^ e := fun e => Real.rpow_nonneg hU0.le e
  -- the near costs
  have h1 : ∑' z : I true, ∫⁻ X, C.localWeight k X z.1.1 ^ w * C.costPart k w X z.1.1 ∂C.law ≤
      loss * ENNReal.ofReal (D.F.U ^ (3 * Exterior.alp)) := by
    have hFm : Measurable fun x => ∑' y, D.nearCost k (2 * w) x y :=
      Measurable.tsum fun y => measurable_nearCost hwm hdc _ _ y
    refine (sum_costPart_le C (fun z : I true => z.1) (hinj true) hw hw' hB
      (fun z => hball true z.1 z.2.1) hwm hcostm hdc s hsm hsae _ hFm fun x =>
        ENNReal.tsum_comp_le_tsum_of_injective (hinj true)
          fun y => D.nearCost k (2 * w) x y).trans ?_
    refine (mul_le_mul' le_rfl (add_le_add
      (mul_le_mul' le_rfl (lintegral_le_of_loss htot hδ))
      (mul_le_mul' le_rfl hsi))).trans ?_
    change _ ≤ ENNReal.ofReal ((2 * D.K) ^ A * D.F.U ^ (4 * δ)) * _
    have hi : 0 ≤ D.testVol⁻¹ := inv_nonneg.2 hV0.le
    simp only [lossFactor, ← hN, hN']
    rw [← ENNReal.ofReal_mul (mul_nonneg (hk0 _) (hu0 _)),
      ← ENNReal.ofReal_mul (mul_nonneg (hk0 _) (hu0 _)), ← ENNReal.ofReal_mul hB,
      ← ENNReal.ofReal_mul hn0,
      ← ENNReal.ofReal_add (mul_nonneg hB (mul_nonneg (mul_nonneg (hk0 _) (hu0 _)) hi))
        (mul_nonneg hn0 (mul_nonneg (mul_nonneg (hk0 _) (hu0 _)) (div_nonneg (hu0 _) hV0.le))),
      ← ENNReal.ofReal_mul hV.le,
      ← ENNReal.ofReal_mul (mul_nonneg (hk0 _) (hu0 _))]
    exact ENNReal.ofReal_le_ofReal (num_near_costs h2K hU1 hB hBM hNM hδ hratio
      (by linarith only [hA, hCS, hCn, hCF, n1, n2, n3, n4, n5, n6, n7, n8, hM0]))
  -- the far costs
  have h2 : ∑' z : I false, ∫⁻ X, C.localWeight k X z.1.1 ^ w * C.costPart k w X z.1.1 ∂C.law ≤
      loss * ENNReal.ofReal (D.F.U ^ (-(1 / 10) + 3 * Exterior.alp)) := by
    set Fc : Sample 4 S → ℝ≥0∞ := fun x =>
      ∑' y : {y // intVec y ∉ D.region (D.F.U ^ Exterior.tau / 2)}, D.nearCost k (2 * w) x y
      with hFc
    have hFm : Measurable Fc :=
      Measurable.tsum fun y => measurable_nearCost hwm hdc _ _ y.1
    have hsub : ∀ z : I false, intVec z.1.1 ∉ D.region (D.F.U ^ Exterior.tau / 2) :=
      fun z h => z.2.1.2 (region_half_subset h)
    have hFle : ∀ x, ∑' z : I false, D.nearCost k (2 * w) x z.1.1 ≤ Fc x := by
      intro x
      refine ENNReal.tsum_comp_le_tsum_of_injective (f := fun z : I false =>
        (⟨z.1.1, hsub z⟩ : {y // intVec y ∉ D.region (D.F.U ^ Exterior.tau / 2)})) ?_
        fun y => D.nearCost k (2 * w) x y.1
      intro a b h
      have h' := congrArg Subtype.val h
      exact hinj false h'
    have hFi : ∫⁻ x, Fc x ∂D.V.law ≤
        ENNReal.ofReal ((2 * D.K) ^ CF * D.F.U ^ (-(1 : ℝ)) / D.testVol) := by
      have h := (hfar n S D hset (hpowA CF (by
        linarith only [hA, hCS, hCn, n1, n2, n3, n4, n5, n6, n7, n8, hM0]))).1
      simpa only [lqNorm, div_one, ENNReal.rpow_one] using h
    refine (sum_costPart_le C (fun z : I false => z.1) (hinj false) hw hw' hB
      (fun z => hball false z.1 z.2.1) hwm hcostm hdc s hsm hsae Fc hFm hFle).trans ?_
    refine (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl hFi)
      (mul_le_mul' le_rfl hsi))).trans ?_
    change _ ≤ ENNReal.ofReal ((2 * D.K) ^ A * D.F.U ^ (4 * δ)) * _
    have hi : 0 ≤ (2 * D.K) ^ CF * D.F.U ^ (-(1 : ℝ)) / D.testVol :=
      div_nonneg (mul_nonneg (hk0 _) (hu0 _)) hV0.le
    simp only [lossFactor, ← hN, hN']
    rw [← ENNReal.ofReal_mul (mul_nonneg (hk0 _) (hu0 _)), ← ENNReal.ofReal_mul hB,
      ← ENNReal.ofReal_mul hn0,
      ← ENNReal.ofReal_add (mul_nonneg hB hi)
        (mul_nonneg hn0 (mul_nonneg (mul_nonneg (hk0 _) (hu0 _)) (div_nonneg (hu0 _) hV0.le))),
      ← ENNReal.ofReal_mul hV.le,
      ← ENNReal.ofReal_mul (mul_nonneg (hk0 _) (hu0 _))]
    exact ENNReal.ofReal_le_ofReal (num_far_costs h2K hU1 hB hBM hNM hδ hCF hratio
      (by linarith only [hA, hCS, hCn, hCF, n1, n2, n3, n4, n5, n6, n7, n8, hM0]))
  -- the blocks
  set bp : Set.Icc (-(D.planes : ℤ) - 1) D.planes → C.Input → ℝ := fun j =>
    blockPart (S := fun _ => S) C.slab C.law D₀ G j with hbp
  set φ : Set.Icc (-(D.planes : ℤ) - 1) D.planes → C.Input → ℝ≥0∞ := fun j X =>
    ENNReal.ofReal (bp j X ^ 2) with hφd
  have hφm : ∀ j, Measurable (φ j) := fun j =>
    ((X10.measurable_blockPart (S := fun _ => S) D₀ hG j).pow_const 2).ennreal_ofReal
  set Φr : ℝ := 4 * D.F.U ^ (6 * Exterior.alp) with hΦr
  have hΦr0 : 0 ≤ Φr := mul_nonneg (by norm_num) (hu0 _)
  have hφΦ : ∀ j X, φ j X ≤ ENNReal.ofReal Φr := by
    intro j X
    refine ENNReal.ofReal_le_ofReal
      ((sq_blockPart_le (S := fun _ => S) C.slab C.law D₀ hGb j X).trans_eq ?_)
    have h5 : D.F.U ^ (6 * Exterior.alp) = (D.F.U ^ (3 * Exterior.alp)) ^ 2 := by
      rw [sq, ← Real.rpow_add hU0]; congr 1; ring
    rw [hΦr, h5]; ring
  have ham : ∀ (E : Bool) (z : I E), Measurable fun X => C.localWeight k X z.1.1 ^ w :=
    fun E z => (hlwm _).pow_const w
  have haloc : ∀ (E : Bool) (z : I E) (X Y : C.Input),
      (∀ y, C.slab y = C.slab z.1 → X y = Y y) →
      C.localWeight k X z.1.1 ^ w = C.localWeight k Y z.1.1 ^ w := fun E z X Y h => by
    rw [C.localWeight_congr hkr₀ hsame z.1 h]
  set hr : ℝ := (2 * D.K) ^ (pM 1 δ) * D.F.U ^ δ with hhr
  have hr0 : 0 ≤ hr := mul_nonneg (hk0 _) (hu0 _)
  have hh : ∀ (E : Bool) (z : I E), ∫⁻ X, C.localWeight k X z.1.1 ^ w ∂C.law ≤
      ENNReal.ofReal hr := by
    intro E z
    rw [ThinCut.law, lintegral_map (ham E z) hrm']
    refine (lintegral_mono fun x => ?_).trans
      ((lintegral_le_of_loss hmax hδ).trans_eq (mul_one _))
    exact ENNReal.rpow_le_rpow ((localWeight_restrict_le_boxWeight C k x _).trans
      (boxWeight_le_maxWeight (hball E z.1 z.2.1) x)) hw
  have hinner : ∀ (E : Bool) (z : I E),
      (fun X => C.localWeight k X z.1.1 ^ w * φ (C.slab z.1) X *
          ∫⁻ X', C.energyPart k w (mergeBlocks (S := fun _ => S) C.slab D₀ X X') z.1.1 ∂C.law) =
        fun X => ∫⁻ X', C.localWeight k X z.1.1 ^ w * φ (C.slab z.1) X *
          C.energyPart k w (mergeBlocks (S := fun _ => S) C.slab D₀ X X') z.1.1 ∂C.law := by
    intro E z
    funext X
    refine (lintegral_const_mul _ ((hepm z.1.1).comp
      ((X10.measurable_merge (S := fun _ => S) C.slab D₀).comp measurable_prodMk_left))).symm
  -- the far energies
  have h4 : ∑' z : I false, ∫⁻ X, C.localWeight k X z.1.1 ^ w * φ (C.slab z.1) X *
        ∫⁻ X', C.energyPart k w (mergeBlocks (S := fun _ => S) C.slab D₀ X X') z.1.1 ∂C.law
          ∂C.law ≤
      loss * ENNReal.ofReal (D.F.U ^ (7 * Exterior.alp)) := by
    have h5 : ∀ z : I false, ∫⁻ X, C.localWeight k X z.1.1 ^ w * φ (C.slab z.1) X *
          ∫⁻ X', C.energyPart k w (mergeBlocks (S := fun _ => S) C.slab D₀ X X') z.1.1 ∂C.law
            ∂C.law ≤
        ENNReal.ofReal Φr * ENNReal.ofReal hr * ∫⁻ X, C.energyPart k w X z.1.1 ∂C.law := by
      intro z
      have h6 : ∀ X, C.localWeight k X z.1.1 ^ w * φ (C.slab z.1) X *
            ∫⁻ X', C.energyPart k w (mergeBlocks (S := fun _ => S) C.slab D₀ X X') z.1.1 ∂C.law ≤
          ENNReal.ofReal Φr * ∫⁻ X', C.localWeight k X z.1.1 ^ w *
            C.energyPart k w (mergeBlocks (S := fun _ => S) C.slab D₀ X X') z.1.1 ∂C.law := by
        intro X
        have h7 := lintegral_const_mul (μ := C.law) (C.localWeight k X z.1.1 ^ w)
          (f := fun X' => C.energyPart k w (mergeBlocks (S := fun _ => S) C.slab D₀ X X') z.1.1)
          ((hepm z.1.1).comp
            ((X10.measurable_merge (S := fun _ => S) C.slab D₀).comp measurable_prodMk_left))
        rw [h7, mul_comm (C.localWeight k X z.1.1 ^ w), mul_assoc]
        exact mul_le_mul' (hφΦ _ _) le_rfl
      refine (lintegral_mono h6).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_mul_merge (S := fun _ => S) C.slab C.law hblock.independent D₀ z.2.2 (ham false z)
          (hepm z.1.1) (haloc false z), mul_assoc]
      exact mul_le_mul' le_rfl (mul_le_mul' (hh false z) le_rfl)
    refine (ENNReal.tsum_le_tsum h5).trans ?_
    rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul' le_rfl ((hBE false).trans (mul_le_mul' le_rfl (add_le_add
      (mul_le_mul' le_rfl (lintegral_le_of_loss htotE hδ))
      (mul_le_mul' le_rfl hri))))).trans ?_
    change _ ≤ ENNReal.ofReal ((2 * D.K) ^ A * D.F.U ^ (4 * δ)) * _
    have hi : 0 ≤ D.vol⁻¹ := inv_nonneg.2 hV.le
    have hv1 : 0 ≤ D.F.U ^ (12 * Exterior.tau) * D.vol := mul_nonneg (hu0 _) hV.le
    have hv2 : 0 ≤ D.F.U ^ (-(1 / 10) + 12 * Exterior.tau) * D.vol := mul_nonneg (hu0 _) hV.le
    have hx1 : 0 ≤ B * ((2 * D.K) ^ (pE 1 δ) * D.F.U ^ δ *
        (D.F.U ^ (12 * Exterior.tau) * D.vol)) :=
      mul_nonneg hB (mul_nonneg (mul_nonneg (hk0 _) (hu0 _)) hv1)
    have hx2 : 0 ≤ (N : ℝ) * ((2 * D.K) ^ B * D.F.U ^ δ *
        (D.F.U ^ (-(1 / 10) + 12 * Exterior.tau) * D.vol)) :=
      mul_nonneg hn0 (mul_nonneg (mul_nonneg (hk0 _) (hu0 _)) hv2)
    simp only [lossFactor, hN']
    rw [← ENNReal.ofReal_mul (mul_nonneg (hk0 _) (hu0 _)),
      ← ENNReal.ofReal_mul (mul_nonneg (hk0 _) (hu0 _)), ← ENNReal.ofReal_mul hB,
      ← ENNReal.ofReal_mul hn0, ← ENNReal.ofReal_add hx1 hx2, ← ENNReal.ofReal_mul hi,
      ← ENNReal.ofReal_mul hΦr0, ← ENNReal.ofReal_mul (mul_nonneg hΦr0 hr0),
      ← ENNReal.ofReal_mul (mul_nonneg (hk0 _) (hu0 _))]
    exact ENNReal.ofReal_le_ofReal (num_far_energy h2K hU1 hB hBM hNM hδ hV
      (by linarith only [hA, hCS, hCn, hCF, n1, n2, n3, n4, n5, n6, n7, n8, hM0]))
  -- the near energies
  have h3 : ∑' z : I true, ∫⁻ X, C.localWeight k X z.1.1 ^ w * φ (C.slab z.1) X *
        ∫⁻ X', C.energyPart k w (mergeBlocks (S := fun _ => S) C.slab D₀ X X') z.1.1 ∂C.law
          ∂C.law ≤
      loss * (ENNReal.ofReal (D.F.U ^ (-(1 / 50) : ℝ)) *
          blockSum (S := fun _ => S) C.slab C.law D₀ G +
        ENNReal.ofReal (D.F.U ^ (-(1 / 10) + 7 * Exterior.alp))) := by
    set tHr : ℝ := (2 * D.K) ^ (pM p δ₀) * D.F.U ^ (2 * δ₀) with htHr
    set tZr : ℝ := (2 * D.K) ^ (pZ p δ₀) * D.F.U ^ (2 * δ₀) * D.F.U ^ (-(1 / 40) : ℝ) with htZr
    set T'r : ℝ := (B + 1) * N * tHr * tZr with hT'r
    have htHr0 : 0 ≤ tHr := mul_nonneg (hk0 _) (hu0 _)
    have htZr0 : 0 ≤ tZr := mul_nonneg (mul_nonneg (hk0 _) (hu0 _)) (hu0 _)
    have hB1 : 0 ≤ B + 1 := by linarith only [hB]
    have hT'r0 : 0 ≤ T'r := mul_nonneg (mul_nonneg (mul_nonneg hB1 hn0) htHr0) htZr0
    set tH : ℝ≥0∞ := ENNReal.ofReal tHr with htH
    set tZ : ℝ≥0∞ := ENNReal.ofReal tZr with htZ
    set T : ℝ≥0∞ := ENNReal.ofReal T'r + ENNReal.ofReal T'r with hTd
    set H : C.Input → ℝ≥0∞ := fun X => ballWeight C X ^ w with hH
    have hHm : Measurable H := (measurable_ballWeight C hwm).pow_const w
    have hHmax : ∀ x, H (C.restrict x) ≤ D.maxWeight x ^ w := fun x =>
      ENNReal.rpow_le_rpow (ballWeight_restrict_le C x) hw
    -- the two events
    have hmaxloss : HasLossProfile pM D.K D.F.U (fun x => D.maxWeight x ^ w)
        (ENNReal.ofReal 1) D.V.law := by
      rw [ENNReal.ofReal_one]; exact hmax
    have hZm : Measurable fun x => ENNReal.ofReal D.vol⁻¹ * slabSup D C.lam k x :=
      (measurable_slabSup C.lam (hde k)).const_mul _
    have hZloss : HasLossProfile pZ D.K D.F.U
        (fun x => ENNReal.ofReal D.vol⁻¹ * slabSup D C.lam k x)
        (ENNReal.ofReal (D.F.U ^ (-(1 / 40) : ℝ))) D.V.law := hslabE n S D hset C.lam
    set u : ℝ≥0∞ := tZ / ENNReal.ofReal D.vol⁻¹ with hu
    have hvi0 : ENNReal.ofReal D.vol⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (inv_pos.2 hV)).ne'
    have hvu : ENNReal.ofReal D.vol⁻¹ * u = tZ := ENNReal.mul_div_cancel hvi0 ENNReal.ofReal_ne_top
    have h100 : ENNReal.ofReal (D.F.U ^ (-(δ₀ * p))) ≤
        ENNReal.ofReal (D.F.U ^ (-(100 : ℝ))) :=
      ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_exponent_le hU1 (by linarith only [hpδ]))
    have hPA1 : D.V.law {x | tH < D.maxWeight x ^ w} ≤
        ENNReal.ofReal (D.F.U ^ (-(100 : ℝ))) := by
      refine le_trans ?_ h100
      have h := meas_gt_le_of_loss hmaxloss (hmaxm w).aemeasurable hp1 hδ₀0 hset.one_lt hU1
        one_pos
      simpa only [mul_one] using h
    have hPA2 : D.V.law {x | u < slabSup D C.lam k x} ≤
        ENNReal.ofReal (D.F.U ^ (-(100 : ℝ))) := by
      refine le_trans (measure_mono fun x (hx : u < slabSup D C.lam k x) => ?_)
        (le_trans (meas_gt_le_of_loss hZloss hZm.aemeasurable hp1 hδ₀0 hset.one_lt hU1
          (Real.rpow_pos_of_pos hU0 _)) h100)
      change tZ < ENNReal.ofReal D.vol⁻¹ * slabSup D C.lam k x
      rw [← hvu]
      exact ENNReal.mul_lt_mul_right hvi0 ENNReal.ofReal_ne_top hx
    have h50 : D.F.U ^ (-(100 : ℝ)) = (D.F.U ^ (-(50 : ℝ))) ^ 2 := by
      rw [sq, ← Real.rpow_add hU0]; congr 1; norm_num
    -- the first part
    set EH : ℝ≥0∞ := ENNReal.ofReal ((2 * D.K) ^ (pM 2 δ₀) * D.F.U ^ δ₀) *
      ENNReal.ofReal (D.F.U ^ (-(50 : ℝ))) with hEH
    have hEHle : ∫⁻ X, (Set.Ioi tH).indicator id (H X) ∂C.law ≤ EH := by
      have hm : Measurable fun X => (Set.Ioi tH).indicator id (H X) :=
        (monotone_above tH).measurable.comp hHm
      rw [ThinCut.law, lintegral_map hm hrm']
      refine (lintegral_above_le hHmax (hmaxm w) tH).trans ?_
      refine mul_le_mul' ((hmax 2 δ₀ (by norm_num) hδ₀0).trans_eq (mul_one _)) ?_
      exact rpow_half_le (hu0 _) (hPA1.trans_eq (by rw [h50]))
    have hcard : ((D₀ᶜ.card : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal (6 * D.F.U ^ 20) := by
      rw [← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      have h6 : D₀ᶜ.card ≤ 2 * D.planes + 2 := by
        refine (Finset.card_le_univ _).trans ?_
        have h := Int.card_fintype_Icc_of_le (a := -(D.planes : ℤ) - 1) (b := (D.planes : ℤ))
          (by omega)
        omega
      have h7 : (D.planes : ℝ) ≤ D.F.U ^ 20 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have h8 : 1 ≤ D.F.U ^ 20 := one_le_pow₀ hU1
      have h9 : (D₀ᶜ.card : ℝ) ≤ 2 * D.planes + 2 := by exact_mod_cast h6
      linarith only [h7, h8, h9]
    have hP1 : ∑ j ∈ D₀ᶜ, ∫⁻ X, φ j X * H X ∂C.law ≤
        tH * blockSum (S := fun _ => S) C.slab C.law D₀ G +
          ENNReal.ofReal (6 * D.F.U ^ 20) * (ENNReal.ofReal Φr * EH) :=
      (sum_lintegral_mul_le D₀ᶜ hφm ENNReal.ofReal_ne_top hφΦ tH).trans
        (add_le_add le_rfl (mul_le_mul' hcard (mul_le_mul' le_rfl hEHle)))
    -- the second part
    have he0 : vecDot (D.e 0) (D.e 0) = 1 := by
      rw [hset.orthonormal 0 0, ite_eq_left rfl]
    have hwin : ∀ z : I true, ∀ z' ∈ latticeBox k z.1.1,
        z' ∈ latticeNbhd (2 * k) D.nearCells ∧
        C.lam + ((C.slab z.1 : ℤ) : ℝ) * D.spacing - (2 * k : ℕ) ≤ D.coord z' ∧
        D.coord z' ≤ C.lam + (((C.slab z.1 : ℤ) : ℝ) + 1) * D.spacing + (2 * k : ℕ) :=
      fun z z' hz' =>
        window_of_mem_box C he0 hU2 hlam0 hlam1 z.1 z.2.1 (hnearb _ z.2.1).1 hz'
    have hT : ENNReal.ofReal B * (ENNReal.ofReal D.vol⁻¹ * ((N : ℝ≥0∞) * (tH * u))) ≤
        ENNReal.ofReal T'r := by
      have e : ENNReal.ofReal B * (ENNReal.ofReal D.vol⁻¹ * ((N : ℝ≥0∞) * (tH * u))) =
          ENNReal.ofReal (B * N * tHr * tZr) := by
        calc _ = ENNReal.ofReal B * (N : ℝ≥0∞) * tH * (ENNReal.ofReal D.vol⁻¹ * u) := by ring
          _ = _ := by
            rw [hvu, htH, htZ, hN', ← ENNReal.ofReal_mul hB,
              ← ENNReal.ofReal_mul (mul_nonneg hB hn0),
              ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hB hn0) htHr0)]
      rw [e, hT'r]
      refine ENNReal.ofReal_le_ofReal ?_
      have h8 : 0 ≤ (N : ℝ) * (tHr * tZr) := mul_nonneg hn0 (mul_nonneg htHr0 htZr0)
      nlinarith only [h8]
    have hP2 : ∫⁻ X, ∑ j ∈ D₀ᶜ, (Set.Ioi T).indicator id
          (slabEnergy C (fun z : I true => z.1) k w j X) ∂C.law ≤
        2 * (ENNReal.ofReal D.vol⁻¹ * ((N : ℝ≥0∞) *
            ∫⁻ x, D.maxWeight x ^ w' * ∑' z, r z x ∂D.V.law)) +
          2 * (ENNReal.ofReal B * (ENNReal.ofReal D.vol⁻¹ *
            (ENNReal.ofReal ((2 * D.K) ^ (pE 2 δ₀) * D.F.U ^ δ₀) *
              ENNReal.ofReal (D.F.U ^ (12 * Exterior.tau) * D.vol) *
              ENNReal.ofReal (2 * D.F.U ^ (-(50 : ℝ)))))) := by
      refine (lintegral_sum_excess_le C (fun z : I true => z.1) D₀ (hinj true) (fun z => z.2.2)
        hw (le_trans (by linarith only [hw]) hw') hB (fun z => hball true z.1 z.2.1) hwin hwm
        (henm k) (hde k) r hrm hrae hT).trans ?_
      refine add_le_add le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)))
      refine mul_le_mul' (htotE 2 δ₀ (by norm_num) hδ₀0) ?_
      refine rpow_half_le (mul_nonneg (by norm_num) (hu0 _)) ?_
      refine (measure_union_le _ _).trans ((add_le_add hPA1 hPA2).trans ?_)
      rw [← ENNReal.ofReal_add (hu0 _) (hu0 _), h50]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith only [sq_nonneg (D.F.U ^ (-(50 : ℝ)))]
    -- the split
    rw [tsum_congr fun z => congrArg (fun f => ∫⁻ X, f X ∂C.law) (hinner true z)]
    refine (tsum_lintegral_split (S := fun _ => S) C.slab C.law hblock.independent D₀
      (fun z : I true => C.slab z.1) (fun z => z.2.2)
      (fun z X => C.localWeight k X z.1.1 ^ w) (fun z Y => C.energyPart k w Y z.1.1) H φ
      (ENNReal.ofReal Φr) T (ENNReal.ofReal hr) (ham true) (fun z => hepm z.1.1) hHm hφm
      (haloc true)
      (fun z X => ENNReal.rpow_le_rpow (localWeight_le_ballWeight C (hball true z.1 z.2.1) X) hw)
      hφΦ (hh true)).trans ?_
    refine (add_le_add (mul_le_mul' le_rfl hP1) (mul_le_mul' le_rfl
      (hP2.trans (add_le_add (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hri)))
        le_rfl)))).trans ?_
    change _ ≤ ENNReal.ofReal ((2 * D.K) ^ A * D.F.U ^ (4 * δ)) * _
    set BS := blockSum (S := fun _ => S) C.slab C.law D₀ G with hBS
    rw [mul_add T, ← mul_assoc T tH, mul_add (ENNReal.ofReal ((2 * D.K) ^ A * D.F.U ^ (4 * δ))),
      ← mul_assoc (ENNReal.ofReal ((2 * D.K) ^ A * D.F.U ^ (4 * δ))), add_assoc]
    refine add_le_add (mul_le_mul' ?_ le_rfl) ?_
    · -- the main term
      rw [hTd, htH, ← ENNReal.ofReal_add hT'r0 hT'r0,
        ← ENNReal.ofReal_mul (add_nonneg hT'r0 hT'r0),
        ← ENNReal.ofReal_mul (mul_nonneg (hk0 _) (hu0 _))]
      exact ENNReal.ofReal_le_ofReal (num_main h2K hU1 hB hB1M hNM hδ
        (by linarith only [hA, hCS, hCn, hCF, n1, n2, n3, n4, n5, n6, n7, n8, hM0]))
    · -- the two small terms
      have h6 : 0 ≤ 6 * D.F.U ^ 20 := by positivity
      have hi : 0 ≤ D.vol⁻¹ := inv_nonneg.2 hV.le
      have hv1 : 0 ≤ D.F.U ^ (12 * Exterior.tau) * D.vol := mul_nonneg (hu0 _) hV.le
      have hv2 : 0 ≤ D.F.U ^ (-(1 / 10) + 12 * Exterior.tau) * D.vol := mul_nonneg (hu0 _) hV.le
      have h50' : 0 ≤ 2 * D.F.U ^ (-(50 : ℝ)) := mul_nonneg (by norm_num) (hu0 _)
      set X1 : ℝ := (T'r + T'r) * (6 * D.F.U ^ 20 * (Φr *
        ((2 * D.K) ^ (pM 2 δ₀) * D.F.U ^ δ₀ * D.F.U ^ (-(50 : ℝ))))) with hX1
      set Y1 : ℝ := 2 * (D.vol⁻¹ * ((N : ℝ) * ((2 * D.K) ^ B * D.F.U ^ δ *
        (D.F.U ^ (-(1 / 10) + 12 * Exterior.tau) * D.vol)))) with hY1
      set Y2 : ℝ := 2 * (B * (D.vol⁻¹ * ((2 * D.K) ^ (pE 2 δ₀) * D.F.U ^ δ₀ *
        (D.F.U ^ (12 * Exterior.tau) * D.vol) * (2 * D.F.U ^ (-(50 : ℝ)))))) with hY2
      have hx1 : 0 ≤ (2 * D.K) ^ (pM 2 δ₀) * D.F.U ^ δ₀ * D.F.U ^ (-(50 : ℝ)) :=
        mul_nonneg (mul_nonneg (hk0 _) (hu0 _)) (hu0 _)
      have hX10 : 0 ≤ X1 :=
        mul_nonneg (add_nonneg hT'r0 hT'r0) (mul_nonneg h6 (mul_nonneg hΦr0 hx1))
      have hw1 : 0 ≤ (N : ℝ) * ((2 * D.K) ^ B * D.F.U ^ δ *
          (D.F.U ^ (-(1 / 10) + 12 * Exterior.tau) * D.vol)) :=
        mul_nonneg hn0 (mul_nonneg (mul_nonneg (hk0 _) (hu0 _)) hv2)
      have hw2 : 0 ≤ (2 * D.K) ^ (pE 2 δ₀) * D.F.U ^ δ₀ *
          (D.F.U ^ (12 * Exterior.tau) * D.vol) * (2 * D.F.U ^ (-(50 : ℝ))) :=
        mul_nonneg (mul_nonneg (mul_nonneg (hk0 _) (hu0 _)) hv1) h50'
      have hY10 : 0 ≤ Y1 := mul_nonneg (by norm_num) (mul_nonneg hi hw1)
      have hY20 : 0 ≤ Y2 := mul_nonneg (by norm_num) (mul_nonneg hB (mul_nonneg hi hw2))
      have eX : T * (ENNReal.ofReal (6 * D.F.U ^ 20) * (ENNReal.ofReal Φr * EH)) =
          ENNReal.ofReal X1 := by
        rw [hTd, hEH, hX1, ← ENNReal.ofReal_add hT'r0 hT'r0,
          ← ENNReal.ofReal_mul (mul_nonneg (hk0 _) (hu0 _)), ← ENNReal.ofReal_mul hΦr0,
          ← ENNReal.ofReal_mul h6, ← ENNReal.ofReal_mul (add_nonneg hT'r0 hT'r0)]
      have h2e : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
      have eY1 : 2 * (ENNReal.ofReal D.vol⁻¹ * ((N : ℝ≥0∞) * (lossFactor D.K D.F.U B δ *
            ENNReal.ofReal (D.F.U ^ (-(1 / 10) + 12 * Exterior.tau) * D.vol)))) =
          ENNReal.ofReal Y1 := by
        rw [hY1, lossFactor, hN', h2e,
          ← ENNReal.ofReal_mul (mul_nonneg (hk0 _) (hu0 _)), ← ENNReal.ofReal_mul hn0,
          ← ENNReal.ofReal_mul hi, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have eY2 : 2 * (ENNReal.ofReal B * (ENNReal.ofReal D.vol⁻¹ *
            (ENNReal.ofReal ((2 * D.K) ^ (pE 2 δ₀) * D.F.U ^ δ₀) *
              ENNReal.ofReal (D.F.U ^ (12 * Exterior.tau) * D.vol) *
              ENNReal.ofReal (2 * D.F.U ^ (-(50 : ℝ)))))) = ENNReal.ofReal Y2 := by
        rw [hY2, h2e,
          ← ENNReal.ofReal_mul (mul_nonneg (hk0 _) (hu0 _)),
          ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (hk0 _) (hu0 _)) hv1),
          ← ENNReal.ofReal_mul hi, ← ENNReal.ofReal_mul hB,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [eX, eY1, eY2, ← ENNReal.ofReal_add hY10 hY20, ← ENNReal.ofReal_mul hΦr0,
        ← ENNReal.ofReal_mul (mul_nonneg hΦr0 hr0),
        ← ENNReal.ofReal_add hX10 (mul_nonneg (mul_nonneg hΦr0 hr0) (add_nonneg hY10 hY20)),
        ← ENNReal.ofReal_mul (mul_nonneg (hk0 _) (hu0 _))]
      refine ENNReal.ofReal_le_ofReal ?_
      exact num_small h2K hU0
        (num_small_weights h2K hU1 hB hB1M hNM hδ
          (by linarith only [hA, hCS, hCn, hCF, n1, n2, n3, n4, n5, n6, n7, n8, hM0]))
        (num_small_energy h2K hU1 hB hBM hNM hδ hV
          (by linarith only [hA, hCS, hCn, hCF, n1, n2, n3, n4, n5, n6, n7, n8, hM0]))
  exact ⟨h1, h2, h3, h4⟩

/-- E50, (11.12). -/
theorem SlabCosts.proof : SlabCosts.Stmt :=
  SlabCosts.proof_of TotalCosts.proof FarCosts.proof SlabEnergy.proof

end HDHC
