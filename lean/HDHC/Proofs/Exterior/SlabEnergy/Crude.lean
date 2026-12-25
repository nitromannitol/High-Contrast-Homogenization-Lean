module

public import HDHC.Proofs.Exterior.SlabEnergy.Energy
public import HDHC.Proofs.Exterior.SlabEnergy.Geometry
public import HDHC.Proofs.Compact.RandomIntegral
import HDHC.Proofs.Walk.FluxVariance.Mass
import HDHC.Proofs.Walk.ObservationDifference.Summation
import HDHC.Proofs.Exterior.SlabEnergy.Frame
import HDHC.Proofs.Exterior.FrameBoxCount
import HDHC.Proofs.Three.DeterminantRatio.LevelComparison

/-!
# The crude bound for the energy of a slab

For Proposition E41: without the local energies, the energy identity and the moments of the mass
give `V_t⁻¹ max_j Σ_{S_j} e_z ≤ (2K)^C U^(12τ)` in every `L^p`. This is the whole estimate if `U` is
at most a power of `2K`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.ExtF

variable {n : ℕ} {S : Type} [MeasurableSpace S] (D : ThinData n S)

/-- The quantity of Proposition E41. -/
noncomputable def slabEnergy (k ρ : ℕ) (lam : ℝ) (x : Sample 4 S) : ℝ≥0∞ :=
  ENNReal.ofReal D.vol⁻¹ *
    ⨆ j : ℤ, ∑' z : slabCells D ρ lam j, ENNReal.ofReal (D.energy k x z)

/-- A set of cells that holds the slabs and the cells of the datum. -/
theorem exists_cells_of_datum (hM : D.F.M.PosSemidef)
    (ho : ∀ i j, vecDot (D.e i) (D.e j) = if i = j then 1 else 0)
    (he : ∀ i, D.F.M *ᵥ D.e i = D.eig i • D.e i) (hU : 1 ≤ D.F.U) (ρ : ℕ) :
    ∃ N : Finset (Fin 4 → ℤ), (∀ lam j, slabCells D ρ lam j ⊆ N) ∧
      (∀ c, D.datum c ≠ 0 → c.1 ∈ N) ∧
      (N.card : ℝ) ≤ ∏ i, 2 * (2 * D.F.U ^ (2 * Exterior.tau) * (D.timeLength * √(D.eig i)) +
        (2 * ρ + 2) + 1) := by
  have hU0 : 0 ≤ D.F.U := zero_le_one.trans hU
  have htau : (0 : ℝ) ≤ Exterior.tau := by norm_num [Exterior.tau, Exterior.alp]
  set w : Fin 4 → ℝ := fun i => D.timeLength * √(D.eig i) with hw
  have hw0 : ∀ i, 0 ≤ w i := fun i => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  set X : Fin 4 → ℝ := fun i => 2 * D.F.U ^ (2 * Exterior.tau) * w i + (2 * ρ + 2) with hX
  have hX0 : ∀ i, 0 ≤ X i := fun i => by
    have := hw0 i
    have := Real.rpow_nonneg hU0 (2 * Exterior.tau)
    positivity
  have hfin := finite_frameBox ho D.x₀ X
  refine ⟨hfin.toFinset, fun lam j z hz => ?_, fun c hc => ?_, ?_⟩
  · rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    intro i
    refine (abs_frame_le_of_mem_nbhd D hM ho he hU0 hz.1 i).trans ?_
    have h1 : D.F.U ^ Exterior.tau ≤ D.F.U ^ (2 * Exterior.tau) :=
      Real.rpow_le_rpow_of_exponent_le hU (by linarith only [htau])
    have h2 := mul_le_mul_of_nonneg_right h1 (hw0 i)
    have h3 := mul_nonneg (Real.rpow_nonneg hU0 (2 * Exterior.tau)) (hw0 i)
    change D.F.U ^ Exterior.tau * w i + 2 * ρ ≤
      2 * D.F.U ^ (2 * Exterior.tau) * w i + (2 * ρ + 2)
    linarith only [h2, h3]
  · rw [Set.Finite.mem_toFinset]
    intro i
    have h1 : c.point ∈ D.region (2 * D.F.U ^ (2 * Exterior.tau)) := by
      unfold ThinData.datum at hc
      split_ifs at hc with h
      · exact h
      · exact absurd rfl hc
    have h2 := ExtE.abs_frame_le_of_mem_region D hM ho he
      (mul_nonneg zero_le_two (Real.rpow_nonneg hU0 _)) h1 i
    have h3 : |vecDot (D.e i) (intVec c.1 - c.point)| ≤ 2 := by
      refine (abs_frame_le_two_mul_norm ho i _).trans ?_
      rw [norm_sub_rev]
      linarith only [Change.norm_point_sub_le c]
    have h4 : vecDot (D.e i) (intVec c.1 - D.x₀) =
        vecDot (D.e i) (intVec c.1 - c.point) + vecDot (D.e i) (c.point - D.x₀) := by
      simp only [vecDot_eq_dotProduct, dotProduct_sub]
      ring
    rw [h4]
    refine (abs_add_le _ _).trans ?_
    change _ ≤ 2 * D.F.U ^ (2 * Exterior.tau) * w i + (2 * ρ + 2)
    have h5 : (0 : ℝ) ≤ ρ := Nat.cast_nonneg ρ
    linarith only [h2, h3, h5]
  · exact card_frameBox_le ho D.x₀ hX0 fun z hz => by
      rwa [Set.Finite.mem_toFinset] at hz

/-- The crude bound on almost every sample. -/
theorem ae_slabEnergy_le [StandardBorelSpace S] {q : ThinConst} (h : IsThinSetting q D)
    (ht : 0 < D.t) (hV : 0 < D.vol) (hf : ∀ c : Contact 4 n, |D.datum c| ≤ D.datumBound)
    (hv : ∀ᵐ x ∂D.V.law, ∀ y, |D.volt x y| ≤ D.datumBound) (k : ℕ) {ρ : ℕ}
    {N : Finset (Fin 4 → ℤ)} (hN : ∀ lam j, slabCells D ρ lam j ⊆ N)
    (hNd : ∀ c, D.datum c ≠ 0 → c.1 ∈ N) (lam : ℝ) :
    ∀ᵐ x ∂D.V.law, slabEnergy D k ρ lam x ≤
      ENNReal.ofReal (D.vol⁻¹ * (4 * D.F.U ^ (4 * Exterior.tau))) *
        ∑ z ∈ N, (1 + 3 * ENNReal.ofReal (faceSum z (D.m x))) := by
  have hU0 : 0 ≤ D.F.U := zero_le_one.trans h.level.massLevel.level.one_le
  filter_upwards [ae_energy_bounds D h ht hf hv] with x hx
  obtain ⟨hfs, -, hcell, henergy⟩ := hx
  set P : ℝ := 4 * D.F.U ^ (4 * Exterior.tau) with hP
  have hP0 : 0 ≤ P := mul_nonneg (by norm_num) (Real.rpow_nonneg hU0 _)
  have hsum : ∑ z ∈ N, (1 + 3 * ENNReal.ofReal (faceSum z (D.m x))) =
      ∑ z ∈ N, ENNReal.ofReal (faceSum z (D.m x)) +
        ∑ z ∈ N, ENNReal.ofReal (1 + 2 * faceSum z (D.m x)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    have h2 : ENNReal.ofReal 2 = 2 := by norm_num
    rw [ENNReal.ofReal_add zero_le_one (mul_nonneg zero_le_two (hfs z)), ENNReal.ofReal_one,
      ENNReal.ofReal_mul zero_le_two, h2]
    ring
  unfold slabEnergy
  rw [ENNReal.ofReal_mul (inv_nonneg.2 hV.le), mul_assoc]
  refine mul_le_mul' le_rfl (iSup_le fun j => ?_)
  have hfin : (slabCells D ρ lam j).Finite := N.finite_toSet.subset (hN lam j)
  set s := hfin.toFinset with hs
  have hsN : s ⊆ N := fun z hz => hN lam j (hfin.mem_toFinset.1 hz)
  have htsum : ∑' z : slabCells D ρ lam j, ENNReal.ofReal (D.energy k x z) =
      ∑ z ∈ s, ENNReal.ofReal (D.energy k x z) := by
    have hc : slabCells D ρ lam j = (s : Set (Fin 4 → ℤ)) := (Set.Finite.coe_toFinset _).symm
    exact (tsum_congr_set_coe (fun z => ENNReal.ofReal (D.energy k x z)) hc).trans
      (Finset.tsum_subtype s fun z => ENNReal.ofReal (D.energy k x z))
  rw [htsum, hsum, mul_add]
  have h1 : ∑ z ∈ s, ENNReal.ofReal (D.energy k x z) ≤
      ∑ z ∈ s, ENNReal.ofReal (cellE (D.env.field x) z (D.volt x)) +
        ∑ z ∈ s, ENNReal.ofReal P * ENNReal.ofReal (1 + 2 * faceSum z (D.m x)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [← ENNReal.ofReal_mul hP0]
    exact (ENNReal.ofReal_le_ofReal (henergy k z)).trans ENNReal.ofReal_add_le
  refine h1.trans (add_le_add ?_ ?_)
  · refine (hcell N s hNd).trans_eq ?_
    rw [ENNReal.ofReal_mul hP0, ENNReal.ofReal_sum_of_nonneg fun z _ => hfs z]
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum_of_subset hsN

/-- The crude bound in `L^p`. -/
theorem exists_crude_bound (hscales : ThinScales.Stmt) (q : ThinConst) (hq : q.IsValid)
    (ρ k : ℕ) :
    ∃ prof : ℝ → ℝ, (∀ p, 0 ≤ prof p) ∧ ∀ (n : ℕ) (S : Type) [MeasurableSpace S]
      [StandardBorelSpace S] (D : ThinData n S), IsThinSetting q D → ∀ (lam p : ℝ), 1 ≤ p →
      lqNorm p (slabEnergy D k ρ lam) D.V.law ≤
        ENNReal.ofReal ((2 * D.K) ^ prof p * D.F.U ^ (12 * Exterior.tau)) := by
  obtain ⟨Cs, hCs, hsc⟩ := hscales q hq
  have hmass : ∀ p : ℝ, ∃ c : ℝ, 0 ≤ c ∧ (1 ≤ p → ∀ (n : ℕ) (S : Type) [MeasurableSpace S]
      (E : WalkEnv 4 n S) (K U : ℝ), 1 ≤ K → E.IsEnvironment q.s K U → ∀ z : Fin 4 → ℤ,
      ∫⁻ x, ENNReal.ofReal (faceSum z (E.mass x)) ^ p ∂E.law ≤ ENNReal.ofReal ((2 * K) ^ c)) := by
    intro p
    by_cases hp : 1 ≤ p
    · obtain ⟨c, hc, h⟩ := W8.lintegral_faceSum_mass_rpow 4 q.s hp
      exact ⟨c, hc, fun _ => h⟩
    · exact ⟨0, le_rfl, fun h => absurd h hp⟩
  choose cm hcm0 hcm using hmass
  set Q : ℝ := 16 * (4 * ρ + 10) ^ 4 with hQ
  obtain ⟨NQ, hNQ⟩ := pow_unbounded_of_one_lt Q one_lt_two
  refine ⟨fun p => NQ + 4 * Cs + cm p, fun p => ?_, fun n S _ _ D h lam p hp => ?_⟩
  · have := hcm0 p
    positivity
  have hm := h.level.massLevel
  have hU1 : 1 ≤ D.F.U := hm.level.one_le
  have hU0 : 0 < D.F.U := zero_lt_one.trans_le hU1
  have h2K : (2 : ℝ) ≤ 2 * D.K := by linarith [h.one_lt]
  have h2K0 : (0 : ℝ) < 2 * D.K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * D.K := by linarith
  have ht : 0 < D.t := (Real.rpow_pos_of_pos hU0 _).trans_le h.le_time
  obtain ⟨-, hV, -, -, -, h0, hi, -, -, hf, hv⟩ := hsc n S D h
  have hMF : D.F.M.PosDef := ThreeRatio.posDef_M hm.level
  have : IsProbabilityMeasure D.V.law := hm.cellEnv.isProbabilityMeasure
  obtain ⟨N, hN, hNd, hcard⟩ := exists_cells_of_datum D hMF.posSemidef h.orthonormal
    h.eigenvector hU1 ρ
  set κ : ℝ := (2 * D.K) ^ Cs with hκ
  have hκ1 : 1 ≤ κ := Real.one_le_rpow h2K1 hCs
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ1
  set w : Fin 4 → ℝ := fun i => D.timeLength * √(D.eig i) with hw
  have hw0 : ∀ i, 0 ≤ w i := fun i => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hwlow : ∀ i, κ⁻¹ ≤ w i := by
    intro i
    by_cases hi0 : i = 0
    · subst hi0
      refine (inv_le_one_of_one_le₀ hκ1).trans (le_trans ?_ h0)
      refine Real.one_le_rpow hU1 ?_
      norm_num [Exterior.alp, Exterior.the]
    · refine le_trans ?_ (hi i hi0).1
      exact le_mul_of_one_le_right (inv_nonneg.2 hκ0.le) (Real.one_le_sqrt.2 hU1)
  set T : ℝ := D.F.U ^ (2 * Exterior.tau) with hT
  have hT1 : 1 ≤ T := Real.one_le_rpow hU1 (by norm_num [Exterior.tau, Exterior.alp])
  have hNV : (N.card : ℝ) ≤ ((4 * ρ + 10) * κ * T) ^ 4 * D.vol := by
    rw [vol_eq_prod D hMF.posSemidef h.orthonormal h.eigenvector]
    refine hcard.trans ?_
    have h4 : ((4 * ρ + 10) * κ * T) ^ 4 = ∏ _i : Fin 4, (4 * ρ + 10) * κ * T := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h4, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
    · have := hw0 i
      positivity
    have h5 : 1 ≤ κ * w i := by
      have := mul_le_mul_of_nonneg_left (hwlow i) hκ0.le
      rwa [mul_inv_cancel₀ hκ0.ne'] at this
    have h6 : 1 ≤ κ * T * w i := by
      calc (1 : ℝ) ≤ κ * w i * T := one_le_mul_of_one_le_of_one_le h5 hT1
        _ = κ * T * w i := by ring
    have h7 : T * w i ≤ κ * T * w i := by
      rw [mul_assoc]
      exact le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans hT1) (hw0 i)) hκ1
    have h8 : (0 : ℝ) ≤ ρ := Nat.cast_nonneg ρ
    have h9 := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ 4 * ρ + 6)
    change 2 * (2 * T * w i + (2 * ρ + 2) + 1) ≤ (4 * ρ + 10) * κ * T * w i
    linear_combination 4 * h7 + h9
  -- the moments of the mass
  have hE : D.env.IsEnvironment q.s D.K D.F.U ∧ D.env.law = D.V.law ∧ D.env.mass = D.m := by
    unfold ThinData.env
    cases D.side
    · exact ⟨hm.environment, rfl, rfl⟩
    · exact ⟨(EnvironmentTranspose.proof 4 n q.s S _ D.K D.F.U hm.environment).1, rfl, rfl⟩
  have hfsm : ∀ z, Measurable fun x => ENNReal.ofReal (faceSum z (D.m x)) := by
    intro z
    refine (Finset.measurable_sum _ fun p _ => ?_).ennreal_ofReal
    have := hE.1.measurable_mass (z, p)
    rwa [hE.2.2] at this
  have hone : ∀ z, lqNorm p (fun x => 1 + 3 * ENNReal.ofReal (faceSum z (D.m x))) D.V.law ≤
      ENNReal.ofReal (4 * (2 * D.K) ^ cm p) := by
    intro z
    have hp0 : 0 < p := zero_lt_one.trans_le hp
    have hb1 : 1 ≤ (2 * D.K) ^ cm p := Real.one_le_rpow h2K1 (hcm0 p)
    have h1 : lqNorm p (fun x => ENNReal.ofReal (faceSum z (D.m x))) D.V.law ≤
        ENNReal.ofReal ((2 * D.K) ^ cm p) := by
      have h2 := hcm p hp n S D.env D.K D.F.U h.one_lt.le hE.1 z
      rw [hE.2.1, hE.2.2] at h2
      refine (ENNReal.rpow_le_rpow h2 (one_div_nonneg.2 hp0.le)).trans ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans hb1) (one_div_nonneg.2 hp0.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      refine (Real.rpow_le_rpow_of_exponent_le hb1 ?_).trans_eq (Real.rpow_one _)
      exact (div_le_one hp0).2 hp
    refine (lqNorm_add_le hp aemeasurable_const ((hfsm z).const_mul 3).aemeasurable).trans ?_
    rw [lqNorm_const hp0, lqNorm_const_mul hp0 (by simp)]
    have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
    refine (add_le_add le_rfl (mul_le_mul' le_rfl h1)).trans ?_
    rw [h3, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hb1])
  set c : ℝ := D.vol⁻¹ * (4 * D.F.U ^ (4 * Exterior.tau)) with hc
  have hc0 : 0 ≤ c := mul_nonneg (inv_nonneg.2 hV.le)
    (mul_nonneg (by norm_num) (Real.rpow_nonneg hU0.le _))
  refine (lqNorm_mono_ae (zero_le_one.trans hp)
    (ae_slabEnergy_le D h ht hV hf hv k hN hNd lam)).trans ?_
  rw [lqNorm_const_mul (zero_lt_one.trans_le hp) ENNReal.ofReal_ne_top]
  have hsum : lqNorm p (fun x => ∑ z ∈ N, (1 + 3 * ENNReal.ofReal (faceSum z (D.m x))))
      D.V.law ≤ ENNReal.ofReal (N.card * (4 * (2 * D.K) ^ cm p)) := by
    refine (lqNorm_finset_sum_le hp _ fun z _ =>
      (measurable_const.add ((hfsm z).const_mul 3)).aemeasurable).trans ?_
    refine (Finset.sum_le_sum fun z _ => hone z).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  refine (mul_le_mul' le_rfl hsum).trans ?_
  rw [← ENNReal.ofReal_mul hc0]
  refine ENNReal.ofReal_le_ofReal ?_
  have hb0 : 0 ≤ (2 * D.K) ^ cm p := Real.rpow_nonneg h2K0.le _
  have h1 : c * (N.card * (4 * (2 * D.K) ^ cm p)) ≤
      c * (((4 * ρ + 10) * κ * T) ^ 4 * D.vol * (4 * (2 * D.K) ^ cm p)) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hNV (mul_nonneg (by norm_num) hb0)) hc0
  have h12 : D.F.U ^ (4 * Exterior.tau) * T ^ 4 = D.F.U ^ (12 * Exterior.tau) := by
    rw [hT, ← Real.rpow_mul_natCast hU0.le, ← Real.rpow_add hU0]; congr 1; push_cast; ring
  have h2 : c * (((4 * ρ + 10) * κ * T) ^ 4 * D.vol * (4 * (2 * D.K) ^ cm p)) =
      Q * κ ^ 4 * (2 * D.K) ^ cm p * D.F.U ^ (12 * Exterior.tau) := by
    have hV0 := hV.ne'
    rw [← h12, hc, hQ]
    field_simp
    ring
  have h3 : Q ≤ (2 * D.K) ^ (NQ : ℝ) := by
    rw [Real.rpow_natCast]
    exact hNQ.le.trans (pow_le_pow_left₀ zero_le_two h2K _)
  have h4 : (2 * D.K) ^ ((NQ : ℝ) + 4 * Cs + cm p) =
      (2 * D.K) ^ (NQ : ℝ) * κ ^ 4 * (2 * D.K) ^ cm p := by
    rw [hκ, ← Real.rpow_mul_natCast h2K0.le, ← Real.rpow_add h2K0, ← Real.rpow_add h2K0]
    congr 1; push_cast; ring
  refine h1.trans (h2.le.trans ?_)
  rw [h4]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h3 (pow_nonneg hκ0.le _)) hb0) (Real.rpow_nonneg hU0.le _)

end HDHC.ExtF

end
