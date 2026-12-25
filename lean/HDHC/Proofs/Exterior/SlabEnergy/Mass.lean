module

public import HDHC.Proofs.Exterior.SlabEnergy.Crude
import HDHC.Proofs.Exterior.SlabEnergy.Frame
import HDHC.Proofs.Exterior.MaxWeightMoments.BallFinset
import HDHC.Proofs.Three.DeterminantRatio.LevelComparison

/-!
# The term of the mass in a large level

For Proposition E41: the weights near a slab are at most the maximal weight of the large ball, so
the mass terms of a slab, divided by `V_t`, are at most `C U^(-1/40)` times a power of that maximum.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.ExtF

/-- The maximum norm is at most the sum of the coordinates in an orthonormal frame. -/
theorem norm_le_sum_abs_frame {e : Fin 4 → Vec 4}
    (ho : ∀ i j, vecDot (e i) (e j) = if i = j then 1 else 0) (v : Vec 4) :
    ‖v‖ ≤ ∑ i, |vecDot (e i) v| := by
  have he : ∀ i, ‖e i‖ ≤ 1 := by
    intro i
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
    have h1 : e i k ^ 2 ≤ vecDot (e i) (e i) := by
      rw [sq]
      exact Finset.single_le_sum (f := fun k => e i k * e i k) (fun k _ => mul_self_nonneg _)
        (Finset.mem_univ k)
    rw [ho i i, ite_eq_left rfl] at h1
    rw [Real.norm_eq_abs]
    exact abs_le_of_sq_le_sq (by rwa [one_pow]) zero_le_one
  calc ‖v‖ = ‖∑ i, vecDot (e i) v • e i‖ := by rw [sum_frame_smul ho]
    _ ≤ ∑ i, ‖vecDot (e i) v • e i‖ := norm_sum_le _ _
    _ ≤ ∑ i, |vecDot (e i) v| := Finset.sum_le_sum fun i _ => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (he i)

/-- In a large level the cells that the mass of a slab reads are in the ball of radius `U^16`. -/
theorem exists_slab_near_ball (hscales : ThinScales.Stmt) (q : ThinConst) (hq : q.IsValid)
    (ρ : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S]
      (D : ThinData n S), IsThinSetting q D → (2 * D.K) ^ A ≤ D.F.U → ∀ (lam : ℝ) (j : ℤ),
      ∀ z ∈ slabCells D ρ lam j, ∀ z' ∈ latticeBox q.s.k z, z' ∈ D.ball (D.F.U ^ 16) := by
  obtain ⟨Cs, hCs, hsc⟩ := hscales q hq
  obtain ⟨Cc, hCc, hco⟩ := ExtE.abs_coord_le_of_mem_region q hq
  set N : ℕ := 8 * ρ + q.s.k + 16 with hN
  refine ⟨Cs + Cc + N, by positivity, fun n S _ _ D h hlarge lam j z hz z' hz' => ?_⟩
  have h2K : (2 : ℝ) ≤ 2 * D.K := by linarith [h.one_lt]
  have h2K0 : (0 : ℝ) < 2 * D.K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * D.K := by linarith
  have hm := h.level.massLevel
  have hU1 : 1 ≤ D.F.U := hm.level.one_le
  have hU0 : 0 < D.F.U := zero_lt_one.trans_le hU1
  have hbig : ∀ r : ℝ, r ≤ Cs + Cc + N → (2 * D.K) ^ r ≤ D.F.U := fun r hr =>
    (Real.rpow_le_rpow_of_exponent_le h2K1 hr).trans hlarge
  have hNU : (N : ℝ) ≤ D.F.U := by
    have h1 : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast Nat.lt_two_pow_self.le
    refine (h1.trans (pow_le_pow_left₀ zero_le_two h2K N)).trans ?_
    rw [← Real.rpow_natCast]
    exact hbig _ (by linarith)
  have hCcU : (2 * D.K) ^ Cc ≤ D.F.U :=
    hbig _ (by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith)
  have hMF : D.F.M.PosDef := ThreeRatio.posDef_M hm.level
  obtain ⟨-, -, -, -, -, -, hi, -⟩ := hsc n S D h
  set T : ℝ := D.F.U ^ Exterior.tau with hT
  have htau0 : (0 : ℝ) ≤ Exterior.tau := by norm_num [Exterior.tau, Exterior.alp]
  have hT0 : 0 ≤ T := Real.rpow_nonneg hU0.le _
  have hTU : T ≤ D.F.U := by
    refine (Real.rpow_le_rpow_of_exponent_le hU1 ?_).trans_eq (Real.rpow_one _)
    norm_num [Exterior.tau, Exterior.alp]
  -- the longitudinal coordinate
  have h0 : |vecDot (D.e 0) (intVec z - D.x₀)| ≤ D.F.U ^ 4 + 2 * ρ := by
    obtain ⟨z₁, hz₁, hzz⟩ := hz.1
    have h1 := hco n S D h T hT0 z₁ hz₁
    have h2 := abs_frame_sub_le_of_near h.orthonormal hzz 0
    have h3 : vecDot (D.e 0) (intVec z - D.x₀) =
        D.coord z₁ + vecDot (D.e 0) (intVec z - intVec z₁) := by
      simp only [ThinData.coord, vecDot_eq_dotProduct, dotProduct_sub]
      ring
    have h4 : T * ((2 * D.K) ^ Cc * D.F.U ^ (1 + Exterior.alp / 2)) ≤ D.F.U ^ 4 := by
      have h5 : D.F.U ^ (1 + Exterior.alp / 2) ≤ D.F.U ^ 2 := by
        rw [← Real.rpow_two]
        exact Real.rpow_le_rpow_of_exponent_le hU1 (by norm_num [Exterior.alp])
      have h6 := mul_le_mul hCcU h5 (Real.rpow_nonneg hU0.le _) hU0.le
      refine (mul_le_mul hTU h6 (mul_nonneg (Real.rpow_nonneg h2K0.le _)
        (Real.rpow_nonneg hU0.le _)) hU0.le).trans_eq ?_
      ring
    rw [h3]
    exact (abs_add_le _ _).trans (add_le_add (h1.trans h4) h2)
  -- the transverse coordinates
  have htr : ∀ i, i ≠ 0 → |vecDot (D.e i) (intVec z - D.x₀)| ≤ 2 * D.F.U ^ 3 + 2 * ρ := by
    intro i hi0
    refine (abs_frame_le_of_mem_nbhd D hMF.posSemidef h.orthonormal h.eigenvector hU0.le
      hz.1 i).trans (add_le_add ?_ le_rfl)
    have h1 : D.timeLength * √(D.eig i) ≤ 2 * D.F.U ^ 2 := by
      refine (hi i hi0).2.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
      rw [← Real.rpow_two]
      refine Real.rpow_le_rpow_of_exponent_le hU1 ?_
      norm_num [Exterior.alp, Exterior.kap]
    refine (mul_le_mul hTU h1 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      hU0.le).trans_eq ?_
    ring
  have hnorm : ‖intVec z - D.x₀‖ ≤ 7 * D.F.U ^ 4 + 8 * ρ := by
    refine (norm_le_sum_abs_frame h.orthonormal _).trans ?_
    have h34 : D.F.U ^ 3 ≤ D.F.U ^ 4 := pow_le_pow_right₀ hU1 (by norm_num)
    rw [Fin.sum_univ_four]
    linarith only [h0, htr 1 (by decide), htr 2 (by decide), htr 3 (by decide), h34]
  have hstep : ‖intVec z' - intVec z‖ ≤ q.s.k := by
    refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).2 fun i => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hz'
    have h3 : |z' i - z i| ≤ (q.s.k : ℤ) := by
      have a := h1 i
      have b := h2 i
      simp only at a b
      rw [abs_le]; omega
    rw [Real.norm_eq_abs]
    change |(z' i : ℝ) - z i| ≤ _
    exact_mod_cast h3
  change ‖intVec z' - D.x₀‖ ≤ D.F.U ^ 16
  have h1 : intVec z' - D.x₀ = (intVec z' - intVec z) + (intVec z - D.x₀) := by abel
  rw [h1]
  refine (norm_add_le _ _).trans ((add_le_add hstep hnorm).trans ?_)
  have hNr : (8 * ρ + q.s.k + 16 : ℝ) ≤ D.F.U := by
    have : (N : ℝ) = 8 * ρ + q.s.k + 16 := by rw [hN]; push_cast; ring
    rwa [this] at hNU
  have hρ : (0 : ℝ) ≤ ρ := Nat.cast_nonneg ρ
  have hk : (0 : ℝ) ≤ q.s.k := Nat.cast_nonneg _
  have h4 : D.F.U ≤ D.F.U ^ 4 := le_self_pow₀ hU1 (by norm_num)
  have h16 : (16 : ℝ) ≤ D.F.U := by linarith only [hNr, hρ, hk]
  have h5 : 8 * D.F.U ^ 4 ≤ D.F.U ^ 16 := by
    have h6 : (8 : ℝ) ≤ D.F.U ^ 12 :=
      (by linarith only [h16] : (8 : ℝ) ≤ D.F.U).trans (le_self_pow₀ hU1 (by norm_num))
    calc 8 * D.F.U ^ 4 ≤ D.F.U ^ 12 * D.F.U ^ 4 :=
          mul_le_mul_of_nonneg_right h6 (pow_nonneg hU0.le _)
      _ = D.F.U ^ 16 := by ring
  linarith only [hNr, h4, h5, hρ]

variable {n : ℕ} {S : Type} [MeasurableSpace S] (D : ThinData n S)

/-- The maximal weight is finite. -/
theorem maxWeight_ne_top (hU : 0 ≤ D.F.U) (x : Sample 4 S) : D.maxWeight x ≠ ∞ := by
  obtain ⟨A, hA, -⟩ := X10.exists_ballFinset D.x₀ (R := D.F.U ^ 16) (pow_nonneg hU _)
  have h1 : (⨆ z ∈ D.ball (D.F.U ^ 16), ENNReal.ofReal (D.V.weight (x z))) ≤
      A.sup fun z => ENNReal.ofReal (D.V.weight (x z)) :=
    iSup₂_le fun z hz => Finset.le_sup (f := fun z => ENNReal.ofReal (D.V.weight (x z))) (hA z hz)
  have h2 : (A.sup fun z => ENNReal.ofReal (D.V.weight (x z))) < ∞ :=
    (Finset.sup_lt_iff ENNReal.zero_lt_top).2 fun _ _ => ENNReal.ofReal_lt_top
  exact max_ne_top ENNReal.one_ne_top (h1.trans_lt h2).ne

/-- The mass terms of the slabs of one phase, divided by `V_t`, on almost every sample. -/
theorem ae_massTerm_le [StandardBorelSpace S] {q : ThinConst} (h : IsThinSetting q D)
    (ht : 0 < D.t) (hV : 0 < D.vol) (hf : ∀ c : Contact 4 n, |D.datum c| ≤ D.datumBound)
    (hv : ∀ᵐ x ∂D.V.law, ∀ y, |D.volt x y| ≤ D.datumBound) {ρ : ℕ}
    (hball : ∀ (lam : ℝ) (j : ℤ), ∀ z ∈ slabCells D ρ lam j, ∀ z' ∈ latticeBox q.s.k z,
      z' ∈ D.ball (D.F.U ^ 16))
    (hfin : ∀ (lam : ℝ) (j : ℤ), (slabCells D ρ lam j).Finite)
    (hcard : ∀ (lam : ℝ) (j : ℤ) (s : Finset (Fin 4 → ℤ)), (∀ z ∈ s, z ∈ slabCells D ρ lam j) →
      (s.card : ℝ) ≤ D.vol * D.F.U ^ (-(39 / 100) : ℝ)) :
    ∀ᵐ x ∂D.V.law, ∀ lam : ℝ,
      ENNReal.ofReal D.vol⁻¹ * (⨆ j : ℤ, ∑' z : slabCells D ρ lam j,
          ENNReal.ofReal (4 * D.F.U ^ (4 * Exterior.tau) * (1 + 2 * faceSum z.1 (D.m x)))) ≤
        ENNReal.ofReal (4 * (1 + 2 * |q.s.c|) * D.F.U ^ (-(1 / 40) : ℝ)) *
          D.maxWeight x ^ |q.s.c| := by
  have hm := h.level.massLevel
  have hU1 : 1 ≤ D.F.U := hm.level.one_le
  have hU0 : 0 < D.F.U := zero_lt_one.trans_le hU1
  filter_upwards [ae_energy_bounds D h ht hf hv] with x hx lam
  obtain ⟨hfs, hmass, -, -⟩ := hx
  set M : ℝ≥0∞ := D.maxWeight x with hM
  set c : ℝ := |q.s.c| with hc
  have hc0 : 0 ≤ c := abs_nonneg _
  have hMtop : M ≠ ∞ := maxWeight_ne_top D hU0.le x
  set H : ℝ := M.toReal with hH
  have hMH : ENNReal.ofReal H = M := ENNReal.ofReal_toReal hMtop
  have hH1 : 1 ≤ H := by
    have := ENNReal.toReal_mono hMtop (le_max_left 1 _ : (1 : ℝ≥0∞) ≤ M)
    rwa [ENNReal.toReal_one] at this
  have hHc : 1 ≤ H ^ c := Real.one_le_rpow hH1 hc0
  set P : ℝ := 4 * D.F.U ^ (4 * Exterior.tau) with hP
  have hP0 : 0 ≤ P := mul_nonneg (by norm_num) (Real.rpow_nonneg hU0.le _)
  have hMc : M ^ c = ENNReal.ofReal (H ^ c) := by
    rw [← hMH, ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans hH1) hc0]
  rw [hMc]
  -- one cell
  have hcell : ∀ (j : ℤ), ∀ z ∈ slabCells D ρ lam j,
      P * (1 + 2 * faceSum z (D.m x)) ≤ P * ((1 + 2 * c) * H ^ c) := by
    intro j z hz
    refine mul_le_mul_of_nonneg_left ?_ hP0
    have hW : WeightBound (fun z => D.V.weight (x z)) q.s.k z H := by
      intro z' hz'
      have h1 : ENNReal.ofReal (D.V.weight (x z')) ≤ M :=
        le_trans (le_iSup₂ (f := fun z (_ : z ∈ D.ball (D.F.U ^ 16)) =>
          ENNReal.ofReal (D.V.weight (x z))) z' (hball lam j z hz z' hz')) (le_max_right _ _)
      exact (ENNReal.ofReal_le_iff_le_toReal hMtop).1 h1
    have h2 : faceSum z (D.m x) ≤ c * H ^ c := by
      refine (hmass z H hW).trans ?_
      refine (mul_le_mul_of_nonneg_right (le_abs_self _)
        (Real.rpow_nonneg (zero_le_one.trans hH1) _)).trans ?_
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hH1 (le_abs_self _)) hc0
    linear_combination 2 * h2 + hHc
  have hsum : (⨆ j : ℤ, ∑' z : slabCells D ρ lam j,
        ENNReal.ofReal (P * (1 + 2 * faceSum z.1 (D.m x)))) ≤
      ENNReal.ofReal (D.vol * D.F.U ^ (-(39 / 100) : ℝ) * (P * ((1 + 2 * c) * H ^ c))) := by
    refine iSup_le fun j => ?_
    set s := (hfin lam j).toFinset with hs
    have hset : slabCells D ρ lam j = (s : Set (Fin 4 → ℤ)) := (Set.Finite.coe_toFinset _).symm
    have htsum : ∑' z : slabCells D ρ lam j,
          ENNReal.ofReal (P * (1 + 2 * faceSum z.1 (D.m x))) =
        ∑ z ∈ s, ENNReal.ofReal (P * (1 + 2 * faceSum z (D.m x))) :=
      (tsum_congr_set_coe (fun z => ENNReal.ofReal (P * (1 + 2 * faceSum z (D.m x)))) hset).trans
        (Finset.tsum_subtype s fun z => ENNReal.ofReal (P * (1 + 2 * faceSum z (D.m x))))
    have hsm : ∀ z ∈ s, z ∈ slabCells D ρ lam j := fun z hz => (hfin lam j).mem_toFinset.1 hz
    rw [htsum]
    refine (Finset.sum_le_sum fun z hz =>
      ENNReal.ofReal_le_ofReal (hcell j z (hsm z hz))).trans ?_
    have h0 : 0 ≤ P * ((1 + 2 * c) * H ^ c) :=
      mul_nonneg hP0 (mul_nonneg (by positivity) (zero_le_one.trans hHc))
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul
      (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hcard lam j s hsm) h0)
  refine (mul_le_mul' le_rfl hsum).trans ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 hV.le),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by norm_num) (by positivity))
      (Real.rpow_nonneg hU0.le _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : D.F.U ^ (-(39 / 100) : ℝ) * D.F.U ^ (4 * Exterior.tau) ≤
      D.F.U ^ (-(1 / 40) : ℝ) := by
    rw [← Real.rpow_add hU0]
    refine Real.rpow_le_rpow_of_exponent_le hU1 ?_
    norm_num [Exterior.tau, Exterior.alp]
  have h2 : D.vol⁻¹ * (D.vol * D.F.U ^ (-(39 / 100) : ℝ) * (P * ((1 + 2 * c) * H ^ c))) =
      4 * (1 + 2 * c) * (D.F.U ^ (-(39 / 100) : ℝ) * D.F.U ^ (4 * Exterior.tau)) * H ^ c := by
    have hV0 := hV.ne'
    rw [hP]
    field_simp
  rw [h2]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity))
    (zero_le_one.trans hHc)

end HDHC.ExtF

end
