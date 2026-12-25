module

public import HDHC.Proofs.Exterior.SlabEnergy.Shifts
import HDHC.Proofs.Three.DeterminantRatio.LevelComparison

/-!
# The slabs and their classes in a large level

For Proposition E41: in a large level only polynomially many slabs of one phase are not empty, and
the cells of a slab fall into polynomially many classes by their transverse position.
-/

@[expose] public section

open MeasureTheory Matrix

namespace HDHC.ExtF

variable {n : ℕ} {S : Type} [MeasurableSpace S] (D : ThinData n S)

/-- What the estimates of the slabs use of a large level. -/
structure IsLargeSlab (ρ : ℕ) : Prop where
  one_le : 1 ≤ D.F.U
  posSemidef : D.F.M.PosSemidef
  orthonormal : ∀ i j, vecDot (D.e i) (D.e j) = if i = j then 1 else 0
  eigenvector : ∀ i, D.F.M *ᵥ D.e i = D.eig i • D.e i
  eig_pos : ∀ i, 0 < D.eig i
  time_pos : 0 < D.timeLength
  tau : 4 ≤ D.F.U ^ Exterior.tau
  radius : (2 * ρ + 3 : ℝ) ≤ D.F.U ^ (9 / 20 : ℝ)
  large : (3 * ρ + 3 : ℝ) ≤ D.F.U
  tenth : 30 ≤ D.F.U ^ (1 / 10 : ℝ)
  long : D.F.U ≤ D.timeLength * √(D.eig 0)
  floor : ∀ i, i ≠ 0 → D.F.U ^ (499 / 1000 : ℝ) ≤ D.timeLength * √(D.eig i)
  wide : ∀ i, i ≠ 0 → 8 * D.F.U ^ (9 / 20 : ℝ) ≤ D.timeLength * √(D.eig i)
  narrow : ∀ i, i ≠ 0 → D.timeLength * √(D.eig i) ≤ 2 * D.F.U ^ (51 / 100 : ℝ)
  coord : ∀ (lam : ℝ) (j : ℤ), ∀ z ∈ slabCells D ρ lam j,
    |vecDot (D.e 0) (intVec z - D.x₀)| ≤ 2 * D.F.U ^ 2

/-- Every level above a power of `2K` is large. -/
theorem exists_isLargeSlab (hscales : ThinScales.Stmt) (q : ThinConst) (hq : q.IsValid) (ρ : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S]
      (D : ThinData n S), IsThinSetting q D → (2 * D.K) ^ A ≤ D.F.U → IsLargeSlab D ρ := by
  obtain ⟨Cs, hCs, hsc⟩ := hscales q hq
  obtain ⟨Cc, hCc, hco⟩ := ExtE.abs_coord_le_of_mem_region q hq
  set N : ℕ := 3 * ρ + 10 with hN
  set A : ℝ := 10 ^ 12 + 2000 * Cs + 10 * Cc + 10 * N with hA
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hA0 : 0 ≤ A := by positivity
  refine ⟨A, hA0, fun n S _ _ D h hlarge => ?_⟩
  have h2K : (2 : ℝ) ≤ 2 * D.K := by linarith [h.one_lt]
  have h2K0 : (0 : ℝ) < 2 * D.K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * D.K := by linarith
  have hm := h.level.massLevel
  have hU1 : 1 ≤ D.F.U := hm.level.one_le
  have hU0 : 0 < D.F.U := zero_lt_one.trans_le hU1
  have hpow : ∀ e r : ℝ, 0 ≤ e → r ≤ A * e → (2 * D.K) ^ r ≤ D.F.U ^ e := by
    intro e r he hr
    refine (Real.rpow_le_rpow_of_exponent_le h2K1 hr).trans ?_
    rw [Real.rpow_mul h2K0.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg h2K0.le _) hlarge he
  have hnat : ∀ k : ℕ, (k : ℝ) ≤ (2 * D.K) ^ (k : ℝ) := by
    intro k
    rw [Real.rpow_natCast]
    refine le_trans ?_ (pow_le_pow_left₀ zero_le_two h2K k)
    exact_mod_cast Nat.lt_two_pow_self.le
  have htau0 : (0 : ℝ) ≤ Exterior.tau := by norm_num [Exterior.tau, Exterior.alp]
  have htau : 4 ≤ D.F.U ^ Exterior.tau := by
    refine le_trans ?_ (hpow _ 2 htau0 ?_)
    · rw [Real.rpow_two]
      nlinarith
    · have h1 : (10 : ℝ) ^ 12 ≤ A := by linarith
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 htau0)
      norm_num [Exterior.tau, Exterior.alp]
  have hrad : (N : ℝ) ≤ D.F.U ^ (9 / 20 : ℝ) :=
    (hnat N).trans (hpow _ _ (by norm_num) (by linarith))
  have hbig : (N : ℝ) ≤ D.F.U :=
    (hnat N).trans ((hpow 1 _ zero_le_one (by linarith)).trans_eq (Real.rpow_one _))
  have hNρ : (N : ℝ) = 3 * ρ + 10 := by rw [hN]; push_cast; ring
  have hρ : (0 : ℝ) ≤ ρ := Nat.cast_nonneg ρ
  have htenth : 30 ≤ D.F.U ^ (1 / 10 : ℝ) := by
    refine le_trans ?_ (hpow _ (5 : ℕ) (by norm_num) (by push_cast; linarith))
    refine le_trans ?_ (show (2 : ℝ) ^ 5 ≤ (2 * D.K) ^ ((5 : ℕ) : ℝ) by
      rw [Real.rpow_natCast]; exact pow_le_pow_left₀ zero_le_two h2K 5)
    norm_num
  have hMF : D.F.M.PosDef := ThreeRatio.posDef_M hm.level
  obtain ⟨-, -, -, -, -, h0, hi, -⟩ := hsc n S D h
  have hκ0 : (0 : ℝ) < (2 * D.K) ^ Cs := Real.rpow_pos_of_pos h2K0 _
  have hlong : D.F.U ≤ D.timeLength * √(D.eig 0) := by
    refine le_trans ?_ h0
    refine (Real.rpow_one D.F.U).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hU1 ?_)
    norm_num [Exterior.alp, Exterior.the]
  have hfloor : ∀ i, i ≠ 0 → D.F.U ^ (499 / 1000 : ℝ) ≤ D.timeLength * √(D.eig i) := by
    intro i hi0
    refine le_trans ?_ (hi i hi0).1
    have h1 : (2 * D.K) ^ Cs ≤ D.F.U ^ (1 / 1000 : ℝ) := hpow _ _ (by norm_num) (by linarith)
    have h2 : √D.F.U = D.F.U ^ (499 / 1000 : ℝ) * D.F.U ^ (1 / 1000 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hU0]; norm_num
    rw [h2, le_inv_mul_iff₀ hκ0]
    have h3 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hU0.le (499 / 1000))
    linear_combination h3
  have hwide : ∀ i, i ≠ 0 → 8 * D.F.U ^ (9 / 20 : ℝ) ≤ D.timeLength * √(D.eig i) := by
    intro i hi0
    refine le_trans ?_ (hfloor i hi0)
    have h1 : 8 ≤ D.F.U ^ (49 / 1000 : ℝ) := by
      refine le_trans ?_ (hpow _ (3 : ℕ) (by norm_num) (by push_cast; linarith))
      refine le_trans ?_ (show (2 : ℝ) ^ 3 ≤ (2 * D.K) ^ ((3 : ℕ) : ℝ) by
        rw [Real.rpow_natCast]; exact pow_le_pow_left₀ zero_le_two h2K 3)
      norm_num
    have h2 : D.F.U ^ (499 / 1000 : ℝ) =
        D.F.U ^ (9 / 20 : ℝ) * D.F.U ^ (49 / 1000 : ℝ) := by
      rw [← Real.rpow_add hU0]; norm_num
    rw [h2, mul_comm 8]
    exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hU0.le _)
  have hpos : ∀ i, 0 < D.timeLength * √(D.eig i) := by
    intro i
    by_cases hi0 : i = 0
    · subst hi0; exact hU0.trans_le hlong
    · exact (mul_pos (by norm_num) (Real.rpow_pos_of_pos hU0 _)).trans_le (hwide i hi0)
  have htime : 0 < D.timeLength := by
    have h1 : 0 ≤ D.timeLength := Real.sqrt_nonneg _
    exact pos_of_mul_pos_left (hpos 0) (Real.sqrt_nonneg _)
  have heig : ∀ i, 0 < D.eig i := fun i =>
    Real.sqrt_pos.1 (pos_of_mul_pos_right (hpos i) htime.le)
  refine ⟨hU1, hMF.posSemidef, h.orthonormal, h.eigenvector, heig, htime, htau,
    by linarith, by linarith, htenth, hlong, hfloor, hwide, fun i hi0 => ?_, fun lam j z hz => ?_⟩
  · refine (hi i hi0).2.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    refine Real.rpow_le_rpow_of_exponent_le hU1 ?_
    norm_num [Exterior.alp, Exterior.kap]
  · obtain ⟨z₁, hz₁, hzz⟩ := hz.1
    have h1 := hco n S D h _ (Real.rpow_nonneg hU0.le Exterior.tau) z₁ hz₁
    have h2 := abs_frame_sub_le_of_near h.orthonormal hzz 0
    have h3 : vecDot (D.e 0) (intVec z - D.x₀) =
        D.coord z₁ + vecDot (D.e 0) (intVec z - intVec z₁) := by
      simp only [ThinData.coord, vecDot_eq_dotProduct, dotProduct_sub]
      ring
    have h4 : D.F.U ^ Exterior.tau * ((2 * D.K) ^ Cc * D.F.U ^ (1 + Exterior.alp / 2)) ≤
        D.F.U ^ 2 := by
      have h5 : (2 * D.K) ^ Cc ≤ D.F.U ^ (1 / 2 : ℝ) := hpow _ _ (by norm_num) (by linarith)
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5
        (Real.rpow_nonneg hU0.le _)) (Real.rpow_nonneg hU0.le _)).trans ?_
      rw [← Real.rpow_add hU0, ← Real.rpow_add hU0, ← Real.rpow_two]
      refine Real.rpow_le_rpow_of_exponent_le hU1 ?_
      norm_num [Exterior.alp, Exterior.tau]
    have h6 : (2 * ρ : ℝ) ≤ D.F.U ^ 2 := by
      have := le_self_pow₀ hU1 (two_ne_zero)
      linarith
    rw [h3]
    exact (abs_add_le _ _).trans ((add_le_add (h1.trans h4) (h2.trans h6)).trans_eq (by ring))

/-- The cells of the slab `j`, as a finite set. -/
noncomputable def slabFinset (ρ : ℕ) (lam : ℝ) (j : ℤ) : Finset (Fin 4 → ℤ) :=
  open Classical in
  if h : (slabCells D ρ lam j).Finite then h.toFinset else ∅

/-- The slabs of one phase that can have cells. -/
noncomputable def slabIdx (ρ : ℕ) (lam : ℝ) : Finset ℤ :=
  Finset.Icc ⌈(-(2 * D.F.U ^ 2) - lam - ρ) / D.spacing - 1⌉
    ⌊(2 * D.F.U ^ 2 - lam + ρ) / D.spacing⌋

/-- The bound for the transverse class in the direction `i`. -/
noncomputable def classBound (ρ : ℕ) (i : Fin 4) : ℕ :=
  ⌈(D.F.U ^ Exterior.tau * (D.timeLength * √(D.eig i)) + 2 * ρ) / D.F.U ^ (9 / 20 : ℝ)⌉₊ + 1

/-- The classes that the cells of a slab can have. -/
noncomputable def classIdx (ρ : ℕ) : Finset (Fin 4 → ℤ) :=
  Fintype.piFinset fun i =>
    if i = 0 then {0} else Finset.Icc (-(classBound D ρ i : ℤ)) (classBound D ρ i)

/-- The cells of the slab `j` in the class `m`. -/
noncomputable def classCells (ρ : ℕ) (lam : ℝ) (j : ℤ) (m : Fin 4 → ℤ) :
    Finset (Fin 4 → ℤ) :=
  (slabFinset D ρ lam j).filter fun z => cellClass D lam j z = m

variable {D}

theorem mem_slabFinset {ρ : ℕ} (hL : IsLargeSlab D ρ) {lam : ℝ} {j : ℤ} {z : Fin 4 → ℤ} :
    z ∈ slabFinset D ρ lam j ↔ z ∈ slabCells D ρ lam j := by
  have h := finite_slabCells D hL.posSemidef hL.orthonormal hL.eigenvector
    (zero_le_one.trans hL.one_le) ρ lam j
  rw [slabFinset, dite_eq_left h, Set.Finite.mem_toFinset]

theorem one_le_spacing {ρ : ℕ} (hL : IsLargeSlab D ρ) : 1 ≤ D.spacing :=
  Real.one_le_rpow hL.one_le (by norm_num)

theorem mem_slabIdx {ρ : ℕ} (hL : IsLargeSlab D ρ) {lam : ℝ} {j : ℤ} {z : Fin 4 → ℤ}
    (hz : z ∈ slabCells D ρ lam j) : j ∈ slabIdx D ρ lam := by
  have hb : 0 < D.spacing := zero_lt_one.trans_le (one_le_spacing hL)
  have h1 := abs_le.1 (hL.coord lam j z hz)
  have h2 := hz.2.1
  have h3 := hz.2.2
  unfold ThinData.coord at h2 h3
  refine Finset.mem_Icc.2 ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩
  · rw [sub_le_iff_le_add, div_le_iff₀ hb]
    linarith only [h1.1, h3]
  · rw [le_div_iff₀ hb]
    linarith only [h1.2, h2]

theorem card_slabIdx_le {ρ : ℕ} (hL : IsLargeSlab D ρ) (lam : ℝ) :
    ((slabIdx D ρ lam).card : ℝ) ≤ D.F.U ^ 3 := by
  have hb1 := one_le_spacing hL
  have hb : 0 < D.spacing := zero_lt_one.trans_le hb1
  have hU1 := hL.one_le
  set x : ℝ := (-(2 * D.F.U ^ 2) - lam - ρ) / D.spacing - 1 with hx
  set y : ℝ := (2 * D.F.U ^ 2 - lam + ρ) / D.spacing with hy
  have h1 : ((slabIdx D ρ lam).card : ℤ) = max (⌊y⌋ + 1 - ⌈x⌉) 0 := by
    rw [slabIdx, Int.card_Icc, Int.toNat_eq_max]
  have h2 : ((slabIdx D ρ lam).card : ℝ) = max ((⌊y⌋ : ℝ) + 1 - ⌈x⌉) 0 := by exact_mod_cast h1
  have hρ : (0 : ℝ) ≤ ρ := Nat.cast_nonneg ρ
  have h30 : (30 : ℝ) ≤ D.F.U := by
    refine hL.tenth.trans ?_
    refine (Real.rpow_le_rpow_of_exponent_le hU1 (by norm_num : (1 / 10 : ℝ) ≤ 1)).trans_eq ?_
    exact Real.rpow_one _
  have hUU : D.F.U ≤ D.F.U ^ 2 := le_self_pow₀ hU1 two_ne_zero
  have h3 : y - x = (4 * D.F.U ^ 2 + 2 * ρ) / D.spacing + 1 := by
    rw [hx, hy]; field_simp; ring
  have h4 : (4 * D.F.U ^ 2 + 2 * ρ) / D.spacing ≤ 4 * D.F.U ^ 2 + 2 * ρ :=
    div_le_self (by positivity) hb1
  have h5 : 5 * D.F.U ^ 2 ≤ D.F.U ^ 3 := by
    rw [pow_succ' D.F.U 2]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hlarge := hL.large
  rw [h2]
  refine max_le ?_ (pow_nonneg (zero_le_one.trans hU1) _)
  linarith only [Int.floor_le y, Int.le_ceil x, h3, h4, h5, hUU, hlarge, h30]

theorem cellClass_mem_classIdx {ρ : ℕ} (hL : IsLargeSlab D ρ) {lam : ℝ} {j : ℤ}
    {z : Fin 4 → ℤ} (hz : z ∈ slabCells D ρ lam j) : cellClass D lam j z ∈ classIdx D ρ := by
  refine Fintype.mem_piFinset.2 fun i => ?_
  by_cases hi : i = 0
  · rw [ite_eq_left hi, cellClass, ite_eq_left hi]
    exact Finset.mem_singleton_self _
  rw [ite_eq_right hi, cellClass, ite_eq_right hi]
  have hU0 : 0 < D.F.U := zero_lt_one.trans_le hL.one_le
  set r : ℝ := D.F.U ^ (9 / 20 : ℝ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hU0 _
  have h1 : vecDot (D.e i) (intVec z - slabCenter D lam j) =
      vecDot (D.e i) (intVec z - D.x₀) := by
    have h2 : intVec z - slabCenter D lam j =
        (intVec z - D.x₀) - (lam + (j + 1 / 2) * D.spacing) • D.e 0 := by
      rw [slabCenter]; abel
    have h3 := hL.orthonormal i 0
    rw [ite_eq_right hi, vecDot_eq_dotProduct] at h3
    rw [h2, vecDot_eq_dotProduct, vecDot_eq_dotProduct, dotProduct_sub, dotProduct_smul, h3,
      smul_zero, sub_zero]
  have h4 := abs_frame_le_of_mem_nbhd D hL.posSemidef hL.orthonormal hL.eigenvector hU0.le
    hz.1 i
  rw [h1]
  set t : ℝ := vecDot (D.e i) (intVec z - D.x₀) / r with ht
  have h5 : |t| ≤ (D.F.U ^ Exterior.tau * (D.timeLength * √(D.eig i)) + 2 * ρ) / r := by
    rw [ht, abs_div, abs_of_pos hr0]
    gcongr
  have h6 : |(round t : ℝ)| ≤ (classBound D ρ i : ℝ) := by
    have h7 := abs_sub_round t
    have h8 := abs_sub_abs_le_abs_sub (round t : ℝ) t
    rw [abs_sub_comm] at h8
    have h9 := Nat.le_ceil ((D.F.U ^ Exterior.tau * (D.timeLength * √(D.eig i)) + 2 * ρ) / r)
    unfold classBound
    push_cast
    linarith only [h5, h7, h8, h9]
  have h10 : |round t| ≤ (classBound D ρ i : ℤ) := by exact_mod_cast h6
  exact Finset.mem_Icc.2 (abs_le.1 h10)

/-- The number of values of one transverse coordinate of the classes. -/
theorem card_class_factor_le {ρ : ℕ} (hL : IsLargeSlab D ρ) {i : Fin 4} (hi : i ≠ 0) :
    ((Finset.Icc (-(classBound D ρ i : ℤ)) (classBound D ρ i)).card : ℝ) ≤
      4 * D.F.U ^ Exterior.tau * (D.timeLength * √(D.eig i)) / D.F.U ^ (9 / 20 : ℝ) := by
  have hU0 : 0 < D.F.U := zero_lt_one.trans_le hL.one_le
  set r : ℝ := D.F.U ^ (9 / 20 : ℝ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hU0 _
  set w : ℝ := D.timeLength * √(D.eig i) with hw
  have hwr : 8 * r ≤ w := hL.wide i hi
  set T : ℝ := D.F.U ^ Exterior.tau with hT
  have hT4 : 4 ≤ T := hL.tau
  have hcard : ((Finset.Icc (-(classBound D ρ i : ℤ)) (classBound D ρ i)).card : ℝ) =
      2 * (classBound D ρ i : ℝ) + 1 := by
    have h1 : (Finset.Icc (-(classBound D ρ i : ℤ)) (classBound D ρ i)).card =
        2 * classBound D ρ i + 1 := by
      rw [Int.card_Icc]; omega
    rw [h1]; push_cast; ring
  have hρ : (0 : ℝ) ≤ ρ := Nat.cast_nonneg ρ
  have hX0 : 0 ≤ (T * w + 2 * ρ) / r := by
    have : 0 ≤ w := le_trans (by positivity) hwr
    have : 0 ≤ T := by linarith
    positivity
  have h1 : (classBound D ρ i : ℝ) ≤ (T * w + 2 * ρ) / r + 2 := by
    unfold classBound
    push_cast
    have := Nat.ceil_lt_add_one hX0
    change (⌈(T * w + 2 * ρ) / r⌉₊ : ℝ) + 1 ≤ _
    linarith only [this]
  have h2 : (2 * ρ + 3 : ℝ) ≤ r := hL.radius
  have h3 : 2 * ((T * w + 2 * ρ) / r + 2) + 1 ≤ 4 * T * w / r := by
    rw [le_div_iff₀ hr0]
    have h4 : 2 * ((T * w + 2 * ρ) / r + 2) + 1 = (2 * (T * w + 2 * ρ) + 5 * r) / r := by
      field_simp; ring
    rw [h4, div_mul_cancel₀ _ hr0.ne']
    have h5 : 8 * w ≤ 2 * T * w :=
      mul_le_mul_of_nonneg_right (by linarith) (le_trans (by positivity) hwr)
    linarith only [h2, hwr, h5]
  rw [hcard]
  linarith only [h1, h3]

theorem card_classIdx_le_prod {ρ : ℕ} (hL : IsLargeSlab D ρ) :
    ((classIdx D ρ).card : ℝ) ≤ 64 * (D.F.U ^ Exterior.tau) ^ 3 *
      (∏ i : Fin 3, D.timeLength * √(D.eig i.succ)) / (D.F.U ^ (9 / 20 : ℝ)) ^ 3 := by
  set f : Fin 3 → ℝ := fun i =>
    4 * D.F.U ^ Exterior.tau * (D.timeLength * √(D.eig i.succ)) / D.F.U ^ (9 / 20 : ℝ) with hf
  have h1 : ((classIdx D ρ).card : ℝ) ≤ ∏ i, f i := by
    rw [classIdx, Fintype.card_piFinset, Fin.prod_univ_succ, ite_eq_left rfl,
      Finset.card_singleton, one_mul, Nat.cast_prod]
    refine Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => ?_
    rw [ite_eq_right (Fin.succ_ne_zero i)]
    exact card_class_factor_le hL (Fin.succ_ne_zero i)
  refine h1.trans_eq ?_
  rw [hf]
  simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  ring

theorem card_classIdx_le {ρ : ℕ} (hL : IsLargeSlab D ρ) :
    ((classIdx D ρ).card : ℝ) ≤ D.F.U ^ 3 := by
  have hU1 := hL.one_le
  have hU0 : 0 < D.F.U := zero_lt_one.trans_le hU1
  have h1 : ∀ i : Fin 3,
      ((Finset.Icc (-(classBound D ρ i.succ : ℤ)) (classBound D ρ i.succ)).card : ℝ) ≤
        D.F.U := by
    intro i
    refine (card_class_factor_le hL (Fin.succ_ne_zero i)).trans ?_
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hU0 _)]
    have h2 := hL.narrow i.succ (Fin.succ_ne_zero i)
    have h3 : 8 ≤ D.F.U ^ (1 / 10 : ℝ) := by linarith [hL.tenth]
    have h4 : D.F.U ^ Exterior.tau * D.F.U ^ (51 / 100 : ℝ) * D.F.U ^ (1 / 10 : ℝ) ≤
        D.F.U * D.F.U ^ (9 / 20 : ℝ) := by
      nth_rw 4 [← Real.rpow_one D.F.U]
      rw [← Real.rpow_add hU0, ← Real.rpow_add hU0, ← Real.rpow_add hU0]
      refine Real.rpow_le_rpow_of_exponent_le hU1 ?_
      norm_num [Exterior.tau, Exterior.alp]
    have hT0 := Real.rpow_nonneg hU0.le Exterior.tau
    refine (mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num) hT0)).trans ?_
    refine le_trans ?_ h4
    have h5 := mul_le_mul_of_nonneg_left h3
      (mul_nonneg hT0 (Real.rpow_nonneg hU0.le (51 / 100)))
    linear_combination h5
  have h2 : ((classIdx D ρ).card : ℝ) ≤ ∏ _i : Fin 3, D.F.U := by
    rw [classIdx, Fintype.card_piFinset, Fin.prod_univ_succ, ite_eq_left rfl,
      Finset.card_singleton, one_mul, Nat.cast_prod]
    refine Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => ?_
    rw [ite_eq_right (Fin.succ_ne_zero i)]
    exact h1 i
  refine h2.trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end HDHC.ExtF

end
