module

public import HDHC.Proofs.Exterior.NearRadius
public import HDHC.Statements.Exterior.ThinScales
import HDHC.Proofs.Exterior.FrameBoxCount

/-!
# The number of cells of a slab

The cells of an enlargement of the near set whose coordinate along `v` lies in a window of width
`b̂` are at most `V_t U^(-39/100)`. This is the first paragraph of the proof of Proposition E41.
-/

@[expose] public section

open MeasureTheory Matrix

namespace HDHC.ExtF

variable {n : ℕ} {S : Type} [MeasurableSpace S] (D : ThinData n S)

/-- The cells of the slab `j` of phase `lam` in `N_ρ` of the near set. -/
def slabCells (ρ : ℕ) (lam : ℝ) (j : ℤ) : Set (Fin 4 → ℤ) :=
  {z | z ∈ latticeNbhd ρ D.nearCells ∧ lam + j * D.spacing - ρ ≤ D.coord z ∧
    D.coord z ≤ lam + (j + 1) * D.spacing + ρ}

/-- Cells at distance at most `ρ` have coordinates at distance at most `2ρ`. -/
theorem abs_frame_sub_le_of_near {e : Fin 4 → Vec 4}
    (ho : ∀ i j, vecDot (e i) (e j) = if i = j then 1 else 0) {ρ : ℕ} {z z' : Fin 4 → ℤ}
    (h : ∀ i, |z i - z' i| ≤ ρ) (i : Fin 4) : |vecDot (e i) (intVec z - intVec z')| ≤ 2 * ρ := by
  have hee : vecNormSq (e i) = 1 := by
    rw [vecNormSq, ho i i, ite_eq_left rfl]
  have hv : vecNormSq (intVec z - intVec z') ≤ (2 * ρ) ^ 2 := by
    have h1 : ∀ k : Fin 4, ((z k : ℝ) - z' k) ^ 2 ≤ (ρ : ℝ) ^ 2 := by
      intro k
      have h2 : |(z k : ℝ) - z' k| ≤ ρ := by exact_mod_cast h k
      exact sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
    calc vecNormSq (intVec z - intVec z') = ∑ k, ((z k : ℝ) - z' k) ^ 2 := by
          simp [vecNormSq, vecDot, intVec, sq]
      _ ≤ ∑ _k : Fin 4, (ρ : ℝ) ^ 2 := Finset.sum_le_sum fun k _ => h1 k
      _ = (2 * ρ) ^ 2 := by simp; ring
  refine abs_le_of_sq_le_sq ((vecDot_sq_le _ _).trans ?_) (by positivity)
  rwa [hee, one_mul]

/-- The coordinates of the cells of `N_ρ` of the near set. -/
theorem abs_frame_le_of_mem_nbhd (hM : D.F.M.PosSemidef)
    (ho : ∀ i j, vecDot (D.e i) (D.e j) = if i = j then 1 else 0)
    (he : ∀ i, D.F.M *ᵥ D.e i = D.eig i • D.e i) (hU : 0 ≤ D.F.U) {ρ : ℕ} {z : Fin 4 → ℤ}
    (hz : z ∈ latticeNbhd ρ D.nearCells) (i : Fin 4) :
    |vecDot (D.e i) (intVec z - D.x₀)| ≤
      D.F.U ^ Exterior.tau * (D.timeLength * √(D.eig i)) + 2 * ρ := by
  obtain ⟨z', hz', hzz⟩ := hz
  have h1 := ExtE.abs_frame_le_of_mem_region D hM ho he (Real.rpow_nonneg hU _) hz' i
  have h2 := abs_frame_sub_le_of_near ho hzz i
  have h3 : vecDot (D.e i) (intVec z - D.x₀) =
      vecDot (D.e i) (intVec z' - D.x₀) + vecDot (D.e i) (intVec z - intVec z') := by
    simp only [vecDot, ← Finset.sum_add_distrib, Pi.sub_apply]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h3]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- The half widths of the box that holds a slab. -/
noncomputable def slabWidth (ρ : ℕ) (i : Fin 4) : ℝ :=
  if i = 0 then D.spacing / 2 + ρ
  else D.F.U ^ Exterior.tau * (D.timeLength * √(D.eig i)) + 2 * ρ

/-- The center of the box that holds the slab `j`. -/
noncomputable def slabCenter (lam : ℝ) (j : ℤ) : Vec 4 :=
  D.x₀ + (lam + (j + 1 / 2) * D.spacing) • D.e 0

theorem slabCells_subset_frameBox (hM : D.F.M.PosSemidef)
    (ho : ∀ i j, vecDot (D.e i) (D.e j) = if i = j then 1 else 0)
    (he : ∀ i, D.F.M *ᵥ D.e i = D.eig i • D.e i) (hU : 0 ≤ D.F.U) (ρ : ℕ) (lam : ℝ) (j : ℤ) :
    slabCells D ρ lam j ⊆
      {z | ∀ i, |vecDot (D.e i) (intVec z - slabCenter D lam j)| ≤ slabWidth D ρ i} := by
  intro z hz i
  have h1 : vecDot (D.e i) (intVec z - slabCenter D lam j) =
      vecDot (D.e i) (intVec z - D.x₀) -
        (lam + (j + 1 / 2) * D.spacing) * vecDot (D.e i) (D.e 0) := by
    simp only [slabCenter, vecDot, Finset.mul_sum, ← Finset.sum_sub_distrib, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h1, ho i 0, slabWidth]
  split_ifs with hi
  · subst hi
    have h2 := hz.2.1
    have h3 := hz.2.2
    unfold ThinData.coord at h2 h3
    rw [mul_one, abs_le]
    exact ⟨by linarith, by linarith⟩
  · rw [mul_zero, sub_zero]
    exact abs_frame_le_of_mem_nbhd D hM ho he hU hz.1 i

theorem slabWidth_nonneg (hb : 0 ≤ D.spacing) (hU : 0 ≤ D.F.U) (ρ : ℕ) (i : Fin 4) :
    0 ≤ slabWidth D ρ i := by
  have htl : 0 ≤ D.timeLength := Real.sqrt_nonneg _
  have hU' := Real.rpow_nonneg hU Exterior.tau
  unfold slabWidth
  split_ifs <;> positivity

theorem finite_slabCells (hM : D.F.M.PosSemidef)
    (ho : ∀ i j, vecDot (D.e i) (D.e j) = if i = j then 1 else 0)
    (he : ∀ i, D.F.M *ᵥ D.e i = D.eig i • D.e i) (hU : 0 ≤ D.F.U) (ρ : ℕ) (lam : ℝ) (j : ℤ) :
    (slabCells D ρ lam j).Finite :=
  (finite_frameBox ho (slabCenter D lam j) (slabWidth D ρ)).subset
    (slabCells_subset_frameBox D hM ho he hU ρ lam j)

/-- `V_t` is the product of the widths `n_t √λ_i`. -/
theorem vol_eq_prod (hM : D.F.M.PosSemidef)
    (ho : ∀ i j, vecDot (D.e i) (D.e j) = if i = j then 1 else 0)
    (he : ∀ i, D.F.M *ᵥ D.e i = D.eig i • D.e i) :
    D.vol = ∏ i, D.timeLength * √(D.eig i) := by
  have heig : ∀ i, 0 ≤ D.eig i := by
    intro i
    have h1 := hM.dotProduct_mulVec_nonneg (D.e i)
    rwa [star_trivial, he i, dotProduct_smul, ← vecDot_eq_dotProduct, ho i i, ite_eq_left rfl,
      smul_eq_mul, mul_one] at h1
  set Q : Mat 4 := Matrix.of fun a i => D.e i a with hQ
  have hQQ : Qᵀ * Q = 1 := by
    ext i j
    rw [Matrix.one_apply, ← ho i j]
    rfl
  have hMQ : D.F.M * Q = Q * diagonal D.eig := by
    ext a i
    rw [mul_diagonal]
    have h := congrFun (he i) a
    rw [Pi.smul_apply, smul_eq_mul, mul_comm] at h
    exact h
  have hQ0 : Q.det ≠ 0 := by
    intro h0
    have h := congrArg Matrix.det hQQ
    rw [det_mul, det_transpose, h0, det_one, mul_zero] at h
    exact zero_ne_one h
  have hdetM : D.F.M.det = ∏ i, D.eig i := by
    have h := congrArg Matrix.det hMQ
    rw [det_mul, det_mul, det_diagonal, mul_comm] at h
    exact mul_left_cancel₀ hQ0 h
  have hdetA : D.F.A.det = √(∏ i, D.eig i) := by
    have h1 : D.F.A * D.F.A = D.F.M := psdSqrt_mul_self hM
    have h2 : D.F.A.det ^ 2 = ∏ i, D.eig i := by
      rw [sq, ← det_mul, h1, hdetM]
    rw [← h2]
    have h3 : 0 ≤ D.F.A.det := (psdSqrt_posSemidef D.F.M).det_nonneg
    exact (Real.sqrt_sq h3).symm
  unfold ThinData.vol
  rw [det_smul, Fintype.card_fin, hdetA, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Real.sqrt_eq_rpow,
    ← Real.finsetProd_rpow _ _ fun i _ => heig i]
  simp only [Real.sqrt_eq_rpow]

/-- The number of cells of a slab, before the sizes of the widths are used. -/
theorem card_slab_le_prod (hM : D.F.M.PosSemidef)
    (ho : ∀ i j, vecDot (D.e i) (D.e j) = if i = j then 1 else 0)
    (he : ∀ i, D.F.M *ᵥ D.e i = D.eig i • D.e i) (hU : 0 ≤ D.F.U) (hb : 0 ≤ D.spacing)
    (ρ : ℕ) (lam : ℝ) (j : ℤ) (s : Finset (Fin 4 → ℤ)) (hs : ∀ z ∈ s, z ∈ slabCells D ρ lam j) :
    (s.card : ℝ) ≤ ∏ i, 2 * (slabWidth D ρ i + 1) :=
  card_frameBox_le ho (slabCenter D lam j) (slabWidth_nonneg D hb hU ρ)
    fun z hz => slabCells_subset_frameBox D hM ho he hU ρ lam j (hs z hz)

/-- A slab has at most `V_t U^(-39/100)` cells. -/
theorem card_slab_le (hscales : ThinScales.Stmt) (q : ThinConst) (hq : q.IsValid) (ρ : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S]
      (D : ThinData n S), IsThinSetting q D → (2 * D.K) ^ A ≤ D.F.U →
      D.F.M.PosSemidef → ∀ (lam : ℝ) (j : ℤ) (s : Finset (Fin 4 → ℤ)),
      (∀ z ∈ s, z ∈ slabCells D ρ lam j) → (s.card : ℝ) ≤ D.vol * D.F.U ^ (-(39 / 100) : ℝ) := by
  obtain ⟨C, hC, hsc⟩ := hscales q hq
  set c : ℕ := (2 * ρ + 3) * (4 * ρ + 4) ^ 3 with hc
  refine ⟨200 * c + 2 * C, by positivity, fun n S _ _ D h hlarge hM lam j s hs => ?_⟩
  have h2K : (2 : ℝ) < 2 * D.K := by linarith [h.one_lt]
  have h2K1 : (1 : ℝ) ≤ 2 * D.K := by linarith
  have h2K0 : (0 : ℝ) < 2 * D.K := by linarith
  have hU1 : 1 ≤ D.F.U :=
    (Real.one_le_rpow h2K1 (by positivity : (0 : ℝ) ≤ 200 * c + 2 * C)).trans hlarge
  have hU0 : 0 < D.F.U := zero_lt_one.trans_le hU1
  obtain ⟨-, hvol, -, -, -, h0, hi, -⟩ := hsc n S D h
  -- the widths
  set w : Fin 4 → ℝ := fun i => D.timeLength * √(D.eig i) with hw
  have hw1 : ∀ i, i ≠ 0 → 1 ≤ w i := by
    intro i hi0
    refine le_trans ?_ (hi i hi0).1
    have hC2 : (2 * D.K) ^ C ≤ √D.F.U := by
      have h1 : (2 * D.K) ^ (2 * C) ≤ D.F.U :=
        (Real.rpow_le_rpow_of_exponent_le h2K1
          (by have : (0 : ℝ) ≤ 200 * c := by positivity
              linarith)).trans hlarge
      refine Real.le_sqrt_of_sq_le ?_
      rwa [sq, ← Real.rpow_add h2K0, ← two_mul]
    rw [inv_mul_eq_div, one_le_div (Real.rpow_pos_of_pos h2K0 _)]
    exact hC2
  have hb1 : 1 ≤ D.spacing := Real.one_le_rpow hU1 (by norm_num)
  have htau : (0 : ℝ) ≤ Exterior.tau := by norm_num [Exterior.tau, Exterior.alp]
  have hUt : 1 ≤ D.F.U ^ Exterior.tau := Real.one_le_rpow hU1 htau
  have h00 : 2 * (slabWidth D ρ 0 + 1) ≤ (2 * ρ + 3) * D.spacing := by
    have h1 : (0 : ℝ) ≤ ρ := Nat.cast_nonneg ρ
    rw [slabWidth, ite_eq_left rfl]
    nlinarith
  have hii : ∀ i, i ≠ 0 →
      2 * (slabWidth D ρ i + 1) ≤ (4 * ρ + 4) * (D.F.U ^ Exterior.tau * w i) := by
    intro i hi0
    have h1 : (0 : ℝ) ≤ ρ := Nat.cast_nonneg ρ
    have h2 : 1 ≤ D.F.U ^ Exterior.tau * w i := one_le_mul_of_one_le_of_one_le hUt (hw1 i hi0)
    rw [slabWidth, ite_eq_right hi0]
    simp only [hw] at h2 ⊢
    nlinarith
  have hcard := card_slab_le_prod D hM h.orthonormal h.eigenvector hU0.le
    (zero_le_one.trans hb1) ρ lam j s hs
  have hnonneg : ∀ i, 0 ≤ 2 * (slabWidth D ρ i + 1) := fun i => by
    have := slabWidth_nonneg D (zero_le_one.trans hb1) hU0.le ρ i
    linarith
  have hprod : D.vol = w 0 * (w 1 * w 2 * w 3) := by
    rw [vol_eq_prod D hM h.orthonormal h.eigenvector, Fin.prod_univ_four]
    simp only [hw]
    ring
  have hP : 0 ≤ w 1 * w 2 * w 3 :=
    mul_nonneg (mul_nonneg (zero_le_one.trans (hw1 1 (by decide)))
      (zero_le_one.trans (hw1 2 (by decide)))) (zero_le_one.trans (hw1 3 (by decide)))
  have hle : (s.card : ℝ) ≤ c * D.spacing * D.F.U ^ (3 * Exterior.tau) * (w 1 * w 2 * w 3) := by
    refine hcard.trans ?_
    rw [Fin.prod_univ_four]
    have h3 : D.F.U ^ (3 * Exterior.tau) = (D.F.U ^ Exterior.tau) ^ 3 := by
      rw [← Real.rpow_natCast (D.F.U ^ Exterior.tau), ← Real.rpow_mul hU0.le, mul_comm,
        Nat.cast_ofNat]
    refine (mul_le_mul (mul_le_mul (mul_le_mul h00 (hii 1 (by decide)) (hnonneg 1)
      ((hnonneg 0).trans h00)) (hii 2 (by decide)) (hnonneg 2) ?_)
      (hii 3 (by decide)) (hnonneg 3) ?_).trans_eq ?_
    · exact mul_nonneg ((hnonneg 0).trans h00) ((hnonneg 1).trans (hii 1 (by decide)))
    · exact mul_nonneg (mul_nonneg ((hnonneg 0).trans h00)
        ((hnonneg 1).trans (hii 1 (by decide)))) ((hnonneg 2).trans (hii 2 (by decide)))
    · rw [h3, hc]
      push_cast
      ring
  -- the powers of `U`
  have hcU : (c : ℝ) ≤ D.F.U ^ (1 / 200 : ℝ) := by
    have h1 : (c : ℝ) ≤ (2 * D.K) ^ (c : ℝ) := by
      rw [Real.rpow_natCast]
      refine le_trans ?_ (pow_le_pow_left₀ zero_le_two h2K.le c)
      exact_mod_cast c.lt_two_pow_self.le
    have h2 : (2 * D.K) ^ (200 * c : ℝ) ≤ D.F.U :=
      (Real.rpow_le_rpow_of_exponent_le h2K1 (by linarith)).trans hlarge
    refine h1.trans ?_
    have h3 := Real.rpow_le_rpow (Real.rpow_nonneg h2K0.le _) h2
      (by norm_num : (0 : ℝ) ≤ 1 / 200)
    rwa [← Real.rpow_mul h2K0.le, show (200 * c : ℝ) * (1 / 200) = c by ring] at h3
  have hbw : D.spacing ≤ w 0 * D.F.U ^ (-(2 / 5) - (Exterior.alp - Exterior.the) / 2) := by
    have h1 := mul_le_mul_of_nonneg_right h0
      (Real.rpow_nonneg hU0.le (-(2 / 5) - (Exterior.alp - Exterior.the) / 2))
    refine le_of_eq_of_le ?_ h1
    rw [ThinData.spacing, ← Real.rpow_add hU0]
    congr 1; ring
  calc (s.card : ℝ)
      ≤ c * D.spacing * D.F.U ^ (3 * Exterior.tau) * (w 1 * w 2 * w 3) := hle
    _ ≤ D.F.U ^ (1 / 200 : ℝ) * (w 0 * D.F.U ^ (-(2 / 5) - (Exterior.alp - Exterior.the) / 2)) *
          D.F.U ^ (3 * Exterior.tau) * (w 1 * w 2 * w 3) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
          (Real.rpow_nonneg hU0.le _)) hP
        exact mul_le_mul hcU hbw (zero_le_one.trans hb1) (Real.rpow_nonneg hU0.le _)
    _ = D.vol * D.F.U ^ ((1 / 200 : ℝ) + (-(2 / 5) - (Exterior.alp - Exterior.the) / 2) +
          3 * Exterior.tau) := by
        rw [hprod, Real.rpow_add hU0, Real.rpow_add hU0]; ring
    _ ≤ D.vol * D.F.U ^ (-(39 / 100) : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hU1 ?_) hvol.le
        norm_num [Exterior.tau, Exterior.alp, Exterior.the]

end HDHC.ExtF
