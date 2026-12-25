module

public import HDHC.Proofs.Exterior.SlabEnergy.Local
import HDHC.Proofs.Exterior.SlabEnergy.Concentration
import HDHC.Proofs.Walk.LossMoments.Weights

/-!
# The local energies of the slabs are tame

For Proposition E41: in a large level the energies of the cells of the slabs of one phase, divided
by `V_t`, are `U^(-1/40)`-tame.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace HDHC.ExtF

variable {n : ℕ} {S : Type} [MeasurableSpace S] {D : ThinData n S}

theorem rpow_le_vol {ρ : ℕ} (hL : IsLargeSlab D ρ) :
    D.F.U * (D.F.U ^ (499 / 1000 : ℝ)) ^ 3 ≤ D.vol := by
  have hU0 : 0 < D.F.U := zero_lt_one.trans_le hL.one_le
  have ha := Real.rpow_nonneg hU0.le (499 / 1000 : ℝ)
  have h1 := hL.floor 1 (by decide)
  have h2 := hL.floor 2 (by decide)
  have h3 := hL.floor 3 (by decide)
  rw [vol_eq_prod D hL.posSemidef hL.orthonormal hL.eigenvector, Fin.prod_univ_four]
  refine le_of_eq_of_le (by ring : _ = D.F.U * D.F.U ^ (499 / 1000 : ℝ) *
    D.F.U ^ (499 / 1000 : ℝ) * D.F.U ^ (499 / 1000 : ℝ)) ?_
  exact mul_le_mul (mul_le_mul (mul_le_mul hL.long h1 ha (hU0.le.trans hL.long)) h2 ha
    (mul_nonneg (hU0.le.trans hL.long) (ha.trans h1))) h3 ha
    (mul_nonneg (mul_nonneg (hU0.le.trans hL.long) (ha.trans h1)) (ha.trans h2))

theorem datumBound_sq_le (hU : 0 ≤ D.F.U) (ht : 0 ≤ D.t)
    (htU : D.t ≤ 2 * D.F.U ^ (2 + Exterior.alp)) :
    D.datumBound ^ 2 ≤
      8 * (D.F.U ^ Exterior.tau) ^ 4 * D.F.U ^ (2 + Exterior.alp) := by
  have h1 : D.F.U ^ (2 * Exterior.tau) = (D.F.U ^ Exterior.tau) ^ 2 := by
    rw [← Real.rpow_mul_natCast hU]; congr 1; push_cast; ring
  have h2 : D.datumBound ^ 2 = 4 * (D.F.U ^ Exterior.tau) ^ 4 * D.t := by
    unfold ThinData.datumBound
    rw [h1, mul_pow, mul_pow, Real.sq_sqrt ht]
    ring
  rw [h2]
  have := mul_le_mul_of_nonneg_left htU
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
      (pow_nonneg (Real.rpow_nonneg hU Exterior.tau) 4))
  linear_combination this

/-- The number of classes times the mean of one averaged sum, without the local energy. -/
theorem card_mul_mean_le {ρ : ℕ} (hL : IsLargeSlab D ρ) (ht : 0 ≤ D.t)
    (htU : D.t ≤ 2 * D.F.U ^ (2 + Exterior.alp)) :
    ((classIdx D ρ).card : ℝ) * (D.vol⁻¹ * D.datumBound ^ 2 * (shiftCount D : ℝ)⁻¹) *
        (2 * (D.spacing / 2 + ρ) + 3) ≤
      2048 * D.F.U ^ (7 * Exterior.tau + Exterior.alp - 13 / 20) := by
  have hU1 := hL.one_le
  have hU0 : 0 < D.F.U := zero_lt_one.trans_le hU1
  set T : ℝ := D.F.U ^ Exterior.tau with hT
  set r : ℝ := D.F.U ^ (9 / 20 : ℝ) with hr
  set g : ℝ := D.F.U ^ (9 / 10 : ℝ) with hg
  set b : ℝ := D.spacing with hb
  set E : ℝ := D.F.U ^ (2 + Exterior.alp) with hE
  have hT0 : 0 < T := Real.rpow_pos_of_pos hU0 _
  have hr0 : 0 < r := Real.rpow_pos_of_pos hU0 _
  have hg0 : 0 < g := Real.rpow_pos_of_pos hU0 _
  have hE0 : 0 < E := Real.rpow_pos_of_pos hU0 _
  have hb0 : 0 < b := Real.rpow_pos_of_pos hU0 _
  set w : ℝ := D.timeLength * √(D.eig 0) with hw
  set P : ℝ := ∏ i : Fin 3, D.timeLength * √(D.eig i.succ) with hP
  have hwU : D.F.U ≤ w := hL.long
  have hw0 : 0 < w := hU0.trans_le hwU
  have hP0 : 0 < P := Finset.prod_pos fun i _ =>
    (Real.rpow_pos_of_pos hU0 _).trans_le (hL.floor _ (Fin.succ_ne_zero i))
  have hvol : D.vol = w * P := by
    rw [vol_eq_prod D hL.posSemidef hL.orthonormal hL.eigenvector, Fin.prod_univ_succ]
  have hY : ((classIdx D ρ).card : ℝ) ≤ 64 * T ^ 3 * P / r ^ 3 := card_classIdx_le_prod hL
  have hD := datumBound_sq_le hU0.le ht htU
  have hgs : (shiftCount D : ℝ)⁻¹ ≤ 2 / g := by
    have h := (half_rpow_le_shiftCount hL).1
    rw [← inv_div]
    exact inv_anti₀ (half_pos hg0) h
  have hW : 2 * (b / 2 + ρ) + 3 ≤ 2 * b := by
    have h1 : r ≤ b := Real.rpow_le_rpow_of_exponent_le hU1 (by norm_num)
    have h2 : (2 * ρ + 3 : ℝ) ≤ r := hL.radius
    linarith only [h1, h2]
  have hρ : (0 : ℝ) ≤ ρ := Nat.cast_nonneg ρ
  have h1 : ((classIdx D ρ).card : ℝ) * (D.vol⁻¹ * D.datumBound ^ 2 * (shiftCount D : ℝ)⁻¹) *
        (2 * (b / 2 + ρ) + 3) ≤
      (64 * T ^ 3 * P / r ^ 3) * ((w * P)⁻¹ * (8 * T ^ 4 * E) * (2 / g)) * (2 * b) := by
    rw [hvol]
    refine mul_le_mul (mul_le_mul hY (mul_le_mul (mul_le_mul_of_nonneg_left hD
      (inv_nonneg.2 (mul_pos hw0 hP0).le)) hgs (by positivity) (by positivity))
      (by positivity) (by positivity)) hW (by positivity) (by positivity)
  have h2 : (64 * T ^ 3 * P / r ^ 3) * ((w * P)⁻¹ * (8 * T ^ 4 * E) * (2 / g)) * (2 * b) =
      2048 * (T ^ 7 * E * b) / (r ^ 3 * g * w) := by
    have h3 := hP0.ne'
    have h4 := hw0.ne'
    field_simp
    ring
  have h3 : 2048 * (T ^ 7 * E * b) / (r ^ 3 * g * w) ≤
      2048 * (T ^ 7 * E * b) / (r ^ 3 * g * D.F.U) := by
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact mul_le_mul_of_nonneg_left hwU (by positivity)
  have h4 : 2048 * (T ^ 7 * E * b) / (r ^ 3 * g * D.F.U) =
      2048 * D.F.U ^ (7 * Exterior.tau + Exterior.alp - 13 / 20) := by
    rw [mul_div_assoc]
    congr 1
    have h5 : T ^ 7 * E * b =
        D.F.U ^ (Exterior.tau * 7 + (2 + Exterior.alp) + 3 / 5) := by
      rw [Real.rpow_add hU0, Real.rpow_add hU0, show b = D.F.U ^ (3 / 5 : ℝ) from rfl, hT, hE,
        ← Real.rpow_mul_natCast hU0.le]
      norm_num
    have h6 : r ^ 3 * g * D.F.U = D.F.U ^ (9 / 20 * 3 + 9 / 10 + 1 : ℝ) := by
      rw [Real.rpow_add hU0, Real.rpow_add hU0, Real.rpow_one, hr, hg,
        ← Real.rpow_mul_natCast hU0.le]
      norm_num
    rw [h5, h6, ← Real.rpow_sub hU0]
    congr 1
    ring
  exact h1.trans (h2.le.trans (h3.trans h4.le))

/-- In a large level the mean condition of the classes of one slab. -/
theorem mean_numeric {ρ : ℕ} (hL : IsLargeSlab D ρ) (ht : 0 ≤ D.t)
    (htU : D.t ≤ 2 * D.F.U ^ (2 + Exterior.alp)) {K c : ℝ} (hK : 1 ≤ K)
    (hbig : (2 * K) ^ (|c| + 37) ≤ D.F.U ^ (3 / 20 : ℝ)) :
    ((classIdx D ρ).card : ℝ) * (D.vol⁻¹ * D.datumBound ^ 2 * (shiftCount D : ℝ)⁻¹) *
          (2 * (D.spacing / 2 + ρ) + 3) *
        ((2 * K) ^ c * D.F.U ^ (1 / 100 : ℝ) * D.F.U ^ (9 / 20 + 6 * Exterior.kap)) ≤
      D.F.U ^ (-(1 / 40) : ℝ) / (4 * ((60 ^ 4 : ℕ) : ℝ)) := by
  have hU1 := hL.one_le
  have hU0 : 0 < D.F.U := zero_lt_one.trans_le hU1
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  set N : ℝ := ((60 ^ 4 : ℕ) : ℝ) with hN
  have hN0 : 0 < N := by positivity
  set Kc : ℝ := (2 * K) ^ c with hKc
  have hKc0 : 0 < Kc := Real.rpow_pos_of_pos h2K0 _
  have h1 : 8192 * N * Kc ≤ D.F.U ^ (3 / 20 : ℝ) := by
    refine le_trans ?_ hbig
    have h2 : 8192 * N ≤ (2 * K) ^ (37 : ℕ) := by
      refine le_trans ?_ (pow_le_pow_left₀ zero_le_two h2K 37)
      rw [hN]; norm_num
    have h3 : Kc ≤ (2 * K) ^ |c| :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (le_abs_self c)
    rw [Real.rpow_add h2K0, mul_comm ((2 * K) ^ |c|),
      show ((2 * K) ^ (37 : ℝ)) = (2 * K) ^ (37 : ℕ) by exact_mod_cast Real.rpow_natCast _ 37]
    exact mul_le_mul h2 h3 hKc0.le (pow_nonneg h2K0.le _)
  have h4 : D.F.U ^ (3 / 20 : ℝ) * (D.F.U ^ (7 * Exterior.tau + Exterior.alp - 13 / 20) *
        (D.F.U ^ (1 / 100 : ℝ) * D.F.U ^ (9 / 20 + 6 * Exterior.kap))) ≤
      D.F.U ^ (-(1 / 40) : ℝ) := by
    rw [← Real.rpow_add hU0, ← Real.rpow_add hU0, ← Real.rpow_add hU0]
    refine Real.rpow_le_rpow_of_exponent_le hU1 ?_
    norm_num [Exterior.tau, Exterior.alp, Exterior.kap]
  set X : ℝ := D.F.U ^ (7 * Exterior.tau + Exterior.alp - 13 / 20) with hX
  set Y : ℝ := D.F.U ^ (1 / 100 : ℝ) * D.F.U ^ (9 / 20 + 6 * Exterior.kap) with hY
  have hX0 : 0 ≤ X := Real.rpow_nonneg hU0.le _
  have hY0 : 0 ≤ Y := mul_nonneg (Real.rpow_nonneg hU0.le _) (Real.rpow_nonneg hU0.le _)
  have h5 := card_mul_mean_le hL ht htU
  have h6 : (2048 * X) * (Kc * Y) ≤ D.F.U ^ (-(1 / 40) : ℝ) / (4 * N) := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ h4
    have h7 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hX0 hY0)
    linear_combination h7
  refine le_trans ?_ h6
  rw [mul_assoc Kc, ← hY]
  exact mul_le_mul_of_nonneg_right h5 (mul_nonneg hKc0.le hY0)

/-- In a large level the size of one averaged sum. -/
theorem moment_numeric {ρ : ℕ} (hL : IsLargeSlab D ρ) (ht : 0 ≤ D.t)
    (htU : D.t ≤ 2 * D.F.U ^ (2 + Exterior.alp)) {K c δ : ℝ} (hK : 1 ≤ K) :
    D.vol⁻¹ * D.datumBound ^ 2 *
        ((2 * K) ^ c * D.F.U ^ δ * D.F.U ^ (9 / 20 + 6 * Exterior.kap)) ≤
      8 * (2 * K) ^ |c| * D.F.U ^ δ * D.F.U ^ (-(1 / 25) : ℝ) := by
  have hU1 := hL.one_le
  have hU0 : 0 < D.F.U := zero_lt_one.trans_le hU1
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hvol := rpow_le_vol hL
  set V₀ : ℝ := D.F.U * (D.F.U ^ (499 / 1000 : ℝ)) ^ 3 with hV₀
  have hV0 : 0 < V₀ := mul_pos hU0 (pow_pos (Real.rpow_pos_of_pos hU0 _) 3)
  set T : ℝ := D.F.U ^ Exterior.tau with hT
  set E : ℝ := D.F.U ^ (2 + Exterior.alp) with hE
  set Z : ℝ := D.F.U ^ (9 / 20 + 6 * Exterior.kap) with hZ
  have hZ0 : 0 ≤ Z := Real.rpow_nonneg hU0.le _
  have hD := datumBound_sq_le hU0.le ht htU
  have h1 : T ^ 4 * E * Z ≤ D.F.U ^ (-(1 / 25) : ℝ) * V₀ := by
    have h2 : T ^ 4 * E * Z =
        D.F.U ^ (Exterior.tau * 4 + (2 + Exterior.alp) + (9 / 20 + 6 * Exterior.kap)) := by
      rw [Real.rpow_add hU0, Real.rpow_add hU0 (Exterior.tau * 4), hT, hE, hZ,
        ← Real.rpow_mul_natCast hU0.le]
      norm_num
    have h3 : D.F.U ^ (-(1 / 25) : ℝ) * V₀ =
        D.F.U ^ (-(1 / 25) + (1 + 499 / 1000 * 3) : ℝ) := by
      rw [Real.rpow_add hU0, Real.rpow_add hU0 1, Real.rpow_one, hV₀,
        ← Real.rpow_mul_natCast hU0.le]
      norm_num
    rw [h2, h3]
    refine Real.rpow_le_rpow_of_exponent_le hU1 ?_
    norm_num [Exterior.tau, Exterior.alp, Exterior.kap]
  have h4 : D.vol⁻¹ * D.datumBound ^ 2 * Z ≤ 8 * D.F.U ^ (-(1 / 25) : ℝ) := by
    have h5 : D.vol⁻¹ * D.datumBound ^ 2 ≤ V₀⁻¹ * (8 * T ^ 4 * E) :=
      mul_le_mul (inv_anti₀ hV0 hvol) hD (sq_nonneg _) (inv_nonneg.2 hV0.le)
    refine (mul_le_mul_of_nonneg_right h5 hZ0).trans ?_
    have h6 : V₀⁻¹ * (8 * T ^ 4 * E) * Z = 8 * (T ^ 4 * E * Z) / V₀ := by ring
    rw [h6, div_le_iff₀ hV0, mul_assoc 8]
    exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  have h7 : (2 * K) ^ c ≤ (2 * K) ^ |c| :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (le_abs_self c)
  have h8 : 0 ≤ D.vol⁻¹ * D.datumBound ^ 2 * Z :=
    mul_nonneg (mul_nonneg (inv_nonneg.2 (hV0.le.trans hvol)) (sq_nonneg _)) hZ0
  have h9 := mul_le_mul_of_nonneg_right (mul_le_mul h4 h7 (Real.rpow_nonneg h2K0.le _)
    (mul_nonneg (by norm_num) (Real.rpow_nonneg hU0.le _))) (Real.rpow_nonneg hU0.le δ)
  linear_combination h9

/-- The energies of the cells of the slabs of one phase in a large level. -/
theorem exists_local_term (hloc : LocalEnergy.Stmt) (hscales : ThinScales.Stmt) (q : ThinConst)
    (hq : q.IsValid) (ρ : ℕ) :
    ∃ (A : ℝ) (prof : ℝ → ℝ → ℝ), 0 ≤ A ∧ ∀ (n : ℕ) (S : Type) [MeasurableSpace S]
      [StandardBorelSpace S] (D : ThinData n S), IsThinSetting q D → (2 * D.K) ^ A ≤ D.F.U →
      ∀ lam : ℝ, ∃ Z : Sample 4 S → ℝ≥0∞, Measurable Z ∧
        (∀ᵐ x ∂D.V.law, ENNReal.ofReal D.vol⁻¹ * (⨆ j : ℤ, ∑' z : slabCells D ρ lam j,
          ENNReal.ofReal (cellE (D.env.field x) z.1 (D.volt x))) ≤ Z x) ∧
        ∀ p δ : ℝ, 1 ≤ p → 0 < δ → lqNorm p Z D.V.law ≤
          ENNReal.ofReal ((2 * D.K) ^ prof p δ * D.F.U ^ δ * D.F.U ^ (-(1 / 40) : ℝ)) := by
  obtain ⟨prof₁, Cl, hCl, hl⟩ := hloc q hq
  obtain ⟨AL, hAL, hlarge⟩ := exists_isLargeSlab hscales q hq ρ
  have hcon : ∀ p : ℝ, ∃ C : ℝ, 0 ≤ C ∧ (1 ≤ p → ∀ (Ω : Type) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (J Y : Type) [Fintype J] [Fintype Y]
      (B : J → Y → Ω → ℝ≥0∞), (∀ j y, Measurable (B j y)) → ∀ col : Y → Fin (60 ^ 4),
      (∀ j c, iIndepFun (fun y : {y // col y = c} => B j y) P) →
      ∀ U κ F : ℝ, 1 ≤ U → 1 ≤ κ → 1 ≤ F → (Fintype.card J : ℝ) ≤ κ * U ^ 3 →
      (Fintype.card Y : ℝ) ≤ κ * U ^ 3 →
      (∀ j, ∑ y, ∫⁻ ω, B j y ω ∂P ≤
        ENNReal.ofReal (U ^ (-(1 / 40) : ℝ) / (4 * ((60 ^ 4 : ℕ) : ℝ)))) →
      (∀ j y, lqNorm (p * (200 * 3 + 1 : ℕ)) (B j y) P ≤
        ENNReal.ofReal (F * U ^ (-(1 / 25) : ℝ))) →
      lqNorm p (fun ω => ⨆ j, ∑ y, B j y ω) P ≤
        ENNReal.ofReal (C * κ ^ 2 * F ^ (200 * 3 + 1) * U ^ (-(1 / 40) : ℝ))) := by
    intro p
    by_cases hp : 1 ≤ p
    · obtain ⟨C, hC, h⟩ := lqNorm_sup_sum_tame (60 ^ 4) 3 (by positivity) hp
      exact ⟨C, hC, fun _ => h⟩
    · exact ⟨0, le_rfl, fun h => absurd h hp⟩
  choose C hC0 hC using hcon
  have hpow2 : ∀ p : ℝ, ∃ N : ℕ, C p * 8 ^ 601 < 2 ^ N := fun p =>
    pow_unbounded_of_one_lt _ one_lt_two
  choose NQ hNQ using hpow2
  set c₁ : ℝ := prof₁ 1 (1 / 100) with hc₁
  set A : ℝ := AL + Cl + 10 * (|c₁| + 40) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨A, fun p δ => NQ p + 601 * |prof₁ (p * 601) (δ / 601)|, hA0,
    fun n S _ _ D h hbig lam => ?_⟩
  have h2K : (2 : ℝ) ≤ 2 * D.K := by linarith [h.one_lt]
  have h2K0 : (0 : ℝ) < 2 * D.K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * D.K := by linarith
  have hm := h.level.massLevel
  have hU1 : 1 ≤ D.F.U := hm.level.one_le
  have hU0 : 0 < D.F.U := zero_lt_one.trans_le hU1
  have hbig' : ∀ r : ℝ, r ≤ A → (2 * D.K) ^ r ≤ D.F.U := fun r hr =>
    (Real.rpow_le_rpow_of_exponent_le h2K1 hr).trans hbig
  have hc0 := abs_nonneg c₁
  have hL : IsLargeSlab D ρ := hlarge n S D h (hbig' _ (by linarith only [hA, hCl, hc0]))
  obtain ⟨J, hJm, hJloc, hJs, hJbox, hJae⟩ := hl n S D h (hbig' _ (by linarith only [hA, hAL, hc0]))
  have : IsProbabilityMeasure D.V.law := hm.cellEnv.isProbabilityMeasure
  have hstat : ∀ a, MeasurePreserving (shiftSample a) D.V.law D.V.law := fun a =>
    ⟨WalkW7.measurable_shiftSample a, hm.cellEnv.stationary a⟩
  have ht : 0 ≤ D.t := (Real.rpow_nonneg hU0.le _).trans h.le_time
  have hmeas : ∀ (j : ℤ) (m : Fin 4 → ℤ), Measurable (slabTerm D J ρ lam j m) := fun j m =>
    (measurable_shiftSum D hJm _ _).const_mul _
  refine ⟨fun x => ⨆ j : slabIdx D ρ lam, ∑ m : classIdx D ρ, slabTerm D J ρ lam j.1 m.1 x,
    Measurable.iSup fun j => Finset.measurable_sum _ fun m _ => hmeas _ _, ?_,
    fun p δ hp hδ => ?_⟩
  · filter_upwards [hJae D.x₀] with x hx
    exact localTerm_le hL hx lam
  set δ' : ℝ := δ / 601 with hδ'
  have hδ'0 : 0 < δ' := by positivity
  set c' : ℝ := prof₁ (p * 601) δ' with hc'
  set F : ℝ := 8 * (2 * D.K) ^ |c'| * D.F.U ^ δ' with hF
  have hKc : 1 ≤ (2 * D.K) ^ |c'| := Real.one_le_rpow h2K1 (abs_nonneg _)
  have hUd : 1 ≤ D.F.U ^ δ' := Real.one_le_rpow hU1 hδ'0.le
  have hF1 : 1 ≤ F := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hKc) hUd
  have hsmall : (2 * D.K) ^ (|c₁| + 37) ≤ D.F.U ^ (3 / 20 : ℝ) := by
    have h1 : |c₁| + 37 ≤ A * (3 / 20) := by
      have : 10 * (|c₁| + 40) ≤ A := by linarith only [hA, hAL, hCl]
      linarith only [this, hc0]
    refine (Real.rpow_le_rpow_of_exponent_le h2K1 h1).trans ?_
    rw [Real.rpow_mul h2K0.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg h2K0.le _) hbig (by norm_num)
  have h601 : (1 : ℝ) ≤ p * 601 := by linarith only [hp]
  refine (hC p hp (Sample 4 S) D.V.law (slabIdx D ρ lam) (classIdx D ρ)
    (fun j m => slabTerm D J ρ lam j.1 m.1) (fun j m => hmeas _ _) (classColour ρ)
    (fun j c => iIndepFun_slabTerm hL hJm hJloc hm.cellEnv.rangeDependent lam j.1 c)
    D.F.U 1 F hU1 le_rfl hF1 ?_ ?_ (fun j => ?_) (fun j m => ?_)).trans ?_
  · rw [Fintype.card_coe, one_mul]
    exact card_slabIdx_le hL lam
  · rw [Fintype.card_coe, one_mul]
    exact card_classIdx_le hL
  · refine (sum_lintegral_slabTerm_le hL hJm hJs hstat
      (fun y => hJbox y 1 (1 / 100) le_rfl (by norm_num)) lam j.1).trans ?_
    have hg : 0 < (shiftCount D : ℝ) := by
      exact_mod_cast (half_rpow_le_shiftCount hL).2
    have hW : 0 ≤ 2 * (D.spacing / 2 + ρ) + 3 := by
      have := one_le_spacing hL
      have : (0 : ℝ) ≤ ρ := Nat.cast_nonneg ρ
      positivity
    have hV : 0 ≤ D.vol⁻¹ := inv_nonneg.2
      ((mul_nonneg hU0.le (pow_nonneg (Real.rpow_nonneg hU0.le _) 3)).trans (rpow_le_vol hL))
    have hc : slabCoeff D =
        ENNReal.ofReal (D.vol⁻¹ * D.datumBound ^ 2 * (shiftCount D : ℝ)⁻¹) := by
      rw [slabCoeff, ENNReal.ofReal_mul (mul_nonneg hV (sq_nonneg _)), ENNReal.ofReal_mul hV,
        ENNReal.ofReal_inv_of_pos hg, ENNReal.ofReal_natCast]
    have h0 : 0 ≤ D.vol⁻¹ * D.datumBound ^ 2 * (shiftCount D : ℝ)⁻¹ :=
      mul_nonneg (mul_nonneg hV (sq_nonneg _)) (inv_nonneg.2 hg.le)
    have hK0 : 0 ≤ (2 * D.K) ^ c₁ * D.F.U ^ (1 / 100 : ℝ) :=
      mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hU0.le _)
    rw [hc, lossFactor, ← hc₁, ← ENNReal.ofReal_mul hK0, ← ENNReal.ofReal_mul hW,
      ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_natCast (classIdx D ρ).card,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    refine le_of_eq_of_le ?_ (mean_numeric hL ht h.time_le h.one_lt.le hsmall)
    ring
  · have h601' : p * ((200 * 3 + 1 : ℕ) : ℝ) = p * 601 := by norm_num
    rw [h601']
    refine (lqNorm_slabTerm_le hL hJm hJs hstat h601
      (fun y => hJbox y (p * 601) δ' h601 hδ'0) lam j.1 m.1).trans ?_
    have hV : 0 ≤ D.vol⁻¹ := inv_nonneg.2
      ((mul_nonneg hU0.le (pow_nonneg (Real.rpow_nonneg hU0.le _) 3)).trans (rpow_le_vol hL))
    have hK0 : 0 ≤ (2 * D.K) ^ c' * D.F.U ^ δ' :=
      mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hU0.le _)
    rw [lossFactor, ← hc', ← ENNReal.ofReal_mul hK0, ← ENNReal.ofReal_mul hV,
      ← ENNReal.ofReal_mul (mul_nonneg hV (sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (moment_numeric hL ht h.time_le h.one_lt.le)
  · refine ENNReal.ofReal_le_ofReal ?_
    rw [one_pow, mul_one]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hU0.le _)
    have h1 : F ^ (200 * 3 + 1) =
        8 ^ 601 * (2 * D.K) ^ (601 * |c'|) * D.F.U ^ δ := by
      have h2 : ((2 * D.K) ^ |c'|) ^ 601 = (2 * D.K) ^ (601 * |c'|) := by
        rw [← Real.rpow_mul_natCast h2K0.le]; congr 1; push_cast; ring
      have h3 : (D.F.U ^ δ') ^ 601 = D.F.U ^ δ := by
        rw [← Real.rpow_mul_natCast hU0.le]; congr 1; rw [hδ']; push_cast; ring
      rw [show (200 * 3 + 1 : ℕ) = 601 from rfl, hF, mul_pow, mul_pow, h2, h3]
    have h4 : C p * 8 ^ 601 ≤ (2 * D.K) ^ (NQ p : ℝ) := by
      rw [Real.rpow_natCast]
      exact (hNQ p).le.trans (pow_le_pow_left₀ zero_le_two h2K _)
    rw [h1, Real.rpow_add h2K0, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4
      (Real.rpow_nonneg h2K0.le _)) (Real.rpow_nonneg hU0.le _)

end HDHC.ExtF

end
