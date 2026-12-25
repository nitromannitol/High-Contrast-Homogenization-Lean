module

public import HDHC.Proofs.Exterior.PlatePrice.Patches
public import HDHC.Proofs.Exterior.TrialParts

/-!
# The sizes in the price of the plates

The patch integrals of the load of the box sum to `U^{9/20+6κ}`, and the error of the grid over the
cells of the box is smaller than this. For large `U` the patches are small against the box.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.ExtE

variable {n : ℕ} {S : Type} [MeasurableSpace S] {D : ThinData n S} {q : ThinConst}

/-- The sum of the patch integrals of the load of the box at the level `Z = U^{9/10-5κ}`. -/
theorem sum_patchIntegral_le_of_level (h : ℕ) : ∃ Cp : ℝ, 0 ≤ Cp ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] (D : ThinData n S) (G : Level 4 n S) (y : Vec 4)
      (L : Mat 4) (C : ℝ), 1 ≤ D.F.U → 0 < 2 * D.K →
      (∀ i j, vecDot (D.e i) (D.e j) = if i = j then 1 else 0) → L.PosDef → G.M.PosSemidef →
      0 < G.U → G.U = D.F.U ^ (9 / 10 - 5 * Exterior.kap) →
      vecNormSq (G.A *ᵥ D.e 0) ≤ (2 * D.K) ^ C * G.U →
      (∀ i, i ≠ 0 → vecNormSq (G.A *ᵥ D.e i) ≤ (2 * D.K) ^ C * D.F.U ^ Exterior.kap) →
      (∀ i j, |vecDot (D.e i) (L *ᵥ Pi.single j 1)| ≤ rad D i) → ∀ Kp : Finset (Fin 4 → ℤ),
      ∑ k ∈ Kp, patchIntegral G.form L h (boxLoad D.e (rad D) y G.Km) k ≤
        ENNReal.ofReal
          (Cp * (4 * (2 * D.K) ^ C * D.F.U ^ (6 * Exterior.kap + 9 / 20))) := by
  obtain ⟨Cp, hCp, hpatch⟩ := sum_patchIntegral_boxLoad_le h
  refine ⟨Cp, hCp, ?_⟩
  intro n S _ D G y L C hU h0 he hL hM hGU0 hGU ha0 hai hL1 Kp
  set U := D.F.U with hUdef
  have hU0 : 0 < U := zero_lt_one.trans_le hU
  have hkap : 0 < Exterior.kap := by norm_num [Exterior.kap]
  have hR0 : ∀ i, 0 < rad D i := fun i => zero_lt_one.trans_le (one_le_rad hU i)
  set a : Fin 4 → ℝ := fun i => (2 * D.K) ^ C * (if i = 0 then G.U else U ^ Exterior.kap)
    with hadef
  have ha : ∀ i, vecNormSq (G.A *ᵥ D.e i) ≤ a i := fun i => by
    simp only [hadef]
    split_ifs with hi
    · exact hi ▸ ha0
    · exact hai i hi
  refine (hpatch n S G D.e (rad D) y L a he hR0 hL1 hL hM hGU0 ha Kp).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hpw : ∀ s t : ℝ, U ^ s * U ^ t = U ^ (s + t) := fun s t => (Real.rpow_add hU0 s t).symm
  have hprod : ∏ i, rad D i = U ^ (9 / 4 : ℝ) := by
    rw [Fin.prod_univ_four]
    simp only [rad, ← hUdef, Fin.reduceEq, ↓reduceIte]
    rw [hpw, hpw, hpw]
    norm_num
  have hsq : ∀ i, rad D i ^ 2 = U ^ (if i = 0 then 9 / 5 else 9 / 10 : ℝ) := fun i => by
    simp only [rad, ← hUdef]
    rw [← Real.rpow_mul_natCast hU0.le]
    split_ifs <;> norm_num
  have hsum : (∑ i, a i / rad D i ^ 2) / G.U ≤
      4 * (2 * D.K) ^ C * U ^ (6 * Exterior.kap - 9 / 5) := by
    have e : (∑ i, a i / rad D i ^ 2) / G.U = (2 * D.K) ^ C *
        (U ^ (-(9 / 5) : ℝ) + 3 * U ^ (6 * Exterior.kap - 9 / 5)) := by
      rw [Fin.sum_univ_four]
      simp only [hadef, hsq, Fin.reduceEq, ↓reduceIte, hGU]
      have e1 : U ^ (6 * Exterior.kap - 9 / 5) = U ^ Exterior.kap /
          (U ^ (9 / 10 : ℝ) * U ^ (9 / 10 - 5 * Exterior.kap)) := by
        rw [hpw, ← Real.rpow_sub hU0]
        ring_nf
      have e2 : U ^ (-(9 / 5) : ℝ) = (U ^ (9 / 5 : ℝ))⁻¹ := Real.rpow_neg hU0.le _
      rw [e1, e2]
      have := (Real.rpow_pos_of_pos hU0 (9 / 10 - 5 * Exterior.kap)).ne'
      have := (Real.rpow_pos_of_pos hU0 (9 / 10)).ne'
      have := (Real.rpow_pos_of_pos hU0 (9 / 5)).ne'
      field_simp
      ring
    have h3 : U ^ (-(9 / 5) : ℝ) ≤ U ^ (6 * Exterior.kap - 9 / 5) :=
      Real.rpow_le_rpow_of_exponent_le hU (by linarith)
    rw [e]
    exact (mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg h0.le _)).trans_eq
      (show (2 * D.K) ^ C * (4 * U ^ (6 * Exterior.kap - 9 / 5)) = _ by ring)
  rw [hprod, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hsum
    (Real.rpow_nonneg hU0.le _)).trans_eq ?_) hCp
  rw [mul_assoc, hpw]
  ring_nf

/-- The error of the grid, summed over the cells of the box. -/
theorem error_scalar_le {U K2 C cu Cd : ℝ} (hU : 1 ≤ U) (hK : 1 ≤ K2) (hC : 0 ≤ C)
    (hcu : 0 ≤ cu) :
    4 * cu * ((Cd / (U ^ (9 / 20 : ℝ)) ^ 2) ^ 2 +
        8 * (12 * (K2 ^ C * U ^ Exterior.kap) * (Cd / (U ^ (9 / 20 : ℝ)) ^ 2)) ^ 2) *
          (18 ^ 4 * U ^ (9 / 4 : ℝ)) ≤
      (4 * cu * (1153 * Cd ^ 2) * 18 ^ 4) * K2 ^ (2 * C) * U ^ (9 / 20 + 6 * Exterior.kap) := by
  have hU0 : 0 < U := zero_lt_one.trans_le hU
  have h0 : 0 < K2 := zero_lt_one.trans_le hK
  have hkap : 0 < Exterior.kap := by norm_num [Exterior.kap]
  set Bd : ℝ := Cd / (U ^ (9 / 20 : ℝ)) ^ 2 with hBd
  set κ' : ℝ := K2 ^ C * U ^ Exterior.kap with hκ'
  have hκ1 : 1 ≤ κ' :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hK hC) (Real.one_le_rpow hU hkap.le)
  have hBd2 : Bd ^ 2 = Cd ^ 2 * U ^ (-(9 / 5) : ℝ) := by
    rw [hBd, div_pow, ← pow_mul, ← Real.rpow_mul_natCast hU0.le, Real.rpow_neg hU0.le,
      div_eq_mul_inv]
    norm_num
  have hδle : Bd ^ 2 + 8 * (12 * κ' * Bd) ^ 2 ≤
      1153 * Cd ^ 2 * (K2 ^ (2 * C) * U ^ (2 * Exterior.kap - 9 / 5)) := by
    have e : K2 ^ (2 * C) * U ^ (2 * Exterior.kap - 9 / 5) = κ' ^ 2 * U ^ (-(9 / 5) : ℝ) := by
      rw [hκ', mul_pow, ← Real.rpow_mul_natCast h0.le, ← Real.rpow_mul_natCast hU0.le,
        mul_assoc, ← Real.rpow_add hU0]
      congr 2 <;> push_cast <;> ring_nf
    have e2 : Bd ^ 2 + 8 * (12 * κ' * Bd) ^ 2 = (1 + 1152 * κ' ^ 2) * Bd ^ 2 := by ring
    rw [e, e2, hBd2]
    have h3 : 1 + 1152 * κ' ^ 2 ≤ 1153 * κ' ^ 2 := by nlinarith
    exact (mul_le_mul_of_nonneg_right h3 (by positivity)).trans_eq (by ring)
  have hUx : U ^ (2 * Exterior.kap - 9 / 5) * U ^ (9 / 4 : ℝ) ≤
      U ^ (9 / 20 + 6 * Exterior.kap) := by
    rw [← Real.rpow_add hU0]
    exact Real.rpow_le_rpow_of_exponent_le hU (by linarith)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδle (by positivity))
    (by positivity)).trans ?_
  refine le_trans (le_of_eq (show _ = (4 * cu * (1153 * Cd ^ 2) * 18 ^ 4) * K2 ^ (2 * C) *
    (U ^ (2 * Exterior.kap - 9 / 5) * U ^ (9 / 4 : ℝ)) by ring)) ?_
  exact mul_le_mul_of_nonneg_left hUx (by positivity)

/-- The norms of a sum of tame variables with weights. -/
theorem lqNorm_patch_sum_le {d : ℕ} {Q : Measure (Sample d S)} {prof : ℝ → ℝ → ℝ} {K T : ℝ}
    {Z : (Fin d → ℤ) → Sample d S → ℝ≥0∞} (hZ : IsTameFamily Q prof K T Z)
    (s : Finset (Fin d → ℤ)) {P : (Fin d → ℤ) → ℝ≥0∞} {M : ℝ≥0∞} (hP : ∑ k ∈ s, P k ≤ M) (hM : M ≠ ∞) {r δ : ℝ}
    (hr : 1 ≤ r) (hδ : 0 < δ) :
    lqNorm r (fun x => ∑ k ∈ s, P k * Z k x) Q ≤ M * lossFactor K T (prof r δ) δ := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hZm : ∀ k ∈ s, AEMeasurable (fun x => P k * Z k x) Q := fun k _ =>
    ((hZ.measurable k).const_mul _).aemeasurable
  refine (lqNorm_finset_sum_le hr s hZm).trans (le_trans ?_ (mul_le_mul_left hP _))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  have hPk : P k ≠ ∞ :=
    ne_top_of_le_ne_top hM ((Finset.single_le_sum (fun _ _ => zero_le) hk).trans hP)
  rw [lqNorm_const_mul hr0 hPk]
  have := hZ.tame k r δ hr hδ
  rw [mul_one] at this
  exact mul_le_mul_right this _

theorem le_pow_ceil {K : ℝ} (hK : 2 ≤ K) (a : ℝ) : a ≤ K ^ (⌈a⌉₊ : ℝ) := by
  rw [Real.rpow_natCast]
  exact (Nat.le_ceil a).trans ((mod_cast Nat.lt_two_pow_self.le :
    (⌈a⌉₊ : ℝ) ≤ 2 ^ ⌈a⌉₊).trans (pow_le_pow_left₀ zero_le_two hK _))

/-- The norm of a multiple of the sum of the weights of the cells of a finite set. -/
theorem lqNorm_const_mul_weights_le (hS : IsThinSetting q D) (B : Finset (Fin 4 → ℤ))
    (hcard : (B.card : ℝ) ≤ 18 ^ 4 * D.F.U ^ (9 / 4 : ℝ)) {a c r : ℝ} (ha : 0 ≤ a)
    (hc : 1 ≤ c) (hr : 1 ≤ r) :
    lqNorm r (fun x => ENNReal.ofReal a * ∑ z ∈ B, ENNReal.ofReal (D.V.weight (x z)) ^ c)
      D.V.law ≤
      ENNReal.ofReal
        (a * (18 ^ 4 * D.F.U ^ (9 / 4 : ℝ)) * (2 * D.K) ^ max (q.s.cH (c * r)) 0) := by
  have hU : 1 ≤ D.F.U := hS.level.massLevel.level.one_le
  have hU0 : 0 < D.F.U := zero_lt_one.trans_le hU
  have hcard' : (B.card : ℝ≥0∞) ≤ ENNReal.ofReal (18 ^ 4 * D.F.U ^ (9 / 4 : ℝ)) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hcard
  rw [lqNorm_const_mul (zero_lt_one.trans_le hr) ENNReal.ofReal_ne_top,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ha, mul_assoc]
  exact mul_le_mul_right ((lqNorm_weight_sum_le hS hc hr _).trans
    (mul_le_mul_left hcard' _)) _

/-- For large `U` the patches of the level are small against the sides of the box. -/
theorem patch_radii (hU : 1 ≤ D.F.U) (h2 : 2 ≤ 2 * D.K) {G : Level 4 n S} (hGU0 : 0 < G.U)
    (hGM : G.M.PosDef) (hGU : G.U = D.F.U ^ (9 / 10 - 5 * Exterior.kap)) {C E Gc : ℝ}
    (hC : 0 ≤ C) (hGc : 0 ≤ Gc) (hE0 : 0 ≤ E)
    (hrad : G.radius Exterior.bet (1 / 4) E D.K ≤
      (2 * D.K) ^ (E + C) * D.F.U ^ (9 / 20 - 2 * Exterior.kap))
    (ha0 : vecNormSq (G.A *ᵥ D.e 0) ≤ (2 * D.K) ^ C * G.U)
    (hai : ∀ i, i ≠ 0 → vecNormSq (G.A *ᵥ D.e i) ≤ (2 * D.K) ^ C * D.F.U ^ Exterior.kap)
    (hlarge : (2 * D.K) ^ (Gc + E + 2 * C + 3) ≤ D.F.U ^ Exterior.kap) :
    (∀ i, 8 ≤ rad D i) ∧ 0 < G.radius Exterior.bet (1 / 4) E D.K ∧
      ∃ ρ : Fin 4 → ℝ, (∀ i, 0 ≤ ρ i) ∧
        (∀ i w, |vecDot (D.e i) ((G.radius Exterior.bet (1 / 4) E D.K • G.A) *ᵥ w)| ≤
          ρ i * √(vecNormSq w)) ∧
        ∀ i, ((2 * D.K) ^ Gc + 2) * ρ i ≤ rad D i / 2 := by
  set U := D.F.U with hUdef
  have hU0 : 0 < U := zero_lt_one.trans_le hU
  have h1 : 1 ≤ 2 * D.K := by linarith
  have h0 : 0 < 2 * D.K := by linarith
  have hkap : 0 < Exterior.kap := by norm_num [Exterior.kap]
  set R : Fin 4 → ℝ := rad D with hRdef
  have hRU : ∀ i, U ^ (9 / 20 : ℝ) ≤ R i := fun i =>
    Real.rpow_le_rpow_of_exponent_le hU (by split_ifs <;> norm_num)
  have h8 : (8 : ℝ) ≤ (2 * D.K) ^ (3 : ℝ) := by
    refine le_trans ?_ (Real.rpow_le_rpow zero_le_two h2 (by norm_num))
    norm_num
  have hR8 : ∀ i, 8 ≤ R i := fun i => by
    refine h8.trans ((Real.rpow_le_rpow_of_exponent_le h1
      (show (3 : ℝ) ≤ Gc + E + 2 * C + 3 by linarith)).trans (hlarge.trans (le_trans ?_ (hRU i))))
    exact Real.rpow_le_rpow_of_exponent_le hU (by norm_num [Exterior.kap])
  have hR0 : ∀ i, 0 < R i := fun i => by linarith [hR8 i]
  set r0 : ℝ := G.radius Exterior.bet (1 / 4) E D.K with hr0def
  have hr0 : 0 < r0 := by
    have hM : 0 < opNorm G.M := by
      refine norm_pos_iff.2 fun h => ?_
      have h' : G.M = 0 := (map_eq_zero_iff _ (toEuclideanCLM (𝕜 := ℝ)).injective).1 h
      have := hGM.diag_pos (i := 0)
      rw [h'] at this
      exact lt_irrefl _ this
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos h0 _) (Real.rpow_pos_of_pos hGU0 _))
      (Real.rpow_pos_of_pos hM _)
  have hr0le : r0 ≤ (2 * D.K) ^ (E + C) * U ^ (9 / 20 - 2 * Exterior.kap) := hrad
  set L : Mat 4 := r0 • G.A with hLdef
  set Γ : ℝ := (2 * D.K) ^ Gc with hΓ
  have hΓ1 : 1 ≤ Γ := Real.one_le_rpow h1 hGc
  set ρ : Fin 4 → ℝ := fun i => (2 * D.K) ^ (E + 2 * C) * U ^ (-Exterior.kap) * R i with hρdef
  have hroot : ∀ i, √(vecNormSq (G.A *ᵥ D.e i)) ≤
      (2 * D.K) ^ C * U ^ (if i = 0 then 9 / 20 - 5 * Exterior.kap / 2 else Exterior.kap / 2) := by
    intro i
    have hP : 1 ≤ (2 * D.K) ^ C := Real.one_le_rpow h1 hC
    rw [Real.sqrt_le_left (by positivity), mul_pow, ← Real.rpow_mul_natCast hU0.le]
    have hP2 : (2 * D.K) ^ C ≤ ((2 * D.K) ^ C) ^ 2 := le_self_pow₀ hP two_ne_zero
    split_ifs with hi
    · rw [hi]
      refine ha0.trans (mul_le_mul hP2 (le_of_eq ?_) (by rw [hGU]; positivity) (by positivity))
      rw [hGU]
      congr 1
      push_cast
      ring
    · refine (hai i hi).trans (mul_le_mul hP2 (le_of_eq ?_) (by positivity) (by positivity))
      congr 1
      push_cast
      ring
  have hρ : ∀ i w, |vecDot (D.e i) (L *ᵥ w)| ≤ ρ i * √(vecNormSq w) := by
    intro i w
    refine (abs_vecDot_smul_mulVec_le (psdSqrt_transpose _) _ _ hr0.le).trans
      (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    refine (mul_le_mul hr0le (hroot i) (Real.sqrt_nonneg _) (by positivity)).trans ?_
    have e1 : (2 * D.K) ^ (E + 2 * C) = (2 * D.K) ^ (E + C) * (2 * D.K) ^ C := by
      rw [← Real.rpow_add h0]
      ring_nf
    have e2 : U ^ (9 / 20 - 2 * Exterior.kap) *
        U ^ (if i = 0 then 9 / 20 - 5 * Exterior.kap / 2 else Exterior.kap / 2) ≤
        U ^ (-Exterior.kap) * R i := by
      rw [hRdef]
      unfold rad
      rw [← hUdef, ← Real.rpow_add hU0, ← Real.rpow_add hU0]
      refine Real.rpow_le_rpow_of_exponent_le hU ?_
      split_ifs <;> linarith
    simp only [hρdef]
    rw [e1]
    refine le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left e2
      (by positivity : 0 ≤ (2 * D.K) ^ (E + C) * (2 * D.K) ^ C)).trans_eq (by ring))
  have hρ0 : ∀ i, 0 ≤ ρ i := fun i => by
    have := (hR0 i).le
    positivity
  have hρR : ∀ i, (Γ + 2) * ρ i ≤ R i / 2 := by
    intro i
    set X : ℝ := (2 * D.K) ^ (Gc + E + 2 * C) with hX
    have hX0 : 0 ≤ X := Real.rpow_nonneg h0.le _
    have h6 : 6 * X ≤ U ^ Exterior.kap := by
      have e : (2 * D.K) ^ (Gc + E + 2 * C + 3) = (2 * D.K) ^ (3 : ℝ) * X := by
        rw [hX, ← Real.rpow_add h0]
        ring_nf
      exact (mul_le_mul_of_nonneg_right (by linarith) hX0).trans (e ▸ hlarge)
    have h7 : 6 * X * U ^ (-Exterior.kap) ≤ 1 := by
      rw [Real.rpow_neg hU0.le]
      exact mul_inv_le_one_of_le₀ h6 (Real.rpow_nonneg hU0.le _)
    have e : Γ * ρ i = X * U ^ (-Exterior.kap) * R i := by
      have : X = Γ * (2 * D.K) ^ (E + 2 * C) := by
        rw [hX, hΓ, ← Real.rpow_add h0]
        ring_nf
      simp only [hρdef]
      rw [this]
      ring
    calc (Γ + 2) * ρ i ≤ (3 * Γ) * ρ i := mul_le_mul_of_nonneg_right (by linarith) (hρ0 i)
      _ = (6 * X * U ^ (-Exterior.kap)) * R i / 2 := by rw [mul_assoc, e]; ring
      _ ≤ 1 * R i / 2 := by
          have := (hR0 i).le
          gcongr
      _ = R i / 2 := by rw [one_mul]
  exact ⟨hR8, hr0, ρ, hρ0, hρ, hρR⟩

end HDHC.ExtE
