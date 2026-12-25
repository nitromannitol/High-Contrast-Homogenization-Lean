module

public import HDHC.Statements.Exterior.ThinScales
public import HDHC.Proofs.Compact.LowerLevelMeans.LevelBounds
public import HDHC.Proofs.Closing.Walk
public import HDHC.Proofs.Three.EllipsoidExit.Geometry

/-!
# Nested boxes about a cell far from the data

About a cell outside `x₀ + ½ U^τ 𝓑` there are any fixed number of nested boxes, with the separations
of the localization in boxes of the ellipsoid and the loss `U^(τ/4)`, which miss the data, if `U` is
large.
-/

public section

open MeasureTheory Matrix

namespace HDHC.ExtE

namespace Nested

/-- The frame coordinates of a vector with entries at most `b`. -/
private theorem abs_frame_le {O : Mat 4} (hO : Oᵀᵀ * Oᵀ = 1) {v : Vec 4} {b : ℝ} (hb : 0 ≤ b)
    (hv : ∀ i, |v i| ≤ b) (k : Fin 4) : |(Oᵀ *ᵥ v) k| ≤ 2 * b := by
  refine H4.abs_le_of_vecNormSq_le (by positivity) ?_ k
  rw [H4.vecNormSq_mulVec_of_orthogonal hO]
  refine (H4.vecNormSq_le_of_abs_le hv).trans_eq ?_
  push_cast
  ring

/-- The frame coordinates of a point of `x₀ + λ A B(0,1)`, measured from `x₀`. -/
private theorem abs_frame_le_of_mem {A O : Mat 4} {a : Fin 4 → ℝ} (h : IsEigenbasis A O a)
    (ha : ∀ i, 0 ≤ a i) {x₀ x : Vec 4} {lam : ℝ} (hl : 0 ≤ lam)
    (hx : x ∈ ellipsoid x₀ (lam • A)) (k : Fin 4) : |(Oᵀ *ᵥ (x - x₀)) k| ≤ lam * a k := by
  obtain ⟨w, hw, rfl⟩ := hx
  have hO : Oᵀᵀ * Oᵀ = 1 := by rw [transpose_transpose, H4.eig_mul_transpose h]
  rw [add_sub_cancel_left, smul_mulVec, mulVec_smul, H4.eig_coords h, Pi.smul_apply, smul_eq_mul,
    abs_mul, abs_of_nonneg hl, abs_mul, abs_of_nonneg (ha k)]
  refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (ha k) ?_) hl
  refine H4.abs_le_of_vecNormSq_le zero_le_one ?_ k
  rw [H4.vecNormSq_mulVec_of_orthogonal hO, one_pow]
  exact hw.le

/-- A natural number is at most the power of a base that is at least two. -/
private theorem natCast_le_rpow {T : ℝ} (hT : 2 ≤ T) (m : ℕ) : (m : ℝ) ≤ T ^ (m : ℝ) := by
  rw [Real.rpow_natCast]
  have h1 : (m : ℝ) ≤ 2 ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  exact h1.trans (pow_le_pow_left₀ zero_le_two hT m)

/-- The sizes of the boxes are small against `U^τ`. -/
private theorem sizes_le {κ U t G c : ℝ} (hκ : 2 ≤ κ) (hU : 1 ≤ U) (hG : 0 ≤ G) (hc : 0 ≤ c)
    (ρ I : ℕ)
    (h : κ ^ (2 * (c + (2 * ρ : ℕ) + I + G + 10) / t) ≤ U) (htau : 0 < t) :
    8 * (κ ^ c + (2 * ρ + 5 : ℕ) + I * (κ ^ G * U ^ (t / 4))) ≤ U ^ t := by
  set E : ℝ := c + (2 * ρ : ℕ) + I + G + 10 with hE
  have hκ0 : 0 < κ := by linarith
  have hκ1 : 1 ≤ κ := by linarith
  have hU0 : 0 < U := by linarith
  have hρ0 : (0 : ℝ) ≤ ((2 * ρ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hI0 : (0 : ℝ) ≤ (I : ℝ) := Nat.cast_nonneg _
  have h8 : (8 : ℝ) ≤ κ ^ (3 : ℝ) := by
    have := natCast_le_rpow hκ 3
    have h1 : (2 : ℝ) ^ (3 : ℝ) ≤ κ ^ (3 : ℝ) := Real.rpow_le_rpow zero_le_two hκ (by norm_num)
    refine le_trans (le_of_eq ?_) h1
    norm_num
  have hhalf : κ ^ E ≤ U ^ (t / 2) := by
    refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow (by positivity) h (by positivity))
    rw [← Real.rpow_mul hκ0.le]
    congr 1
    field_simp
  have hmono : ∀ {x y : ℝ}, x ≤ y → κ ^ x ≤ κ ^ y := fun hxy =>
    Real.rpow_le_rpow_of_exponent_le hκ1 hxy
  have h1 : 8 * κ ^ c ≤ κ ^ (E - 2) := by
    refine (mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg hκ0.le _)).trans ?_
    rw [← Real.rpow_add hκ0]
    exact hmono (by rw [hE]; linarith)
  have h2 : 8 * ((2 * ρ + 5 : ℕ) : ℝ) ≤ κ ^ (E - 2) := by
    refine (mul_le_mul h8 (natCast_le_rpow hκ (2 * ρ + 5)) (Nat.cast_nonneg _)
      (Real.rpow_nonneg hκ0.le _)).trans ?_
    rw [← Real.rpow_add hκ0]
    refine hmono ?_
    rw [hE]
    push_cast
    linarith
  have h3 : 8 * ((I : ℝ) * κ ^ G) ≤ κ ^ (E - 2) := by
    refine (mul_le_mul h8 (mul_le_mul_of_nonneg_right (natCast_le_rpow hκ I)
      (Real.rpow_nonneg hκ0.le _)) (by positivity) (Real.rpow_nonneg hκ0.le _)).trans ?_
    rw [← Real.rpow_add hκ0, ← Real.rpow_add hκ0]
    exact hmono (by rw [hE]; linarith)
  have hsum : 8 * κ ^ c + 8 * ((2 * ρ + 5 : ℕ) : ℝ) + 8 * ((I : ℝ) * κ ^ G) ≤ κ ^ E := by
    have h4 : (4 : ℝ) ≤ κ ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      nlinarith
    have h5 : κ ^ (2 : ℝ) * κ ^ (E - 2) = κ ^ E := by
      rw [← Real.rpow_add hκ0]
      congr 1
      ring
    have h6 := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hκ0.le (E - 2))
    have h7 := Real.rpow_nonneg hκ0.le (E - 2)
    linarith
  have hq : 1 ≤ U ^ (t / 4) := Real.one_le_rpow hU (by linarith)
  have hqh : U ^ (t / 4) ≤ U ^ (t / 2) := Real.rpow_le_rpow_of_exponent_le hU (by linarith)
  calc 8 * (κ ^ c + (2 * ρ + 5 : ℕ) + I * (κ ^ G * U ^ (t / 4)))
      ≤ (8 * κ ^ c + 8 * ((2 * ρ + 5 : ℕ) : ℝ) + 8 * ((I : ℝ) * κ ^ G)) * U ^ (t / 4) := by
        have h9 : 0 ≤ 8 * κ ^ c + 8 * ((2 * ρ + 5 : ℕ) : ℝ) := by positivity
        have h10 := mul_le_mul_of_nonneg_left hq h9
        nlinarith only [h10]
    _ ≤ U ^ (t / 2) * U ^ (t / 2) :=
        mul_le_mul (hsum.trans hhalf) hqh (by positivity) (by positivity)
    _ = U ^ t := by rw [← Real.rpow_add hU0, add_halves]

end Nested

/-- About a cell outside `x₀ + ½ U^τ 𝓑` there are `I` nested boxes which miss the data. -/
theorem exists_nestedBoxes (hT : ThinScales.Stmt) (q : ThinConst) (hq : q.IsValid) (ρ I : ℕ)
    {G C₀ : ℝ} (hG : 0 ≤ G) (hC₀ : 0 ≤ C₀) :
    ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (D : ThinData n S),
        IsThinSetting q D → (2 * D.K) ^ C ≤ D.F.U →
        ∀ z : Fin 4 → ℤ, ‖intVec z - D.x₀‖ ≤ (2 * D.K) ^ C₀ * D.F.U ^ (5 : ℝ) →
          intVec z ∉ D.region (D.F.U ^ Exterior.tau / 2) →
          ∃ (O : Mat 4) (a : Fin 4 → ℝ) (y₁ : Vec 4) (r : ℕ → Fin 4 → ℝ),
            IsEigenbasis D.F.A O a ∧ (∀ i k, 0 ≤ r i k) ∧
            (∀ i < I, ∀ k, r i k + (2 * D.K) ^ G * D.F.U ^ (Exterior.tau / 4) * √(D.t / D.F.U) * a k
              ≤ r (i + 1) k) ∧
            (∀ z' ∈ latticeBox ρ z, z' ∈ cellsMeeting (frameBox O y₁ (r 0))) ∧
            ∀ i ≤ I, frameBox O y₁ (r i) ⊆ ellipsoid D.x₀ ((2 * D.K * D.t) ^ M • (1 : Mat 4)) ∧
              ∀ z'' ∈ cellsMeeting (frameBox O y₁ (r i)), ∀ z₂ ∈ latticeBox 1 z'',
                D.slopes z₂ = 0 ∧ D.loads z₂ = 0 := by
  obtain ⟨CL, hCL0, hbounds⟩ := CompactK12.exists_level_bounds LevelDecay.proof 4 q.𝔟 q.c
    (by norm_num) hq.one_le_c
  obtain ⟨CT, hCT0, hsc⟩ := hT q hq
  have htau : 0 < Exterior.tau := by norm_num [Exterior.tau, Exterior.alp]
  have htau1 : Exterior.tau ≤ 1 := by norm_num [Exterior.tau, Exterior.alp]
  set C : ℝ := max (2 * (CT + (2 * ρ : ℕ) + I + G + 10) / Exterior.tau) CL with hC
  set M : ℝ := G + CL + C₀ + (2 * ρ : ℕ) + I + 20 with hM
  have hρ0 : (0 : ℝ) ≤ ((2 * ρ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hI0 : (0 : ℝ) ≤ (I : ℝ) := Nat.cast_nonneg _
  refine ⟨C, M, hCL0.trans (le_max_right _ _), by rw [hM]; linarith,
    fun n S _ _ D h hU z hzx hz => ?_⟩
  have hm := h.level.massLevel
  have hU1 : 1 ≤ D.F.U := hm.level.one_le
  have hU0 : 0 < D.F.U := zero_lt_one.trans_le hU1
  have hK := h.one_lt
  have hκ2 : (2 : ℝ) ≤ 2 * D.K := by linarith
  have hκ1 : (1 : ℝ) ≤ 2 * D.K := by linarith
  have hκ0 : (0 : ℝ) < 2 * D.K := by linarith
  -- the time
  have hUt : D.F.U ^ (2 : ℝ) ≤ D.t :=
    (Real.rpow_le_rpow_of_exponent_le hU1 (by norm_num [Exterior.alp])).trans h.le_time
  have hUt1 : D.F.U ≤ D.t := by
    refine le_trans (le_of_eq (Real.rpow_one _).symm) (le_trans ?_ hUt)
    exact Real.rpow_le_rpow_of_exponent_le hU1 one_le_two
  have ht1 : 1 ≤ D.t := hU1.trans hUt1
  have ht0 : 0 ≤ D.t := zero_le_one.trans ht1
  set nt : ℝ := √(D.t / D.F.U) with hnt
  have hnt0 : 0 ≤ nt := Real.sqrt_nonneg _
  have hnt2 : nt ^ 2 = D.t / D.F.U := Real.sq_sqrt (div_nonneg ht0 hU0.le)
  have hUnt : D.F.U ≤ nt ^ 2 := by
    rw [hnt2, le_div_iff₀ hU0, ← sq, ← Real.rpow_two]
    exact hUt
  -- the eigenvalues
  obtain ⟨O, a, hE, ha0⟩ := H4.exists_eigenbasis (A := D.F.A) (psdSqrt_posSemidef D.F.M)
  obtain ⟨hlow, hup, -⟩ := hbounds n S D.V D.K h.mesh h.one_lt hm.cellEnv D.F hm.level
  have hO : Oᵀᵀ * Oᵀ = 1 := by rw [transpose_transpose, H4.eig_mul_transpose hE]
  have hunit : ∀ k, vecNormSq (O *ᵥ Pi.single k 1) = 1 ∧
      vecNormSq (D.F.A *ᵥ (O *ᵥ Pi.single k 1)) = a k ^ 2 := by
    intro k
    constructor
    · rw [H4.vecNormSq_mulVec_of_orthogonal hE.1]
      simp [vecNormSq, vecDot, Pi.single_apply]
    · rw [← H4.vecNormSq_mulVec_of_orthogonal hO, H4.eig_coords hE, mulVec_mulVec, hE.1,
        one_mulVec, H4.vecNormSq_eq_sum_sq, Finset.sum_eq_single k]
      · simp
      · intro j _ hj
        simp [hj]
      · simp
  have hCLU : (2 * D.K) ^ CL ≤ D.F.U :=
    (Real.rpow_le_rpow_of_exponent_le hκ1 (le_max_right _ _)).trans hU
  have hna : ∀ k, 1 ≤ nt * a k := by
    intro k
    have h1 := hlow (O *ᵥ Pi.single k 1)
    rw [(hunit k).1, (hunit k).2] at h1
    have h2 : 1 ≤ (nt * a k) ^ 2 := by
      rw [mul_pow]
      exact h1.trans (mul_le_mul_of_nonneg_right (hCLU.trans hUnt) (sq_nonneg _))
    exact (one_le_sq_iff₀ (mul_nonneg hnt0 (ha0 k))).1 h2
  have hapos : ∀ k, 0 < a k := fun k =>
    pos_of_mul_pos_right (zero_lt_one.trans_le (hna k)) hnt0
  -- the boxes
  set L : ℝ := (2 * D.K) ^ G * D.F.U ^ (Exterior.tau / 4) with hL
  have hL0 : 0 ≤ L := mul_nonneg (Real.rpow_nonneg hκ0.le _) (Real.rpow_nonneg hU0.le _)
  set r : ℕ → Fin 4 → ℝ := fun i k => (2 * ρ + 1 : ℕ) + i * L * nt * a k with hr
  have hr0 : ∀ i k, 0 ≤ r i k := fun i k => add_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hL0) hnt0) (ha0 k))
  have hrI : ∀ i ≤ I, ∀ k, r i k ≤ (2 * ρ + 1 : ℕ) + I * L * (nt * a k) := by
    intro i hi k
    have h1 : (i : ℝ) * (L * (nt * a k)) ≤ I * (L * (nt * a k)) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi) (mul_nonneg hL0 (mul_nonneg hnt0 (ha0 k)))
    simp only [hr, mul_assoc]
    linarith
  refine ⟨O, a, intVec z, r, hE, hr0, fun i _ k => le_of_eq ?_, fun z' hz' => ?_,
    fun i hi => ⟨fun y hy => ?_, fun z'' hz'' z₂ hz₂ => ?_⟩⟩
  · simp only [hr]
    push_cast
    ring
  · refine ⟨0, fun j => by simp, fun k => ?_⟩
    rw [add_zero]
    have hd : ∀ j, |(intVec z' - intVec z) j| ≤ (ρ : ℝ) := by
      intro j
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hz'
      have h3 : z j - ρ ≤ z' j := h1 j
      have h4 : z' j ≤ z j + ρ := h2 j
      have h5 : |z' j - z j| ≤ (ρ : ℤ) := abs_le.2 ⟨by omega, by omega⟩
      simp only [Pi.sub_apply, intVec]
      exact_mod_cast h5
    refine (Nested.abs_frame_le hO (Nat.cast_nonneg _) hd k).trans ?_
    simp [hr]
  · -- the box lies in a large ball
    set T : ℝ := 2 * D.K * D.t with hTdef
    have hκT : 2 * D.K ≤ T := le_mul_of_one_le_right hκ0.le ht1
    have htT : D.t ≤ T := le_mul_of_one_le_left ht0 hκ1
    have hT2 : 2 ≤ T := hκ2.trans hκT
    have hT1 : 1 ≤ T := one_le_two.trans hT2
    have hT0 : 0 < T := zero_lt_one.trans_le hT1
    have hUT : D.F.U ≤ T := hUt1.trans htT
    have hκx : ∀ x : ℝ, 0 ≤ x → (2 * D.K) ^ x ≤ T ^ x := fun x hx =>
      Real.rpow_le_rpow hκ0.le hκT hx
    have hnaT : ∀ k, nt * a k ≤ T ^ (CL + 1) := by
      intro k
      have h1 := hup (O *ᵥ Pi.single k 1)
      rw [(hunit k).1, (hunit k).2, mul_one] at h1
      refine (le_self_pow₀ (hna k) two_ne_zero).trans ?_
      rw [mul_pow, hnt2]
      refine (mul_le_mul_of_nonneg_left h1 (div_nonneg ht0 hU0.le)).trans ?_
      rw [Real.rpow_add_one hT0.ne', mul_comm (T ^ CL)]
      refine le_trans (le_of_eq ?_) (mul_le_mul htT (hκx CL hCL0)
        (Real.rpow_nonneg hκ0.le _) hT0.le)
      field_simp
    have hLT : L ≤ T ^ (G + 1) := by
      rw [Real.rpow_add_one hT0.ne']
      refine mul_le_mul (hκx G hG) (le_trans ?_ hUT) (Real.rpow_nonneg hU0.le _)
        (Real.rpow_nonneg hT0.le _)
      exact (Real.rpow_le_rpow_of_exponent_le hU1 (by linarith)).trans_eq (Real.rpow_one _)
    set m : ℝ := G + CL + C₀ + (2 * ρ : ℕ) + I + 8 with hmdef
    have hTmono : ∀ {x y : ℝ}, x ≤ y → T ^ x ≤ T ^ y := fun hxy =>
      Real.rpow_le_rpow_of_exponent_le hT1 hxy
    have hside : ∀ k, r i k ≤ T ^ m := by
      intro k
      have h1 : (I : ℝ) * L * (nt * a k) ≤ I * T ^ (G + CL + 2) := by
        rw [mul_assoc, show G + CL + 2 = (G + 1) + (CL + 1) by ring, Real.rpow_add hT0]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hLT (hnaT k) (mul_nonneg hnt0 (ha0 k))
          (Real.rpow_nonneg hT0.le _)) hI0
      have h2 : 1 ≤ T ^ (G + CL + 2) := Real.one_le_rpow hT1 (by linarith)
      have h3 : r i k ≤ ((2 * ρ + 1 + I : ℕ) : ℝ) * T ^ (G + CL + 2) := by
        refine (hrI i hi k).trans ((add_le_add le_rfl h1).trans ?_)
        have h4 := mul_le_mul_of_nonneg_left h2
          (Nat.cast_nonneg (α := ℝ) (2 * ρ + 1))
        push_cast at h4 ⊢
        nlinarith only [h4]
      refine h3.trans ((mul_le_mul_of_nonneg_right (Nested.natCast_le_rpow hT2 _)
        (Real.rpow_nonneg hT0.le _)).trans ?_)
      rw [← Real.rpow_add hT0]
      refine hTmono ?_
      rw [hmdef]
      push_cast
      linarith
    have hcentre : ‖intVec z - D.x₀‖ ≤ T ^ m := by
      refine hzx.trans ?_
      have h1 : D.F.U ^ (5 : ℝ) ≤ T ^ (5 : ℝ) := Real.rpow_le_rpow hU0.le hUT (by norm_num)
      refine (mul_le_mul (hκx C₀ hC₀) h1 (Real.rpow_nonneg hU0.le _)
        (Real.rpow_nonneg hT0.le _)).trans ?_
      rw [← Real.rpow_add hT0]
      exact hTmono (by rw [hmdef]; linarith)
    have hcoord : ∀ k, |(Oᵀ *ᵥ (y - D.x₀)) k| ≤ 3 * T ^ m := by
      intro k
      have h1 : |(Oᵀ *ᵥ (y - intVec z)) k| ≤ T ^ m := (hy k).trans (hside k)
      have h2 := Nested.abs_frame_le hO (norm_nonneg _)
        (fun j => norm_le_pi_norm (intVec z - D.x₀) j) k
      rw [show y - D.x₀ = (y - intVec z) + (intVec z - D.x₀) by abel, mulVec_add, Pi.add_apply]
      refine (abs_add_le _ _).trans ?_
      linarith
    have hnorm : vecNormSq (y - D.x₀) < (T ^ M) ^ 2 := by
      have h1 := H4.vecNormSq_le_of_abs_le hcoord
      rw [H4.vecNormSq_mulVec_of_orthogonal hO] at h1
      have h2 : 7 * T ^ m ≤ T ^ M := by
        have h3 : (8 : ℝ) ≤ T ^ (3 : ℝ) := by
          refine le_trans (le_of_eq (by norm_num : (8 : ℝ) = 2 ^ (3 : ℝ))) ?_
          exact Real.rpow_le_rpow zero_le_two hT2 (by norm_num)
        have h4 := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hT0.le m)
        rw [← Real.rpow_add hT0] at h4
        have h5 : T ^ (3 + m) ≤ T ^ M := hTmono (by rw [hM, hmdef]; linarith)
        have h6 := Real.rpow_nonneg hT0.le m
        linarith
      have h7 : 0 < T ^ m := Real.rpow_pos_of_pos hT0 _
      refine h1.trans_lt ?_
      have h8 := pow_le_pow_left₀ (by positivity) h2 2
      push_cast
      nlinarith only [h8, pow_pos h7 2]
    have hP : 0 < T ^ M := Real.rpow_pos_of_pos hT0 _
    refine ⟨(T ^ M)⁻¹ • (y - D.x₀), ?_, ?_⟩
    · have e : vecNormSq ((T ^ M)⁻¹ • (y - D.x₀)) = vecNormSq (y - D.x₀) / (T ^ M) ^ 2 := by
        simp only [H4.vecNormSq_eq_sum_sq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
        rw [inv_pow, inv_mul_eq_div]
      rw [e, div_lt_one (pow_pos hP 2)]
      exact hnorm
    · rw [smul_mulVec, one_mulVec, smul_smul, mul_inv_cancel₀ hP.ne', one_smul,
        add_sub_cancel]
  · -- the cells near the box carry no data
    have h0 : sampleWeight D.χ (D.l • D.W.A) D.x₀ z₂ = 0 := by
      by_contra h0
      obtain ⟨-, -, -, -, hsupp, -⟩ := hsc n S D h
      have hreg : intVec z₂ ∈ ellipsoid D.x₀ (((2 * D.K) ^ CT * nt) • D.F.A) := hsupp z₂ h0
      have hdata := Nested.abs_frame_le_of_mem hE ha0
        (mul_nonneg (Real.rpow_nonneg hκ0.le _) hnt0) hreg
      obtain ⟨y, hy, hbox⟩ := hz''
      have hv : ∀ j, |(intVec z₂ - (intVec z'' + y)) j| ≤ 2 := by
        intro j
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hz₂
        have h3 : z'' j - 1 ≤ z₂ j := h1 j
        have h4 : z₂ j ≤ z'' j + 1 := h2 j
        have h5 : |z₂ j - z'' j| ≤ 1 := abs_le.2 ⟨by omega, by omega⟩
        have h6 : |(z₂ j : ℝ) - (z'' j : ℝ)| ≤ 1 := by exact_mod_cast h5
        have h7 := abs_le.1 (hy j)
        have h8 := abs_le.1 h6
        simp only [Pi.sub_apply, Pi.add_apply, intVec]
        exact abs_le.2 ⟨by linarith [h7.2, h8.1], by linarith [h7.1, h8.2]⟩
      apply hz
      have hsize := Nested.sizes_le hκ2 hU1 hG hCT0 ρ I
        ((Real.rpow_le_rpow_of_exponent_le hκ1 (le_max_left _ _)).trans hU) htau
      have hlam : 0 < D.F.U ^ Exterior.tau / 2 * nt := by
        have h1 : 0 < nt := pos_of_mul_pos_left (zero_lt_one.trans_le (hna 0)) (ha0 0)
        have h2 := Real.rpow_pos_of_pos hU0 Exterior.tau
        positivity
      have hp : ∀ k, |(Oᵀ *ᵥ (intVec z - D.x₀)) k| ≤
          1 / 4 * (D.F.U ^ Exterior.tau / 2 * nt * a k) := by
        intro k
        have h1 := hdata k
        have h2 := Nested.abs_frame_le hO zero_le_two hv k
        have h3 : |(Oᵀ *ᵥ (intVec z'' + y - intVec z)) k| ≤
            (2 * ρ + 1 : ℕ) + I * L * (nt * a k) := (hbox k).trans (hrI i hi k)
        have e : intVec z - D.x₀ = (intVec z₂ - D.x₀) - (intVec z₂ - (intVec z'' + y)) -
            (intVec z'' + y - intVec z) := by abel
        rw [e, mulVec_sub, mulVec_sub, Pi.sub_apply, Pi.sub_apply]
        refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
        refine (add_le_add (add_le_add h1 h2) h3).trans ?_
        have h4 := mul_le_mul_of_nonneg_left (hna k)
          (Nat.cast_nonneg (α := ℝ) (2 * ρ + 5))
        have h5 := mul_le_mul_of_nonneg_right hsize (zero_le_one.trans (hna k))
        rw [← hL] at h5
        push_cast at h4 h5 ⊢
        nlinarith only [h4, h5]
      have hmem := H4.eig_mem_ellipsoid hE hlam hapos (x₀ := 0) (p := intVec z - D.x₀)
        (c₁ := 1 / 4) (c₂ := 0) (by norm_num) hp (fun k => by simp)
      obtain ⟨w, hw, e⟩ := hmem
      refine ⟨w, hw, ?_⟩
      rw [zero_add] at e
      change intVec z = D.x₀ + ((D.F.U ^ Exterior.tau / 2 * nt) • D.F.A) *ᵥ w
      rw [← e, add_sub_cancel]
    exact ⟨by simp [ThinData.slopes, h0], by simp [ThinData.loads, h0]⟩

end HDHC.ExtE
