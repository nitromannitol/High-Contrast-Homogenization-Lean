module

public import HDHC.Statements.Exterior.FaceLoads
public import HDHC.Proofs.Compact.MassLevel
public import HDHC.Proofs.Exterior.FaceLoads.Ramp
public import HDHC.Proofs.Exterior.FaceLoads.Level
public import HDHC.Proofs.Exterior.FaceLoads.Price

/-!
# A correction that reaches a face

Proof of `FaceLoads.Stmt` ((9.5)).

With the lengths `a_Z = (2K)^{C₁} Z^{β+1/2}` the unit is split into `1 - r_{a_1}`, the differences
`r_{a_Z} - r_{a_{Z'}}` of consecutive dyadic levels and `r_{a_{Zmax}}`. The first piece lives in a
layer of bounded thickness, where the flat price is paid. Each other piece is corrected at its own
level by `RandomLoads`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

open X3

/-- **E26**, (9.5): a correction on the cube for a load that reaches a face. -/
theorem FaceLoads.proof : FaceLoads.Stmt := by
  intro d 𝔟 E₀ β e m₀ hd h𝔟 hThr hsh hm₀ hCB c E ζ M a δ hc hE hζ hM ha hδ
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  obtain ⟨G₀, hG₀, hlev⟩ := level_piece d 𝔟 E₀ β e m₀ hd h𝔟 hThr hsh hm₀ hCB
    RandomLoads.proof c E hc hE
  obtain ⟨s, hmass⟩ := isMassLevel_of LevelEnvironment.proof d 𝔟 c hd1 hc
  obtain ⟨Cr, hCr, hramp⟩ := exists_derivBound_ramp d (m₀ + d + 1)
  obtain ⟨CR, hCR, hlev⟩ := hlev s a ζ M (δ / 2) (2 * Cr) ha hζ hM (half_pos hδ) (by linarith)
  obtain ⟨C₀, hC₀, htwo⟩ := hThr.two_levels e c 0 hsh.quarter_le hsh.le_half hc
  obtain ⟨cm, hform⟩ := LocalMin.exists_level_form_bounds LevelEnvironment.proof
    StartSolutions.proof hd 𝔟 hc
  obtain ⟨Cf, af, hCf, haf, hflat⟩ := LocalMin.exists_flatPrice_bound hd1 hc
  have haaf : 1 ≤ a + af := by linarith
  obtain ⟨Cw, hCw, hweight⟩ := exists_lintegral_weight_mul_le 𝔟 (q := a + af) (ζ := ζ) (M := M)
    (δ := δ / 2) haaf hζ hM (half_pos hδ)
  have hE0 : 0 ≤ E := (hThr.nonneg e c).trans hE
  have hβ : 0 < β + 1 / 2 := by linarith [hsh.half_lt]
  set C₁ : ℝ := G₀ + 4 + (C₀ + E) with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set ε : ℝ := δ / 4 with hε
  have hε0 : 0 < ε := by positivity
  set D : ℝ := (2 / ε + 3) ^ 2 * (6 * d * Cf + 65) with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨D + max cm 0 + Cw + C₁ + CR, by positivity, ?_⟩
  intro n S _ _ V K hn hK hV F hF Zmax Gl hZmax hZU 𝒵 hG z₀ L l X b' hL hl hX hbm hbc hvan hbd
  have := hV.isProbabilityMeasure
  have hK1 : 1 ≤ K := hK.le
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hFU : 1 ≤ F.U := hF.one_le
  have hFU0 : 0 < F.U := by linarith
  have hZmax0 : 0 < Zmax := by linarith
  obtain ⟨m, κ₀, hm⟩ := hmass n S V K hn hK hV F hF
  -- the lengths
  set aZ : ℝ → ℝ := fun Z => (2 * K) ^ C₁ * Z ^ (β + 1 / 2) with haZ
  have haZ0 : ∀ Z, 0 < Z → 0 < aZ Z := fun Z hZ =>
    mul_pos (Real.rpow_pos_of_pos h2K0 _) (Real.rpow_pos_of_pos hZ _)
  have haZmono : ∀ Z Z', 0 ≤ Z → Z ≤ Z' → aZ Z ≤ aZ Z' := fun Z Z' hZ h =>
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hZ h hβ.le) (Real.rpow_nonneg h2K0.le _)
  have haZ1 : ∀ Z, 1 ≤ Z → 1 ≤ aZ Z := fun Z hZ =>
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow h2K hC₁0) (Real.one_le_rpow hZ hβ.le)
  -- the lower levels
  have hlow : ∀ Z ∈ 𝒵, 1 ≤ Z → ((2 * K) ^ G₀ + 2) * opNorm ((Gl Z).L β e E K) < aZ Z ∧
      4 * opNorm ((Gl Z).L β e E K) ≤ aZ Z ∧ opNorm ((Gl Z).L β e E K) ≤ aZ Z := by
    intro Z hZ hZ1
    obtain ⟨hU, hW, -⟩ := hG Z hZ
    have h1 := (htwo β E hsh hE n S V K hn hK hV (Gl Z) (Gl Z) hW rfl).2.2.2.2.2
    rw [hU] at h1
    set Λ : ℝ := (2 * K) ^ (C₀ + E) * Z ^ (β + 1 / 2) with hΛ
    have hΛ1 : 1 ≤ Λ := one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow h2K (add_nonneg hC₀ hE0)) (Real.one_le_rpow hZ1 hβ.le)
    set Γ : ℝ := (2 * K) ^ G₀ with hΓ
    have hΓ1 : 1 ≤ Γ := Real.one_le_rpow h2K hG₀
    have h16 : (16 : ℝ) ≤ (2 * K) ^ (4 : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ (2 * K) ^ 4 := pow_le_pow_left₀ zero_le_two (by linarith) 4
    have e1 : aZ Z = Γ * (2 * K) ^ (4 : ℝ) * Λ := by
      simp only [haZ, hΓ, hΛ, hC₁]
      rw [Real.rpow_add h2K0 (G₀ + 4), Real.rpow_add h2K0 G₀]
      ring
    have h2 : 16 * (Γ * Λ) ≤ aZ Z := by
      rw [e1]
      calc 16 * (Γ * Λ) = Γ * 16 * Λ := by ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h16 ?_) ?_ <;>
            linarith
    have h0 : 0 ≤ opNorm ((Gl Z).L β e E K) := CompactK5.opNorm_nonneg' _
    have h3 : Λ ≤ Γ * Λ := le_mul_of_one_le_left (by linarith) hΓ1
    have h4 : (Γ + 2) * opNorm ((Gl Z).L β e E K) ≤ (Γ + 2) * Λ :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    refine ⟨?_, ?_, ?_⟩
    · nlinarith only [h2, h3, h4, hΛ1, hΓ1]
    · linarith
    · linarith
  -- the dyadic list
  set N : ℕ := ⌈Real.logb 2 Zmax⌉₊ with hN
  set Zs : ℕ → ℝ := fun i => min (2 ^ i) Zmax with hZs
  have hlt : ∀ i < N, (2 : ℝ) ^ i < Zmax := by
    intro i hi
    have h1 := (Real.lt_logb_iff_rpow_lt one_lt_two hZmax0).1 (Nat.lt_ceil.1 hi)
    rwa [Real.rpow_natCast] at h1
  have hge : Zmax ≤ 2 ^ N := by
    have h1 := (Real.logb_le_iff_le_rpow one_lt_two hZmax0).1 (Nat.le_ceil (Real.logb 2 Zmax))
    rwa [Real.rpow_natCast] at h1
  have hZsN : Zs N = Zmax := min_eq_right hge
  have hZsmem : ∀ i ≤ N, Zs i ∈ 𝒵 := by
    intro i hi
    rcases hi.eq_or_lt with h | h
    · rw [h, hZsN]
      exact Or.inl rfl
    · have h1 : Zs i = 2 ^ i := min_eq_left (hlt i h).le
      rw [h1]
      exact Or.inr ⟨hlt i h, i, rfl⟩
  have hZs1 : ∀ i, 1 ≤ Zs i := fun i => le_min (one_le_pow₀ one_le_two) hZmax
  have hZs0 : Zs 0 = 1 := by
    simp only [hZs, pow_zero]
    exact min_eq_left hZmax
  have hZsmono : ∀ i, Zs i ≤ Zs (i + 1) := fun i =>
    min_le_min_right _ (pow_le_pow_right₀ one_le_two (Nat.le_succ i))
  have hZs2 : ∀ i, Zs (i + 1) ≤ 2 * Zs i := by
    intro i
    simp only [hZs]
    rw [mul_min_of_nonneg _ _ zero_le_two, ← pow_succ']
    exact min_le_min le_rfl (by linarith)
  set r : ℕ → Vec d → ℝ := fun i => ramp z₀ L (aZ (Zs i)) with hr
  have har : ∀ i, 0 < aZ (Zs i) := fun i => haZ0 _ (zero_lt_one.trans_le (hZs1 i))
  set χ : ℕ → Vec d → ℝ := fun i y => r i y - if i < N then r (i + 1) y else 0 with hχ
  have hrs : ∀ i, ContDiff ℝ ∞ (r i) := fun i => contDiff_ramp _
  have hχs : ∀ i, ContDiff ℝ ∞ (χ i) := by
    intro i
    by_cases h : i < N
    · simp only [hχ, h, ite_true]
      exact (hrs i).sub (hrs (i + 1))
    · simp only [hχ, h, ite_false, sub_zero]
      exact hrs i
  have hsumχ : ∀ y, ∑ i ∈ Finset.range (N + 1), χ i y = r 0 y := by
    intro y
    simp only [hχ]
    rw [Finset.sum_sub_distrib, Finset.sum_range_succ',
      Finset.sum_range_succ (f := fun i => if i < N then r (i + 1) y else 0),
      ite_eq_right (lt_irrefl N), add_zero,
      Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.1 hi), add_sub_cancel_left]
  -- the pieces of the levels
  set Y : ℝ := X * (L : ℝ) ^ (d - 1) with hY
  have hY0 : 0 ≤ Y := by positivity
  set P : ℝ := F.U ^ (β + 1 / 2) + l * F.U / Zmax with hP
  have hUP : F.U ^ (β + 1 / 2) ≤ P :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg (by linarith) hFU0.le) hZmax0.le)
  have hP0 : 0 ≤ P := (Real.rpow_nonneg hFU0.le _).trans hUP
  set Bl : ℝ := 65 * (2 * K) ^ (C₁ + CR) * F.U ^ (δ / 2) with hBl
  have hlevel : ∀ i ∈ Finset.range (N + 1), ∃ (y : Sample d S → Contact d n → ℝ)
      (h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ),
      (∀ y', Measurable fun x => y x y') ∧ (∀ z e', Measurable fun x => h x z e') ∧
      (∀ᵐ x ∂V.law, IsCorrection (cubeCells z₀ L : Set (Fin d → ℤ)) (y x) (h x)) ∧
      ∫⁻ x, massCost V F (m x) (F.U * (Gl (Zs i)).radius β e E K ^ 2) a x
          (fun v => χ i v • b' x v) (y x) (h x) ∂V.law ≤ ENNReal.ofReal (Bl * (P * Y)) := by
    intro i hi
    have hiN : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hZmem := hZsmem i hiN
    obtain ⟨hU, hW, hred⟩ := hG _ hZmem
    obtain ⟨hrG, hr4, hr1⟩ := hlow _ hZmem (hZs1 i)
    have hZ0 : 0 < Zs i := zero_lt_one.trans_le (hZs1 i)
    set w : ℝ := if i < N then 2 * aZ (Zs (i + 1)) else l with hw
    set om : ℝ := if i < N then 65 * aZ (Zs i) else 2 * l with hom
    have hom0 : 0 ≤ om := by
      rw [hom]
      split
      · exact mul_nonneg (by norm_num) (har i).le
      · linarith
    have hderiv : ∀ k ≤ m₀ + d + 1, ∀ y, ‖iteratedFDeriv ℝ k
        (fun u => χ i (y + (Gl (Zs i)).L β e E K *ᵥ u)) 0‖ ≤ 2 * Cr := by
      intro k hk y
      have h1 := hramp z₀ L (aZ (Zs i)) y ((Gl (Zs i)).L β e E K) (har i) hr1
      by_cases h : i < N
      swap
      · simp only [hχ, h, ite_false, sub_zero]
        exact (h1.2 k hk 0).trans (by linarith)
      have h2 := hramp z₀ L (aZ (Zs (i + 1))) y ((Gl (Zs i)).L β e E K) (har (i + 1))
        (hr1.trans (haZmono _ _ hZ0.le (hZsmono i)))
      simp only [hχ, h, ite_true]
      have hk' : (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
      have e1 := iteratedFDeriv_sub_apply (x := (0 : Vec d)) (i := k)
        (h1.1.of_le hk').contDiffAt (h2.1.of_le hk').contDiffAt
      refine (le_of_eq (congrArg _ e1)).trans ((norm_sub_le _ _).trans ?_)
      rw [two_mul]
      exact add_le_add (h1.2 k hk 0) (h2.2 k hk 0)
    have hsupp : ∀ x y, χ i y • b' x y ≠ 0 →
        y ∈ innerBox z₀ L (aZ (Zs i)) ∩ collar z₀ L w := by
      intro x y hne
      obtain ⟨hχ0, hb0⟩ := smul_ne_zero_iff.1 hne
      by_cases h : i < N
      · simp only [hχ, h, ite_true] at hχ0
        simp only [hw, h, ite_true]
        have hmono := haZmono _ _ hZ0.le (hZsmono i)
        refine ⟨?_, ?_⟩
        · by_cases h1 : r i y = 0
          · rw [h1, zero_sub, neg_ne_zero] at hχ0
            exact innerBox_mono hmono (mem_innerBox_of_ramp_ne_zero (har _) hχ0)
          · exact mem_innerBox_of_ramp_ne_zero (har _) h1
        · by_contra hc'
          have h2 : y ∈ innerBox z₀ L (2 * aZ (Zs (i + 1))) := fun p =>
            (not_le.1 fun hp => hc' ⟨p, hp⟩).le
          have h3 : r (i + 1) y = 1 := ramp_eq_one (har _) h2
          have h4 : r i y = 1 := ramp_eq_one (har _) (innerBox_mono (by linarith) h2)
          rw [h3, h4, sub_self] at hχ0
          exact hχ0 rfl
      · simp only [hχ, h, ite_false, sub_zero] at hχ0
        simp only [hw, h, ite_false]
        refine ⟨mem_innerBox_of_ramp_ne_zero (har _) hχ0, ?_⟩
        by_contra hc'
        refine hb0 (hvan x y fun j => ?_)
        have h1 := not_le.1 fun hp => hc' ⟨(j, true), hp⟩
        have h2 := not_le.1 fun hp => hc' ⟨(j, false), hp⟩
        simp only [faceCoord, ite_true, Bool.false_eq_true, ite_false] at h1 h2
        exact ⟨by linarith, by linarith⟩
    have hwr : (innerBox z₀ L (aZ (Zs i)) ∩ collar z₀ L w).Nonempty → w + aZ (Zs i) ≤ om := by
      rintro ⟨q, hq, p, hp⟩
      by_cases h : i < N
      · simp only [hw, hom, h, ite_true]
        have h1 : aZ (Zs (i + 1)) ≤ 32 * aZ (Zs i) := by
          have h2 : Zs (i + 1) ^ (β + 1 / 2) ≤ 32 * Zs i ^ (β + 1 / 2) := by
            refine (Real.rpow_le_rpow (zero_le_one.trans (hZs1 _)) (hZs2 i) hβ.le).trans ?_
            rw [Real.mul_rpow zero_le_two hZ0.le]
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hZ0.le _)
            calc (2 : ℝ) ^ (β + 1 / 2) ≤ 2 ^ (5 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [hsh.le_four])
              _ = 32 := by
                  rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
                  norm_num
          simp only [haZ]
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg h2K0.le _)
        linarith
      · simp only [hw, hom, h, ite_false] at hp ⊢
        linarith [hq p]
    have hyp : ∀ y ∈ innerBox z₀ L 0, ∀ k ≤ m₀ + d + 1, ∀ j : Fin k → Fin d,
        ∫⁻ x, ENNReal.ofReal (F.form (coordDeriv ((Gl (Zs i)).L β e E K) j (b' x) y)) ∂V.law ≤
            ENNReal.ofReal X ∧
          lqNorm (1 + ζ) (fun x => ENNReal.ofReal
              (F.form (coordDeriv ((Gl (Zs i)).L β e E K) j (b' x) y))) V.law ≤
            ENNReal.ofReal ((2 * K * F.U) ^ M * X) := by
      intro y hy k hk j
      refine hbd _ hZmem k hk j y fun i' => ?_
      have h1 := mem_innerBox_iff.1 hy i'
      rw [add_zero, sub_zero] at h1
      exact h1
    obtain ⟨y, h, hym, hhm, hcor, hcost⟩ := hlev n S V K hn hK F (Gl (Zs i)) m κ₀ hm hW hred
      z₀ L X (aZ (Zs i)) w om (χ i) b' hL hX hbm hbc (hχs i) hderiv hsupp hom0 hwr hrG hr4 hyp
    refine ⟨y, h, hym, hhm, hcor, hcost.trans ?_⟩
    rw [lossFactor, ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h2K0.le _)
      (Real.rpow_nonneg hFU0.le _))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hU]
    have h1 : F.U / Zs i * om ≤ 65 * (2 * K) ^ C₁ * P := by
      have hΓ1 : (1 : ℝ) ≤ (2 * K) ^ C₁ := Real.one_le_rpow h2K hC₁0
      by_cases h : i < N
      · simp only [hom, h, ite_true]
        have h2 : F.U / Zs i * aZ (Zs i) ≤ (2 * K) ^ C₁ * F.U ^ (β + 1 / 2) := by
          have h3 : Zs i ^ (β + 1 / 2) = Zs i ^ (β - 1 / 2) * Zs i := by
            nth_rewrite 3 [← Real.rpow_one (Zs i)]
            rw [← Real.rpow_add hZ0]
            congr 1
            ring
          have h4 : F.U ^ (β + 1 / 2) = F.U ^ (β - 1 / 2) * F.U := by
            nth_rewrite 3 [← Real.rpow_one F.U]
            rw [← Real.rpow_add hFU0]
            congr 1
            ring
          have h5 : Zs i ≤ F.U := (min_le_right _ _).trans hZU
          have h6 : F.U / Zs i * aZ (Zs i) = (2 * K) ^ C₁ * (Zs i ^ (β - 1 / 2) * F.U) := by
            simp only [haZ, h3]
            field_simp
          rw [h6, h4]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hZ0.le h5 (by linarith [hsh.half_lt])) hFU0.le)
            (Real.rpow_nonneg h2K0.le _)
        calc F.U / Zs i * (65 * aZ (Zs i)) = 65 * (F.U / Zs i * aZ (Zs i)) := by ring
          _ ≤ 65 * ((2 * K) ^ C₁ * P) := by
              refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by norm_num)
              exact mul_le_mul_of_nonneg_left hUP (by linarith)
          _ = _ := by ring
      · have hiN' : i = N := le_antisymm hiN (not_lt.1 h)
        simp only [hom, h, ite_false]
        rw [hiN', hZsN]
        have h2 : F.U / Zmax * (2 * l) = 2 * (l * F.U / Zmax) := by ring
        rw [h2]
        refine mul_le_mul ?_ (le_add_of_nonneg_left (Real.rpow_nonneg hFU0.le _))
          (div_nonneg (mul_nonneg (by linarith) hFU0.le) hZmax0.le) (by positivity)
        linarith
    have e1 : F.U / Zs i * om * X * (L : ℝ) ^ (d - 1) = F.U / Zs i * om * Y := by
      rw [hY]
      ring
    rw [e1]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hY0) (mul_nonneg
      (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hFU0.le _))).trans (le_of_eq ?_)
    rw [hBl, Real.rpow_add h2K0 C₁]
    ring
  choose! yl hl' hym hhm hcor hcost using hlevel
  -- the piece near the boundary
  set ζ₀ : Vec d → ℝ := fun y => 1 - r 0 y with hζ₀
  set b₀ : Sample d S → Vec d → BlockVec d := fun x v => ζ₀ v • b' x v with hb₀
  have hb₀m : ∀ v, Measurable fun x => b₀ x v := fun v => (hbm v).const_smul (ζ₀ v)
  have hzm : AEStronglyMeasurable (fun _ : Sample d S => (0 : ℝ)) V.law :=
    aestronglyMeasurable_const
  have hflatm : ∀ z, AEMeasurable (fun x => loadPrice F x (b₀ x) 0 0 z) V.law := fun z =>
    aemeasurable_loadPrice hF (b := b₀) (y := fun _ => 0) (h := fun _ => 0) hb₀m
      (fun _ => measurable_const) (fun _ _ => measurable_const)
      (.of_forall fun _ _ => by simp [IsZeroTotal]) z
  set Bf : ℝ := 6 * d * Cf * (2 * K) ^ (max cm 0 + Cw + C₁) * F.U ^ (δ / 2) with hBf
  set F₀ : Sample d S → ℝ≥0∞ := fun x => ∑ z ∈ cubeCells z₀ L,
    ENNReal.ofReal (V.weight (x z) ^ a) * loadPrice F x (b₀ x) 0 0 z with hF₀
  have hwm : ∀ z : Fin d → ℤ, Measurable fun x : Sample d S =>
      ENNReal.ofReal (V.weight (x z) ^ a) := fun z => LocalMin.measurable_weight_at hV z a
  have hF₀m : AEMeasurable F₀ V.law :=
    Finset.aemeasurable_fun_sum _ fun z _ => (hwm z).aemeasurable.mul (hflatm z)
  have hflatcost : ∫⁻ x, F₀ x ∂V.law ≤ ENNReal.ofReal (Bf * (P * Y)) := by
    classical
    set a1 : ℝ := aZ 1 with ha1
    have ha11 : 1 ≤ a1 := haZ1 1 le_rfl
    have ha1e : a1 = (2 * K) ^ C₁ := by simp only [ha1, haZ, Real.one_rpow, mul_one]
    set T₀ : Finset (Fin d → ℤ) :=
      (cubeCells z₀ L).filter fun z => intVec z ∈ collar z₀ L (2 * a1) with hT₀
    set cf : ℝ := Cf * (2 * K) ^ max cm 0 * F.U with hcf
    have hcf0 : 0 ≤ cf := mul_nonneg (mul_nonneg hCf (Real.rpow_nonneg h2K0.le _)) hFU0.le
    set Gz : (Fin d → ℤ) → Sample d S → ℝ≥0∞ := fun z x =>
      ENNReal.ofReal (F.form (b' x (intVec z))) with hGz
    have hGzm : ∀ z, Measurable (Gz z) := fun z =>
      ((CompactK5.measurable_form F).comp (hbm _)).ennreal_ofReal
    have hpt : ∀ᵐ x ∂V.law, F₀ x ≤ ∑ z ∈ T₀, ENNReal.ofReal cf *
        (ENNReal.ofReal (V.weight (x z) ^ (a + af)) * Gz z x) := by
      filter_upwards [hflat n S V F hF, hV.one_le_weight,
        CompactK2.ae_isNetwork_isIrreducible hF] with x hfx hwx hnx
      have hsU : 0 < √F.U := Real.sqrt_pos.2 hFU0
      have hzero : ∀ z ∈ cubeCells z₀ L, z ∉ T₀ →
          ENNReal.ofReal (V.weight (x z) ^ a) * loadPrice F x (b₀ x) 0 0 z = 0 := by
        intro z hz hz'
        have h1 : intVec z ∈ innerBox z₀ L (2 * a1) := fun p =>
          (not_le.1 fun hp => hz' (Finset.mem_filter.2 ⟨hz, p, hp⟩)).le
        have h2 : r 0 (intVec z) = 1 := by
          have h3 : aZ (Zs 0) = a1 := by rw [hZs0]
          exact ramp_eq_one (har 0) (by rwa [h3])
        have h4 : b₀ x (intVec z) = 0 := by simp only [hb₀, hζ₀, h2, sub_self, zero_smul]
        have hn' : IsNetwork (F.field x z) := (hnx z).1.smul (inv_nonneg.2 hsU.le)
        have h5 : loadPrice F x (b₀ x) 0 0 z = 0 := by
          have e1 : (cellFlatVolt (0 : BlockVec d).1 : Terminal d n → ℝ) = 0 := by
            funext e'
            simp [cellFlatVolt, vecDot]
          have e2 : (flatCurrent (0 : BlockVec d).2 : Terminal d n → ℝ) = 0 := by
            funext e'
            simp [flatCurrent, vecDot]
          have e3 : cellVolt (0 : Contact d n → ℝ) z = 0 := rfl
          rw [loadPrice, h4, e1, e2, e3, add_zero, Pi.zero_apply, add_zero, unitPrice, smul_zero,
            LocalMin.price_zero_zero, ENNReal.ofReal_zero]
        rw [h5, mul_zero]
      simp only [hF₀]
      rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero]
      refine Finset.sum_le_sum fun z _ => ?_
      have hH1 := hwx z
      have hH0 : 0 < V.weight (x z) := zero_lt_one.trans_le hH1
      have hθ0 : 0 ≤ ζ₀ (intVec z) := sub_nonneg.2 (ramp_le_one _ _)
      have hθ1 : ζ₀ (intVec z) ≤ 1 := sub_le_self _ (ramp_nonneg _ _)
      have hsm : ∀ p : Vec d, vecNormSq (ζ₀ (intVec z) • p) ≤ vecNormSq p := by
        intro p
        have h1 : vecNormSq (ζ₀ (intVec z) • p) = ζ₀ (intVec z) ^ 2 * vecNormSq p := by
          simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [h1]
        exact mul_le_of_le_one_left (vecNormSq_nonneg _) (pow_le_one₀ hθ0 hθ1)
      have hform' := (hform n S V K hn hK hV F hF).1 (b' x (intVec z))
      have hprice : unitPrice F.U (F.field x z) (cellFlatVolt (b₀ x (intVec z)).1)
          (flatCurrent (b₀ x (intVec z)).2) ≤
          V.weight (x z) ^ af * (cf * F.form (b' x (intVec z))) := by
        refine (hfx z hH1 _ _).trans ?_
        rw [mul_comm Cf, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hH0.le _)
        rw [hcf, mul_assoc, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hCf
        refine (add_le_add (hsm _) (hsm _)).trans (hform'.2.trans ?_)
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le h2K (le_max_left _ _))
          (mul_nonneg hFU0.le hform'.1)
      have h0 : cellVolt (0 : Contact d n → ℝ) z = 0 := rfl
      rw [loadPrice, h0, add_zero, Pi.zero_apply, add_zero]
      refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal hprice) _).trans (le_of_eq ?_)
      simp only [hGz]
      have h1 := Real.rpow_nonneg hH0.le a
      have h2 := Real.rpow_nonneg hH0.le af
      have h3 := Real.rpow_nonneg hH0.le (a + af)
      rw [← ENNReal.ofReal_mul h3, ← ENNReal.ofReal_mul hcf0, ← ENNReal.ofReal_mul h1,
        Real.rpow_add hH0]
      congr 1
      ring
    have hmean : ∀ z ∈ T₀, ∫⁻ x, ENNReal.ofReal (V.weight (x z) ^ (a + af)) * Gz z x ∂V.law ≤
        ENNReal.ofReal ((2 * K) ^ Cw * F.U ^ (δ / 2)) * ENNReal.ofReal X := by
      intro z hz
      have hz1 : z ∈ cubeCells z₀ L := (Finset.mem_filter.1 hz).1
      have hbox : ∀ i', (z₀ i' : ℝ) - 1 / 2 ≤ intVec z i' ∧
          intVec z i' ≤ z₀ i' + L - 1 / 2 := by
        intro i'
        have h1 := mem_innerBox_iff.1 (intVec_mem_innerBox_iff.2 hz1) i'
        rwa [add_zero, sub_zero] at h1
      have h1 := hbd Zmax (Or.inl rfl) 0 (Nat.zero_le _) Fin.elim0 (intVec z) hbox
      simp only [coordDeriv_zero] at h1
      exact hweight d S V K F.U hV hK1 hFU z X (Gz z) (hGzm z) h1.1 h1.2
    have hcard : (T₀.card : ℝ) ≤ 6 * d * a1 * (L : ℝ) ^ (d - 1) := by
      have h1 := card_collar_le (z₀ := z₀) (L := L) hL (w := 2 * a1) (by linarith) T₀
        fun z hz => Finset.mem_filter.1 hz
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have h2 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      nlinarith only [h2, ha11]
    refine (lintegral_mono_ae hpt).trans ?_
    have hTm : ∀ z ∈ T₀, AEMeasurable (fun x => ENNReal.ofReal cf *
        (ENNReal.ofReal (V.weight (x z) ^ (a + af)) * Gz z x)) V.law := fun z _ =>
      (((LocalMin.measurable_weight_at hV z (a + af)).mul (hGzm z)).const_mul _).aemeasurable
    rw [lintegral_finsetSum' _ hTm]
    have hterm : ∀ z ∈ T₀, ∫⁻ x, ENNReal.ofReal cf *
        (ENNReal.ofReal (V.weight (x z) ^ (a + af)) * Gz z x) ∂V.law ≤
        ENNReal.ofReal (cf * ((2 * K) ^ Cw * F.U ^ (δ / 2)) * X) := by
      intro z hz
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul_right (hmean z hz) _).trans (le_of_eq ?_)
      have h1 : 0 ≤ (2 * K) ^ Cw * F.U ^ (δ / 2) :=
        mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hFU0.le _)
      rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul hcf0, ← mul_assoc]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 0 ≤ cf * ((2 * K) ^ Cw * F.U ^ (δ / 2)) * X :=
      mul_nonneg (mul_nonneg hcf0 (mul_nonneg (Real.rpow_nonneg h2K0.le _)
        (Real.rpow_nonneg hFU0.le _))) hX.le
    refine (mul_le_mul_of_nonneg_right hcard h1).trans ?_
    have h2 : F.U ≤ P := by
      refine le_trans ?_ hUP
      nth_rewrite 1 [← Real.rpow_one F.U]
      exact Real.rpow_le_rpow_of_exponent_le hFU (by linarith [hsh.half_lt])
    have e1 : 6 * d * a1 * (L : ℝ) ^ (d - 1) * (cf * ((2 * K) ^ Cw * F.U ^ (δ / 2)) * X) =
        Bf * (F.U * Y) := by
      rw [hBf, hcf, hY, ha1e, Real.rpow_add h2K0 (max cm 0 + Cw), Real.rpow_add h2K0 (max cm 0)]
      ring
    rw [e1]
    have hBf0 : 0 ≤ Bf := mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hCf)
      (Real.rpow_nonneg h2K0.le _)) (Real.rpow_nonneg hFU0.le _)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hY0) hBf0
  -- the sum of the pieces
  set R : Finset ℕ := Finset.range (N + 1) with hR
  refine ⟨fun x => ∑ i ∈ R, yl i x, fun x => ∑ i ∈ R, hl' i x, fun y' => ?_, fun z e' => ?_,
    ?_, ?_⟩
  · simp only [Finset.sum_apply]
    exact Finset.measurable_fun_sum _ fun i hi => hym i hi y'
  · simp only [Finset.sum_apply]
    exact Finset.measurable_fun_sum _ fun i hi => hhm i hi z e'
  · filter_upwards [(Finset.eventually_all R).2 hcor] with x hx
    have h1 := CompactK2.isCorrection_smul_sum R 1 hx
    simpa only [one_smul] using h1
  set Fl : ℕ → Sample d S → ℝ≥0∞ := fun i x => ∑ z ∈ cubeCells z₀ L,
    ENNReal.ofReal (V.weight (x z) ^ a) *
      loadPrice F x (fun v => χ i v • b' x v) (yl i x) (hl' i x) z with hFl
  have hFlm : ∀ i ∈ R, AEMeasurable (Fl i) V.law := by
    intro i hi
    refine Finset.aemeasurable_fun_sum _ fun z _ => (hwm z).aemeasurable.mul ?_
    refine aemeasurable_loadPrice hF (fun v => (hbm v).const_smul (χ i v)) (hym i hi)
      (hhm i hi) ?_ z
    filter_upwards [hcor i hi] with x hx z'
    exact hx.isCurrentField.1 z'
  have hFlcost : ∀ i ∈ R, ∫⁻ x, Fl i x ∂V.law ≤ ENNReal.ofReal (Bl * (P * Y)) := by
    intro i hi
    refine le_trans (lintegral_mono fun x => ?_) (hcost i hi)
    exact (Finset.sum_le_sum fun z _ => mul_le_mul_right le_self_add _).trans
      (ENNReal.sum_le_tsum _)
  have hpt : ∀ᵐ x ∂V.law, ∑ z ∈ cubeCells z₀ L, ENNReal.ofReal (V.weight (x z) ^ a) *
      loadPrice F x (b' x) (∑ i ∈ R, yl i x) (∑ i ∈ R, hl' i x) z ≤
      (N + 2 : ℕ) * (F₀ x + ∑ i ∈ R, Fl i x) := by
    filter_upwards [(Finset.eventually_all R).2 hcor,
      CompactK2.ae_isNetwork_isIrreducible hF] with x hx hnx
    have hsU : 0 < √F.U := Real.sqrt_pos.2 hFU0
    simp only [hF₀, hFl]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [← Finset.mul_sum, ← mul_add, mul_left_comm]
    refine mul_le_mul_right ?_ _
    have hn' : IsNetwork (F.field x z) := (hnx z).1.smul (inv_nonneg.2 hsU.le)
    have hi' : IsIrreducible (F.field x z) :=
      CompactK2.isIrreducible_smul (hnx z).2 (inv_ne_zero hsU.ne')
    have hdec : b' x (intVec z) = b₀ x (intVec z) +
        ∑ i ∈ R, (fun v => χ i v • b' x v) (intVec z) := by
      simp only [hb₀, hζ₀, hR]
      rw [← Finset.sum_smul, hsumχ, ← add_smul, sub_add_cancel, one_smul]
    have h := loadPrice_add_sum_le hn' hi' R (b := b' x) (b₀ := b₀ x)
      (bs := fun i v => χ i v • b' x v) hdec (fun i => yl i x) (fun i => hl' i x)
      (fun i hi => (hx i hi).isCurrentField.1 z)
    have e1 : R.card + 1 = N + 2 := by rw [hR, Finset.card_range]
    rwa [e1] at h
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _), lintegral_add_left' hF₀m,
    lintegral_finsetSum' _ hFlm]
  refine (mul_le_mul_right (add_le_add hflatcost (Finset.sum_le_sum hFlcost)) _).trans ?_
  have hBf0 : 0 ≤ Bf := mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hCf)
    (Real.rpow_nonneg h2K0.le _)) (Real.rpow_nonneg hFU0.le _)
  have hBl0 : 0 ≤ Bl := mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg h2K0.le _))
    (Real.rpow_nonneg hFU0.le _)
  have hPY : 0 ≤ P * Y := mul_nonneg hP0 hY0
  rw [Finset.sum_const, hR, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast (N + 1),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_add (mul_nonneg hBf0 hPY) (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg hBl0 hPY)), ← ENNReal.ofReal_natCast (N + 2),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), lossFactor,
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h2K0.le _)
      (Real.rpow_nonneg hFU0.le _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have ePY : (F.U ^ (β + 1 / 2) + l * F.U / Zmax) * X * (L : ℝ) ^ (d - 1) = P * Y := by
    rw [hP, hY]
    ring
  rw [ePY]
  -- the number of levels
  have hNle : ((N + 2 : ℕ) : ℝ) ≤ (2 / ε + 3) * F.U ^ ε := by
    have h1 : (N : ℝ) < Real.logb 2 Zmax + 1 :=
      Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_two hZmax)
    have h2 : Real.logb 2 Zmax ≤ 2 * Real.log F.U := by
      have h3 : 0 ≤ Real.log F.U := Real.log_nonneg hFU
      have h4 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have := Real.log_two_gt_d9
        linarith
      rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
      refine (Real.log_le_log hZmax0 hZU).trans ?_
      nlinarith only [h3, h4]
    have h5 := Real.log_le_rpow_div hFU0.le hε0
    have h6 : (1 : ℝ) ≤ F.U ^ ε := Real.one_le_rpow hFU hε0.le
    have h7 : 2 * (F.U ^ ε / ε) = 2 / ε * F.U ^ ε := by ring
    push_cast
    nlinarith only [h1, h2, h5, h6, h7]
  have hNN : ((N + 1 : ℕ) : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
  have h1N : (1 : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hsum : ((N + 2 : ℕ) : ℝ) * (Bf * (P * Y) + ((N + 1 : ℕ) : ℝ) * (Bl * (P * Y))) ≤
      ((N + 2 : ℕ) : ℝ) ^ 2 * (Bf + Bl) * (P * Y) := by
    have h1 : Bf * (P * Y) ≤ ((N + 2 : ℕ) : ℝ) * (Bf * (P * Y)) :=
      le_mul_of_one_le_left (mul_nonneg hBf0 hPY) h1N
    have h2 : ((N + 1 : ℕ) : ℝ) * (Bl * (P * Y)) ≤ ((N + 2 : ℕ) : ℝ) * (Bl * (P * Y)) :=
      mul_le_mul_of_nonneg_right hNN (mul_nonneg hBl0 hPY)
    refine (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (Nat.cast_nonneg _)).trans
      (le_of_eq ?_)
    ring
  refine hsum.trans (mul_le_mul_of_nonneg_right ?_ hPY)
  set E₁ : ℝ := max cm 0 + Cw + C₁ + CR with hE₁
  have hBB : Bf + Bl ≤ (6 * d * Cf + 65) * (2 * K) ^ E₁ * F.U ^ (δ / 2) := by
    have h1 : (2 * K) ^ (max cm 0 + Cw + C₁) ≤ (2 * K) ^ E₁ :=
      Real.rpow_le_rpow_of_exponent_le h2K (by linarith)
    have h2 : (2 * K) ^ (C₁ + CR) ≤ (2 * K) ^ E₁ := by
      refine Real.rpow_le_rpow_of_exponent_le h2K ?_
      have := le_max_right cm 0
      linarith
    have h3 : Bf ≤ 6 * d * Cf * (2 * K) ^ E₁ * F.U ^ (δ / 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (mul_nonneg (by positivity) hCf))
        (Real.rpow_nonneg hFU0.le _)
    have h4 : Bl ≤ 65 * (2 * K) ^ E₁ * F.U ^ (δ / 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num))
        (Real.rpow_nonneg hFU0.le _)
    refine (add_le_add h3 h4).trans (le_of_eq ?_)
    ring
  have hDK : D ≤ (2 * K) ^ D := CompactK2.le_two_mul_rpow hK1 hD0
  have hsq : ((N + 2 : ℕ) : ℝ) ^ 2 ≤ (2 / ε + 3) ^ 2 * F.U ^ (δ / 2) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hNle 2).trans (le_of_eq ?_)
    rw [mul_pow, ← Real.rpow_natCast (F.U ^ ε), ← Real.rpow_mul hFU0.le]
    congr 2
    rw [hε]
    push_cast
    ring
  have hUU : F.U ^ (δ / 2) * F.U ^ (δ / 2) = F.U ^ δ := by
    rw [← Real.rpow_add hFU0, add_halves]
  have htot : ((N + 2 : ℕ) : ℝ) ^ 2 * (Bf + Bl) ≤
      D * ((2 * K) ^ E₁ * F.U ^ δ) := by
    refine (mul_le_mul hsq hBB (add_nonneg hBf0 hBl0)
      (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hFU0.le _))).trans (le_of_eq ?_)
    rw [hD, ← hUU]
    ring
  have e2 : D + E₁ = D + max cm 0 + Cw + C₁ + CR := by
    rw [hE₁]
    ring
  have hfin := mul_le_mul_of_nonneg_right hDK
    (mul_nonneg (Real.rpow_nonneg h2K0.le E₁) (Real.rpow_nonneg hFU0.le δ))
  refine htot.trans (hfin.trans (le_of_eq ?_))
  rw [← mul_assoc, ← Real.rpow_add h2K0, e2]

end HDHC
