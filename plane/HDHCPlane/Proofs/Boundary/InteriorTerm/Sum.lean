import HDHCPlane.Proofs.Boundary.InteriorTerm.Weights
import HDHCPlane.Proofs.Boundary.BoundaryTerms.Cells
import HDHCPlane.Proofs.Boundary.BoundaryTerms.Moments
import HDHC.Defs.SanityField
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lemma `l:int`: the moments of the weights and the sum over the cells

`𝔼 H_n Y_n² ≤ C Λ^m s_n^{-27/25}`, and `∑_n s_n^{-27/25} ≤ C L` since `s_n` is at least a third of
the distance to the boundary.
-/

open MeasureTheory Set
open scoped ENNReal

namespace HDHC.Plane.P12

variable {c : Consts} {M : ℝ≥0∞ → ℝ} {Λ s Cd : ℝ} {P : Measure (CoeffSpace 2)} {D : HomData}

/-- `∑_{n ∈ idx M₀} s_n^{-p} ≤ C (2 M₀ + 1)` if `p > 1` and `s_n` is at least a third of the number
of cells between `n` and the boundary. -/
theorem sum_rpow_neg_le {p : ℝ} (hp : 1 < p) :
    ∃ Z : ℝ, 0 ≤ Z ∧ ∀ (M₀ : ℕ) (s : (Fin 2 → ℤ) → ℝ),
      (∀ n ∈ idx M₀, ∃ j, ((M₀ : ℝ) - |(n j : ℝ)| + 1) / 3 ≤ s n) →
      ∑ n ∈ idx M₀, s n ^ (-p) ≤ Z * (2 * M₀ + 1) := by
  have hsum : Summable fun i : ℕ => ((i : ℝ) + 1) ^ (-p) := by
    have := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (neg_lt_neg hp))
    simpa only [Nat.cast_add, Nat.cast_one] using this
  set T := ∑' i : ℕ, ((i : ℝ) + 1) ^ (-p) with hT
  have hT0 : 0 ≤ T := tsum_nonneg fun i => Real.rpow_nonneg (by positivity) _
  have h3 : (0 : ℝ) ≤ 3 ^ p := Real.rpow_nonneg (by norm_num) _
  refine ⟨3 ^ p * (4 * T), mul_nonneg h3 (mul_nonneg (by norm_num) hT0), fun M₀ s hs => ?_⟩
  set g : ℤ → ℝ := fun k => ((M₀ : ℝ) - |(k : ℝ)| + 1) ^ (-p) with hg
  set I := Finset.Icc (-(M₀ : ℤ)) M₀ with hI
  have hpos : ∀ k ∈ I, 0 < (M₀ : ℝ) - |(k : ℝ)| + 1 := by
    intro k hk
    rw [hI, Finset.mem_Icc] at hk
    have : |(k : ℝ)| ≤ M₀ := abs_le.2 ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
    linarith
  have g0 : ∀ k ∈ I, 0 ≤ g k := fun k hk => Real.rpow_nonneg (hpos k hk).le _
  have hgI : ∑ k ∈ I, g k ≤ 2 * T := by
    set R := Finset.range (M₀ + 1) with hR
    set e₁ : ℕ → ℤ := fun i => (M₀ : ℤ) - i with he₁
    set e₂ : ℕ → ℤ := fun i => -((M₀ : ℤ) - i) with he₂
    have hsub : I ⊆ R.image e₁ ∪ R.image e₂ := by
      intro k hk
      rw [hI, Finset.mem_Icc] at hk
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      rcases le_total 0 k with h | h
      · refine Or.inl ⟨((M₀ : ℤ) - k).toNat, Finset.mem_range.2 (by omega), ?_⟩
        simp only [he₁]
        omega
      · refine Or.inr ⟨((M₀ : ℤ) + k).toNat, Finset.mem_range.2 (by omega), ?_⟩
        simp only [he₂]
        omega
    have hval : ∀ i ∈ R, g (e₁ i) = ((i : ℝ) + 1) ^ (-p) ∧ g (e₂ i) = ((i : ℝ) + 1) ^ (-p) := by
      intro i hi
      rw [hR, Finset.mem_range] at hi
      have hle : (i : ℝ) ≤ M₀ := by exact_mod_cast Nat.lt_succ_iff.1 hi
      have h1 : |((e₁ i : ℤ) : ℝ)| = (M₀ : ℝ) - i := by
        simp only [he₁, Int.cast_sub, Int.cast_natCast]
        exact abs_of_nonneg (by linarith)
      have h2 : |((e₂ i : ℤ) : ℝ)| = (M₀ : ℝ) - i := by
        simp only [he₂, Int.cast_neg, Int.cast_sub, Int.cast_natCast, abs_neg]
        exact abs_of_nonneg (by linarith)
      have e : (M₀ : ℝ) - ((M₀ : ℝ) - i) + 1 = i + 1 := by ring
      simp only [hg, h1, h2, e, and_self]
    have mem : ∀ e : ℕ → ℤ, (e = e₁ ∨ e = e₂) → ∀ k ∈ R.image e, 0 ≤ g k := by
      intro e he k hk
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
      rcases he with rfl | rfl
      · rw [(hval i hi).1]; exact Real.rpow_nonneg (by positivity) _
      · rw [(hval i hi).2]; exact Real.rpow_nonneg (by positivity) _
    have part : ∀ e : ℕ → ℤ, (e = e₁ ∨ e = e₂) → ∑ k ∈ R.image e, g k ≤ T := by
      intro e he
      refine (Finset.sum_image_le_of_nonneg (mem e he)).trans ?_
      have h : ∑ i ∈ R, g (e i) = ∑ i ∈ R, ((i : ℝ) + 1) ^ (-p) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rcases he with rfl | rfl
        exacts [(hval i hi).1, (hval i hi).2]
      rw [h]
      exact hsum.sum_le_tsum R fun i _ => Real.rpow_nonneg (by positivity) _
    have hnn : ∀ k ∈ R.image e₁ ∪ R.image e₂, 0 ≤ g k := by
      intro k hk
      rcases Finset.mem_union.1 hk with h | h
      exacts [mem e₁ (Or.inl rfl) k h, mem e₂ (Or.inr rfl) k h]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => hnn k hk).trans ?_
    have h1 := Finset.sum_union_inter (s₁ := R.image e₁) (s₂ := R.image e₂) (f := g)
    have h2 : 0 ≤ ∑ k ∈ R.image e₁ ∩ R.image e₂, g k :=
      Finset.sum_nonneg fun k hk => hnn k (Finset.mem_union_left _ (Finset.mem_inter.1 hk).1)
    linarith [part e₁ (Or.inl rfl), part e₂ (Or.inr rfl)]
  have term : ∀ n ∈ idx M₀, s n ^ (-p) ≤ 3 ^ p * ∑ j, g (n j) := by
    intro n hn
    obtain ⟨j, hj⟩ := hs n hn
    have hmem : ∀ i, n i ∈ I := fun i => Finset.mem_Icc.2 (mem_idx.1 hn i)
    have h1 := hpos _ (hmem j)
    have h2 : s n ^ (-p) ≤ (((M₀ : ℝ) - |(n j : ℝ)| + 1) / 3) ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hj (by linarith)
    have h4 : (((M₀ : ℝ) - |(n j : ℝ)| + 1) / 3) ^ (-p) = 3 ^ p * g (n j) := by
      rw [Real.div_rpow h1.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
        div_inv_eq_mul, mul_comm]
    refine (h2.trans_eq h4).trans (mul_le_mul_of_nonneg_left ?_ h3)
    exact Finset.single_le_sum (f := fun i => g (n i)) (fun i _ => g0 _ (hmem i))
      (Finset.mem_univ j)
  refine (Finset.sum_le_sum term).trans ?_
  have h4 : ∑ n ∈ idx M₀, ∑ j, g (n j) = 2 * (2 * M₀ + 1) * ∑ k ∈ I, g k := by
    rw [Finset.sum_comm]
    have hc : I.card = 2 * M₀ + 1 := by
      rw [hI, Int.card_Icc]
      omega
    have h : ∀ j : Fin 2, ∑ n ∈ idx M₀, g (n j) = (2 * M₀ + 1) * ∑ k ∈ I, g k := by
      intro j
      rw [idx, Fintype.sum_piFinset_apply g, ← hI, hc]
      simp
    simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [← Finset.mul_sum, h4]
  have h5 := mul_le_mul_of_nonneg_left hgI (show (0 : ℝ) ≤ 2 * (2 * M₀ + 1) by positivity)
  refine (mul_le_mul_of_nonneg_left h5 h3).trans (le_of_eq ?_)
  ring

/-- `𝔼 |H(τ_n 𝐚)| Y_n² ≤ C Λ^m s^{-27/25}`. -/
theorem lintegral_H_Y_le (hA : AverageMeasurable.Stmt) (hc : c.IsValid)
    (hD : IsHomLaw c M Λ P D) (hq : IsShape D.q Λ) (hΛ : 1 ≤ Λ) (hCd : 1 ≤ Cd) {m : ℕ}
    (hDec : ∀ (r : ℝ) (y : Vec 2), 1 ≤ r →
      ∫⁻ a, ENNReal.ofReal (opNorm (D.V r y a) ^ 2 + opNorm (D.W r y a) ^ 2) ∂P ≤
          ENNReal.ofReal (Cd * Λ ^ m * r ^ (-(6 / 5) : ℝ)) ∧
        ∫⁻ a, ENNReal.ofReal (opNorm (D.V r y a) ^ 4 + opNorm (D.W r y a) ^ 4) ∂P ≤
          ENNReal.ofReal (Cd * Λ ^ m))
    (hs : 2 ≤ s) (n : Fin 2 → ℤ) (y : Vec 2) :
    ∫⁻ a, ENNReal.ofReal (|D.H (translateCoeff n a)| * cellY D s y a ^ 2) ∂P ≤
      ENNReal.ofReal (Cd * Λ ^ m * (64 + 2048 * max (M 20) 0 ^ 10) *
        s ^ (-(27 / 25) : ℝ)) := by
  have hP := hD.isProbabilityMeasure
  have hs0 : 0 < s := by linarith
  set MH := max (M 20) 0 with hMH
  have hMH0 : 0 ≤ MH := le_max_right _ _
  set C := Cd * Λ ^ m with hC
  have hC1 : 1 ≤ C := one_le_mul_of_one_le_of_one_le hCd (one_le_pow₀ hΛ)
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  set r := √(s ^ 2 / 2) with hr
  have hr1 : 1 ≤ r := by
    refine Real.one_le_sqrt.2 ?_
    nlinarith
  set ρ := r ^ (-(6 / 5) : ℝ) with hρ
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg (by positivity) _
  have hρs : ρ ≤ 2 * s ^ (-(6 / 5) : ℝ) := by
    have e : r = s * (√2)⁻¹ := by
      rw [hr, Real.sqrt_div' _ zero_le_two, Real.sqrt_sq hs0.le, div_eq_mul_inv]
    have h2 : (√2)⁻¹ ^ (-(6 / 5) : ℝ) ≤ 2 := by
      rw [Real.inv_rpow (Real.sqrt_nonneg _), ← Real.rpow_neg (Real.sqrt_nonneg _), neg_neg,
        Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two]
      refine (Real.rpow_le_rpow_of_exponent_le one_le_two (show
        (1 / 2 : ℝ) * (6 / 5) ≤ 1 by norm_num)).trans_eq (Real.rpow_one 2)
    rw [hρ, e, Real.mul_rpow hs0.le (inv_nonneg.2 (Real.sqrt_nonneg _)), mul_comm 2]
    exact mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hs0.le _)
  have mY : Measurable (cellY D s y) := measurable_cellY hA hc hD hs0 y
  have Y0 : ∀ a, 0 ≤ cellY D s y a := fun a => cellY_nonneg hq hs0 y a
  have mH : Measurable fun a => |D.H (translateCoeff n a)| :=
    continuous_abs.measurable.comp (hD.measurable_H.comp (measurable_translateCoeff n))
  set h : CoeffSpace 2 → ℝ≥0∞ := fun a => ENNReal.ofReal |D.H (translateCoeff n a)| with hh
  set Y : CoeffSpace 2 → ℝ≥0∞ := fun a => ENNReal.ofReal (cellY D s y a) with hY
  have hm : Measurable h := mH.ennreal_ofReal
  have Ym : Measurable Y := mY.ennreal_ofReal
  have hY2 : ∫⁻ a, Y a ^ 2 ∂P ≤ ENNReal.ofReal (64 * C * s ^ (-(6 / 5) : ℝ)) := by
    refine le_trans (lintegral_cellY_pow_le hA hc hD hq hs0 y two_ne_zero
      (B := ENNReal.ofReal (32 * (C * ρ))) fun z => ?_) (ENNReal.ofReal_le_ofReal ?_)
    · have h1 := (hDec r z hr1).1
      calc ∫⁻ a, ENNReal.ofReal (devSum D r z a) ^ 2 ∂P
          ≤ ∫⁻ a, ENNReal.ofReal 32 *
              ENNReal.ofReal (opNorm (D.V r z a) ^ 2 + opNorm (D.W r z a) ^ 2) ∂P := by
            refine lintegral_mono fun a => ?_
            rw [← ENNReal.ofReal_pow (devSum_nonneg _ _ _ _),
              ← ENNReal.ofReal_mul (by norm_num)]
            exact ENNReal.ofReal_le_ofReal (devSum_pow_le D r z a).1
        _ ≤ ENNReal.ofReal 32 * ENNReal.ofReal (C * ρ) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact mul_le_mul_right h1 _
        _ = ENNReal.ofReal (32 * (C * ρ)) := by rw [← ENNReal.ofReal_mul (by norm_num)]
    · have := mul_le_mul_of_nonneg_left hρs (show 0 ≤ 32 * C by positivity)
      linarith
  have hY4 : ∫⁻ a, Y a ^ 4 ∂P ≤ ENNReal.ofReal (2048 * C) := by
    refine lintegral_cellY_pow_le hA hc hD hq hs0 y four_ne_zero fun z => ?_
    have h1 := (hDec r z hr1).2
    calc ∫⁻ a, ENNReal.ofReal (devSum D r z a) ^ 4 ∂P
        ≤ ∫⁻ a, ENNReal.ofReal 2048 *
            ENNReal.ofReal (opNorm (D.V r z a) ^ 4 + opNorm (D.W r z a) ^ 4) ∂P := by
          refine lintegral_mono fun a => ?_
          rw [← ENNReal.ofReal_pow (devSum_nonneg _ _ _ _),
            ← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (devSum_pow_le D r z a).2
      _ ≤ ENNReal.ofReal 2048 * ENNReal.ofReal C := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul_right h1 _
      _ = ENNReal.ofReal (2048 * C) := by rw [← ENNReal.ofReal_mul (by norm_num)]
  have hH : ∫⁻ a, h a ^ 20 ∂P ≤ ENNReal.ofReal MH ^ 20 := by
    have h0 : ∫⁻ a, ENNReal.ofReal |D.H a| ^ 20 ∂P ≤ ENNReal.ofReal MH ^ 20 := by
      have hHa : Measurable fun a => |D.H a| := continuous_abs.measurable.comp hD.measurable_H
      refine lintegral_pow_le hHa (fun _ => abs_nonneg _) (by norm_num) ?_
      have := hD.moment_H 20 (by norm_num) (by simp)
      simp only [← Real.norm_eq_abs, eLpNorm_norm _ hD.measurable_H.aestronglyMeasurable]
      exact_mod_cast this
    have hmp : MeasurePreserving (translateCoeff (d := 2) n) P P :=
      ⟨measurable_translateCoeff n, hD.isStationary n⟩
    have hf : Measurable fun a => ENNReal.ofReal |D.H a| ^ 20 :=
      ((continuous_abs.measurable.comp hD.measurable_H).ennreal_ofReal).pow_const 20
    exact (hmp.lintegral_comp hf).le.trans h0
  set lam := s ^ (3 / 25 : ℝ) with hlam
  have hlam0 : 0 < lam := Real.rpow_pos_of_pos hs0 _
  have point : ∀ a, ENNReal.ofReal (|D.H (translateCoeff n a)| * cellY D s y a ^ 2) ≤
      ENNReal.ofReal lam * Y a ^ 2 + ENNReal.ofReal (lam ^ 9)⁻¹ * (h a ^ 10 * Y a ^ 2) := by
    intro a
    set x := |D.H (translateCoeff n a)| with hx
    have hx0 : 0 ≤ x := abs_nonneg _
    have key : x ≤ lam + (lam ^ 9)⁻¹ * x ^ 10 := by
      have h9 : 0 < lam ^ 9 := pow_pos hlam0 _
      rcases le_total x lam with hle | hle
      · exact le_add_of_le_of_nonneg hle (mul_nonneg (inv_nonneg.2 h9.le) (pow_nonneg hx0 _))
      · refine le_add_of_nonneg_of_le hlam0.le ?_
        rw [le_inv_mul_iff₀ h9, pow_succ x 9]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlam0.le hle 9) hx0
    have e : h a = ENNReal.ofReal x := rfl
    have e' : Y a = ENNReal.ofReal (cellY D s y a) := rfl
    have h9 : 0 ≤ (lam ^ 9)⁻¹ := inv_nonneg.2 (pow_nonneg hlam0.le _)
    rw [e, e', ← ENNReal.ofReal_pow (Y0 a), ← ENNReal.ofReal_pow hx0,
      ← ENNReal.ofReal_mul hlam0.le, ← ENNReal.ofReal_mul (pow_nonneg hx0 _),
      ← ENNReal.ofReal_mul h9,
      ← ENNReal.ofReal_add (mul_nonneg hlam0.le (sq_nonneg _))
        (mul_nonneg h9 (mul_nonneg (pow_nonneg hx0 _) (sq_nonneg _)))]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_right key (sq_nonneg (cellY D s y a))
    linarith
  have hmix : ∫⁻ a, h a ^ 10 * Y a ^ 2 ∂P ≤ ENNReal.ofReal (MH ^ 10 * (2048 * C)) := by
    refine (lintegral_mul_le_sqrt (hm.pow_const 10).aemeasurable
      (Ym.pow_const 2).aemeasurable).trans ?_
    simp only [← pow_mul]
    have h1 := ENNReal.rpow_le_rpow hH (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h2 := ENNReal.rpow_le_rpow hY4 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [show ENNReal.ofReal MH ^ 20 = ENNReal.ofReal MH ^ (2 * 10) from rfl,
      rpow_half_pow_two_mul] at h1
    have h3 : ENNReal.ofReal (2048 * C) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (2048 * C) := by
      have h4 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2048 * C) := by
        rw [ENNReal.one_le_ofReal]
        linarith
      exact (ENNReal.rpow_le_rpow_of_exponent_le h4 (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq
        (ENNReal.rpow_one _)
    refine (mul_le_mul' h1 (h2.trans h3)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_pow hMH0, ← ENNReal.ofReal_mul (pow_nonneg hMH0 _)]
  refine (lintegral_mono point).trans ?_
  rw [lintegral_add_left ((Ym.pow_const 2).const_mul _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (add_le_add (mul_le_mul_right hY2 _) (mul_le_mul_right hmix _)).trans ?_
  have hl9 : 0 ≤ (lam ^ 9)⁻¹ := inv_nonneg.2 (pow_nonneg hlam0.le _)
  rw [← ENNReal.ofReal_mul hlam0.le, ← ENNReal.ofReal_mul hl9,
    ← ENNReal.ofReal_add (mul_nonneg hlam0.le (mul_nonneg (by positivity)
      (Real.rpow_nonneg hs0.le _))) (mul_nonneg hl9 (mul_nonneg (pow_nonneg hMH0 _)
        (by positivity)))]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have e1 : lam * s ^ (-(6 / 5) : ℝ) = s ^ (-(27 / 25) : ℝ) := by
    rw [hlam, ← Real.rpow_add hs0]
    norm_num
  have e2 : (lam ^ 9)⁻¹ = s ^ (-(27 / 25) : ℝ) := by
    rw [hlam, ← Real.rpow_natCast, ← Real.rpow_mul hs0.le, ← Real.rpow_neg hs0.le]
    norm_num
  rw [e2, show lam * (64 * C * s ^ (-(6 / 5) : ℝ)) = 64 * C * (lam * s ^ (-(6 / 5) : ℝ)) by ring,
    e1]
  ring

end HDHC.Plane.P12
