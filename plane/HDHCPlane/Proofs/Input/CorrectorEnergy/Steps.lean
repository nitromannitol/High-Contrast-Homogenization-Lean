import HDHCPlane.Proofs.Input.CorrectorEnergy.Mollify
import HDHCPlane.Statements.Cube.Caccioppoli

/-!
# The steps of `l:energy`

Helpers of `CorrectorEnergy.Stmt`: Caccioppoli's inequality and (e:pl.moll) for the correctors on a
good square, one step `F_{i-2} ≤ F_i / 9 + B` of the iteration, and the iteration.
-/

open MeasureTheory Filter
open scoped Topology

namespace HDHC.Plane.P5

/-- `F_i ≤ F_{i+2} / 9 + B` can be iterated. -/
theorem le_of_iterate_ninth {F : ℕ → ℝ} {B : ℝ}
    (h : ∀ n, F n ≤ F (n + 2) / 9 + B) (l n : ℕ) :
    F n ≤ (1 / 9) ^ l * F (n + 2 * l) + (9 / 8) * (1 - (1 / 9) ^ l) * B := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h1 := mul_le_mul_of_nonneg_left (h (n + 2 * l))
      (by positivity : (0 : ℝ) ≤ (1 / 9) ^ l)
    have e : n + 2 * (l + 1) = n + 2 * l + 2 := by ring
    rw [e, pow_succ]
    nlinarith

/-- A sequence with `F_n ≤ F_{n+2} / 9 + B` that grows at most like `3^{n/2}` is at most `2 B`. -/
theorem le_two_mul_of_iterate {F : ℕ → ℝ} {B K₁ K₂ : ℝ} (hB : 0 ≤ B)
    (h : ∀ n, F n ≤ F (n + 2) / 9 + B)
    (hg : ∀ᶠ n : ℕ in atTop, F n ≤ K₁ + K₂ * √((3 : ℝ) ^ n)) (n : ℕ) : F n ≤ 2 * B := by
  have hlim : Tendsto (fun l : ℕ => (1 / 9) ^ l * (K₁ + K₂ * √((3 : ℝ) ^ n) * 3 ^ l) + 2 * B)
      atTop (𝓝 (2 * B)) := by
    have h1 : Tendsto (fun l : ℕ => (1 / 9 : ℝ) ^ l) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h2 : Tendsto (fun l : ℕ => (1 / 3 : ℝ) ^ l) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h3 := ((h1.const_mul K₁).add (h2.const_mul (K₂ * √((3 : ℝ) ^ n)))).add_const (2 * B)
    simp only [mul_zero, add_zero, zero_add] at h3
    refine h3.congr fun l => ?_
    have e : (1 / 3 : ℝ) ^ l = (1 / 9) ^ l * 3 ^ l := by
      rw [← mul_pow]
      norm_num
    rw [e]
    ring
  refine ge_of_tendsto hlim ?_
  have hg' : ∀ᶠ l : ℕ in atTop, F (n + 2 * l) ≤ K₁ + K₂ * √((3 : ℝ) ^ (n + 2 * l)) :=
    (tendsto_atTop_mono (fun l => show l ≤ n + 2 * l by omega) tendsto_id).eventually hg
  filter_upwards [hg'] with l hl
  have e : √((3 : ℝ) ^ (n + 2 * l)) = √((3 : ℝ) ^ n) * 3 ^ l := by
    rw [pow_add, pow_mul', Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [e, ← mul_assoc] at hl
  refine (le_of_iterate_ninth h l n).trans (add_le_add
    (mul_le_mul_of_nonneg_left hl (by positivity)) ?_)
  have h1 : (0 : ℝ) ≤ (1 / 9) ^ l := by positivity
  nlinarith [mul_nonneg h1 hB]

/-- The least power of three above `81 D²`. -/
theorem exists_pow_three {D : ℝ} (hD : 1 ≤ D) :
    ∃ j : ℕ, 81 * D ^ 2 ≤ (3 : ℝ) ^ j ∧ (3 : ℝ) ^ j ≤ 243 * D ^ 2 := by
  classical
  have hex : ∃ j : ℕ, 81 * D ^ 2 ≤ (3 : ℝ) ^ j := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (81 * D ^ 2) (by norm_num : (1 : ℝ) < 3)
    exact ⟨j, hj.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  have hD2 : 1 ≤ D ^ 2 := one_le_pow₀ hD
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
  · rw [h0, pow_zero]
    linarith
  · have h1 := Nat.find_min hex (Nat.sub_lt h0 one_pos)
    have e : (3 : ℝ) ^ Nat.find hex = 3 ^ (Nat.find hex - 1) * 3 := by
      rw [← pow_succ, Nat.sub_add_cancel h0]
    rw [e]
    linarith [not_le.1 h1]

/-- Caccioppoli's inequality for `u = e · x + φ_e` on a good square of side `3^i`. -/
theorem energy_le_of_caccioppoli {γ CC : ℝ}
    (hC : ∀ (Λ : ℝ) (Q : Cube 2) (a : CoeffSpace 2), IsGood γ Λ Q a →
      ∀ w : H1Function Q.toSet, IsWeakSol a.field Q.toSet w.grad → ∀ c₀ : ℝ,
        energyNorm a.field (Cube.toSet ⟨Q.center, Q.side / 9⟩) w.grad ≤
          CC * Λ ^ (1 / (1 - γ)) * Q.side⁻¹ * l2Norm Q.toSet fun x => w.toFun x - c₀)
    {Λ : ℝ} {a : CoeffSpace 2} {φ : Potential}
    (hH1 : ∀ i, IsH1Loc Set.univ (φ.val i) (φ.grad i)) (e : Vec 2)
    (hsol : IsWeakSol a.field Set.univ fun x => e + φ.gradAt e x) (i : ℤ)
    (hgood : IsGood γ Λ (square ((3 : ℝ) ^ i)) a) (c : ℝ) :
    energyNorm a.field (square ((3 : ℝ) ^ (i - 2))).toSet (fun x => e + φ.gradAt e x) ≤
      CC * Λ ^ (1 / (1 - γ)) * ((3 : ℝ) ^ i)⁻¹ *
        l2Norm (square ((3 : ℝ) ^ i)).toSet (fun x => vecDot e x + φ.valAt e x - c) := by
  obtain ⟨u, hu, hdu⟩ := exists_affineAdd (square_isDomain (zpow_pos three_pos i))
    (Cube.isBounded _) hH1 e
  have h := hC Λ _ a hgood u (hdu ▸ P3.isWeakSol_mono hsol (Set.subset_univ _)) c
  rw [hdu, hu] at h
  have e2 : (⟨(square ((3 : ℝ) ^ i)).center, (square ((3 : ℝ) ^ i)).side / 9⟩ : Cube 2) =
      square ((3 : ℝ) ^ (i - 2)) := by
    have e3 : (3 : ℝ) ^ i / 9 = 3 ^ (i - 2) := by
      rw [zpow_sub₀ three_ne_zero]
      norm_num
    change (⟨0, (3 : ℝ) ^ i / 9⟩ : Cube 2) = _
    rw [e3]
    rfl
  rw [e2] at h
  exact h

/-- `‖e · x + φ_e - c‖ ≤ ‖φ_e - c‖ + |e| h` on the square of side `h`. -/
theorem l2Norm_affineAdd_le {h : ℝ} (hh : 0 < h) {φ : Potential}
    (hH1 : ∀ i, IsH1Loc Set.univ (φ.val i) (φ.grad i)) (e : Vec 2) (c : ℝ) :
    l2Norm (square h).toSet (fun x => vecDot e x + φ.valAt e x - c) ≤
      l2Norm (square h).toSet (fun x => φ.valAt e x - c) + vecLen e * h := by
  have : IsFiniteMeasure (volume.restrict (square h).toSet) :=
    isFiniteMeasure_restrict.2 (Cube.volume_ne_top _)
  have hf : MemLp (fun x => φ.valAt e x - c) 2 (volume.restrict (square h).toSet) :=
    (memLp_potential (square_isDomain hh) (Cube.isBounded _) hH1 e).1.sub (memLp_const c)
  obtain ⟨u, hu, -⟩ := exists_affineAdd (square_isDomain hh) (Cube.isBounded _) hH1 e
  refine l2Norm_le_add_const (Cube.measurableSet _) (Cube.volume_ne_top _)
    (mul_nonneg (vecLen_nonneg _) hh.le) (g := fun x => φ.valAt e x - c)
    (h := fun x => vecDot e x) hf ?_ (fun x => by ring) (fun x hx => ?_)
  · have h1 : MemLp (fun x => u.toFun x - c - (φ.valAt e x - c)) 2
        (volume.restrict (square h).toSet) := (u.memL2.sub (memLp_const c)).sub hf
    refine h1.ae_eq (Filter.Eventually.of_forall fun x => ?_)
    simp only [hu]
    ring
  · exact abs_vecDot_le_of_abs_le e x hh.le fun k => (mem_square.1 hx k).le

/-- The arithmetic of (e:pl.moll): the two terms of `l2Norm_sub_smooth_le`. -/
theorem moll_arith {γ CP M Bm Λ h ξ E F : ℝ} (hγ1 : γ < 1) (hCP1 : 1 ≤ CP) (hM : 0 ≤ M)
    (hB1 : (1 + M) * CP * √2 ≤ Bm) (hB2 : 3 * M ≤ Bm) (hΛ : 1 ≤ Λ) (hh : 0 < h) (hξ : 0 ≤ ξ)
    (hE : 0 ≤ E) (hF : 0 ≤ F) (j : ℕ) :
    (1 + M) * (h / 3 ^ j) * (CP * √(Λ * ((3 : ℝ) ^ γ) ^ j) * √2 * F + E) +
        Λ * E * ξ * h * h * (M / (h / 3 ^ j) + h * (2 * (M / (h / 3 ^ j) ^ 2))) ≤
      Bm * Λ * h * ((√((3 : ℝ) ^ j))⁻¹ * (F + E) + 9 ^ j * ξ * E) := by
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  set t : ℝ := √((3 : ℝ) ^ j) with ht
  have ht1 : 1 ≤ t := Real.one_le_sqrt.2 (one_le_pow₀ (by norm_num))
  have ht0 : 0 < t := one_pos.trans_le ht1
  have htt : (3 : ℝ) ^ j = t ^ 2 := (Real.sq_sqrt (by positivity)).symm
  have hγj : √(Λ * ((3 : ℝ) ^ γ) ^ j) ≤ Λ * t := by
    rw [Real.sqrt_mul hΛ0.le]
    refine mul_le_mul ((Real.sqrt_le_left hΛ0.le).2 (le_self_pow₀ hΛ two_ne_zero))
      (Real.sqrt_le_sqrt (pow_le_pow_left₀ (Real.rpow_nonneg three_pos.le _) ?_ j))
      (Real.sqrt_nonneg _) hΛ0.le
    calc (3 : ℝ) ^ γ ≤ 3 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ1.le
      _ = 3 := Real.rpow_one _
  have hsqrt2 : 1 ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  have hCP2 : 1 ≤ CP * √2 := one_le_mul_of_one_le_of_one_le hCP1 hsqrt2
  have h1 : (1 + M) * (h / 3 ^ j) * (CP * √(Λ * ((3 : ℝ) ^ γ) ^ j) * √2 * F + E) ≤
      Bm * Λ * h * (t⁻¹ * (F + E)) := by
    have h2 : CP * √(Λ * ((3 : ℝ) ^ γ) ^ j) * √2 * F + E ≤ CP * √2 * (Λ * t) * (F + E) := by
      have h4 : CP * √(Λ * ((3 : ℝ) ^ γ) ^ j) * √2 * F ≤ CP * √2 * (Λ * t) * F := by
        refine mul_le_mul_of_nonneg_right ?_ hF
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_left hγj (zero_le_one.trans hCP2)
      have h5 : 1 * E ≤ CP * √2 * (Λ * t) * E :=
        mul_le_mul_of_nonneg_right
          (one_le_mul_of_one_le_of_one_le hCP2 (one_le_mul_of_one_le_of_one_le hΛ ht1)) hE
      linarith
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
    have h6 : (1 + M) * (h / 3 ^ j) * (CP * √2 * (Λ * t) * (F + E)) =
        ((1 + M) * CP * √2) * (Λ * h * (t⁻¹ * (F + E))) := by
      rw [htt]
      field_simp
    rw [h6]
    refine (mul_le_mul_of_nonneg_right hB1 (by positivity)).trans (le_of_eq ?_)
    ring
  have h9 : Λ * E * ξ * h * h * (M / (h / 3 ^ j) + h * (2 * (M / (h / 3 ^ j) ^ 2))) ≤
      Bm * Λ * h * (9 ^ j * ξ * E) := by
    have e1 : Λ * E * ξ * h * h * (M / (h / 3 ^ j) + h * (2 * (M / (h / 3 ^ j) ^ 2))) =
        (M * (3 ^ j + 2 * (3 ^ j) ^ 2)) * (Λ * h * (ξ * E)) := by
      field_simp
    have e2 : ((3 : ℝ) ^ j) ^ 2 = 9 ^ j := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have e3 : (3 : ℝ) ^ j ≤ 9 ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
    have h10 : M * (3 ^ j + 2 * (3 ^ j) ^ 2) ≤ Bm * 9 ^ j := by
      rw [e2]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hB2 (by positivity))
      nlinarith [mul_le_mul_of_nonneg_left e3 hM]
    rw [e1]
    refine (mul_le_mul_of_nonneg_right h10 (by positivity)).trans (le_of_eq ?_)
    ring
  refine (add_le_add h1 h9).trans (le_of_eq ?_)
  ring

/-- (e:pl.moll) for the correctors. -/
theorem exists_l2Norm_potential_sub_le {γ CP Bm : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hCP1 : 1 ≤ CP)
    (hP : ∀ (Λ : ℝ) (Q : Cube 2) (a : CoeffSpace 2), IsGood γ Λ Q a →
      ∀ w : H1Function Q.toSet, IsWeakSol a.field Q.toSet w.grad →
        ∀ f : H1Function Q.toSet,
          (f.grad =ᵐ[volume.restrict Q.toSet] w.grad ∨
            (fun x => matVecMul rot (f.grad x)) =ᵐ[volume.restrict Q.toSet]
              fun x => matVecMul (a.field x) (w.grad x)) →
          oscNorm Q.toSet f.toFun ≤
            CP * √Λ * Q.side * pairNorm a.field Q.toSet (solPair a.field w.grad))
    (K : Kernel) (hB1 : (1 + K.M) * CP * √2 ≤ Bm) (hB2 : 3 * K.M ≤ Bm) {κ Λ X : ℝ}
    {q : Mat 2} {a : CoeffSpace 2} {φ : Potential} (hΛ : 1 ≤ Λ) (hX : 0 ≤ X) (hq : IsShape q Λ)
    (hH1 : ∀ i, IsH1Loc Set.univ (φ.val i) (φ.grad i)) (e : Vec 2)
    (hsol : IsWeakSol a.field Set.univ fun x => e + φ.gradAt e x)
    (hweak : ∀ r : ℝ, X ≤ r → ∀ (ψ : H10Function (ellipse q 0 r)) (η : Vec 2),
      |∫ x in ellipse q 0 r, ψ.toFun x * vecDot η (φ.gradAt e x)| ≤
        Λ * vecLen e * (X / r) ^ κ * r * vecLen η *
          (intNorm (ellipse q 0 r) ψ.toFun + r * intNormVec (ellipse q 0 r) ψ.grad))
    (i : ℤ) (hi : X ≤ (3 : ℝ) ^ i) (hgood : IsGood γ Λ (square ((3 : ℝ) ^ i)) a) (j : ℕ) :
    ∃ c : ℝ, l2Norm (square ((3 : ℝ) ^ i)).toSet (fun x => φ.valAt e x - c) ≤
      Bm * Λ * 3 ^ i * ((√((3 : ℝ) ^ j))⁻¹ *
          (energyNorm a.field (square ((3 : ℝ) ^ i)).toSet (fun x => e + φ.gradAt e x) +
            vecLen e) +
        9 ^ j * (X / 3 ^ i) ^ κ * vecLen e) := by
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = 3 ^ i := ⟨_, rfl⟩
  rw [← hh] at hi hgood ⊢
  have hh0 : 0 < h := hh ▸ zpow_pos three_pos _
  have hdom := square_isDomain hh0
  have hbd : Bornology.IsBounded (square h).toSet := Cube.isBounded _
  obtain ⟨u, hu, hdu⟩ := exists_affineAdd hdom hbd hH1 e
  -- `φ_e` as a function of `H¹`
  obtain ⟨w, hw, hdw⟩ : ∃ w : H1Function (square h).toSet,
      w.toFun = φ.valAt e ∧ w.grad = φ.gradAt e := by
    let v : Homogenization.H1Function (square h).toSet :=
      e 0 • (h1OfLoc hdom.1 hbd (hH1 0)).toLib + e 1 • (h1OfLoc hdom.1 hbd (hH1 1)).toLib
    refine ⟨H1Function.ofLib v, ?_, ?_⟩
    · funext x
      change e 0 * φ.val 0 x + e 1 * φ.val 1 x = _
      rw [Potential.valAt, Fin.sum_univ_two]
    · funext x
      change e 0 • φ.grad 0 x + e 1 • φ.grad 1 x = _
      rw [Potential.gradAt, Fin.sum_univ_two]
  have hξ : 0 ≤ (X / h) ^ κ := Real.rpow_nonneg (div_nonneg hX hh0.le) _
  have hA0 : 0 ≤ Λ * vecLen e * (X / h) ^ κ * h :=
    mul_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans hΛ) (vecLen_nonneg _)) hξ) hh0.le
  have hw' : ∀ (ψ : H10Function (ellipse q 0 h)) (η : Vec 2),
      |∫ x in ellipse q 0 h, ψ.toFun x * vecDot η (w.grad x)| ≤
        Λ * vecLen e * (X / h) ^ κ * h * vecLen η * (intNorm (ellipse q 0 h) ψ.toFun +
          h * intNormVec (ellipse q 0 h) ψ.grad) := by
    intro ψ η
    rw [hdw]
    exact hweak h hi ψ η
  obtain ⟨c, hc⟩ := l2Norm_sub_smooth_le (zero_le_one.trans hCP1) hP K hγ0 hh j e w u
    (by rw [hu, hw]) (hdu ▸ P3.isWeakSol_mono hsol (Set.subset_univ _)) hgood
    (square_subset_ellipse hq hh0) hA0 hw'
  refine ⟨c, ?_⟩
  rw [hw, hdu] at hc
  exact hc.trans (moll_arith hγ1 hCP1 (zero_le_one.trans K.one_le) hB1 hB2 hΛ hh0 hξ
    (vecLen_nonneg _) (Real.sqrt_nonneg _) j)

/-- The arithmetic of one step of the iteration: `F_{i-2} ≤ F_i / 9 + 3 · 243² D⁵ |e|`, if `3^j`
is about `81 D²`. -/
theorem step_arith {CC Bm Λ R D h ξ E F F' N N' : ℝ} {p j : ℕ} (hCC : 1 ≤ CC) (hBm : 1 ≤ Bm)
    (hΛ : 1 ≤ Λ) (hR0 : 0 ≤ R) (hR : R ≤ Λ ^ p) (hD : D = CC * Bm * Λ ^ (p + 1)) (hh : 0 < h)
    (hξ1 : ξ ≤ 1) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hj1 : 81 * D ^ 2 ≤ (3 : ℝ) ^ j) (hj2 : (3 : ℝ) ^ j ≤ 243 * D ^ 2)
    (hu : N ≤ N' + E * h)
    (hc : N' ≤ Bm * Λ * h * ((√((3 : ℝ) ^ j))⁻¹ * (F + E) + 9 ^ j * ξ * E))
    (hcacc : F' ≤ CC * R * h⁻¹ * N) : F' ≤ F / 9 + 3 * 243 ^ 2 * D ^ 5 * E := by
  have hD1 : 1 ≤ D := hD ▸ one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hCC hBm) (one_le_pow₀ hΛ)
  set δ : ℝ := (√((3 : ℝ) ^ j))⁻¹ with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hsqrt : 9 * D ≤ √((3 : ℝ) ^ j) := by
    refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) hj1)
    ring
  have hδD : D * δ ≤ 1 / 9 := by
    rw [hδ, ← div_eq_mul_inv, div_le_iff₀ (lt_of_lt_of_le (by positivity) hsqrt)]
    linarith
  have hδ1 : δ ≤ 1 := by
    refine inv_le_one_of_one_le₀ (le_trans ?_ hsqrt)
    linarith
  have h9j : (9 : ℝ) ^ j ≤ (243 * D ^ 2) ^ 2 := by
    have e9 : (9 : ℝ) ^ j = (3 ^ j) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [e9]
    exact pow_le_pow_left₀ (by positivity) hj2 2
  have h91 : (1 : ℝ) ≤ 9 ^ j := one_le_pow₀ (by norm_num)
  have h1 : h⁻¹ * N ≤ Bm * Λ * (δ * (F + E) + 9 ^ j * E) + E := by
    rw [inv_mul_le_iff₀ hh]
    refine (hu.trans (add_le_add hc le_rfl)).trans ?_
    have h2 : Bm * Λ * h * (δ * (F + E) + 9 ^ j * ξ * E) ≤
        Bm * Λ * h * (δ * (F + E) + 9 ^ j * E) := by
      refine mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hξ1) hE))
        (by have := zero_le_one.trans hBm; have := zero_le_one.trans hΛ; positivity)
    linarith
  have h2 : Bm * Λ * (δ * (F + E) + 9 ^ j * E) + E ≤ Bm * Λ * (δ * F + 3 * 9 ^ j * E) := by
    have h4 : δ * E ≤ 9 ^ j * E := mul_le_mul_of_nonneg_right (hδ1.trans h91) hE
    have h5 : E ≤ Bm * Λ * (9 ^ j * E) := by
      have h6 : 1 ≤ Bm * Λ * 9 ^ j :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hBm hΛ) h91
      have h7 := mul_le_mul_of_nonneg_right h6 hE
      rw [one_mul] at h7
      linarith
    have h8 := mul_le_mul_of_nonneg_left h4
      (mul_nonneg (zero_le_one.trans hBm) (zero_le_one.trans hΛ))
    linarith
  have h3 : CC * R * (Bm * Λ) ≤ D := by
    have e4 : D = CC * Λ ^ p * (Bm * Λ) := by
      rw [hD, pow_succ]
      ring
    rw [e4]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (zero_le_one.trans hCC))
      (mul_nonneg (zero_le_one.trans hBm) (zero_le_one.trans hΛ))
  have h4 : D * δ * F ≤ F / 9 := by
    have := mul_le_mul_of_nonneg_right hδD hF
    linarith
  have h5 : 3 * D * 9 ^ j * E ≤ 3 * 243 ^ 2 * D ^ 5 * E := by
    have h6 := mul_le_mul_of_nonneg_left h9j (show 0 ≤ 3 * D by positivity)
    refine (mul_le_mul_of_nonneg_right h6 hE).trans (le_of_eq ?_)
    ring
  have h6 : CC * R * h⁻¹ * N ≤ D * δ * F + 3 * D * 9 ^ j * E := by
    have h7 : 0 ≤ CC * R := mul_nonneg (zero_le_one.trans hCC) hR0
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (h1.trans h2) h7).trans ?_
    have h8 := mul_le_mul_of_nonneg_right h3
      (show 0 ≤ δ * F + 3 * 9 ^ j * E by positivity)
    refine (le_of_eq (mul_assoc _ _ _).symm).trans (h8.trans (le_of_eq ?_))
    ring
  linarith

end HDHC.Plane.P5
