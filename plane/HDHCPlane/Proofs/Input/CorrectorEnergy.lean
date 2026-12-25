import HDHCPlane.Proofs.Cube.Caccioppoli
import HDHCPlane.Proofs.Cube.PoincareCube
import HDHCPlane.Proofs.Input.CorrectorEnergy.Steps
import HDHCPlane.Statements.Input.CorrectorEnergy

/-!
# Lemma `l:energy`, proof

Target `HDHC.Plane.CorrectorEnergy.Stmt`, node S12. With `F_i = ‖s^{1/2} ∇u‖` on the square of side
`3^i`, `u = e · x + φ_e`: (e:pl.moll) (`CorrectorEnergy/Mollify.lean`, `Steps.lean`) and
Caccioppoli's inequality give `F_{i-2} ≤ F_i / 9 + B`, the growth of `φ_e` kills the remote term,
and so `F_i ≤ 2 B`. Then (e:pl.moll) gives sublinearity on squares, and `E_r` lies in a square of
comparable area.
-/

open MeasureTheory Filter
open scoped Topology

namespace HDHC.Plane

theorem CorrectorEnergy.proof : CorrectorEnergy.Stmt := by
  intro γ hγ0 hγ1
  obtain ⟨CP, hCP1, hP⟩ := PoincareCube.proof γ hγ0 hγ1
  obtain ⟨CC, hCC1, hC⟩ := Caccioppoli.proof γ hγ0 hγ1
  obtain ⟨K⟩ := P5.nonempty_kernel
  have hM : 0 ≤ K.M := zero_le_one.trans K.one_le
  set p : ℕ := ⌈1 / (1 - γ)⌉₊ with hp
  set Bm : ℝ := max ((1 + K.M) * CP * √2) (3 * K.M) with hBm
  have hBm1 : 1 ≤ Bm := by
    refine le_trans ?_ (le_max_right _ _)
    linarith [K.one_le]
  set Acc : ℝ := CC * Bm with hAcc
  have hAcc1 : 1 ≤ Acc := one_le_mul_of_one_le_of_one_le hCC1 hBm1
  set C₀ : ℝ := 6 * 243 ^ 2 * Acc ^ 5 with hC₀
  have hC₀1 : 1 ≤ C₀ := by
    have h1 : (1 : ℝ) ≤ Acc ^ 5 := one_le_pow₀ hAcc1
    rw [hC₀]
    nlinarith
  refine ⟨5 * (p + 1) + 1, 9 * C₀, by linarith, ?_⟩
  intro κ Λ X q a φ hκ hΛ hX hq hH1 hsol hgrowth hgood hweak e
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  have hX0 : 0 < X := one_pos.trans_le hX
  have he : 0 ≤ vecLen e := P5.vecLen_nonneg e
  set D : ℝ := Acc * Λ ^ (p + 1) with hD
  have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le hAcc1 (one_le_pow₀ hΛ)
  set B : ℝ := 3 * 243 ^ 2 * D ^ 5 * vecLen e with hB
  have hB0 : 0 ≤ B := by positivity
  have h2B : 2 * B = C₀ * Λ ^ (5 * (p + 1)) * vecLen e := by
    rw [hB, hD, hC₀, mul_pow, ← pow_mul, mul_comm (p + 1) 5]
    ring
  -- `Λ^{1/(1-γ)} ≤ Λ^p`
  have hrpow : Λ ^ (1 / (1 - γ)) ≤ Λ ^ p := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hΛ (Nat.le_ceil _)
  have hrpow0 : 0 ≤ Λ ^ (1 / (1 - γ)) := Real.rpow_nonneg hΛ0.le _
  set G : Vec 2 → Vec 2 := fun x => e + φ.gradAt e x with hG
  set F : ℤ → ℝ := fun i => energyNorm a.field (P5.square ((3 : ℝ) ^ i)).toSet G with hF
  have h3 : ∀ i : ℤ, (0 : ℝ) < 3 ^ i := fun i => zpow_pos three_pos _
  have hsq : ∀ i : ℤ, Homogenization.IsOpenBoundedConvexDomain
      (P5.square ((3 : ℝ) ^ i)).toSet := fun i => P5.square_isDomain (h3 i)
  have hbd : ∀ i : ℤ, Bornology.IsBounded (P5.square ((3 : ℝ) ^ i)).toSet := fun i =>
    Cube.isBounded _
  have hgoodsq : ∀ i : ℤ, X ≤ (3 : ℝ) ^ i → IsGood γ Λ (P5.square ((3 : ℝ) ^ i)) a :=
    fun i hi => P5.latticeCube_zero i ▸ hgood i hi
  -- one step of the iteration
  obtain ⟨j, hj1, hj2⟩ := P5.exists_pow_three hD1
  have hmoll : ∀ (i : ℤ), X ≤ (3 : ℝ) ^ i → ∀ j : ℕ, ∃ c : ℝ,
      l2Norm (P5.square ((3 : ℝ) ^ i)).toSet (fun x => φ.valAt e x - c) ≤
        Bm * Λ * 3 ^ i * ((√((3 : ℝ) ^ j))⁻¹ * (F i + vecLen e) +
          9 ^ j * (X / 3 ^ i) ^ κ * vecLen e) := fun i hi j =>
    P5.exists_l2Norm_potential_sub_le hγ0 hγ1 hCP1 hP K (le_max_left _ _) (le_max_right _ _)
      hΛ hX0.le hq hH1 e (hsol e) (fun r hr ψ η => hweak r hr ψ η e) i hi (hgoodsq i hi) j
  have hcacc : ∀ (i : ℤ), X ≤ (3 : ℝ) ^ i → ∀ c : ℝ,
      F (i - 2) ≤ CC * Λ ^ (1 / (1 - γ)) * ((3 : ℝ) ^ i)⁻¹ *
        l2Norm (P5.square ((3 : ℝ) ^ i)).toSet
          (fun x => vecDot e x + φ.valAt e x - c) := fun i hi c =>
    P5.energy_le_of_caccioppoli hC hH1 e (hsol e) i (hgoodsq i hi) c
  have hstep : ∀ (i : ℤ), X ≤ (3 : ℝ) ^ i → F (i - 2) ≤ F i / 9 + B := by
    intro i hi
    obtain ⟨c, hc⟩ := hmoll i hi j
    have hξ1 : (X / (3 : ℝ) ^ i) ^ κ ≤ 1 :=
      Real.rpow_le_one (div_nonneg hX0.le (h3 i).le) ((div_le_one (h3 i)).2 hi) hκ.le
    exact P5.step_arith hCC1 hBm1 hΛ hrpow0 hrpow (by rw [hD, hAcc]) (h3 i) hξ1 he
      (Real.sqrt_nonneg _) hj1 hj2 (P5.l2Norm_affineAdd_le (h3 i) hH1 e c) hc (hcacc i hi c)
  -- growth
  have hgrow : ∀ᶠ i : ℤ in atTop, X ≤ (3 : ℝ) ^ i ∧
      F (i - 2) ≤ CC * Λ ^ p * vecLen e + CC * Λ ^ p * (3 * Λ) * √((3 : ℝ) ^ i) := by
    have hpow : Tendsto (fun i : ℤ => (3 : ℝ) ^ i) atTop atTop := by
      refine tendsto_atTop_atTop.2 fun b => ?_
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt b (by norm_num : (1 : ℝ) < 3)
      refine ⟨n, fun i hi => hn.le.trans ?_⟩
      rw [← zpow_natCast]
      exact zpow_le_zpow_right₀ (by norm_num) hi
    have h1 : ∀ᶠ r : ℝ in atTop, r ^ (-(5 / 4) : ℝ) * l2Norm (ellipse q 0 r) (φ.valAt e) < 1 :=
      (hgrowth e).eventually_lt_const one_pos
    filter_upwards [hpow.eventually h1, hpow.eventually (eventually_ge_atTop X)] with i hi hiX
    refine ⟨hiX, ?_⟩
    set h : ℝ := (3 : ℝ) ^ i with hh
    have hh0 : 0 < h := h3 i
    have hh1 : 1 ≤ h := hX.trans hiX
    have hsub : (P5.square h).toSet ⊆ ellipse q 0 h := P5.square_subset_ellipse hq hh0
    obtain ⟨hdom, hb⟩ := P5.ellipse_isDomain hq h
    have hvol : (volume (P5.square h).toSet).toReal = h ^ 2 := P5.volume_square hh0.le
    have h2 : l2Norm (P5.square h).toSet (φ.valAt e) ≤
        3 * Λ * l2Norm (ellipse q 0 h) (φ.valAt e) := by
      refine P5.l2Norm_le_of_subset (P5.memLp_potential hdom hb hH1 e).1 hsub
        hb.measure_lt_top.ne (hvol ▸ by positivity) (by positivity) ?_
      rw [hvol, ← mul_pow]
      exact P5.volume_ellipse_le hq hΛ hh0
    have h4 : l2Norm (ellipse q 0 h) (φ.valAt e) ≤ h * √h := by
      have h5 : l2Norm (ellipse q 0 h) (φ.valAt e) ≤ h ^ (5 / 4 : ℝ) := by
        rw [Real.rpow_neg hh0.le, inv_mul_lt_iff₀ (Real.rpow_pos_of_pos hh0 _), mul_one] at hi
        exact hi.le
      have e5 : h * √h = h ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hh0,
          Real.rpow_one]
      rw [e5]
      exact h5.trans (Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num))
    have h6 := hcacc i hiX 0
    simp only [sub_zero] at h6
    have h7 : l2Norm (P5.square h).toSet (fun x => vecDot e x + φ.valAt e x) ≤
        h * (vecLen e + 3 * Λ * √h) := by
      have h8 : l2Norm (P5.square h).toSet (fun x => vecDot e x + φ.valAt e x) ≤
          l2Norm (P5.square h).toSet (φ.valAt e) + vecLen e * h := by
        obtain ⟨u, hu, -⟩ := P5.exists_affineAdd (hsq i) (hbd i) hH1 e
        have hf := (P5.memLp_potential (hsq i) (hbd i) hH1 e).1
        refine P5.l2Norm_le_add_const (Cube.measurableSet _) (Cube.volume_ne_top _)
          (mul_nonneg he hh0.le) (g := φ.valAt e) (h := fun x => vecDot e x) hf
          ?_ (fun x => by ring) (fun x hx => ?_)
        · have h1 : MemLp (fun x => u.toFun x - φ.valAt e x) 2
              (volume.restrict (P5.square h).toSet) := u.memL2.sub hf
          refine h1.ae_eq (Filter.Eventually.of_forall fun x => ?_)
          simp only [hu]
          ring
        · exact P5.abs_vecDot_le_of_abs_le e x hh0.le fun k => (P5.mem_square.1 hx k).le
      have h9 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 3 * Λ by positivity)
      linarith [h2.trans h9]
    refine h6.trans ?_
    rw [mul_assoc]
    have h10 : h⁻¹ * l2Norm (P5.square h).toSet (fun x => vecDot e x + φ.valAt e x) ≤
        vecLen e + 3 * Λ * √h := (inv_mul_le_iff₀ hh0).2 h7
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hrpow (zero_le_one.trans hCC1)) h10
      (mul_nonneg (inv_nonneg.2 hh0.le) (P5.l2Norm_nonneg _ _))
      (mul_nonneg (zero_le_one.trans hCC1) (by positivity))).trans (le_of_eq ?_)
    ring
  -- the energies are bounded
  have hFB : ∀ i : ℤ, X ≤ (3 : ℝ) ^ i → F i ≤ 2 * B := by
    intro i hi
    have hmono : ∀ n : ℕ, X ≤ (3 : ℝ) ^ (i + n) := fun n =>
      hi.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
    have h := P5.le_two_mul_of_iterate (F := fun n : ℕ => F (i + n)) (B := B)
      (K₁ := CC * Λ ^ p * vecLen e)
      (K₂ := CC * Λ ^ p * (3 * Λ) * √((3 : ℝ) ^ (i + 2))) hB0
      (fun n => ?_) ?_ 0
    · simpa using h
    · have h1 := hstep (i + n + 2) (by
        have := hmono (n + 2)
        rwa [Nat.cast_add, Nat.cast_two, ← add_assoc] at this)
      rw [add_sub_cancel_right] at h1
      simpa [add_assoc] using h1
    · have hsh : Tendsto (fun n : ℕ => i + n + 2) atTop atTop :=
        tendsto_atTop_add_const_right _ _
          (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
      filter_upwards [hsh.eventually hgrow] with n hn
      have h1 := hn.2
      rw [add_sub_cancel_right] at h1
      refine h1.trans (le_of_eq ?_)
      have e1 : √((3 : ℝ) ^ (i + n + 2)) = √((3 : ℝ) ^ (i + 2)) * √((3 : ℝ) ^ n) := by
        rw [← Real.sqrt_mul (h3 _).le, ← zpow_natCast, ← zpow_add₀ three_ne_zero,
          add_right_comm]
      rw [e1]
      ring
  -- a square around `E_r`
  have hsquare : ∀ r : ℝ, 0 < r → ∃ i : ℤ, 3 * Λ * r < 3 ^ i ∧ (3 : ℝ) ^ i ≤ 9 * Λ * r ∧
      ellipse q 0 r ⊆ (P5.square ((3 : ℝ) ^ i)).toSet ∧
      0 < (volume (ellipse q 0 r)).toReal ∧
      (volume (P5.square ((3 : ℝ) ^ i)).toSet).toReal ≤
        (9 * Λ) ^ 2 * (volume (ellipse q 0 r)).toReal := by
    intro r hr
    have hΛr : 0 < Λ * r := mul_pos hΛ0 hr
    obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow (x := 3 * Λ * r) (y := (3 : ℝ))
      (by positivity) (by norm_num)
    have h1 : (3 : ℝ) ^ (n + 1) ≤ 9 * Λ * r := by
      rw [zpow_add_one₀ three_ne_zero]
      linarith
    have hvol := P5.le_volume_ellipse (Λ := Λ) hq hr
    refine ⟨n + 1, hn2, h1, P5.ellipse_subset_square hq hΛ0.le hr.le (by linarith),
      lt_of_lt_of_le (by positivity) hvol, ?_⟩
    rw [P5.volume_square (h3 _).le]
    refine (pow_le_pow_left₀ (h3 _).le h1 2).trans ?_
    rw [mul_pow (9 * Λ)]
    exact mul_le_mul_of_nonneg_left hvol (by positivity)
  refine ⟨fun r hr => ?_, ?_⟩
  · have hr0 : 0 < r := hX0.trans_le hr
    obtain ⟨i, hi1, _, hsub, hU, hvol⟩ := hsquare r hr0
    have hXi : X ≤ (3 : ℝ) ^ i := by
      refine hr.trans (le_trans ?_ hi1.le)
      nlinarith
    have h1 := P5.energyNorm_le_of_subset a (P5.square ((3 : ℝ) ^ i)) (h3 i)
      (Cube.measurableSet _) subset_rfl (P5.memLp_potential (hsq i) (hbd i) hH1 e).2 hsub hU
      (by positivity : (0 : ℝ) ≤ 9 * Λ) hvol
    refine h1.trans ?_
    refine (mul_le_mul_of_nonneg_left (hFB i hXi) (by positivity)).trans (le_of_eq ?_)
    rw [h2B, pow_succ]
    ring
  · -- sublinearity
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    set ε₁ : ℝ := ε / (162 * Λ ^ 2) with hε₁
    have hε₁0 : 0 < ε₁ := div_pos hε (by positivity)
    set W : ℝ := Bm * Λ * (2 * B + vecLen e + 1) with hW
    have hW0 : 0 < W := by
      have : 0 < 2 * B + vecLen e + 1 := by positivity
      have : 0 < Bm := one_pos.trans_le hBm1
      positivity
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((2 * W / ε₁) ^ 2)
      (by norm_num : (1 : ℝ) < 3)
    set t : ℝ := √((3 : ℝ) ^ k) with ht
    have ht0 : 0 < t := Real.sqrt_pos.2 (by positivity)
    have htW : 2 * W ≤ ε₁ * t := by
      have h1 : 2 * W / ε₁ ≤ t := Real.le_sqrt_of_sq_le hk.le
      rwa [div_le_iff₀' hε₁0] at h1
    have h1 : Tendsto (fun h : ℝ => W * 9 ^ k * (X / h) ^ κ) atTop (𝓝 0) := by
      have h2 : Tendsto (fun h : ℝ => X / h) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
      have h4 := (h2.rpow_const (Or.inr hκ.le)).const_mul (W * 9 ^ k)
      rwa [Real.zero_rpow hκ.ne', mul_zero] at h4
    obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 (h1.eventually_le_const (half_pos hε₁0))
    refine ⟨max (max X R₁) 1, fun r hr => ?_⟩
    have hrX : X ≤ r := (le_max_left _ _).trans ((le_max_left _ _).trans hr)
    have hrR : R₁ ≤ r := (le_max_right _ _).trans ((le_max_left _ _).trans hr)
    have hr0 : 0 < r := hX0.trans_le hrX
    obtain ⟨i, hi1, hi2, hsub, hU, hvol⟩ := hsquare r hr0
    set h : ℝ := (3 : ℝ) ^ i with hh
    have hh0 : 0 < h := h3 i
    have hrh : r ≤ h := by
      refine le_trans ?_ hi1.le
      nlinarith
    have hXi : X ≤ h := hrX.trans hrh
    obtain ⟨c, hc⟩ := hmoll i hXi k
    have hcube : l2Norm (P5.square h).toSet (fun x => φ.valAt e x - c) ≤ ε₁ * h := by
      refine hc.trans ?_
      have hXh : 0 ≤ (X / h) ^ κ := Real.rpow_nonneg (div_nonneg hX0.le hh0.le) _
      have h4 : Bm * Λ * (t⁻¹ * (F i + vecLen e)) ≤ ε₁ / 2 := by
        have h5 : Bm * Λ * (F i + vecLen e) ≤ W := by
          refine mul_le_mul_of_nonneg_left ?_ (by
            have : 0 ≤ Bm := zero_le_one.trans hBm1
            positivity)
          linarith [hFB i hXi]
        have h6 : Bm * Λ * (t⁻¹ * (F i + vecLen e)) =
            Bm * Λ * (F i + vecLen e) / t := by
          ring
        rw [h6, div_le_iff₀ ht0]
        linarith
      have h7 : Bm * Λ * (9 ^ k * (X / h) ^ κ * vecLen e) ≤ ε₁ / 2 := by
        have h8 : Bm * Λ * vecLen e ≤ W := by
          refine mul_le_mul_of_nonneg_left (by linarith) ?_
          have : 0 ≤ Bm := zero_le_one.trans hBm1
          positivity
        have h9 := mul_le_mul_of_nonneg_right h8
          (show 0 ≤ 9 ^ k * (X / h) ^ κ by positivity)
        have h10 := hR₁ h (hrR.trans hrh)
        calc Bm * Λ * (9 ^ k * (X / h) ^ κ * vecLen e)
            = Bm * Λ * vecLen e * (9 ^ k * (X / h) ^ κ) := by ring
          _ ≤ W * (9 ^ k * (X / h) ^ κ) := h9
          _ = W * 9 ^ k * (X / h) ^ κ := by ring
          _ ≤ ε₁ / 2 := h10
      have h11 := mul_le_mul_of_nonneg_right (add_le_add h4 h7) hh0.le
      rw [add_halves] at h11
      refine le_trans (le_of_eq ?_) h11
      ring
    obtain ⟨hdom, hb⟩ := P5.ellipse_isDomain hq r
    have hmem : MemLp (fun x => φ.valAt e x - c) 2 (volume.restrict (P5.square h).toSet) := by
      have : IsFiniteMeasure (volume.restrict (P5.square h).toSet) :=
        isFiniteMeasure_restrict.2 (Cube.volume_ne_top _)
      exact (P5.memLp_potential (hsq i) (hbd i) hH1 e).1.sub (memLp_const c)
    have h2 := P5.l2Norm_le_of_subset hmem hsub (Cube.volume_ne_top _) hU
      (by positivity : (0 : ℝ) ≤ 9 * Λ) hvol
    have h4 := P5.oscNorm_le_l2Norm_sub hb.measure_lt_top.ne
      (P5.memLp_potential hdom hb hH1 e).1 c
    have h5 : oscNorm (ellipse q 0 r) (φ.valAt e) ≤ 9 * Λ * (ε₁ * (9 * Λ * r)) :=
      h4.trans (h2.trans (mul_le_mul_of_nonneg_left
        (hcube.trans (mul_le_mul_of_nonneg_left hi2 hε₁0.le)) (by positivity)))
    have h6 : 0 ≤ oscNorm (ellipse q 0 r) (φ.valAt e) := Real.sqrt_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.2 hr0.le) h6),
      inv_mul_lt_iff₀ hr0]
    refine h5.trans_lt ?_
    have e6 : 9 * Λ * (ε₁ * (9 * Λ * r)) = r * (ε / 2) := by
      rw [hε₁]
      field_simp
      ring
    rw [e6]
    exact mul_lt_mul_of_pos_left (half_lt_self hε) hr0

end HDHC.Plane
