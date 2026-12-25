module

public import HDHC.Proofs.LowerBound.Coefficient
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# The tent, the ramp and their integrals

Target: `HDHC.LowerBound.Stmt`. the functions `zeta` and `(1 - 4 (x_2 + L/2))_+` with the
integrals `1`, `8/3` and `128` per period, and the product formula for integrals over `Q_L` of
functions of two coordinates.
-/

@[expose] public section

open MeasureTheory Set Filter intervalIntegral

namespace HDHC.LowerBound

variable {d : ℕ}

/-! ## The two profiles -/

/-- `zeta(t) = 4 (1 - 4 dist(t, ℤ))_+`. -/
noncomputable def tent (t : ℝ) : ℝ := 4 * max 0 (1 - 4 * intDist t)

/-- `(1 - 4 (s - c))_+`, cut at one so that it is bounded; the cut is not active for `s ≥ c`. -/
noncomputable def ramp (c s : ℝ) : ℝ := max 0 (min 1 (1 - 4 * (s - c)))

theorem tent_periodic : Function.Periodic tent 1 := fun t => by
  simp only [tent, intDist_periodic t]

theorem lipschitzWith_tent : LipschitzWith 16 tent := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  have h := lipschitzWith_intDist.dist_le_mul s t
  rw [NNReal.coe_one, one_mul, Real.dist_eq] at h
  rw [Real.dist_eq, tent, tent, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have h' := abs_max_sub_max_le_abs (1 - 4 * intDist s) (1 - 4 * intDist t) 0
  rw [max_comm, max_comm (1 - 4 * intDist t)] at h'
  have h'' : |(1 - 4 * intDist s) - (1 - 4 * intDist t)| = 4 * |intDist s - intDist t| := by
    rw [show (1 - 4 * intDist s) - (1 - 4 * intDist t) = -(4 * (intDist s - intDist t)) by ring,
      abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  rw [show ((16 : NNReal) : ℝ) = 16 by norm_num]
  linarith

theorem tent_nonneg (t : ℝ) : 0 ≤ tent t := mul_nonneg (by norm_num) (le_max_left _ _)

theorem tent_le (t : ℝ) : tent t ≤ 4 := by
  have h := intDist_nonneg t
  have : max 0 (1 - 4 * intDist t) ≤ 1 := max_le zero_le_one (by linarith)
  unfold tent
  linarith

theorem lipschitzWith_ramp (c : ℝ) : LipschitzWith 4 (ramp c) := by
  have h : LipschitzWith 4 fun s : ℝ => 1 - 4 * (s - c) := by
    refine LipschitzWith.of_dist_le_mul fun s t => le_of_eq ?_
    rw [Real.dist_eq, Real.dist_eq, show 1 - 4 * (s - c) - (1 - 4 * (t - c)) = -4 * (s - t) by
      ring, abs_mul]
    norm_num
  exact (h.const_min 1).const_max 0

theorem ramp_nonneg (c s : ℝ) : 0 ≤ ramp c s := le_max_left _ _

theorem ramp_le_one (c s : ℝ) : ramp c s ≤ 1 := max_le zero_le_one (min_le_left _ _)

/-- The tent lives where `b = h`. -/
theorem layerEntry_of_tent_ne_zero (h : ℝ) {t : ℝ} (ht : tent t ≠ 0) : layerEntry h t = h := by
  refine ite_eq_left ?_
  by_contra hc
  exact ht (by rw [tent, max_eq_left (by linarith), mul_zero])

theorem sub_layerEntry_mul_tent (h m t : ℝ) :
    (m - layerEntry h t) * tent t = (m - h) * tent t := by
  by_cases ht : tent t = 0
  · rw [ht, mul_zero, mul_zero]
  · rw [layerEntry_of_tent_ne_zero h ht]

theorem layerEntry_mul_tent_sq (h t : ℝ) : layerEntry h t * tent t ^ 2 = h * tent t ^ 2 := by
  by_cases ht : tent t = 0
  · rw [ht]; ring
  · rw [layerEntry_of_tent_ne_zero h ht]

/-! ## Derivatives -/

theorem deriv_eq_of_eqOn_Ioo {f p : ℝ → ℝ} {a b t : ℝ} (h : EqOn f p (Ioo a b))
    (ht : t ∈ Ioo a b) : deriv f t = deriv p t :=
  (h.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2)).deriv_eq

theorem deriv_tent_periodic : Function.Periodic (deriv tent) 1 := fun t => by
  rw [← deriv_comp_add_const, show (fun s => tent (s + 1)) = tent from funext tent_periodic]

theorem tent_eqOn_left : EqOn tent (fun _ => 0) (Ioo (-(1 / 2)) (-(1 / 4))) := fun t ht => by
  have h : |t| = -t := abs_of_neg (by linarith [ht.2])
  rw [tent, intDist_eq_abs (by rw [h]; linarith [ht.1]), h,
    max_eq_left (by linarith [ht.2]), mul_zero]

theorem tent_eqOn_up : EqOn tent (fun t => 4 + 16 * t) (Ioo (-(1 / 4)) 0) := fun t ht => by
  have h : |t| = -t := abs_of_neg ht.2
  rw [tent, intDist_eq_abs (by rw [h]; linarith [ht.1]), h, max_eq_right (by linarith [ht.1])]
  ring

theorem tent_eqOn_down : EqOn tent (fun t => 4 - 16 * t) (Ioo 0 (1 / 4)) := fun t ht => by
  have h : |t| = t := abs_of_pos ht.1
  rw [tent, intDist_eq_abs (by rw [h]; linarith [ht.2]), h, max_eq_right (by linarith [ht.2])]
  ring

theorem tent_eqOn_right : EqOn tent (fun _ => 0) (Ioo (1 / 4) (1 / 2)) := fun t ht => by
  have h : |t| = t := abs_of_pos (by linarith [ht.1])
  rw [tent, intDist_eq_abs (by rw [h]; linarith [ht.2]), h,
    max_eq_left (by linarith [ht.1]), mul_zero]

theorem ramp_eqOn_near (c : ℝ) : EqOn (ramp c) (fun s => 1 - 4 * (s - c)) (Ioo c (c + 1 / 4)) :=
  fun s hs => by
    rw [ramp, min_eq_right (by linarith [hs.1]), max_eq_right (by linarith [hs.2])]

theorem ramp_eqOn_far (c b : ℝ) : EqOn (ramp c) (fun _ => 0) (Ioo (c + 1 / 4) b) :=
  fun s hs => by
    rw [ramp, max_eq_left ((min_le_right _ _).trans (by linarith [hs.1]))]

theorem deriv_ramp_near (c : ℝ) : EqOn (deriv (ramp c)) (fun _ => -4) (Ioo c (c + 1 / 4)) := by
  intro s hs
  rw [deriv_eq_of_eqOn_Ioo (ramp_eqOn_near c) hs]
  have h : HasDerivAt (fun s => 1 - 4 * (s - c)) (-(4 * 1)) s :=
    (((hasDerivAt_id s).sub_const c).const_mul 4).const_sub 1
  rw [h.deriv, mul_one]

theorem deriv_ramp_far (c b : ℝ) : EqOn (deriv (ramp c)) (fun _ => 0) (Ioo (c + 1 / 4) b) := by
  intro s hs
  rw [deriv_eq_of_eqOn_Ioo (ramp_eqOn_far c b) hs, deriv_const]

/-! ## Integrals of piecewise polynomials -/

theorem integral_quadratic (a b c₀ c₁ c₂ : ℝ) :
    ∫ t in a..b, (c₀ + c₁ * t + c₂ * t ^ 2) =
      c₀ * (b - a) + c₁ * ((b ^ 2 - a ^ 2) / 2) + c₂ * ((b ^ 3 - a ^ 3) / 3) := by
  have h0 : IntervalIntegrable (fun _ : ℝ => c₀) volume a b := intervalIntegrable_const
  have h1 : IntervalIntegrable (fun t : ℝ => c₁ * t) volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun t : ℝ => c₂ * t ^ 2) volume a b :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (h0.add h1) h2, intervalIntegral.integral_add h0 h1,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow, smul_eq_mul]
  norm_num
  ring

/-- On an interval where `f` agrees inside with a quadratic polynomial. -/
theorem piece {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (c₀ c₁ c₂ : ℝ)
    (h : EqOn f (fun t => c₀ + c₁ * t + c₂ * t ^ 2) (Ioo a b)) :
    IntervalIntegrable f volume a b ∧ ∫ t in a..b, f t =
      c₀ * (b - a) + c₁ * ((b ^ 2 - a ^ 2) / 2) + c₂ * ((b ^ 3 - a ^ 3) / 3) := by
  have hc : Continuous fun t : ℝ => c₀ + c₁ * t + c₂ * t ^ 2 := by fun_prop
  have hae : ∀ᵐ t ∂volume, t ∈ uIoc a b → c₀ + c₁ * t + c₂ * t ^ 2 = f t := by
    rw [uIoc_of_le hab]
    filter_upwards [Measure.ae_ne volume b] with t htb ht
    exact (h ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩).symm
  refine ⟨(hc.intervalIntegrable a b).congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 hae), ?_⟩
  rw [← integral_quadratic]
  exact (integral_congr_ae hae).symm

/-- A function of period one, integrated over `(-L/2, L/2)`. -/
theorem setIntegral_periodic {f : ℝ → ℝ} (hf : Function.Periodic f 1)
    (hint : IntervalIntegrable f volume (-(1 / 2)) (1 / 2)) (L : ℕ) :
    ∫ t in Ioo (-((L : ℝ) / 2)) ((L : ℝ) / 2), f t = L * ∫ t in (-(1 / 2))..(1 / 2), f t := by
  have hL : -((L : ℝ) / 2) ≤ (L : ℝ) / 2 := by
    have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    linarith
  have hall : ∀ a b, IntervalIntegrable f volume a b :=
    hf.intervalIntegrable one_ne_zero (t := -(1 / 2)) (by
      rw [show (-(1 / 2) : ℝ) + 1 = 1 / 2 by norm_num]; exact hint)
  have h := hf.intervalIntegral_add_zsmul_eq (L : ℤ) (-((L : ℝ) / 2)) hall
  rw [show -((L : ℝ) / 2) + (L : ℤ) • (1 : ℝ) = (L : ℝ) / 2 by simp; ring,
    hf.intervalIntegral_add_eq (-((L : ℝ) / 2)) (-(1 / 2)),
    show (-(1 / 2) : ℝ) + 1 = 1 / 2 by norm_num] at h
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_of_le hL, h, zsmul_eq_mul, Int.cast_natCast]

/-- The integral over `(-L/2, L/2)` of a function of period one that is a quadratic polynomial on
each quarter of the period. -/
theorem setIntegral_periodic_quarters {f : ℝ → ℝ} (hf : Function.Periodic f 1) (L : ℕ)
    (a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ e₀ e₁ e₂ : ℝ)
    (ha : EqOn f (fun t => a₀ + a₁ * t + a₂ * t ^ 2) (Ioo (-(1 / 2)) (-(1 / 4))))
    (hb : EqOn f (fun t => b₀ + b₁ * t + b₂ * t ^ 2) (Ioo (-(1 / 4)) 0))
    (hc : EqOn f (fun t => c₀ + c₁ * t + c₂ * t ^ 2) (Ioo 0 (1 / 4)))
    (he : EqOn f (fun t => e₀ + e₁ * t + e₂ * t ^ 2) (Ioo (1 / 4) (1 / 2))) :
    ∫ t in Ioo (-((L : ℝ) / 2)) ((L : ℝ) / 2), f t =
      L * ((a₀ / 4 - 3 * a₁ / 32 + 7 * a₂ / 192) + (b₀ / 4 - b₁ / 32 + b₂ / 192) +
        (c₀ / 4 + c₁ / 32 + c₂ / 192) + (e₀ / 4 + 3 * e₁ / 32 + 7 * e₂ / 192)) := by
  obtain ⟨i1, v1⟩ := piece (by norm_num) _ _ _ ha
  obtain ⟨i2, v2⟩ := piece (by norm_num) _ _ _ hb
  obtain ⟨i3, v3⟩ := piece (by norm_num) _ _ _ hc
  obtain ⟨i4, v4⟩ := piece (by norm_num) _ _ _ he
  have i12 := i1.trans i2
  have i123 := i12.trans i3
  rw [setIntegral_periodic hf (i123.trans i4), ← integral_add_adjacent_intervals i123 i4,
    ← integral_add_adjacent_intervals i12 i3, ← integral_add_adjacent_intervals i1 i2, v1, v2,
    v3, v4]
  ring

/-! ## The integrals of the paper -/

theorem integral_layerEntry (h : ℝ) (L : ℕ) :
    ∫ t in Ioo (-((L : ℝ) / 2)) ((L : ℝ) / 2), layerEntry h t = L * ((1 + h) / 2) := by
  have far : ∀ t : ℝ, 1 / 4 < |t| → |t| < 1 / 2 → layerEntry h t = 1 := fun t h1 h2 => by
    rw [layerEntry, intDist_eq_abs h2.le, ite_eq_right (by linarith)]
  have near : ∀ t : ℝ, |t| < 1 / 4 → layerEntry h t = h := fun t h1 => by
    rw [layerEntry, intDist_eq_abs (by linarith), ite_eq_left h1]
  rw [setIntegral_periodic_quarters (layerEntry_periodic h) L 1 0 0 h 0 0 h 0 0 1 0 0]
  · ring
  · intro t ht
    have e : |t| = -t := abs_of_neg (by linarith [ht.2])
    simp [far t (by rw [e]; linarith [ht.2]) (by rw [e]; linarith [ht.1])]
  · intro t ht
    have e : |t| = -t := abs_of_neg ht.2
    simp [near t (by rw [e]; linarith [ht.1])]
  · intro t ht
    have e : |t| = t := abs_of_pos ht.1
    simp [near t (by rw [e]; exact ht.2)]
  · intro t ht
    have e : |t| = t := abs_of_pos (by linarith [ht.1])
    simp [far t (by rw [e]; exact ht.1) (by rw [e]; exact ht.2)]

theorem integral_tent (L : ℕ) :
    ∫ t in Ioo (-((L : ℝ) / 2)) ((L : ℝ) / 2), tent t = L := by
  rw [setIntegral_periodic_quarters tent_periodic L 0 0 0 4 16 0 4 (-16) 0 0 0 0]
  · ring
  · exact fun t ht => by simp [tent_eqOn_left ht]
  · exact fun t ht => by simp [tent_eqOn_up ht]
  · exact fun t ht => by simp [tent_eqOn_down ht, sub_eq_add_neg]
  · exact fun t ht => by simp [tent_eqOn_right ht]

theorem integral_tent_sq (L : ℕ) :
    ∫ t in Ioo (-((L : ℝ) / 2)) ((L : ℝ) / 2), tent t ^ 2 = L * (8 / 3) := by
  have hf : Function.Periodic (fun t => tent t ^ 2) 1 := fun t => by
    simp only [tent_periodic t]
  rw [setIntegral_periodic_quarters hf L 0 0 0 16 128 256 16 (-128) 256 0 0 0]
  · ring
  · exact fun t ht => by simp [tent_eqOn_left ht]
  · exact fun t ht => by simp only [tent_eqOn_up ht]; ring
  · exact fun t ht => by simp only [tent_eqOn_down ht]; ring
  · exact fun t ht => by simp [tent_eqOn_right ht]

theorem integral_deriv_tent_sq (L : ℕ) :
    ∫ t in Ioo (-((L : ℝ) / 2)) ((L : ℝ) / 2), deriv tent t ^ 2 = L * 128 := by
  have hf : Function.Periodic (fun t => deriv tent t ^ 2) 1 := fun t => by
    simp only [deriv_tent_periodic t]
  have hup : ∀ t : ℝ, HasDerivAt (fun s => 4 + 16 * s) 16 t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul 16).const_add 4
  have hdown : ∀ t : ℝ, HasDerivAt (fun s => 4 - 16 * s) (-16) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul 16).const_sub 4
  rw [setIntegral_periodic_quarters hf L 0 0 0 256 0 0 256 0 0 0 0 0]
  · ring
  · intro t ht
    simp [deriv_eq_of_eqOn_Ioo tent_eqOn_left ht]
  · intro t ht
    simp only [deriv_eq_of_eqOn_Ioo tent_eqOn_up ht, (hup t).deriv]
    norm_num
  · intro t ht
    simp only [deriv_eq_of_eqOn_Ioo tent_eqOn_down ht, (hdown t).deriv]
    norm_num
  · intro t ht
    simp [deriv_eq_of_eqOn_Ioo tent_eqOn_right ht]

/-- A function on `(-L/2, L/2)` that is quadratic on the first quarter and vanishes after it. -/
theorem setIntegral_first_quarter {f : ℝ → ℝ} {L : ℕ} (hL : 0 < L) (c₀ c₁ c₂ : ℝ)
    (ha : EqOn f (fun s => c₀ + c₁ * (s + L / 2) + c₂ * (s + L / 2) ^ 2)
      (Ioo (-((L : ℝ) / 2)) (-((L : ℝ) / 2) + 1 / 4)))
    (hb : EqOn f (fun _ => 0) (Ioo (-((L : ℝ) / 2) + 1 / 4) ((L : ℝ) / 2))) :
    ∫ s in Ioo (-((L : ℝ) / 2)) ((L : ℝ) / 2), f s = c₀ / 4 + c₁ / 32 + c₂ / 192 := by
  have h1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hle : -((L : ℝ) / 2) + 1 / 4 ≤ (L : ℝ) / 2 := by linarith
  obtain ⟨i1, v1⟩ := piece (f := f) (a := -((L : ℝ) / 2)) (b := -((L : ℝ) / 2) + 1 / 4)
    (by linarith) (c₀ + c₁ * (L / 2) + c₂ * (L / 2) ^ 2) (c₁ + 2 * c₂ * (L / 2)) c₂
    (fun s hs => by rw [ha hs]; ring)
  obtain ⟨i2, v2⟩ := piece (f := f) hle 0 0 0 (fun s hs => by rw [hb hs]; ring)
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_of_le (by linarith),
    ← integral_add_adjacent_intervals i1 i2, v1, v2]
  ring

theorem integral_ramp_sq {L : ℕ} (hL : 0 < L) :
    ∫ s in Ioo (-((L : ℝ) / 2)) ((L : ℝ) / 2), ramp (-((L : ℝ) / 2)) s ^ 2 = 1 / 12 := by
  rw [setIntegral_first_quarter hL 1 (-8) 16]
  · norm_num
  · exact fun s hs => by simp only [ramp_eqOn_near _ hs]; ring
  · exact fun s hs => by simp [ramp_eqOn_far _ _ hs]

theorem integral_deriv_ramp {L : ℕ} (hL : 0 < L) :
    ∫ s in Ioo (-((L : ℝ) / 2)) ((L : ℝ) / 2), deriv (ramp (-((L : ℝ) / 2))) s = -1 := by
  rw [setIntegral_first_quarter hL (-4) 0 0]
  · norm_num
  · exact fun s hs => by simp [deriv_ramp_near _ hs]
  · exact deriv_ramp_far _ _

theorem integral_deriv_ramp_sq {L : ℕ} (hL : 0 < L) :
    ∫ s in Ioo (-((L : ℝ) / 2)) ((L : ℝ) / 2), deriv (ramp (-((L : ℝ) / 2))) s ^ 2 = 4 := by
  rw [setIntegral_first_quarter hL 16 0 0]
  · norm_num
  · exact fun s hs => by simp only [deriv_ramp_near _ hs]; ring
  · exact fun s hs => by simp [deriv_ramp_far _ _ hs]

/-! ## Functions of two coordinates on `Q_L` -/

theorem integral_cube_mul {i k : Fin d} (hik : i ≠ k) {ℓ : ℝ} (hℓ : 0 < ℓ) (f g : ℝ → ℝ) :
    ∫ x in (centeredCube d ℓ).toSet, f (x i) * g (x k) =
      (∫ t in Ioo (-(ℓ / 2)) (ℓ / 2), f t) * (∫ t in Ioo (-(ℓ / 2)) (ℓ / 2), g t) *
        ℓ ^ d / ℓ ^ 2 := by
  set I : Set ℝ := Ioo (-(ℓ / 2)) (ℓ / 2) with hI
  have hQ : (centeredCube d ℓ).toSet = Set.univ.pi fun _ => I := by
    rw [Cube.toSet_eq_pi]
    simp [centeredCube, hI]
  have hμ : volume.restrict (centeredCube d ℓ).toSet =
      Measure.pi fun _ : Fin d => volume.restrict I := by
    rw [hQ, volume_pi, Measure.restrict_pi_pi]
  set F : Fin d → ℝ → ℝ := fun j => if j = i then f else if j = k then g else fun _ => 1 with hF
  have hFi : F i = f := by simp [hF]
  have hFk : F k = g := by simp [hF, hik.symm]
  have hFo : ∀ j, j ≠ i ∧ j ≠ k → F j = fun _ => 1 := fun j hj => by simp [hF, hj.1, hj.2]
  have h1 : ∀ x : Vec d, f (x i) * g (x k) = ∏ j, F j (x j) := fun x => by
    rw [Fintype.prod_eq_mul i k hik fun j hj => by rw [hFo j hj], hFi, hFk]
  have h2 : ∫ _ in I, (1 : ℝ) = ℓ := by
    rw [setIntegral_const, smul_eq_mul, mul_one, hI, Real.volume_real_Ioo_of_le (by linarith)]
    ring
  have h3 : ∏ j, ∫ t in I, F j t = (∏ j, (∫ t in I, F j t) / ℓ) * ℓ ^ d := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      div_mul_cancel₀ _ (pow_ne_zero _ hℓ.ne')]
  have h4 : ∏ j, (∫ t in I, F j t) / ℓ = (∫ t in I, f t) / ℓ * ((∫ t in I, g t) / ℓ) := by
    rw [Fintype.prod_eq_mul i k hik fun j hj => by rw [hFo j hj, h2, div_self hℓ.ne'], hFi, hFk]
  calc ∫ x in (centeredCube d ℓ).toSet, f (x i) * g (x k)
      = ∫ x, ∏ j, F j (x j) ∂(Measure.pi fun _ : Fin d => volume.restrict I) := by
        rw [hμ]; simp only [h1]
    _ = ∏ j, ∫ t in I, F j t := integral_fintype_prod_eq_prod F
    _ = _ := by rw [h3, h4]; ring

end HDHC.LowerBound
