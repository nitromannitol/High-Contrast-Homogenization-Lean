module

public import HDHC.Proofs.Three.GridHitting.Load

/-!
# The errors of the sampled load

Helpers for `GridHitting.Stmt`: the second derivatives of the cutoff, and the distance of the
discrete current to `K ∇g` at the centers of the cells. Both are of order `r⁻²`.
-/

public section

open Matrix
open scoped ContDiff

namespace HDHC.GridHit

variable {d : ℕ}

/-- The Euclidean norm. -/
@[expose] noncomputable def ν (v : Vec d) : ℝ := ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖

theorem ν_sq (v : Vec d) : ν v ^ 2 = vecNormSq v := by
  rw [ν, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq]

theorem ν_nonneg (v : Vec d) : 0 ≤ ν v := norm_nonneg _

theorem ν_add (a b : Vec d) : ν (a + b) ≤ ν a + ν b := norm_add_le _ _

theorem ν_sub (a b : Vec d) : ν (a - b) ≤ ν a + ν b := norm_sub_le _ _

theorem ν_neg (a : Vec d) : ν (-a) = ν a := norm_neg (WithLp.toLp 2 a : EuclideanSpace ℝ (Fin d))

theorem ν_smul (t : ℝ) (a : Vec d) : ν (t • a) = |t| * ν a := by
  rw [ν, ν, ← Real.norm_eq_abs, ← norm_smul]
  rfl

theorem ν_le {v : Vec d} {s : ℝ} (hs : 0 ≤ s) (h : vecNormSq v ≤ s ^ 2) : ν v ≤ s := by
  rw [← ν_sq] at h
  exact (sq_le_sq₀ (ν_nonneg v) hs).1 h

theorem abs_apply_le_ν (v : Vec d) (i : Fin d) : |v i| ≤ ν v :=
  abs_apply_le_of_sq (ν_nonneg v) (ν_sq v).ge i

theorem vecNormSq_le_of_abs {v : Vec d} {s : ℝ} (h : ∀ i, |v i| ≤ s) :
    vecNormSq v ≤ d * s ^ 2 := by
  have e : (d : ℝ) * s ^ 2 = ∑ _i : Fin d, s ^ 2 := by simp
  rw [e]
  change ∑ i, v i * v i ≤ _
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← sq, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2

variable {n : ℕ} {S : Type} [MeasurableSpace S] {V : CellEnv d S} {G : Level d n S} {c κ r : ℝ}

omit [MeasurableSpace S] in
/-- `|M v|² ≤ (κ / r)² |v|²` for `M = r⁻¹ A⁻¹`. -/
theorem vecNormSq_M_le (hinv : ∀ u : Vec d, vecNormSq (G.A⁻¹ *ᵥ u) ≤ κ * vecNormSq u)
    (v : Vec d) : vecNormSq ((r⁻¹ • G.A⁻¹) *ᵥ v) ≤ (r ^ 2)⁻¹ * (κ * vecNormSq v) := by
  have e : vecNormSq ((r⁻¹ • G.A⁻¹) *ᵥ v) = (r ^ 2)⁻¹ * vecNormSq (G.A⁻¹ *ᵥ v) := by
    rw [smul_mulVec]
    simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [← inv_pow]; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (hinv v) (by positivity)

/-- The errors of the voltage and of the current. -/
theorem exists_trial_bounds (d : ℕ) : ∃ C₂ E₀ : ℝ, 0 ≤ C₂ ∧ 0 ≤ E₀ ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] (V : CellEnv d S) (G : Level d n S) (c κ r : ℝ)
      (x₀ : Vec d), IsLevel V c G → 1 ≤ κ → 0 < r → √G.U ≤ r →
      (∀ u : Vec d, vecNormSq (G.A⁻¹ *ᵥ u) ≤ κ * vecNormSq u) →
      (∀ a : Vec d, vecNormSq (G.Km *ᵥ a) ≤ κ * vecNormSq (G.A *ᵥ a)) →
      (∀ a : Vec d, vecNormSq (G.A *ᵥ a) ≤ κ * G.U * vecNormSq a) →
      let g := gAt (r⁻¹ • G.A⁻¹) x₀
      (∀ a b u : Vec d, |dir a (dir b g) u| ≤ C₂ * κ ^ 2 / r ^ 2 * ‖a‖ * ‖b‖) ∧
      (∀ (z : Fin d → ℤ) (i : Fin d), |flux G.Km (fun w => g (intVec w)) z i -
        (G.Km *ᵥ vgrad g (intVec z)) i| ≤ E₀ * κ ^ 4 / r ^ 2) ∧
      ∀ (z : Fin d → ℤ) (i : Fin d), |flux G.Km (fun w => g (intVec w)) (z - Pi.single i 1) i -
        (G.Km *ᵥ vgrad g (intVec z)) i| ≤ E₀ * κ ^ 4 / r ^ 2 := by
  obtain ⟨c2, hc2, h2⟩ := exists_dir_bound₂ (contDiff_cut (d := d)) hasCompactSupport_cut
  obtain ⟨c3, hc3, h3⟩ := exists_dir_bound₃ (contDiff_cut (d := d)) hasCompactSupport_cut
  refine ⟨c2 * d ^ 2, 2 * c3 * d ^ 4 + c2 * d, by positivity, by positivity,
    fun n S _ V G c κ r x₀ hG hκ hr hUr hinv hKm hup => ?_⟩
  intro g
  have hκ0 : 0 ≤ κ := le_trans zero_le_one hκ
  have hU : 0 ≤ G.U := by linarith [hG.one_le]
  set M : Mat d := r⁻¹ • G.A⁻¹ with hM
  have hMs : Mᵀ = M := transpose_inv_smul_A hG r
  have hK : G.Kmᵀ = -G.Km := hG.isMeanMatrix.skew
  -- `‖M a‖ ≤ κ d ‖a‖ / r`
  have hMa : ∀ a : Vec d, ‖M *ᵥ a‖ ≤ κ * d / r * ‖a‖ := by
    intro a
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Real.norm_eq_abs]
    refine abs_apply_le_of_sq (by positivity) ?_ i
    refine (vecNormSq_M_le hinv a).trans ?_
    have ha : vecNormSq a ≤ d * ‖a‖ ^ 2 :=
      vecNormSq_le_of_abs fun j => by simpa using norm_le_pi_norm a j
    have hd1 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
      have : d ≤ d ^ 2 := Nat.le_self_pow two_ne_zero d
      exact_mod_cast this
    have hκ1 : κ ≤ κ ^ 2 := le_self_pow₀ hκ two_ne_zero
    calc (r ^ 2)⁻¹ * (κ * vecNormSq a) ≤ (r ^ 2)⁻¹ * (κ ^ 2 * ((d : ℝ) ^ 2 * ‖a‖ ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul hκ1
            (ha.trans (mul_le_mul_of_nonneg_right hd1 (sq_nonneg _))) ?_ (sq_nonneg _))
            (by positivity)
          exact vecNormSq_nonneg a
      _ = (κ * d / r * ‖a‖) ^ 2 := by ring
  have B2 : ∀ a b u : Vec d, |dir a (dir b g) u| ≤ c2 * (κ * d / r) ^ 2 * ‖a‖ * ‖b‖ := by
    intro a b u
    rw [show g = gAt M x₀ from rfl, dir_dir_gAt]
    refine (h2 _ _ _).trans ?_
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (hMa a) hc2) (hMa b) (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  have B3 : ∀ a b e u : Vec d, |dir a (dir b (dir e g)) u| ≤
      c3 * (κ * d / r) ^ 3 * ‖a‖ * ‖b‖ * ‖e‖ := by
    intro a b e u
    rw [show g = gAt M x₀ from rfl, dir_dir_dir_gAt]
    refine (h3 _ _ _ _).trans ?_
    refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hMa a) hc3) (hMa b) (norm_nonneg _)
      (by positivity)) (hMa e) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  -- the entries of `K`
  have hKij : ∀ i j, |G.Km i j| ≤ κ * r := by
    intro i j
    have h := (hKm (Pi.single j 1)).trans (mul_le_mul_of_nonneg_left (hup (Pi.single j 1)) hκ0)
    have e1 : vecNormSq (Pi.single (M := fun _ => ℝ) j 1) = 1 := by
      simp [vecNormSq, vecDot, Pi.single_apply]
    rw [e1, mul_one, mulVec_single_one] at h
    refine abs_apply_le_of_sq (mul_nonneg hκ0 hr.le) (h.trans ?_) i
    have hs : G.U ≤ r ^ 2 := by
      rw [← Real.sq_sqrt hU]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hUr 2
    calc κ * (κ * G.U) ≤ κ * (κ * r ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hκ0) hκ0
      _ = (κ * r) ^ 2 := by ring
  -- the rows of `M K`
  have hMK : ∀ i, ‖M *ᵥ G.Km i‖ ≤ κ / r := by
    intro i
    set w : Vec d := G.A⁻¹ *ᵥ (G.Km *ᵥ Pi.single i 1) with hw
    have hA : IsUnit G.A.det := (isUnit_iff_isUnit_det _).1 hG.posDef_A.isUnit
    have hAt : (G.A⁻¹)ᵀ = G.A⁻¹ := by
      have h : G.Aᵀ = G.A := by
        have := hG.posDef_A.isHermitian.eq
        rwa [conjTranspose_eq_transpose_of_trivial] at this
      rw [transpose_nonsing_inv, h]
    have hrow : M *ᵥ G.Km i = -(r⁻¹ • w) := by
      have e : G.Km i = -(G.Km *ᵥ Pi.single i 1) := by
        rw [mulVec_single_one]
        funext j
        have := congrFun (congrFun hK j) i
        simpa [col_apply] using this
      rw [e, hM, smul_mulVec, mulVec_neg, ← hw, smul_neg]
    have hw2 : ν w ≤ κ := by
      have hsk : ∀ x y : Vec d, x ⬝ᵥ G.Km *ᵥ y = -((G.Km *ᵥ x) ⬝ᵥ y) := fun x y => by
        rw [dotProduct_mulVec, ← mulVec_transpose, hK, neg_mulVec, neg_dotProduct]
      have h1 : vecNormSq w = -((G.Km *ᵥ (G.A⁻¹ *ᵥ w)) ⬝ᵥ Pi.single i 1) := by
        rw [← hsk]
        change w ⬝ᵥ w = _
        conv_lhs => arg 2; rw [hw]
        rw [dotProduct_mulVec, ← mulVec_transpose, hAt]
      have h2' : vecNormSq (G.Km *ᵥ (G.A⁻¹ *ᵥ w)) ≤ κ * vecNormSq w := by
        have h := hKm (G.A⁻¹ *ᵥ w)
        rwa [mulVec_mulVec w G.A, mul_nonsing_inv _ hA, one_mulVec] at h
      have h3' : ν w ^ 2 ≤ κ * ν w := by
        have h4 : ν w ^ 2 ≤ ν (G.Km *ᵥ (G.A⁻¹ *ᵥ w)) := by
          rw [ν_sq, h1, dotProduct_single_one]
          exact (neg_le_abs _).trans (abs_apply_le_ν _ i)
        refine h4.trans (ν_le (mul_nonneg hκ0 (ν_nonneg _)) (h2'.trans ?_))
        rw [mul_pow, ν_sq]
        exact mul_le_mul_of_nonneg_right (le_self_pow₀ hκ two_ne_zero) (vecNormSq_nonneg _)
      rcases (ν_nonneg w).eq_or_lt with h0 | h0
      · rw [← h0]
        exact hκ0
      · rw [sq] at h3'
        exact le_of_mul_le_mul_right h3' h0
    rw [hrow, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hr.le)
    rw [pi_norm_le_iff_of_nonneg hκ0]
    exact fun j => (abs_apply_le_ν w j).trans hw2
  have hg : ContDiff ℝ ∞ g := contDiff_gAt M x₀
  -- the variation of `K ∇g`
  have hq : ∀ (u v : Vec d) (i : Fin d), ‖v‖ ≤ 1 / 2 →
      |(G.Km *ᵥ vgrad g (u + v)) i - (G.Km *ᵥ vgrad g u) i| ≤ c2 * κ ^ 2 * d / r ^ 2 := by
    intro u v i hv
    have e : ∀ u : Vec d, (G.Km *ᵥ vgrad g u) i = dir (G.Km i) g u := by
      intro u
      rw [dir_eq_sum]
      rfl
    have hder : ∀ x, ‖fderiv ℝ (dir (G.Km i) g) x‖ ≤ c2 * (κ / r) * (κ * d / r) := by
      intro x
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
      rw [Real.norm_eq_abs]
      change |dir a (dir (G.Km i) g) x| ≤ _
      rw [show g = gAt M x₀ from rfl, dir_dir_gAt]
      refine (h2 _ _ _).trans ?_
      refine (mul_le_mul (mul_le_mul_of_nonneg_left (hMa a) hc2) (hMK i) (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
    have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := dir (G.Km i) g)
      (fun x _ => (contDiff_dir hg _).differentiable (by simp) x) (fun x _ => hder x)
      (Set.mem_univ u) (Set.mem_univ (u + v))
    rw [e, e, ← Real.norm_eq_abs]
    refine h.trans ?_
    rw [add_sub_cancel_left]
    refine (mul_le_mul_of_nonneg_left (hv.trans (by norm_num : (1 : ℝ) / 2 ≤ 1))
      (by positivity)).trans_eq (by ring)
  have hhalf : ∀ i : Fin d, ‖(1 / 2 : ℝ) • (Pi.single i 1 : Vec d)‖ ≤ 1 / 2 := by
    intro i
    rw [norm_smul, Pi.norm_single, norm_one, mul_one, Real.norm_of_nonneg (by norm_num)]
  have hB3 : 0 ≤ c3 * (κ * d / r) ^ 3 := by positivity
  have hflux := abs_flux_sub_le hg hB3 G.Km hKij B3
  have htot : (d : ℝ) * (κ * r * (2 * (c3 * (κ * d / r) ^ 3))) + c2 * κ ^ 2 * d / r ^ 2 ≤
      (2 * c3 * d ^ 4 + c2 * d) * κ ^ 4 / r ^ 2 := by
    have e : (d : ℝ) * (κ * r * (2 * (c3 * (κ * d / r) ^ 3))) = 2 * c3 * d ^ 4 * κ ^ 4 / r ^ 2 := by
      field_simp
    have h : c2 * κ ^ 2 * d ≤ c2 * d * κ ^ 4 := by
      have h24 : κ ^ 2 ≤ κ ^ 4 := pow_le_pow_right₀ hκ (by norm_num)
      calc c2 * κ ^ 2 * d = c2 * d * κ ^ 2 := by ring
        _ ≤ c2 * d * κ ^ 4 := mul_le_mul_of_nonneg_left h24 (by positivity)
    rw [e, add_mul, add_div]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right h (sq_nonneg _))
  have tri : ∀ x y z : ℝ, |x - z| ≤ |x - y| + |y - z| := fun x y z => abs_sub_le x y z
  refine ⟨fun a b u => ?_, fun z i => ?_, fun z i => ?_⟩
  · refine (B2 a b u).trans_eq ?_
    ring
  · refine (tri _ ((G.Km *ᵥ vgrad g (intVec z + (1 / 2 : ℝ) • Pi.single i 1)) i) _).trans ?_
    exact (add_le_add (hflux z i) (hq _ _ i (hhalf i))).trans htot
  · have h := hflux (z - Pi.single i 1) i
    have e : intVec (z - Pi.single i 1) + (1 / 2 : ℝ) • Pi.single i 1 =
        intVec z + -((1 / 2 : ℝ) • Pi.single i 1) := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp [intVec]
        ring
      · simp [intVec, hj]
    rw [e] at h
    refine (tri _ ((G.Km *ᵥ vgrad g (intVec z + -((1 / 2 : ℝ) • Pi.single i 1))) i) _).trans ?_
    exact (add_le_add h (hq _ _ i (by rw [norm_neg]; exact hhalf i))).trans htot

end HDHC.GridHit
