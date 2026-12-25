import HDHCPlane.Proofs.Cube.PoincareCube
import HDHCPlane.Statements.Cube.ProductCube

/-!
# Lemma `l:prod`, proof

Proof of `HDHC.Plane.ProductCube.Stmt`: the multiscale decomposition (`DualCube/Multiscale.lean`)
for `ψ = η v`, with `l:poinc` on the descendants and interpolation between the two bounds for the
oscillation of `ψ`.
-/

open MeasureTheory Homogenization

namespace HDHC.Plane

/-! ## Elementary facts on a cube -/

private theorem abs_vecDot_le (p x : Vec 2) : |vecDot p x| ≤ vecLen p * vecLen x := by
  unfold vecLen
  rw [← Real.sqrt_mul (vecNormSq_nonneg p)]
  exact Real.abs_le_sqrt (vecDot_sq_le p x)

private theorem vecLen_sub_le (Q : Cube 2) (hQ : 0 < Q.side) {x y : Vec 2} (hx : x ∈ Q.toSet)
    (hy : y ∈ Q.toSet) : vecLen (x - y) ≤ 2 * Q.side := by
  have h : ∀ i, (x - y) i * (x - y) i ≤ Q.side * Q.side := fun i => by
    obtain ⟨h1, h2⟩ := hx i
    obtain ⟨h3, h4⟩ := hy i
    have : |(x - y) i| ≤ Q.side := by
      rw [Pi.sub_apply, abs_le]
      constructor <;> linarith
    rw [← abs_mul_abs_self]
    exact mul_self_le_mul_self (abs_nonneg _) this
  unfold vecLen
  rw [Real.sqrt_le_left (by positivity), vecNormSq, vecDot, Fin.sum_univ_two]
  nlinarith [h 0, h 1]

private theorem volume_real_pos (Q : Cube 2) (hQ : 0 < Q.side) : 0 < volume.real Q.toSet :=
  Q.volume_toReal_pos hQ

private theorem abs_volumeAverage_sub_le (Q : Cube 2) (hQ : 0 < Q.side) {h : Vec 2 → ℝ}
    (hh : IntegrableOn h Q.toSet) {z M : ℝ} (hM : ∀ y ∈ Q.toSet, |h y - z| ≤ M) :
    |volumeAverage Q.toSet h - z| ≤ M := by
  have hV := volume_real_pos Q hQ
  have : IsFiniteMeasure (volume.restrict Q.toSet) :=
    isFiniteMeasure_restrict.2 Q.volume_ne_top
  have e : volumeAverage Q.toSet h - z =
      (volume.real Q.toSet)⁻¹ * ∫ y in Q.toSet, (h y - z) := by
    rw [integral_sub hh (integrable_const _), setIntegral_const, smul_eq_mul, mul_sub,
      inv_mul_cancel_left₀ hV.ne']
    rfl
  have h1 : ‖∫ y in Q.toSet, (h y - z)‖ ≤ M * volume.real Q.toSet :=
    norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.2 Q.volume_ne_top) hM
  rw [e, abs_mul, abs_of_pos (inv_pos.2 hV), inv_mul_le_iff₀ hV, mul_comm]
  exact h1

/-- `‖α a + β‖ ≤ α ‖a‖ + β` in the normalized `L²` norm of a cube. -/
private theorem volumeAverage_sq_le_of_abs_le (Q : Cube 2) (hQ : 0 < Q.side)
    {g a : Vec 2 → ℝ} (hg : MemLp g 2 (volume.restrict Q.toSet))
    (ha : MemLp a 2 (volume.restrict Q.toSet)) {α β : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (h : ∀ x ∈ Q.toSet, |g x| ≤ α * a x + β) :
    √(volumeAverage Q.toSet fun x => g x ^ 2) ≤
      α * √(volumeAverage Q.toSet fun x => a x ^ 2) + β := by
  have hV := volume_real_pos Q hQ
  have : IsFiniteMeasure (volume.restrict Q.toSet) :=
    isFiniteMeasure_restrict.2 Q.volume_ne_top
  set m2 := volumeAverage Q.toSet fun x => a x ^ 2 with hm2
  set m1 := volumeAverage Q.toSet a with hm1
  have hm20 : 0 ≤ m2 :=
    mul_nonneg (inv_nonneg.2 hV.le) (integral_nonneg fun _ => sq_nonneg _)
  have hi1 : Integrable a (volume.restrict Q.toSet) := ha.integrable one_le_two
  have hi2 : Integrable (fun x => a x ^ 2) (volume.restrict Q.toSet) := ha.integrable_sq
  have hI1 : ∫ x in Q.toSet, a x = volume.real Q.toSet * m1 :=
    (mul_inv_cancel_left₀ hV.ne' _).symm
  have hI2 : ∫ x in Q.toSet, a x ^ 2 = volume.real Q.toSet * m2 :=
    (mul_inv_cancel_left₀ hV.ne' _).symm
  have hvar : m1 ^ 2 ≤ m2 := by
    have h0 : 0 ≤ ∫ x in Q.toSet, (a x - m1) ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have e : (fun x => (a x - m1) ^ 2) = fun x => a x ^ 2 - (2 * m1) * a x + m1 ^ 2 := by
      funext x
      ring
    have j2 : Integrable (fun x => (2 * m1) * a x) (volume.restrict Q.toSet) := hi1.const_mul _
    have j1 : Integrable (fun x => a x ^ 2 - (2 * m1) * a x) (volume.restrict Q.toSet) :=
      hi2.sub j2
    rw [e, integral_add j1 (integrable_const _), integral_sub hi2 j2, integral_const_mul, hI1,
      hI2, setIntegral_const, smul_eq_mul] at h0
    have h1 : 0 ≤ volume.real Q.toSet * (m2 - m1 ^ 2) := by
      refine h0.trans (le_of_eq ?_)
      ring
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h1 hV)
  have hm1le : m1 ≤ √m2 := (le_abs_self _).trans (Real.abs_le_sqrt hvar)
  have hbound : (volumeAverage Q.toSet fun x => g x ^ 2) ≤ (α * √m2 + β) ^ 2 := by
    have j1 : Integrable (fun x => α ^ 2 * a x ^ 2) (volume.restrict Q.toSet) := hi2.const_mul _
    have j2 : Integrable (fun x => (2 * α * β) * a x) (volume.restrict Q.toSet) :=
      hi1.const_mul _
    have j3 : Integrable (fun x => α ^ 2 * a x ^ 2 + (2 * α * β) * a x)
        (volume.restrict Q.toSet) := j1.add j2
    have hint : ∫ x in Q.toSet, g x ^ 2 ≤
        ∫ x in Q.toSet, (α ^ 2 * a x ^ 2 + (2 * α * β) * a x + β ^ 2) := by
      refine setIntegral_mono_on hg.integrable_sq (j3.add (integrable_const _)) Q.measurableSet
        fun x hx => ?_
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (h x hx) 2
      rw [sq_abs] at h1
      refine h1.trans (le_of_eq ?_)
      ring
    rw [integral_add j3 (integrable_const _), integral_add j1 j2, integral_const_mul,
      integral_const_mul, hI1, hI2, setIntegral_const, smul_eq_mul] at hint
    have h2 : (volumeAverage Q.toSet fun x => g x ^ 2) ≤
        α ^ 2 * m2 + (2 * α * β) * m1 + β ^ 2 := by
      change (volume.real Q.toSet)⁻¹ * (∫ x in Q.toSet, g x ^ 2) ≤ _
      rw [inv_mul_le_iff₀ hV]
      refine hint.trans (le_of_eq ?_)
      ring
    refine h2.trans ?_
    have h3 := mul_le_mul_of_nonneg_left hm1le (by positivity : (0 : ℝ) ≤ 2 * α * β)
    have h4 : (α * √m2 + β) ^ 2 = α ^ 2 * m2 + (2 * α * β) * √m2 + β ^ 2 := by
      rw [add_sq, mul_pow, Real.sq_sqrt hm20]
      ring
    rw [h4]
    linarith
  rw [Real.sqrt_le_left (by positivity)]
  exact hbound

/-- `min(a, b) ≤ a^{1-ϑ} b^ϑ`. -/
private theorem le_rpow_interpolation {x a b θ : ℝ} (hx : 0 ≤ x) (ha : x ≤ a) (hb : x ≤ b)
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : x ≤ a ^ (1 - θ) * b ^ θ := by
  have e : x = x ^ (1 - θ) * x ^ θ := by
    rw [← Real.rpow_add' hx (by simp), sub_add_cancel, Real.rpow_one]
  calc x = x ^ (1 - θ) * x ^ θ := e
    _ ≤ a ^ (1 - θ) * b ^ θ :=
      mul_le_mul (Real.rpow_le_rpow hx ha (by linarith)) (Real.rpow_le_rpow hx hb h0)
        (Real.rpow_nonneg hx _) (Real.rpow_nonneg (hx.trans ha) _)

/-! ## The functions `v = f + p · x + c₀` and `ψ = η v` -/

private theorem lipschitzConst_nonneg (Q : Cube 2) (hQ : 0 < Q.side) {η : Vec 2 → ℝ} {L : ℝ}
    (hL : ∀ x ∈ Q.toSet, ∀ y ∈ Q.toSet, |η x - η y| ≤ L * vecLen (x - y)) : 0 ≤ L := by
  set y : Vec 2 := Q.center + Pi.single 0 (Q.side / 4) with hy
  have h3 : ∀ j : Fin 2, 0 ≤ (Pi.single (M := fun _ => ℝ) 0 (Q.side / 4) : Vec 2) j ∧
      (Pi.single (M := fun _ => ℝ) 0 (Q.side / 4) : Vec 2) j < Q.side / 2 := by
    intro j
    by_cases hj : j = 0
    · subst hj
      rw [Pi.single_eq_same]
      constructor <;> linarith
    · rw [Pi.single_eq_of_ne hj]
      constructor <;> linarith
  have hym : y ∈ Q.toSet := by
    intro j
    rw [hy, Pi.add_apply]
    constructor <;> linarith [(h3 j).1, (h3 j).2]
  have h1 := hL y hym _ (Q.center_mem hQ)
  have h2 : 0 < vecLen (y - Q.center) := by
    refine Real.sqrt_pos.2 ?_
    rw [hy, add_sub_cancel_left]
    simp [vecNormSq, vecDot, Fin.sum_univ_two, hQ.ne']
  exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h1) h2

private theorem memLp_add_affine (Q : Cube 2) {f : Vec 2 → ℝ}
    (hf : MemLp f 2 (volume.restrict Q.toSet)) (p : Vec 2) (c₀ : ℝ) :
    MemLp (fun x => f x + vecDot p x + c₀) 2 (volume.restrict Q.toSet) := by
  have : IsFiniteMeasure (volume.restrict Q.toSet) :=
    isFiniteMeasure_restrict.2 Q.volume_ne_top
  have hcont : Continuous fun x : Vec 2 => vecDot p x + c₀ := by
    unfold vecDot
    fun_prop
  obtain ⟨M, hM⟩ := Q.isBounded.isCompact_closure.exists_bound_of_continuousOn
    hcont.continuousOn
  have haff : MemLp (fun x => vecDot p x + c₀) 2 (volume.restrict Q.toSet) := by
    refine MemLp.of_bound hcont.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem Q.measurableSet] with x hx
    exact hM x (subset_closure hx)
  have e : (fun x => f x + vecDot p x + c₀) = fun x => f x + (vecDot p x + c₀) := by
    funext x
    exact add_assoc _ _ _
  rw [e]
  exact hf.add haff

private theorem memLp_lipschitz_mul (Q : Cube 2) {η v : Vec 2 → ℝ} {N L : ℝ} (hL0 : 0 ≤ L)
    (hN : ∀ x ∈ Q.toSet, |η x| ≤ N)
    (hL : ∀ x ∈ Q.toSet, ∀ y ∈ Q.toSet, |η x - η y| ≤ L * vecLen (x - y))
    (hv : MemLp v 2 (volume.restrict Q.toSet)) :
    MemLp (fun x => η x * v x) 2 (volume.restrict Q.toSet) := by
  have hηc : ContinuousOn η Q.toSet := by
    refine (LipschitzOnWith.of_dist_le_mul (K := (2 * L).toNNReal)
      fun x hx y hy => ?_).continuousOn
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq]
    refine (hL x hx y hy).trans ?_
    have h1 : vecLen (x - y) ≤ 2 * dist x y := by
      have h2 : ∀ j, (x - y) j * (x - y) j ≤ dist x y * dist x y := fun j => by
        have h3 := dist_le_pi_dist x y j
        rw [Real.dist_eq] at h3
        rw [Pi.sub_apply, ← abs_mul_abs_self]
        exact mul_self_le_mul_self (abs_nonneg _) h3
      unfold vecLen
      rw [Real.sqrt_le_left (by positivity), vecNormSq, vecDot, Fin.sum_univ_two]
      nlinarith [h2 0, h2 1, dist_nonneg (x := x) (y := y)]
    refine (mul_le_mul_of_nonneg_left h1 hL0).trans (le_of_eq ?_)
    ring
  refine hv.of_le_mul (c := N)
    ((hηc.aestronglyMeasurable Q.measurableSet).mul hv.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem Q.measurableSet] with x hx
  simp only [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hN x hx) (abs_nonneg _)

/-! ## The oscillation of `η v` on one cube -/

/-- `‖ψ - η(x_P) v_P‖_P` on a cube `P` of side `ℓ` that is good for `𝐛`. -/
private theorem sqrt_volumeAverage_product_le {γ CP : ℝ}
    (hCP : ∀ (Λ : ℝ) (Q : Cube 2) (a : CoeffSpace 2), IsGood γ Λ Q a →
      ∀ w : H1Function Q.toSet, IsWeakSol a.field Q.toSet w.grad →
        ∀ f : H1Function Q.toSet,
          (f.grad =ᵐ[volume.restrict Q.toSet] w.grad ∨
            (fun x => matVecMul rot (f.grad x)) =ᵐ[volume.restrict Q.toSet]
              fun x => matVecMul (a.field x) (w.grad x)) →
          oscNorm Q.toSet f.toFun ≤
            CP * √Λ * Q.side * pairNorm a.field Q.toSet (solPair a.field w.grad))
    {Λ : ℝ} {P : Cube 2} (hP0 : 0 < P.side) {a : CoeffSpace 2} (hgood : IsGood γ Λ P a)
    (w f : H1Function P.toSet) (hw : IsWeakSol a.field P.toSet w.grad)
    (hf : f.grad =ᵐ[volume.restrict P.toSet] w.grad ∨
      (fun x => matVecMul rot (f.grad x)) =ᵐ[volume.restrict P.toSet]
        fun x => matVecMul (a.field x) (w.grad x))
    (p : Vec 2) (c₀ : ℝ) {η v : Vec 2 → ℝ} (hv : ∀ x, v x = f.toFun x + vecDot p x + c₀)
    {N L : ℝ} (hL0 : 0 ≤ L) (hN : ∀ x ∈ P.toSet, |η x| ≤ N)
    (hL : ∀ x ∈ P.toSet, ∀ y ∈ P.toSet, |η x - η y| ≤ L * vecLen (x - y)) :
    √(volumeAverage P.toSet fun x =>
        (η x * v x - η P.center * volumeAverage P.toSet v) ^ 2) ≤
      N * (CP * √Λ * P.side * pairNorm a.field P.toSet (solPair a.field w.grad)) +
        2 * N * P.side * vecLen p + L * P.side * √(volumeAverage P.toSet fun x => v x ^ 2) := by
  have hfin : IsFiniteMeasure (volume.restrict P.toSet) :=
    isFiniteMeasure_restrict.2 P.volume_ne_top
  set ℓ := P.side with hℓ
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN _ (P.center_mem hP0))
  have hp0 : 0 ≤ vecLen p := Real.sqrt_nonneg _
  have hfm : MemLp f.toFun 2 (volume.restrict P.toSet) := f.memL2
  have hvm : MemLp v 2 (volume.restrict P.toSet) := by
    rw [show v = fun x => f.toFun x + vecDot p x + c₀ from funext hv]
    exact memLp_add_affine P hfm p c₀
  have hψm := memLp_lipschitz_mul P hL0 hN hL hvm
  set fP := volumeAverage P.toSet f.toFun with hfP
  set vP := volumeAverage P.toSet v with hvP
  set y := √(volumeAverage P.toSet fun x => v x ^ 2) with hy
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hosc : √(volumeAverage P.toSet fun x => |f.toFun x - fP| ^ 2) ≤
      CP * √Λ * ℓ * pairNorm a.field P.toSet (solPair a.field w.grad) := by
    simp only [sq_abs]
    exact hCP Λ P a hgood w hw f hf
  have hvvP : ∀ x ∈ P.toSet, |v x - vP| ≤ |f.toFun x - fP| + 2 * ℓ * vecLen p := by
    intro x hx
    have hint : IntegrableOn (fun y => v y - f.toFun y) P.toSet :=
      (hvm.sub hfm).integrable one_le_two
    have h1 : |volumeAverage P.toSet (fun y => v y - f.toFun y) - (v x - f.toFun x)| ≤
        2 * ℓ * vecLen p := by
      refine abs_volumeAverage_sub_le P hP0 hint fun y hy => ?_
      have e : v y - f.toFun y - (v x - f.toFun x) = vecDot p (y - x) := by
        rw [hv, hv]
        simp only [vecDot, Fin.sum_univ_two, Pi.sub_apply]
        ring
      rw [e]
      refine (abs_vecDot_le _ _).trans ?_
      rw [mul_comm (2 * ℓ)]
      exact mul_le_mul_of_nonneg_left (vecLen_sub_le P hP0 hy hx) hp0
    have h2 : volumeAverage P.toSet (fun y => v y - f.toFun y) = vP - fP := by
      rw [hvP, hfP]
      unfold volumeAverage
      rw [integral_sub (hvm.integrable one_le_two) (hfm.integrable one_le_two), mul_sub]
    rw [h2] at h1
    have e : v x - vP = (f.toFun x - fP) - ((vP - fP) - (v x - f.toFun x)) := by ring
    rw [e]
    exact (abs_sub _ _).trans (add_le_add_right h1 _)
  have hvPy : |vP| ≤ y := by
    exact Real.abs_le_sqrt (P3.sq_volumeAverage_le P hP0 hvm)
  have hpt : ∀ x ∈ P.toSet, |η x * v x - η P.center * vP| ≤
      N * |f.toFun x - fP| + (2 * N * ℓ * vecLen p + L * ℓ * y) := by
    intro x hx
    have e : η x * v x - η P.center * vP = η x * (v x - vP) + (η x - η P.center) * vP := by
      ring
    have h1 : |η x * (v x - vP)| ≤ N * (|f.toFun x - fP| + 2 * ℓ * vecLen p) := by
      rw [abs_mul]
      exact mul_le_mul (hN x hx) (hvvP x hx) (abs_nonneg _) hN0
    have h2 : |η x - η P.center| ≤ L * ℓ := by
      refine (hL x hx _ (P.center_mem hP0)).trans (mul_le_mul_of_nonneg_left ?_ hL0)
      have h3 : ∀ j, (x - P.center) j * (x - P.center) j ≤ (ℓ / 2) * (ℓ / 2) := fun j => by
        obtain ⟨h4, h5⟩ := hx j
        have h6 : |(x - P.center) j| ≤ ℓ / 2 := by
          rw [Pi.sub_apply, abs_le]
          constructor <;> linarith
        rw [← abs_mul_abs_self]
        exact mul_self_le_mul_self (abs_nonneg _) h6
      unfold vecLen
      rw [Real.sqrt_le_left hP0.le, vecNormSq, vecDot, Fin.sum_univ_two]
      nlinarith [h3 0, h3 1]
    have h7 : |(η x - η P.center) * vP| ≤ (L * ℓ) * y := by
      rw [abs_mul]
      exact mul_le_mul h2 hvPy (abs_nonneg _) (mul_nonneg hL0 hP0.le)
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add h1 h7).trans (le_of_eq ?_))
    ring
  have h8 := volumeAverage_sq_le_of_abs_le P hP0 (g := fun x => η x * v x - η P.center * vP)
    (a := fun x => |f.toFun x - fP|) (hψm.sub (memLp_const _)) (hfm.sub (memLp_const _)).abs
    hN0 (by positivity : 0 ≤ 2 * N * ℓ * vecLen p + L * ℓ * y) hpt
  refine h8.trans ?_
  have h9 := mul_le_mul_of_nonneg_left hosc hN0
  linarith

/-! ## The oscillations over the descendants -/

private theorem sqrt_descendantsAverage_three_le (Q : TriadicCube 2) (n : ℕ)
    (x z : TriadicCube 2 → ℝ) {α β γ' : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ') :
    √(descendantsAverage Q n fun R => (α * x R + β + γ' * z R) ^ 2) ≤
      α * √(descendantsAverage Q n fun R => x R ^ 2) + β +
        γ' * √(descendantsAverage Q n fun R => z R ^ 2) := by
  have hconst : ∀ (d : ℝ) (g : TriadicCube 2 → ℝ), 0 ≤ d →
      √(descendantsAverage Q n fun P => (d * g P) ^ 2) =
        d * √(descendantsAverage Q n fun P => g P ^ 2) := by
    intro d g hd
    simp only [mul_pow]
    rw [descendantsAverage_mul_left, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd]
  have hβc : √(descendantsAverage Q n fun _ => β ^ 2) = β := by
    have e : (descendantsAverage Q n fun _ => β ^ 2) = β ^ 2 := by
      dsimp only [descendantsAverage]
      have hne : ((descendantsAtDepth Q n).card : ℝ) ≠ 0 := by
        exact_mod_cast Finset.card_ne_zero.2 (descendantsAtDepth_nonempty Q n)
      rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hne]
    rw [e, Real.sqrt_sq hβ]
  have h := (P3.sqrt_descendantsAverage_add_sq_le Q n (fun R => α * x R + β)
    (fun R => γ' * z R)).trans (add_le_add_left
      (P3.sqrt_descendantsAverage_add_sq_le Q n (fun R => α * x R) fun _ => β) _)
  rwa [hconst α x hα, hconst γ' z hγ, hβc] at h

/-- The mean square over the descendants of side `ℓ = 3^{-n} h`. -/
private theorem sqrt_descendantsAverage_product_le {γ CP : ℝ} (hγ0 : 0 ≤ γ) (hCP1 : 1 ≤ CP)
    (hCP : ∀ (Λ : ℝ) (Q : Cube 2) (a : CoeffSpace 2), IsGood γ Λ Q a →
      ∀ w : H1Function Q.toSet, IsWeakSol a.field Q.toSet w.grad →
        ∀ f : H1Function Q.toSet,
          (f.grad =ᵐ[volume.restrict Q.toSet] w.grad ∨
            (fun x => matVecMul rot (f.grad x)) =ᵐ[volume.restrict Q.toSet]
              fun x => matVecMul (a.field x) (w.grad x)) →
          oscNorm Q.toSet f.toFun ≤
            CP * √Λ * Q.side * pairNorm a.field Q.toSet (solPair a.field w.grad))
    {Λ : ℝ} {c : Vec 2} {R₀ : TriadicCube 2} {a : CoeffSpace 2}
    (hgood : IsGood γ Λ (P3.cubeAt c R₀) a) (w f : H1Function (P3.cubeAt c R₀).toSet)
    (hw : IsWeakSol a.field (P3.cubeAt c R₀).toSet w.grad)
    (hf : f.grad =ᵐ[volume.restrict (P3.cubeAt c R₀).toSet] w.grad ∨
      (fun x => matVecMul rot (f.grad x)) =ᵐ[volume.restrict (P3.cubeAt c R₀).toSet]
        fun x => matVecMul (a.field x) (w.grad x))
    (p : Vec 2) (c₀ : ℝ) {η v : Vec 2 → ℝ} (hv : ∀ x, v x = f.toFun x + vecDot p x + c₀)
    {N L : ℝ} (hL0 : 0 ≤ L) (hN : ∀ x ∈ (P3.cubeAt c R₀).toSet, |η x| ≤ N)
    (hL : ∀ x ∈ (P3.cubeAt c R₀).toSet, ∀ y ∈ (P3.cubeAt c R₀).toSet,
      |η x - η y| ≤ L * vecLen (x - y)) (n : ℕ) :
    √(descendantsAverage R₀ n fun P => volumeAverage (P3.cubeAt c P).toSet
        fun x => (η x * v x - volumeAverage (P3.cubeAt c P).toSet (fun y => η y * v y)) ^ 2) ≤
      2 * CP * (√((3 : ℝ) ^ γ) / 3) ^ n *
        (√Λ * (P3.cubeAt c R₀).side *
          (N * (pairNorm a.field (P3.cubeAt c R₀).toSet (solPair a.field w.grad) + vecLen p) +
            L * l2Norm (P3.cubeAt c R₀).toSet v)) := by
  set h := (P3.cubeAt c R₀).side with hh
  have hh0 : 0 < h := P3.cubeAt_side_pos c R₀
  set r := √((3 : ℝ) ^ γ) with hr
  have h3γ : (0 : ℝ) ≤ 3 ^ γ := Real.rpow_nonneg three_pos.le _
  have hr1 : 1 ≤ r := Real.one_le_sqrt.2 (Real.one_le_rpow (by norm_num) hγ0)
  have hΛ1 : 1 ≤ Λ := hgood.one_le
  have hΛ : 0 ≤ Λ := zero_le_one.trans hΛ1
  have hsΛ : 1 ≤ √Λ := Real.one_le_sqrt.2 hΛ1
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN _ ((P3.cubeAt c R₀).center_mem hh0))
  have hp0 : 0 ≤ vecLen p := Real.sqrt_nonneg _
  have hvmem : MemLp v 2 (volume.restrict (P3.cubeAt c R₀).toSet) := by
    rw [show v = fun x => f.toFun x + vecDot p x + c₀ from funext hv]
    exact memLp_add_affine _ f.memL2 p c₀
  have hψmem := memLp_lipschitz_mul _ hL0 hN hL hvmem
  set Z := pairNorm a.field (P3.cubeAt c R₀).toSet (solPair a.field w.grad) with hZ
  have hZ0 : 0 ≤ Z := Real.sqrt_nonneg _
  set V := l2Norm (P3.cubeAt c R₀).toSet v with hV
  have hV0 : 0 ≤ V := Real.sqrt_nonneg _
  set ℓ := h / 3 ^ n with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  set α := N * (CP * √Λ * r ^ n * ℓ) with hα
  have hα0 : 0 ≤ α := by positivity
  set β := 2 * N * ℓ * vecLen p with hβ
  have hβ0 : 0 ≤ β := by positivity
  set z : TriadicCube 2 → ℝ := fun P =>
    pairNorm a.field (P3.cubeAt c P).toSet (solPair a.field w.grad) with hz
  set y : TriadicCube 2 → ℝ := fun P =>
    √(volumeAverage (P3.cubeAt c P).toSet fun x => v x ^ 2) with hy
  set k : TriadicCube 2 → ℝ := fun P =>
    η (P3.cubeAt c P).center * volumeAverage (P3.cubeAt c P).toSet v with hk
  have hP : ∀ P ∈ descendantsAtDepth R₀ n,
      √(volumeAverage (P3.cubeAt c P).toSet fun x => (η x * v x - k P) ^ 2) ≤
        α * z P + β + (L * ℓ) * y P := by
    intro P hPm
    have hsub := P3.cubeAt_subset c hPm
    have hℓP : (P3.cubeAt c P).side = ℓ := P3.cubeAt_side_desc c hPm
    have hratio : ((P3.cubeAt c R₀).side / (P3.cubeAt c P).side) ^ γ = ((3 : ℝ) ^ γ) ^ n := by
      rw [hℓP, hℓ, ← hh, div_div_cancel₀ hh0.ne', ← Real.rpow_natCast,
        ← Real.rpow_natCast, ← Real.rpow_mul three_pos.le, ← Real.rpow_mul three_pos.le,
        mul_comm]
    have hPgood := hgood.descendant hγ0 (P3.isTriadicDescendant_cubeAt c R₀ n P hPm)
    rw [hratio] at hPgood
    have h1 := sqrt_volumeAverage_product_le hCP (P3.cubeAt_side_pos c P) hPgood
      (P3.restrictH1 w (P3.cubeAt c P).isOpen hsub) (P3.restrictH1 f (P3.cubeAt c P).isOpen hsub)
      (P3.isWeakSol_mono hw hsub)
      (hf.imp (ae_restrict_of_ae_restrict_of_subset hsub)
        (ae_restrict_of_ae_restrict_of_subset hsub))
      p c₀ (η := η) (v := v) hv hL0 (fun x hx => hN x (hsub hx))
      (fun x hx y hy => hL x (hsub hx) y (hsub hy))
    have e : √(Λ * ((3 : ℝ) ^ γ) ^ n) = √Λ * r ^ n := by
      rw [Real.sqrt_mul hΛ]
      congr 1
      rw [Real.sqrt_eq_iff_eq_sq (pow_nonneg h3γ _) (by positivity), ← pow_mul,
        mul_comm n 2, pow_mul, hr, Real.sq_sqrt h3γ]
    rw [e, hℓP] at h1
    simp only [P3.restrictH1_grad] at h1
    refine h1.trans (le_of_eq ?_)
    rw [hα, hz]
    ring
  have hmean : √(descendantsAverage R₀ n fun P => volumeAverage (P3.cubeAt c P).toSet
        fun x => (η x * v x - volumeAverage (P3.cubeAt c P).toSet (fun y => η y * v y)) ^ 2) ≤
      √(descendantsAverage R₀ n fun P =>
        volumeAverage (P3.cubeAt c P).toSet fun x => (η x * v x - k P) ^ 2) := by
    refine Real.sqrt_le_sqrt (descendantsAverage_le_descendantsAverage R₀ n fun P hPm => ?_)
    have h1 := P3.cubeAverage_sq_sub_mean_le P (P3.memLp_comp_add c P
      (hψmem.mono_measure (Measure.restrict_mono (P3.cubeAt_subset c hPm) le_rfl))) (k P)
    simp only [P3.volumeAverage_cubeAt]
    exact h1
  have h1 : √(descendantsAverage R₀ n fun P =>
        volumeAverage (P3.cubeAt c P).toSet fun x => (η x * v x - k P) ^ 2) ≤
      √(descendantsAverage R₀ n fun P => (α * z P + β + (L * ℓ) * y P) ^ 2) := by
    refine Real.sqrt_le_sqrt (descendantsAverage_le_descendantsAverage R₀ n fun P hPm => ?_)
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hP P hPm) 2
    have h0 : 0 ≤ volumeAverage (P3.cubeAt c P).toSet fun x => (η x * v x - k P) ^ 2 :=
      mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg fun _ => sq_nonneg _)
    rwa [Real.sq_sqrt h0] at h2
  have hzsum : √(descendantsAverage R₀ n fun P => z P ^ 2) = Z := by
    obtain ⟨_, hint, hnn⟩ := P3.energy_of_subset_cube a _ hh0
      (P3.cubeAt c R₀).measurableSet subset_rfl w.memLp_grad
    have e : ∀ P ∈ descendantsAtDepth R₀ n, z P ^ 2 = volumeAverage (P3.cubeAt c P).toSet
        (fun x => pairEnergy (a.field x) (solPair a.field w.grad x)) := fun P hPm =>
      P3.pairNorm_sq (ae_restrict_of_ae_restrict_of_subset (P3.cubeAt_subset c hPm) hnn)
    have e' : (descendantsAverage R₀ n fun P => z P ^ 2) = Z ^ 2 := by
      rw [hZ, P3.pairNorm_sq hnn, P3.volumeAverage_eq_descendantsAverage c R₀ n hint]
      unfold descendantsAverage
      exact congrArg _ (Finset.sum_congr rfl e)
    rw [e', Real.sqrt_sq hZ0]
  have hysum : √(descendantsAverage R₀ n fun P => y P ^ 2) = V := by
    have e : ∀ P, y P ^ 2 = volumeAverage (P3.cubeAt c P).toSet fun x => v x ^ 2 := fun P =>
      Real.sq_sqrt (mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
        (integral_nonneg fun _ => sq_nonneg _))
    simp only [e]
    rw [← P3.volumeAverage_eq_descendantsAverage c R₀ n hvmem.integrable_sq]
    rfl
  have h3 := sqrt_descendantsAverage_three_le R₀ n z y hα0 hβ0 (mul_nonneg hL0 hℓ0.le)
  rw [hzsum, hysum] at h3
  refine (hmean.trans (h1.trans h3)).trans ?_
  have hCr : 1 ≤ CP * r ^ n := one_le_mul_of_one_le_of_one_le hCP1 (one_le_pow₀ hr1)
  have hfin : α * Z + β + L * ℓ * V ≤
      2 * CP * r ^ n * ℓ * (√Λ * (N * (Z + vecLen p) + L * V)) := by
    have hK : 1 ≤ CP * r ^ n * √Λ := one_le_mul_of_one_le_of_one_le hCr hsΛ
    have h4 : β ≤ 2 * (CP * r ^ n * √Λ) * (N * ℓ * vecLen p) := by
      have h5 := mul_le_mul_of_nonneg_right hK (by positivity : 0 ≤ N * ℓ * vecLen p)
      rw [hβ]
      linarith
    have h6 : L * ℓ * V ≤ 2 * (CP * r ^ n * √Λ) * (L * ℓ * V) := by
      have h7 : 0 ≤ L * ℓ * V := mul_nonneg (mul_nonneg hL0 hℓ0.le) hV0
      have h5 := mul_le_mul_of_nonneg_right hK h7
      linarith
    have h8 : 0 ≤ CP * r ^ n * √Λ * (N * ℓ * Z) := by positivity
    rw [hα]
    linear_combination h4 + h6 + h8
  refine hfin.trans (le_of_eq ?_)
  rw [hℓ, div_pow]
  ring

/-- The sum: interpolation between the two bounds for the oscillation, and a geometric series. -/
private theorem sum_interpolation {CP θ A B X r s Y : ℝ} {δ : ℕ → ℝ} (hCP1 : 1 ≤ CP)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hX0 : 0 ≤ X) (hr0 : 0 < r)
    (hs0 : 0 < s) (hsθ : (r / 3) ^ θ = s) (hρ : s * r < 1) (hδ0 : ∀ n, 0 ≤ δ n)
    (hδA : ∀ n, δ n ≤ A) (hδB : ∀ n, δ n ≤ 2 * CP * (r / 3) ^ n * B)
    (htail : ∀ t : ℕ → ℝ, Summable t → (∀ n, δ n * (r ^ (n + 1) * X) ≤ t n) →
      Y ≤ A * X + ∑' n, t n) :
    Y ≤ max 1 (2 * CP * r / (1 - s * r)) * X * (A + A ^ (1 - θ) * B ^ θ) := by
  set M := A ^ (1 - θ) * B ^ θ with hM
  have hM0 : 0 ≤ M := mul_nonneg (Real.rpow_nonneg hA0 _) (Real.rpow_nonneg hB0 _)
  have h2CP : 1 ≤ 2 * CP := by linarith
  have h2CP0 : 0 ≤ 2 * CP := zero_le_one.trans h2CP
  have hδM : ∀ n, δ n ≤ 2 * CP * M * s ^ n := by
    intro n
    have h1 := le_rpow_interpolation (x := δ n) (hδ0 n) (hδA n) (hδB n) hθ0 hθ1
    refine h1.trans ?_
    have h3 : 0 ≤ (r / 3) ^ n := by positivity
    have h2 : (2 * CP * (r / 3) ^ n * B) ^ θ = (2 * CP) ^ θ * s ^ n * B ^ θ := by
      rw [Real.mul_rpow (mul_nonneg h2CP0 h3) hB0, Real.mul_rpow h2CP0 h3,
        ← Real.rpow_pow_comm (by positivity), hsθ]
    have h4 : (2 * CP) ^ θ ≤ 2 * CP := by
      calc (2 * CP) ^ θ ≤ (2 * CP) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2CP hθ1
        _ = 2 * CP := Real.rpow_one _
    rw [h2]
    have h5 := mul_le_mul_of_nonneg_right h4 (mul_nonneg (pow_nonneg hs0.le n)
      (Real.rpow_nonneg hB0 θ))
    have h6 := mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg hA0 (1 - θ))
    rw [hM]
    calc A ^ (1 - θ) * ((2 * CP) ^ θ * s ^ n * B ^ θ)
        = A ^ (1 - θ) * ((2 * CP) ^ θ * (s ^ n * B ^ θ)) := by ring
      _ ≤ A ^ (1 - θ) * (2 * CP * (s ^ n * B ^ θ)) := h6
      _ = 2 * CP * (A ^ (1 - θ) * B ^ θ) * s ^ n := by ring
  have hρ0 : 0 ≤ s * r := mul_nonneg hs0.le hr0.le
  set T := 2 * CP * M * r * X with hT
  have hsum : Summable fun n : ℕ => T * (s * r) ^ n :=
    (summable_geometric_of_lt_one hρ0 hρ).mul_left _
  have hmain := htail _ hsum fun n => by
    refine (mul_le_mul_of_nonneg_right (hδM n)
      (mul_nonneg (pow_nonneg hr0.le _) hX0)).trans (le_of_eq ?_)
    rw [hT, pow_succ, mul_pow]
    ring
  rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ] at hmain
  set C := max 1 (2 * CP * r / (1 - s * r)) with hC
  have hC1 : 1 ≤ C := le_max_left _ _
  have h2 : T * (1 - s * r)⁻¹ ≤ C * (M * X) := by
    have h3 : 2 * CP * r / (1 - s * r) ≤ C := le_max_right _ _
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h3 (mul_nonneg hM0 hX0))
    rw [hT]
    ring
  have h4 : A * X ≤ C * (A * X) := le_mul_of_one_le_left (mul_nonneg hA0 hX0) hC1
  refine hmain.trans ((add_le_add h4 h2).trans (le_of_eq ?_))
  ring

/-! ## The lemma -/

theorem ProductCube.proof : ProductCube.Stmt := by
  intro γ hγ0 hγ1
  obtain ⟨CP, hCP1, hCP⟩ := PoincareCube.proof γ hγ0 hγ1
  set θ := 1 / (2 - γ) with hθ
  have h2γ : (0 : ℝ) < 2 - γ := by linarith
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one h2γ]
    linarith
  set r := √((3 : ℝ) ^ γ) with hr
  have hr' : r = (3 : ℝ) ^ (γ / 2) := by
    rw [hr, Real.sqrt_eq_rpow, ← Real.rpow_mul three_pos.le]
    ring_nf
  have hr0 : 0 < r := by rw [hr']; exact Real.rpow_pos_of_pos three_pos _
  set s : ℝ := (3 : ℝ) ^ (-(1 / 2) : ℝ) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos three_pos _
  have hsθ : (r / 3) ^ θ = s := by
    have e : r / 3 = (3 : ℝ) ^ (γ / 2 - 1) := by
      rw [hr', Real.rpow_sub three_pos, Real.rpow_one]
    rw [e, hs, ← Real.rpow_mul three_pos.le]
    congr 1
    have h2 : 2 - γ ≠ 0 := h2γ.ne'
    rw [hθ]
    field_simp
    ring
  have hρ : s * r < 1 := by
    rw [hs, hr', ← Real.rpow_add three_pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hρ0 : 0 ≤ s * r := by positivity
  refine ⟨max 1 (2 * CP * r / (1 - s * r)), le_max_left _ _, ?_⟩
  intro Λ Q a a' hgood ha'
  have hgood' : IsGood γ Λ Q a' := by
    rcases ha' with rfl | rfl
    · exact hgood
    · exact hgood.transpose
  obtain ⟨i, hi⟩ := hgood.side_eq
  obtain ⟨c, R₀, rfl⟩ : ∃ c R₀, Q = P3.cubeAt c R₀ :=
    ⟨Q.center, originCube 2 i, (P3.cubeAt_originCube Q i hi).symm⟩
  intro w w' f hw hw' hf p c₀ N L η hN hL b v A B
  have hΛ : 0 ≤ Λ := zero_le_one.trans hgood.one_le
  have hh0 : 0 < (P3.cubeAt c R₀).side := P3.cubeAt_side_pos c R₀
  have hfin : IsFiniteMeasure (volume.restrict (P3.cubeAt c R₀).toSet) :=
    isFiniteMeasure_restrict.2 (P3.cubeAt c R₀).volume_ne_top
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN _ ((P3.cubeAt c R₀).center_mem hh0))
  have hL0 : 0 ≤ L := lipschitzConst_nonneg _ hh0 hL
  have hvmem : MemLp v 2 (volume.restrict (P3.cubeAt c R₀).toSet) :=
    memLp_add_affine _ f.memL2 p c₀
  set ψ : Vec 2 → ℝ := fun x => η x * v x with hψ
  have hψmem : MemLp ψ 2 (volume.restrict (P3.cubeAt c R₀).toSet) :=
    memLp_lipschitz_mul _ hL0 hN hL hvmem
  set F : Vec 2 → ℝ := fun x => blockVecDot b (solPair a.field w.grad x) with hF
  have hFmem : MemLp F 2 (volume.restrict (P3.cubeAt c R₀).toSet) := by
    have hj := (P3.energy_of_subset_cube a _ hh0 (P3.cubeAt c R₀).measurableSet subset_rfl
      w.memLp_grad).1
    have e : F = fun x => (b.1 0 * w.grad x 0 + b.1 1 * w.grad x 1) +
        (b.2 0 * matVecMul (a.field x) (w.grad x) 0 +
          b.2 1 * matVecMul (a.field x) (w.grad x) 1) := by
      funext x
      simp only [hF, blockVecDot, solPair, vecDot, Fin.sum_univ_two]
    rw [e]
    exact (((w.gradMemL2 0).const_mul _).add ((w.gradMemL2 1).const_mul _)).add
      (((hj.eval 0).const_mul _).add ((hj.eval 1).const_mul _))
  set Z := pairNorm a.field (P3.cubeAt c R₀).toSet (solPair a.field w.grad) with hZ
  have hZ0 : 0 ≤ Z := Real.sqrt_nonneg _
  have hp0 : 0 ≤ vecLen p := Real.sqrt_nonneg _
  have hA0 : 0 ≤ A := mul_nonneg hN0 (Real.sqrt_nonneg _)
  have hB0 : 0 ≤ B := by
    refine mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hh0.le) (add_nonneg ?_ ?_)
    · exact mul_nonneg hN0 (add_nonneg (Real.sqrt_nonneg _) hp0)
    · exact mul_nonneg hL0 (Real.sqrt_nonneg _)
  set X := pairLen b * √Λ * Z with hX
  have hX0 : 0 ≤ X := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hZ0
  have hFn : ∀ n, √(descendantsAverage R₀ n fun R =>
        volumeAverage (P3.cubeAt c R).toSet F ^ 2) ≤ r ^ n * X := by
    intro n
    refine (P3.sqrt_descendantsAverage_component_le hgood w hw b n).trans (le_of_eq ?_)
    rw [hX, hr, hZ]
    ring
  have hψA : √(volumeAverage (P3.cubeAt c R₀).toSet fun x => ψ x ^ 2) ≤ A := by
    have h1 := volumeAverage_sq_le_of_abs_le (P3.cubeAt c R₀) hh0 (g := ψ)
      (a := fun x => |v x|) hψmem hvmem.abs hN0 le_rfl fun x hx => by
        rw [add_zero]
        change |η x * v x| ≤ N * |v x|
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hN x hx) (abs_nonneg _)
    simp only [sq_abs, add_zero] at h1
    exact h1
  set δ : ℕ → ℝ := fun n => √(descendantsAverage R₀ n fun P =>
    volumeAverage (P3.cubeAt c P).toSet
      fun x => (ψ x - volumeAverage (P3.cubeAt c P).toSet ψ) ^ 2) with hδ
  have hδA : ∀ n, δ n ≤ A := by
    intro n
    have h1 : δ n ≤ √(descendantsAverage R₀ n fun P =>
        volumeAverage (P3.cubeAt c P).toSet fun x => ψ x ^ 2) := by
      refine Real.sqrt_le_sqrt (descendantsAverage_le_descendantsAverage R₀ n fun P hPm => ?_)
      have h2 := P3.cubeAverage_sq_sub_mean_le P (P3.memLp_comp_add c P
        (hψmem.mono_measure (Measure.restrict_mono (P3.cubeAt_subset c hPm) le_rfl))) 0
      simp only [sub_zero] at h2
      simp only [P3.volumeAverage_cubeAt]
      exact h2
    rw [← P3.volumeAverage_eq_descendantsAverage c R₀ n hψmem.integrable_sq] at h1
    exact h1.trans hψA
  have hδB : ∀ n, δ n ≤ 2 * CP * (r / 3) ^ n * B := by
    intro n
    have h1 := sqrt_descendantsAverage_product_le hγ0 hCP1 hCP hgood' w' f hw' hf p c₀
      (η := η) (v := v) (fun _ => rfl) hL0 hN hL n
    exact h1
  have h0F : |volumeAverage (P3.cubeAt c R₀).toSet F| ≤ X := by
    have h1 := hFn 0
    rwa [P3.descendantsAverage_depth_zero, Real.sqrt_sq_eq_abs, pow_zero, one_mul] at h1
  have h0ψ : |volumeAverage (P3.cubeAt c R₀).toSet ψ| ≤ A :=
    (Real.abs_le_sqrt (P3.sq_volumeAverage_le _ hh0 hψmem)).trans hψA
  change |volumeAverage (P3.cubeAt c R₀).toSet fun x => ψ x * F x| ≤ _
  have htail : ∀ t : ℕ → ℝ, Summable t → (∀ n, δ n * (r ^ (n + 1) * X) ≤ t n) →
      |volumeAverage (P3.cubeAt c R₀).toSet fun x => ψ x * F x| ≤ A * X + ∑' n, t n := by
    intro t ht hb
    refine (P3.abs_volumeAverage_mul_le c R₀ hψmem hFmem ht fun n => ?_).trans
      (add_le_add_left ?_ _)
    · exact (mul_le_mul_of_nonneg_left (hFn (n + 1)) (Real.sqrt_nonneg _)).trans (hb n)
    · rw [abs_mul]
      exact mul_le_mul h0ψ h0F (abs_nonneg _) hA0
  have h := sum_interpolation hCP1 hθ0 hθ1 hA0 hB0 hX0 hr0 hs0 hsθ hρ (fun n => Real.sqrt_nonneg _)
    hδA hδB htail
  refine h.trans (le_of_eq ?_)
  rw [hX]
  ring

end HDHC.Plane
