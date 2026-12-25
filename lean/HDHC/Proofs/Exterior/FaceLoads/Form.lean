module

public import HDHC.Defs.Compact.Minimum
public import HDHC.Defs.Walk.Pairs
public import HDHC.Proofs.Compact.RandomLoads.Measurable
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Algebra.Order.Chebyshev

/-!
# The form of a level on the derivatives of a cut off load

Helper of `FaceLoads.Stmt`: for a symmetric nonnegative form `Q`, `Q(∂^α(ζ f))` is at most a
constant times `Σ_{|β| ≤ h} Q(∂^β f)`, if the derivatives of `ζ` are bounded.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.X3

noncomputable section

variable {d : ℕ}

/-- The lists of directions of length at most `h`. -/
def lists (d h : ℕ) : Finset (Σ i : ℕ, Fin i → Fin d) :=
  (Finset.range (h + 1)).sigma fun _ => Finset.univ

theorem sum_lists {M : Type*} [AddCommMonoid M] (d h : ℕ) (g : (i : ℕ) → (Fin i → Fin d) → M) :
    ∑ p ∈ lists d h, g p.1 p.2 = ∑ i ∈ Finset.range (h + 1), ∑ J : Fin i → Fin d, g i J := by
  rw [lists, Finset.sum_sigma]

/-- Leibniz's rule, measured by a symmetric nonnegative form. -/
theorem form_coordDeriv_smul_le (B : BlockVec d →ₗ[ℝ] BlockVec d →ₗ[ℝ] ℝ)
    (hsym : ∀ u v, B u v = B v u) (hpos : ∀ v, 0 ≤ B v v) {h k : ℕ} (hk : k ≤ h)
    {ζ : Vec d → ℝ} (hζ : ContDiff ℝ ∞ ζ) {f : Vec d → BlockVec d} (hf : ContDiff ℝ h f)
    (M : Mat d) (j : Fin k → Fin d) (y : Vec d) {Cζ : ℝ}
    (hC : ∀ i ≤ h, ‖iteratedFDeriv ℝ i (fun w => ζ (y + M *ᵥ w)) 0‖ ≤ Cζ) :
    B (coordDeriv M j (fun v => ζ v • f v) y) (coordDeriv M j (fun v => ζ v • f v) y) ≤
      (2 ^ h * Cζ) ^ 2 * (lists d h).card *
        ∑ p ∈ lists d h, B (coordDeriv M p.2 f y) (coordDeriv M p.2 f y) := by
  set w := coordDeriv M j (fun v => ζ v • f v) y with hw
  set S : ℝ := ∑ p ∈ lists d h, √(B (coordDeriv M p.2 f y) (coordDeriv M p.2 f y)) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hCζ : 0 ≤ Cζ := (norm_nonneg _).trans (hC 0 (Nat.zero_le _))
  set ℓ : BlockVec d →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (B w) with hℓ
  have hℓa : ∀ v, ℓ v = B w v := fun v => rfl
  have hcs : ∀ v, |ℓ v| ≤ √(B w w) * √(B v v) := by
    intro v
    have h1 := LinearMap.BilinForm.apply_mul_apply_le_of_forall_zero_le B hpos w v
    rw [hsym v w, ← sq] at h1
    rw [hℓa, ← Real.sqrt_mul (hpos w)]
    exact Real.abs_le_sqrt h1
  have haff : ContDiff ℝ ∞ fun u : Vec d => y + M *ᵥ u :=
    contDiff_const.add (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)).contDiff
  set ζM : Vec d → ℝ := fun u => ζ (y + M *ᵥ u) with hζM
  set fM : Vec d → BlockVec d := fun u => f (y + M *ᵥ u) with hfM
  have h1 : ContDiff ℝ h ζM := (hζ.comp haff).of_le (by exact_mod_cast le_top)
  have h2 : ContDiff ℝ h fM := hf.comp (haff.of_le (by exact_mod_cast le_top))
  have h3 : ContDiff ℝ h fun u => ℓ (fM u) := ℓ.contDiff.comp h2
  have hkh : (k : WithTop ℕ∞) ≤ (h : WithTop ℕ∞) := by exact_mod_cast hk
  have hprod : ContDiff ℝ h fun u => ζM u • fM u := h1.smul h2
  have h4 : ℓ w = iteratedFDeriv ℝ k (fun u => ζM u * ℓ (fM u)) 0
      fun i => Pi.single (j i) 1 := by
    have e : (fun u => ζM u * ℓ (fM u)) = ℓ ∘ fun u => ζM u • fM u := by
      funext u
      simp [map_smul]
    rw [e, ℓ.iteratedFDeriv_comp_left (n := (h : WithTop ℕ∞)) hprod.contDiffAt hkh]
    rfl
  have h5 : |ℓ w| ≤ ‖iteratedFDeriv ℝ k (fun u => ζM u * ℓ (fM u)) 0‖ := by
    rw [h4, ← Real.norm_eq_abs]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans (le_of_eq ?_)
    rw [Finset.prod_eq_one fun i _ => ?_, mul_one]
    rw [Pi.norm_single, norm_one]
  have h6 : ∀ m ≤ h, ‖iteratedFDeriv ℝ m (fun u => ℓ (fM u)) 0‖ ≤ √(B w w) * S := by
    intro m hm
    refine (CompactK5.norm_multilinear_le_sum _).trans ?_
    have e : ∀ J : Fin m → Fin d, ‖iteratedFDeriv ℝ m (fun u => ℓ (fM u)) 0
        (fun l => Pi.single (J l) 1)‖ = |ℓ (coordDeriv M J f y)| := by
      intro J
      have e1 : (fun u => ℓ (fM u)) = ℓ ∘ fM := rfl
      rw [e1, ℓ.iteratedFDeriv_comp_left (n := (h : WithTop ℕ∞)) h2.contDiffAt
        (by exact_mod_cast hm), Real.norm_eq_abs]
      rfl
    simp only [e]
    refine (Finset.sum_le_sum fun J _ => hcs _).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    rw [hS, sum_lists d h fun i J => √(B (coordDeriv M J f y) (coordDeriv M J f y))]
    exact Finset.single_le_sum (f := fun i => ∑ J : Fin i → Fin d,
      √(B (coordDeriv M J f y) (coordDeriv M J f y)))
      (fun _ _ => Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
  have h7 : ‖iteratedFDeriv ℝ k (fun u => ζM u * ℓ (fM u)) 0‖ ≤ 2 ^ h * Cζ * S * √(B w w) := by
    refine (norm_iteratedFDeriv_mul_le (N := (h : WithTop ℕ∞)) h1 h3 0 hkh).trans ?_
    have h8 : ∀ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i ζM 0‖ *
        ‖iteratedFDeriv ℝ (k - i) (fun u => ℓ (fM u)) 0‖ ≤
        (k.choose i : ℝ) * (Cζ * (√(B w w) * S)) := by
      intro i hi
      have hik : i ≤ h := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans hk
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hC i hik) (h6 _ ((Nat.sub_le _ _).trans hk))
        (norm_nonneg _) hCζ) (Nat.cast_nonneg _)
    refine (Finset.sum_le_sum h8).trans ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
    push_cast
    have h9 : (2 : ℝ) ^ k ≤ 2 ^ h := pow_le_pow_right₀ one_le_two hk
    refine (mul_le_mul_of_nonneg_right h9
      (mul_nonneg hCζ (mul_nonneg (Real.sqrt_nonneg _) hS0))).trans (le_of_eq ?_)
    ring
  have h10 : √(B w w) ≤ 2 ^ h * Cζ * S := by
    have h11 : B w w ≤ 2 ^ h * Cζ * S * √(B w w) := by
      rw [← hℓa]
      exact (le_abs_self _).trans (h5.trans h7)
    rcases (Real.sqrt_nonneg (B w w)).eq_or_lt with h12 | h12
    · rw [← h12]
      positivity
    refine le_of_mul_le_mul_right ?_ h12
    rwa [Real.mul_self_sqrt (hpos w)]
  have h13 : S ^ 2 ≤ (lists d h).card *
      ∑ p ∈ lists d h, B (coordDeriv M p.2 f y) (coordDeriv M p.2 f y) := by
    refine sq_sum_le_card_mul_sum_sq.trans (le_of_eq ?_)
    congr 1
    exact Finset.sum_congr rfl fun p _ => Real.sq_sqrt (hpos _)
  calc B w w = √(B w w) ^ 2 := (Real.sq_sqrt (hpos w)).symm
    _ ≤ (2 ^ h * Cζ * S) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h10 2
    _ = (2 ^ h * Cζ) ^ 2 * S ^ 2 := by ring
    _ ≤ (2 ^ h * Cζ) ^ 2 * ((lists d h).card *
        ∑ p ∈ lists d h, B (coordDeriv M p.2 f y) (coordDeriv M p.2 f y)) :=
      mul_le_mul_of_nonneg_left h13 (sq_nonneg _)
    _ = _ := by ring

/-- The bilinear form of `meanForm T K / √U`. -/
def levelForm (T Km : Mat d) (U : ℝ) : BlockVec d →ₗ[ℝ] BlockVec d →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => (u.1 ⬝ᵥ T *ᵥ v.1 +
      (u.2 - Km *ᵥ u.1) ⬝ᵥ T⁻¹ *ᵥ (v.2 - Km *ᵥ v.1)) / √U)
    (fun u u' v => by
      simp only [Prod.fst_add, Prod.snd_add, mulVec_add, add_sub_add_comm, add_dotProduct]
      ring)
    (fun c u v => by
      simp only [Prod.smul_fst, Prod.smul_snd, mulVec_smul, ← smul_sub, smul_dotProduct,
        smul_eq_mul]
      ring)
    (fun u v v' => by
      simp only [Prod.fst_add, Prod.snd_add, mulVec_add, add_sub_add_comm, dotProduct_add]
      ring)
    fun c u v => by
      simp only [Prod.smul_fst, Prod.smul_snd, mulVec_smul, ← smul_sub, dotProduct_smul,
        smul_eq_mul]
      ring

theorem levelForm_self (T Km : Mat d) (U : ℝ) (v : BlockVec d) :
    levelForm T Km U v v = meanForm T Km v.1 v.2 / √U := rfl

theorem levelForm_symm {T : Mat d} (hT : T.PosDef) (Km : Mat d) (U : ℝ) (u v : BlockVec d) :
    levelForm T Km U u v = levelForm T Km U v u := by
  have h : ∀ (A : Mat d), A.IsHermitian → ∀ a b : Vec d, a ⬝ᵥ A *ᵥ b = b ⬝ᵥ A *ᵥ a := by
    intro A hA a b
    have hA' : Aᵀ = A := by
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact hA
    rw [dotProduct_mulVec, ← mulVec_transpose, hA', dotProduct_comm]
  change (_ + _) / √U = (_ + _) / √U
  rw [h T hT.isHermitian u.1, h T⁻¹ hT.inv.isHermitian (u.2 - Km *ᵥ u.1)]

end

end HDHC.X3
