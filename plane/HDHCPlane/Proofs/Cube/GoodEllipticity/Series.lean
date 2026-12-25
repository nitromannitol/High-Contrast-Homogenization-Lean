import HDHC.Bridge.Cubes
import Homogenization.Book.Ch02.MultiscaleEllipticity

/-!
# The multiscale ellipticity constants from a bound on the descendants

The geometric series of `l:ell`, for any field, so that `Caccioppoli.Stmt` can use it for a
translated field. Helper of `GoodEllipticity.Stmt`.
-/

open MeasureTheory Homogenization.Book.Ch02
open Homogenization (TriadicCube descendantsAtDepth descendantsAtScale childCubes openCubeSet)

namespace HDHC.Plane.P2

/-- A descendant of depth `n` of the library is a triadic descendant, of side `3^(m - n)`. -/
theorem descendant_of_mem_depth {Q : TriadicCube 2} :
    ∀ {n : ℕ} {R : TriadicCube 2}, R ∈ descendantsAtDepth Q n →
      IsTriadicDescendant (Cube.ofLib Q) (Cube.ofLib R) ∧ R.scale = Q.scale - n := by
  intro n
  induction n with
  | zero =>
    intro R hR
    obtain rfl : R = Q := by simpa [descendantsAtDepth] using hR
    exact ⟨.refl, by simp⟩
  | succ n ih =>
    intro R hR
    simp only [descendantsAtDepth, Finset.mem_biUnion, childCubes, Finset.mem_image,
      Finset.mem_univ, true_and] at hR
    obtain ⟨S, hS, e, rfl⟩ := hR
    obtain ⟨h1, h2⟩ := ih hS
    refine ⟨?_, ?_⟩
    · rw [← Cube.third_ofLib]
      exact h1.third e
    · change S.scale - 1 = _
      rw [h2]
      push_cast
      ring

/-- A geometric series bounded term by term. -/
private theorem tsum_weighted_le {s p γ Λ : ℝ} (hs : 0 < s) (hp : 0 < p) (hsγ : γ / 2 < s)
    (hΛ : 0 ≤ Λ) (M : ℕ → ℝ) (hM0 : ∀ n, 0 ≤ M n) (hM : ∀ n : ℕ, M n ≤ Λ * (3 : ℝ) ^ (γ * n)) :
    0 ≤ ∑' n : ℕ, geometricWeight s p n * Real.rpow (M n) (p / 2) ∧
      (∑' n : ℕ, geometricWeight s p n * Real.rpow (M n) (p / 2)) ≤
        ((1 - (3 : ℝ) ^ (-(s * p))) / (1 - (3 : ℝ) ^ (-((s - γ / 2) * p)))) *
          Λ ^ (p / 2) := by
  set c := 1 - (3 : ℝ) ^ (-(s * p)) with hc
  set r := (3 : ℝ) ^ (-((s - γ / 2) * p)) with hr
  have hc0 : 0 ≤ c := by
    have : (3 : ℝ) ^ (-(s * p)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by nlinarith)
    linarith
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by nlinarith [mul_pos (sub_pos.2 hsγ) hp])
  have hw : ∀ n : ℕ, geometricWeight s p n = c * (3 : ℝ) ^ (-s * p * n) := by
    intro n
    rw [geometricWeight, geometricDiscount, hc, neg_mul]
    rfl
  have h0 : ∀ n : ℕ, 0 ≤ geometricWeight s p n * Real.rpow (M n) (p / 2) := fun n => by
    rw [hw]
    exact mul_nonneg (mul_nonneg hc0 (by positivity)) (Real.rpow_nonneg (hM0 n) _)
  have h1 : ∀ n : ℕ, geometricWeight s p n * Real.rpow (M n) (p / 2) ≤
      c * Λ ^ (p / 2) * r ^ n := by
    intro n
    have h2 : Real.rpow (M n) (p / 2) ≤ Λ ^ (p / 2) * (3 : ℝ) ^ (γ * n * (p / 2)) := by
      rw [Real.rpow_mul (by norm_num), ← Real.mul_rpow hΛ (by positivity)]
      exact Real.rpow_le_rpow (hM0 n) (hM n) (by positivity)
    have h3 : (3 : ℝ) ^ (-s * p * n) * (3 : ℝ) ^ (γ * n * (p / 2)) = r ^ n := by
      rw [hr, ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1
      ring
    rw [hw, ← h3]
    refine (mul_le_mul_of_nonneg_left h2 (mul_nonneg hc0 (by positivity))).trans (le_of_eq ?_)
    ring
  have hg : Summable fun n : ℕ => c * Λ ^ (p / 2) * r ^ n :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  refine ⟨tsum_nonneg h0, ((Summable.of_nonneg_of_le h0 h1 hg).tsum_le_tsum h1 hg).trans
    (le_of_eq ?_)⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  ring

private theorem finsetSupReal_le {α : Type*} {t : Finset α} {f : α → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ x ∈ t, f x ≤ b) : finsetSupReal t f ≤ b :=
  Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) hb

private theorem finsetSupReal_nonneg {α : Type*} {t : Finset α} {f : α → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ finsetSupReal t f :=
  Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact h x)

/-- The bounds of `l:ell` when the norms of the two blocks on the descendants of depth `n` are at
most `Λ 3^(γ n)`. -/
theorem ellipticity_le_of_depth_bound {γ Λ : ℝ} (hγ : 0 ≤ γ) (hΛ : 0 ≤ Λ) (Q : TriadicCube 2)
    (A : TriadicCoeffFamily 2)
    (h : ∀ n : ℕ, ∀ R ∈ descendantsAtScale Q (Q.scale - (n : ℤ)),
      coarseBMatrixNorm R A ≤ Λ * (3 : ℝ) ^ (γ * n) ∧
        coarseSigmaStarInvMatrixNorm R A ≤ Λ * (3 : ℝ) ^ (γ * n))
    (s : ℝ) (hs : γ / 2 < s) :
    (∀ p : ℝ, 1 ≤ p →
      LambdaSqFinite Q s p A ≤
        ((1 - (3 : ℝ) ^ (-(s * p))) / (1 - (3 : ℝ) ^ (-((s - γ / 2) * p)))) ^ (2 / p) * Λ ∧
      (lambdaSqFinite Q s p A)⁻¹ ≤
        ((1 - (3 : ℝ) ^ (-(s * p))) / (1 - (3 : ℝ) ^ (-((s - γ / 2) * p)))) ^ (2 / p) * Λ) ∧
    LambdaSqInfinity Q s A ≤ Λ ∧ (lambdaSqInfinity Q s A)⁻¹ ≤ Λ := by
  have hs0 : 0 < s := lt_of_le_of_lt (by positivity) hs
  have hB0 : ∀ n : ℕ, 0 ≤ maxDescendantBMatrixNormAtScale Q (Q.scale - (n : ℤ)) A :=
    fun n => finsetSupReal_nonneg fun R => norm_nonneg _
  have hS0 : ∀ n : ℕ, 0 ≤ maxDescendantSigmaStarInvMatrixNormAtScale Q (Q.scale - (n : ℤ)) A :=
    fun n => finsetSupReal_nonneg fun R => norm_nonneg _
  have hB : ∀ n : ℕ, maxDescendantBMatrixNormAtScale Q (Q.scale - (n : ℤ)) A ≤
      Λ * (3 : ℝ) ^ (γ * n) :=
    fun n => finsetSupReal_le (by positivity) fun R hR => (h n R hR).1
  have hS : ∀ n : ℕ, maxDescendantSigmaStarInvMatrixNormAtScale Q (Q.scale - (n : ℤ)) A ≤
      Λ * (3 : ℝ) ^ (γ * n) :=
    fun n => finsetSupReal_le (by positivity) fun R hR => (h n R hR).2
  refine ⟨fun p hp => ?_, ?_⟩
  · have hp0 : 0 < p := one_pos.trans_le hp
    set K := (1 - (3 : ℝ) ^ (-(s * p))) / (1 - (3 : ℝ) ^ (-((s - γ / 2) * p))) with hK
    have hK0 : 0 ≤ K := by
      have h1 : (3 : ℝ) ^ (-(s * p)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by nlinarith)
      have h2 : (3 : ℝ) ^ (-((s - γ / 2) * p)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
          (by nlinarith [mul_pos (sub_pos.2 hs) hp0])
      exact div_nonneg (by linarith) (by linarith)
    have hroot : (K * Λ ^ (p / 2)) ^ (2 / p) = K ^ (2 / p) * Λ := by
      rw [Real.mul_rpow hK0 (by positivity), ← Real.rpow_mul hΛ,
        show p / 2 * (2 / p) = 1 by field_simp, Real.rpow_one]
    obtain ⟨b0, b1⟩ := tsum_weighted_le hs0 hp0 hs hΛ _ hB0 hB
    obtain ⟨s0, s1⟩ := tsum_weighted_le hs0 hp0 hs hΛ _ hS0 hS
    constructor
    · rw [← hroot]
      exact Real.rpow_le_rpow b0 b1 (by positivity)
    · rw [← hroot]
      refine le_of_eq_of_le ?_ (Real.rpow_le_rpow s0 s1 (by positivity : (0 : ℝ) ≤ 2 / p))
      rw [lambdaSqFinite]
      exact (congrArg Inv.inv (Real.rpow_neg s0 _)).trans (inv_inv _)
  · have hle : ∀ (M : ℕ → ℝ), (∀ n : ℕ, M n ≤ Λ * (3 : ℝ) ^ (γ * n)) →
        sSup {x : ℝ | ∃ n : ℕ, x = Real.rpow (3 : ℝ) (-2 * s * (n : ℝ)) * M n} ≤ Λ := by
      intro M hM
      refine Real.sSup_le ?_ hΛ
      rintro _ ⟨n, rfl⟩
      have h1 : (3 : ℝ) ^ (-2 * s * n) * (3 : ℝ) ^ (γ * n) ≤ 1 := by
        rw [← Real.rpow_add (by norm_num)]
        refine Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) ?_
        nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      refine (mul_le_mul_of_nonneg_left (hM n) (Real.rpow_nonneg (by norm_num) _)).trans ?_
      calc _ = Λ * ((3 : ℝ) ^ (-2 * s * n) * (3 : ℝ) ^ (γ * n)) := by
            ring
        _ ≤ Λ := mul_le_of_le_one_right hΛ h1
    refine ⟨hle _ hB, ?_⟩
    rw [lambdaSqInfinity, inv_inv]
    exact hle _ hS

end HDHC.Plane.P2
