module

public import HDHC.Defs.Response
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Checks of the triadic descendants and of the length `L_σ`
-/

@[expose] public section

open MeasureTheory

namespace HDHC

variable {d : ℕ}

/-- The triadic descendants of `Q_t`, `t = 3^m`, are the cubes `3^k w + Q_{3^k}` with `k ≤ m` and
`w ∈ ℤ^d` whose center lies in `Q_t`. Here `k = m - n`, and `2 |w_i| < 3^n` says that the center
lies in `Q_t`. -/
theorem isTriadicDescendant_centeredCube_iff (m : ℤ) (Q : Cube d) :
    IsTriadicDescendant (centeredCube d ((3 : ℝ) ^ m)) Q ↔
      ∃ (n : ℕ) (w : Fin d → ℤ), (∀ i, 2 * |w i| < 3 ^ n) ∧
        Q = ⟨fun i => (3 : ℝ) ^ (m - n) * w i, (3 : ℝ) ^ (m - n)⟩ := by
  have hside : ∀ n : ℕ, (3 : ℝ) ^ (m - (n : ℤ)) / 3 = (3 : ℝ) ^ (m - ((n + 1 : ℕ) : ℤ)) := by
    intro n
    rw [show m - ((n + 1 : ℕ) : ℤ) = m - n - 1 by push_cast; ring, zpow_sub_one₀ (by norm_num)]
    rfl
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, 0, by simp, by ext <;> simp [centeredCube]⟩
    | third _ e ih =>
      obtain ⟨n, w, hw, rfl⟩ := ih
      refine ⟨n + 1, fun i => 3 * w i + ((e i : ℕ) : ℤ) - 1, fun i => ?_, ?_⟩
      · have h1 := hw i
        have h2 : (e i : ℕ) < 3 := (e i).2
        dsimp only
        rw [pow_succ]
        generalize (3 : ℤ) ^ n = X at h1 ⊢
        rw [← abs_two, ← abs_mul, abs_lt] at h1 ⊢
        omega
      · ext i
        · simp only [Cube.third]
          rw [hside, ← hside]
          push_cast
          ring
        · exact hside n
  · rintro ⟨n, w, hw, rfl⟩
    induction n generalizing w with
    | zero =>
      have h0 : ∀ i, w i = 0 := fun i => by
        have h := hw i
        rw [pow_zero] at h
        exact abs_eq_zero.1 (by have := abs_nonneg (w i); omega)
      have h1 : (⟨fun i => (3 : ℝ) ^ (m - (0 : ℕ)) * w i, (3 : ℝ) ^ (m - (0 : ℕ))⟩ : Cube d) =
          centeredCube d ((3 : ℝ) ^ m) := by
        ext i <;> simp [centeredCube, h0]
      rw [h1]
      exact .refl
    | succ n ih =>
      have h3 : ∀ i, ((w i + 1) % 3).toNat < 3 := fun i => by omega
      have h4 := IsTriadicDescendant.third (ih (fun i => (w i + 1) / 3) fun i => ?_)
        (fun i => ⟨((w i + 1) % 3).toNat, h3 i⟩)
      · convert h4 using 1
        ext i
        · simp only [Cube.third]
          rw [hside, ← hside]
          have h5 : w i = 3 * ((w i + 1) / 3) + (((w i + 1) % 3).toNat : ℤ) - 1 := by omega
          have h6 : (w i : ℝ) =
              3 * (((w i + 1) / 3 : ℤ) : ℝ) + (((w i + 1) % 3).toNat : ℝ) - 1 := by
            exact_mod_cast h5
          rw [h6]
          ring
        · exact (hside n).symm
      · have h1 := hw i
        have hodd : (3 : ℤ) ^ n % 2 = 1 := Int.odd_iff.1 (Odd.pow (by decide))
        rw [pow_succ] at h1
        generalize (3 : ℤ) ^ n = X at h1 hodd ⊢
        rw [← abs_two, ← abs_mul, abs_lt] at h1 ⊢
        omega

/-- A finite bound on `L_σ` asserts that a power `3^m` below the bound has the property that
defines `L_σ`. In particular the set of these powers is then not empty. -/
theorem sampleLength_le_iff (P : Measure (CoeffSpace d)) (σ B : ℝ) :
    sampleLength P σ ≤ ENNReal.ofReal B ↔
      ∃ m : ℕ, (3 : ℝ) ^ m ≤ B ∧ ∀ j : ℕ, m ≤ j → sampleContrast P (3 ^ j) ≤ 1 + σ := by
  classical
  have hcast : ∀ m : ℕ, (3 : ENNReal) ^ m = ENNReal.ofReal ((3 : ℝ) ^ m) := fun m => by
    rw [ENNReal.ofReal_pow (by norm_num)]; norm_num
  have hiff : ∀ m : ℕ, (3 : ENNReal) ^ m ≤ ENNReal.ofReal B ↔ (3 : ℝ) ^ m ≤ B := fun m => by
    rw [hcast, ENNReal.ofReal_le_ofReal_iff']
    have : (0 : ℝ) < 3 ^ m := by positivity
    constructor
    · rintro (h | h)
      · exact h
      · linarith
    · exact Or.inl
  constructor
  · intro h
    have hne : ∃ m : ℕ, ∀ j : ℕ, m ≤ j → sampleContrast P (3 ^ j) ≤ 1 + σ := by
      by_contra hcon
      have : sampleLength P σ = ⊤ := by
        refine sInf_eq_top.2 ?_
        rintro _ ⟨m, _, hm⟩
        exact (hcon ⟨m, hm⟩).elim
      rw [this] at h
      exact ENNReal.ofReal_ne_top (top_le_iff.1 h)
    refine ⟨Nat.find hne, (hiff _).1 (le_trans ?_ h), Nat.find_spec hne⟩
    refine le_sInf ?_
    rintro _ ⟨m, rfl, hm⟩
    exact pow_le_pow_right₀ (by norm_num) (Nat.find_min' hne hm)
  · rintro ⟨m, h1, h2⟩
    refine le_trans ?_ ((hiff m).2 h1)
    exact sInf_le (show (3 : ENNReal) ^ m ∈ _ from ⟨m, rfl, h2⟩)

end HDHC
