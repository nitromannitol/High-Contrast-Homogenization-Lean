module

public import HDHC.Defs.Network.Facts
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The algebra of (4.4)

Helper for `SystemProducts.Stmt` (Proposition `c:p4.1i`, Step 1, *Products*): for a network `T` and
a space of voltages stable under a set of multipliers, the one-sided bound `0 ≤ B E(f) + ⟨ℓ f, T f⟩`
gives (4.4) with the constant `8 B`, by polarization.
-/

public section

open Matrix

namespace HDHC

namespace SystemProducts

variable {X : Type*} [Fintype X]

private theorem pair_add_left (T : Matrix X X ℝ) (g g' f : X → ℝ) :
    pairing T (g + g') f = pairing T g f + pairing T g' f := by
  simp only [pairing_eq_dotProduct, add_dotProduct]

private theorem pair_add_right (T : Matrix X X ℝ) (g f f' : X → ℝ) :
    pairing T g (f + f') = pairing T g f + pairing T g f' := by
  simp only [pairing_eq_dotProduct, mulVec_add, dotProduct_add]

private theorem pair_smul_left (T : Matrix X X ℝ) (s : ℝ) (g f : X → ℝ) :
    pairing T (s • g) f = s * pairing T g f := by
  simp only [pairing_eq_dotProduct, smul_dotProduct, smul_eq_mul]

private theorem pair_smul_right (T : Matrix X X ℝ) (s : ℝ) (g f : X → ℝ) :
    pairing T g (s • f) = s * pairing T g f := by
  simp only [pairing_eq_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- If `s c ≤ a + s² b` for all `s`, then `c² ≤ 4 a b`. -/
private theorem disc {a b c : ℝ} (h : ∀ s : ℝ, s * c ≤ a + s ^ 2 * b) : c ^ 2 ≤ 4 * a * b := by
  have := discrim_le_zero (a := b) (b := -c) (c := a) fun s => by nlinarith [h s]
  simp only [discrim] at this; nlinarith

/-- The absorption: `e = E(ℓ f)`, `E = E(f)`. -/
private theorem arith {B E e : ℝ} (hB : 4 ≤ B) (hE : 0 ≤ E) (he : 0 ≤ e)
    (h : e ≤ 2 * B * √(E * e) + 2 * B * E) : 2 * √(e * E) + 2 * B * E ≤ 8 * B * E := by
  have h0 : √(E * e) = √E * √e := Real.sqrt_mul hE e
  have h0' : √(e * E) = √e * √E := Real.sqrt_mul he E
  rw [h0] at h; rw [h0']
  have h1 := Real.sq_sqrt hE
  have h2 := Real.sq_sqrt he
  have p := Real.sqrt_nonneg E
  have q := Real.sqrt_nonneg e
  have : √e ≤ 3 * B * √E := by
    by_contra hc
    have hc := not_le.1 hc
    have hq : 0 < √e := lt_of_le_of_lt (by positivity) hc
    have a1 : 3 * B * √E * √e ≤ √e * √e := mul_le_mul_of_nonneg_right hc.le q
    have a2 : 3 * B * √E * √E ≤ √e * √E := mul_le_mul_of_nonneg_right hc.le p
    have a3 : 12 * √E ≤ √e := by nlinarith
    have a4 : 12 * √E * √e ≤ √e * √e := mul_le_mul_of_nonneg_right a3 q
    nlinarith [mul_pos hq hq]
  nlinarith [mul_le_mul_of_nonneg_right this p]

/-- The algebra of (4.4): `S` the voltages that vanish at the nodes, `L` the multipliers. -/
theorem products {T : Matrix X X ℝ} (hT : IsNetwork T) {B : ℝ} (hB : 4 ≤ B)
    (S : Submodule ℝ (X → ℝ)) (L : Set (X → ℝ)) (hS : ∀ l ∈ L, ∀ f ∈ S, l * f ∈ S)
    (hL : ∀ l ∈ L, (-l) ∈ L ∧ (1 / 2 : ℝ) • (l * l) ∈ L)
    (h : ∀ l ∈ L, ∀ f ∈ S, 0 ≤ B * energy T f + pairing T (l * f) f) :
    ∀ f ∈ S, ∀ l ∈ L, |pairing T (l * f) f| + |pairing Tᵀ (l * f) f| ≤ 8 * B * energy T f := by
  have h1 : ∀ l ∈ L, ∀ f ∈ S, |pairing T (l * f) f| ≤ B * energy T f := by
    intro l hl f hf
    have a := h l hl f hf
    have b := h (-l) (hL l hl).1 f hf
    have : -l * f = (-1 : ℝ) • (l * f) := by rw [neg_one_smul, neg_mul]
    rw [this, pair_smul_left] at b
    rw [abs_le]; constructor <;> linarith
  intro f hf l hl
  obtain ⟨g, hg⟩ : ∃ g, g = l * f := ⟨_, rfl⟩
  have hgS : g ∈ S := hg ▸ hS l hl f hf
  have hE := hT.energy_nonneg f
  have he := hT.energy_nonneg g
  -- polarization
  have pol : (pairing T (l * f) g + pairing T (l * g) f) ^ 2 ≤
      4 * (B * energy T f) * (B * energy T g) := by
    refine disc fun s => ?_
    have a := (abs_le.1 (h1 l hl (f + s • g) (S.add_mem hf (S.smul_mem s hgS)))).2
    have b := (abs_le.1 (h1 l hl (f + (-s) • g) (S.add_mem hf (S.smul_mem _ hgS)))).1
    have e : ∀ s : ℝ, l * (f + s • g) = l * f + s • (l * g) := fun s => by
      rw [mul_add, mul_smul_comm]
    simp only [energy, e, pair_add_left, pair_add_right, pair_smul_left, pair_smul_right] at a b ⊢
    nlinarith
  have sq2 : |pairing T (l * g) f| ≤ 2 * B * energy T f := by
    have a := h1 _ (hL l hl).2 f hf
    have : ((1 / 2 : ℝ) • (l * l)) * f = (1 / 2 : ℝ) • (l * g) := by
      rw [hg, smul_mul_assoc, mul_assoc]
    rw [this, pair_smul_left, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at a
    linarith
  have hroot : energy T g + pairing T (l * g) f ≤ 2 * B * √(energy T f * energy T g) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hE he)]
    have : energy T g = pairing T (l * f) g := by rw [← hg]; rfl
    rw [this] at pol ⊢; nlinarith
  have key := arith (e := energy T g) hB hE he (by linarith [(abs_le.1 sq2).1])
  -- Cauchy-Schwarz for the energy
  have cs : (pairing T g f + pairing T f g) ^ 2 ≤ 4 * energy T f * energy T g := by
    refine disc fun s => ?_
    have := hT.energy_nonneg (f + (-s) • g)
    simp only [energy, pair_add_left, pair_add_right, pair_smul_left, pair_smul_right] at this ⊢
    nlinarith
  have cs' : |pairing T g f + pairing T f g| ≤ 2 * √(energy T g * energy T f) := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (mul_nonneg he hE)]; linarith
  have b1 := h1 l hl f hf
  rw [pairing_transpose, ← hg] at *
  have : |pairing T f g| ≤ |pairing T g f + pairing T f g| + |pairing T g f| := by
    have := abs_sub (pairing T g f + pairing T f g) (pairing T g f)
    rwa [add_sub_cancel_left] at this
  linarith

end SystemProducts

end HDHC
