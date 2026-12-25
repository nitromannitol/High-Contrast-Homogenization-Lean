module

public import HDHC.Defs.Cell.Patch
public import HDHC.Defs.Network.Facts

/-!
# Helpers for `PatchTests`: vector voltages on a cut patch

The matrices `R_N` of `CutLimit` act on vector voltages component by component. Here: the identity
on the old terminals, Jensen's inequality for a Lipschitz map, the limits of the pairings, and the
terms of `⟨y, Λ' d⟩` that survive when `y` lives on the old and `d` on the new terminals.
-/

public section

open Matrix Filter

namespace HDHC.PatchTestsAux

section Avg

variable {X Y : Type*} [Fintype X] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- `R f` for a vector voltage `f`. -/
@[expose] def avg (R : Matrix Y X ℝ) (f : X → V) : Y → V := fun ξ => ∑ x, R ξ x • f x

theorem avg_apply {m : ℕ} (R : Matrix Y X ℝ) (f : X → Volt m) (ξ : Y) (c : Fin m) :
    avg R f ξ c = (R *ᵥ fun x => f x c) ξ := by
  simp [avg, mulVec, dotProduct]

/-- A matrix that reproduces the value at `x₀` of every scalar voltage does so for vectors. -/
theorem avg_of_mulVec {R : Matrix Y X ℝ} {ξ : Y} {x₀ : X} (h : ∀ f : X → ℝ, (R *ᵥ f) ξ = f x₀)
    (f : X → V) : avg R f ξ = f x₀ := by
  classical
  have h1 : ∀ x, R ξ x = if x = x₀ then 1 else 0 := fun x => by
    have h2 := h (Pi.single x 1)
    rw [mulVec_single_one, col_apply] at h2
    rw [h2, Pi.single_apply]
    exact if_congr eq_comm rfl rfl
  simp [avg, h1, ite_smul]

theorem norm_avg_sub_le {R : Matrix Y X ℝ} {ξ : Y} (h0 : ∀ x, 0 ≤ R ξ x)
    (h1 : ∑ x, R ξ x = 1) (f : X → V) (c : V) :
    ‖avg R f ξ - c‖ ≤ ∑ x, R ξ x * ‖f x - c‖ := by
  have e : avg R f ξ - c = ∑ x, R ξ x • (f x - c) := by
    simp only [avg, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h1, one_smul]
  rw [e]
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun x _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (h0 x)]

/-- A probability row: `|G(R z) - R(G z)|² ≤ (2K)² R|z - z(x₀)|²`, evaluated at one point. -/
theorem norm_comp_avg_sub_le {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {R : Matrix Y X ℝ} {ξ : Y} (h0 : ∀ x, 0 ≤ R ξ x) (h1 : ∑ x, R ξ x = 1) {G : V → W} {K : ℝ}
    (hK : 0 ≤ K) (hG : ∀ a b, ‖G a - G b‖ ≤ K * ‖a - b‖) (z : X → V) (x₀ : X) :
    ‖G (avg R z ξ) - avg R (fun x => G (z x)) ξ‖ ≤
      2 * K * √((R *ᵥ fun x => ‖z x - z x₀‖ ^ 2) ξ) := by
  set s := ∑ x, R ξ x * ‖z x - z x₀‖ with hs
  have t1 : ‖G (avg R z ξ) - G (z x₀)‖ ≤ K * s :=
    (hG _ _).trans (mul_le_mul_of_nonneg_left (norm_avg_sub_le h0 h1 z (z x₀)) hK)
  have t2 : ‖avg R (fun x => G (z x)) ξ - G (z x₀)‖ ≤ K * s := by
    refine (norm_avg_sub_le h0 h1 _ _).trans ?_
    rw [hs, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hG _ _) (h0 x)
  have t3 : s ≤ √((R *ᵥ fun x => ‖z x - z x₀‖ ^ 2) ξ) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => √(R ξ x))
      (fun x => √(R ξ x) * ‖z x - z x₀‖)
    simp only [← mul_assoc, Real.mul_self_sqrt (h0 _), mul_pow, Real.sq_sqrt (h0 _), h1,
      one_mul] at h
    exact h
  have t4 := norm_sub_le_norm_sub_add_norm_sub (G (avg R z ξ)) (G (z x₀))
    (avg R (fun x => G (z x)) ξ)
  rw [norm_sub_rev (G (z x₀))] at t4
  have t5 := mul_le_mul_of_nonneg_left t3 hK
  linarith

end Avg

section Pairing

variable {X : Type*} [Fintype X] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem pairing_eq_sum_inner (Λ : Matrix X X ℝ) (g f : X → V) :
    pairing Λ g f = ∑ x, inner ℝ (g x) (∑ y, Λ x y • f y) := by
  simp only [pairing, inner_sum, real_inner_smul_right]

theorem pairing_sub_right (Λ : Matrix X X ℝ) (g f f' : X → V) :
    pairing Λ g (fun x => f x - f' x) = pairing Λ g f - pairing Λ g f' := by
  simp only [pairing, inner_sub_right, mul_sub, Finset.sum_sub_distrib]

end Pairing

section Sum

variable {T J : Type*} [Fintype T] [Fintype J] {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]

/-- `y` lives on the old terminals and `e` on the new ones. -/
theorem pairing_old_new (P : Matrix (T ⊕ J) (T ⊕ J) ℝ) (y e : T ⊕ J → V)
    (hy : ∀ j, y (.inr j) = 0) (he : ∀ x, e (.inl x) = 0) :
    pairing P y e = ∑ x, ∑ j, P (.inl x) (.inr j) * inner ℝ (y (.inl x)) (e (.inr j)) := by
  simp [pairing, Fintype.sum_sum_type, hy, he]

/-- The rates from the old to the new terminals are bounded by the energy. -/
theorem sum_old_new_le {P : Matrix (T ⊕ J) (T ⊕ J) ℝ} (hP : IsNetwork P) (y : T ⊕ J → V)
    (hy : ∀ j, y (.inr j) = 0) :
    ∑ x, ∑ j, -P (.inl x) (.inr j) * ‖y (.inl x)‖ ^ 2 ≤ 2 * energy P y := by
  have h0 : ∀ a b, 0 ≤ -P a b * ‖y a - y b‖ ^ 2 := fun a b => by
    rcases eq_or_ne a b with rfl | h
    · simp
    · exact mul_nonneg (neg_nonneg.2 (hP.offDiag_nonpos a b h)) (sq_nonneg _)
  have h1 : ∑ x, ∑ j, -P (.inl x) (.inr j) * ‖y (.inl x)‖ ^ 2 ≤
      ∑ a, ∑ b, -P a b * ‖y a - y b‖ ^ 2 := by
    rw [Fintype.sum_sum_type]
    refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun x _ => ?_)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => h0 _ _)
    rw [Fintype.sum_sum_type]
    refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => h0 _ _)
      (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    rw [hy, sub_zero]
  rw [hP.energy_eq]
  linarith

/-- For `h ≥ 0` that vanishes at an old terminal, the sum over the new ones is at most `-(P h)`. -/
theorem sum_new_le {P : Matrix (T ⊕ J) (T ⊕ J) ℝ} (hP : IsNetwork P) {h : T ⊕ J → ℝ}
    (h0 : ∀ a, 0 ≤ h a) {x : T} (hx : h (.inl x) = 0) :
    ∑ j, -P (.inl x) (.inr j) * h (.inr j) ≤ -(P *ᵥ h) (.inl x) := by
  have e : -(P *ᵥ h) (.inl x) = ∑ a, -P (.inl x) a * h a := by
    simp [mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib]
  rw [e, Fintype.sum_sum_type]
  refine le_add_of_nonneg_left (Finset.sum_nonneg fun y _ => ?_)
  rcases eq_or_ne x y with rfl | hxy
  · simp [hx]
  · exact mul_nonneg (neg_nonneg.2 (hP.offDiag_nonpos _ _ (by simpa using hxy))) (h0 _)

end Sum

/-- The limit of `⟨y, Λ'_s R_s g⟩` when `y` does not depend on `s` and lives on the old
terminals. -/
theorem tendsto_pairing_avg {T X : Type*} [Fintype T] [Fintype X] {J : ℕ → Type*}
    [∀ s, Fintype (J s)] {m : ℕ} (e : T → X)
    (P : ∀ s, Matrix (T ⊕ J s) (T ⊕ J s) ℝ) (R : ∀ s, Matrix (T ⊕ J s) X ℝ) (Λ : Matrix X X ℝ)
    (h : ∀ (f : X → ℝ) (x : T), Tendsto (fun s => (P s *ᵥ (R s *ᵥ f)) (.inl x)) atTop
      (nhds ((Λ *ᵥ f) (e x))))
    (y : ∀ s, T ⊕ J s → Volt m) (y₀ : T → Volt m) (hy : ∀ s x, y s (.inl x) = y₀ x)
    (hy' : ∀ s j, y s (.inr j) = 0) (g : X → Volt m) :
    Tendsto (fun s => pairing (P s) (y s) (avg (R s) g)) atTop
      (nhds (∑ x, inner ℝ (y₀ x) (∑ x', Λ (e x) x' • g x'))) := by
  have e1 : ∀ s, pairing (P s) (y s) (avg (R s) g) =
      ∑ x, ∑ c, y₀ x c * (P s *ᵥ (R s *ᵥ fun x' => g x' c)) (.inl x) := fun s => by
    rw [pairing_eq_sum_inner, Fintype.sum_sum_type]
    simp only [hy', inner_zero_left, Finset.sum_const_zero, add_zero, hy]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [RCLike.inner_apply, conj_trivial]
    rw [mul_comm, WithLp.ofLp_sum, Finset.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun η _ => ?_
    simp [avg_apply]
  have e2 : ∑ x, inner ℝ (y₀ x) (∑ x', Λ (e x) x' • g x') =
      ∑ x, ∑ c, y₀ x c * (Λ *ᵥ fun x' => g x' c) (e x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [RCLike.inner_apply, conj_trivial]
    rw [mul_comm, WithLp.ofLp_sum, Finset.sum_apply]
    congr 1
  simp only [e1, e2]
  exact tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun c _ => (h _ x).const_mul _

end HDHC.PatchTestsAux
