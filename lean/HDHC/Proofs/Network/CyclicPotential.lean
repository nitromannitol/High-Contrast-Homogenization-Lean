module

public import HDHC.Statements.Network.CyclicPotential
import HDHC.Proofs.Network.NetworkDecomposition
import HDHC.Proofs.Network.CyclicPotential.Farkas
import HDHC.Defs.Network.Facts

/-!
# Proof of `CyclicPotential.Stmt`

Target: `CyclicPotential.Stmt`, (4.8). With `b x y = |v y - v x|² / 2 - θ x · (v y - v x)` one finds
a potential `q` with `q x + b x y ≤ q y`: otherwise Farkas' lemma gives a balanced flow `j ≥ 0` with
`Σ j b > 0`, and the network of `j` is a combination of permutations. Then `H u = max_x (q x - θ x ·
(u - v x) + |u - v x|² / 2)`.
-/

public section

open Matrix

namespace HDHC

/-- A potential for the edge weights `b`, from the sign of the loads of all permutations. -/
private theorem exists_potential {X : Type} [Fintype X] [DecidableEq X] {m : ℕ}
    (v θ : X → Volt m)
    (hσ : ∀ σ : Equiv.Perm X, pairing (permNetwork σ) (fun x => v x + θ x) v ≤ 0) :
    ∃ q : X → ℝ, ∀ x y,
      q x + (‖v x - v y‖ ^ 2 / 2 - inner ℝ (θ x) (v y - v x)) ≤ q y := by
  obtain ⟨b, hb⟩ : ∃ b : X → X → ℝ, ∀ x y,
      b x y = ‖v x - v y‖ ^ 2 / 2 - inner ℝ (θ x) (v y - v x) := ⟨_, fun _ _ => rfl⟩
  simp only [← hb]
  obtain ⟨cob, hcob⟩ : ∃ cob : X → X × X → ℝ, ∀ z p,
      cob z p = (if p.2 = z then 1 else 0) - (if p.1 = z then 1 else 0) :=
    ⟨_, fun _ _ => rfl⟩
  rcases N1.farkas (Sum.elim (Sum.elim cob (fun z => -cob z))
      (fun p : X × X => -(Pi.single p (1 : ℝ)))) (fun p => b p.1 p.2) with
    ⟨c, hc, h⟩ | ⟨f, hf, h⟩
  · refine ⟨fun z => c (.inl (.inl z)) - c (.inl (.inr z)), fun x y => ?_⟩
    have := congrFun h (x, y)
    simp [Fintype.sum_sum_type, Finset.sum_apply, Pi.single_apply, hcob, mul_sub,
      Finset.sum_sub_distrib] at this
    linarith [hc (.inr (x, y))]
  exfalso
  obtain ⟨j, hjf⟩ : ∃ j : X → X → ℝ, ∀ x y, j x y = -f (Pi.single (x, y) 1) := ⟨_, fun _ _ => rfl⟩
  have key : ∀ g : X × X → ℝ, ∑ x, ∑ y, j x y * g (x, y) = -f g := by
    intro g
    rw [← N1.sum_apply_single_mul f g, Fintype.sum_prod_type]
    simp only [hjf, neg_mul, Finset.sum_neg_distrib]
  have hj : ∀ x y, 0 ≤ j x y := fun x y => by
    have := hf (.inr (x, y))
    simpa [hjf] using this
  have hbal : ∀ z, ∑ x, j x z = ∑ y, j z y := by
    intro z
    have h0 : f (cob z) = 0 :=
      le_antisymm (by simpa using hf (.inl (.inr z))) (hf (.inl (.inl z)))
    have := key (cob z)
    rw [h0] at this
    simp [hcob, mul_sub, Finset.sum_sub_distrib] at this
    linarith
  obtain ⟨T, hTj⟩ : ∃ T : Matrix X X ℝ, ∀ x y,
      T x y = (if x = y then ∑ z, j x z else 0) - j x y :=
    ⟨fun x y => (if x = y then ∑ z, j x z else 0) - j x y, fun _ _ => rfl⟩
  have hT : IsNetwork T := by
    refine ⟨fun x y hxy => ?_, fun x => ?_, fun y => ?_⟩
    · simp [hTj, hxy, hj]
    · simp [hTj, Finset.sum_sub_distrib]
    · simp [hTj, Finset.sum_sub_distrib, hbal]
  obtain ⟨w, hw, hTw⟩ := NetworkDecomposition.proof X T hT
  have hneg : pairing T (fun x => v x + θ x) v ≤ 0 := by
    have : pairing T (fun x => v x + θ x) v =
        ∑ σ, w σ * pairing (permNetwork σ) (fun x => v x + θ x) v := by
      rw [hTw]
      simp only [pairing, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]
      rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
    rw [this]
    exact Finset.sum_nonpos fun σ _ => mul_nonpos_of_nonneg_of_nonpos (hw σ) (hσ σ)
  have hE : pairing T (fun x => v x + θ x) v = ∑ x, ∑ y, j x y * b x y := by
    have h1 : pairing T (fun x => v x + θ x) v = energy T v + pairing T θ v := by
      simp [pairing, energy, inner_add_left, mul_add, Finset.sum_add_distrib]
    have h2 : ∑ x, ∑ y, -T x y * ‖v x - v y‖ ^ 2 = ∑ x, ∑ y, j x y * ‖v x - v y‖ ^ 2 := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases hxy : x = y
      · simp [hxy]
      · simp [hTj, hxy]
    have h3 : pairing T θ v = -∑ x, ∑ y, j x y * inner ℝ (θ x) (v y - v x) := by
      simp only [pairing, hTj, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, inner_sub_right, mul_sub, Finset.sum_mul]
      ring
    rw [h1, hT.energy_eq, h2, h3, Finset.mul_sum, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hb]
    ring
  have := key (fun p => b p.1 p.2)
  simp only at this
  linarith

theorem CyclicPotential.proof : CyclicPotential.Stmt := by
  intro X _ _ m v θ hσ
  obtain ⟨q, hq⟩ := exists_potential v θ hσ
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨fun u => ‖u‖ ^ 2 / 2, by simpa using convexOn_const 0 convex_univ,
      fun x => hX.elim x⟩
  have hne : (Finset.univ : Finset X).Nonempty := Finset.univ_nonempty
  obtain ⟨A, hAdef⟩ : ∃ A : X → Volt m → ℝ, ∀ x u,
      A x u = q x - inner ℝ (θ x) (u - v x) + ‖u - v x‖ ^ 2 / 2 - ‖u‖ ^ 2 / 2 :=
    ⟨_, fun _ _ => rfl⟩
  refine ⟨fun u => Finset.univ.sup' hne (fun x => A x u) + ‖u‖ ^ 2 / 2, ?_, fun x u => ?_⟩
  · simp only [add_sub_cancel_right]
    have hA : ∀ x, ConvexOn ℝ Set.univ (A x) := by
      intro x
      refine ⟨convex_univ, fun u _ w _ s t _ _ hst => le_of_eq ?_⟩
      have hA' : ∀ u, A x u
          = q x + inner ℝ (θ x) (v x) + ‖v x‖ ^ 2 / 2 - inner ℝ (θ x + v x) u := by
        intro u
        rw [hAdef, norm_sub_sq_real, inner_sub_right, inner_add_left, real_inner_comm (v x) u]
        ring
      simp only [hA', inner_add_right, inner_smul_right, smul_eq_mul]
      linear_combination (q x + inner ℝ (θ x) (v x) + ‖v x‖ ^ 2 / 2) * (-hst)
    refine ⟨convex_univ, fun u _ w _ s t hs ht hst => ?_⟩
    refine Finset.sup'_le _ _ fun x _ => ((hA x).2 trivial trivial hs ht hst).trans ?_
    simp only [smul_eq_mul]
    gcongr
    · exact Finset.le_sup' (fun x => A x u) (Finset.mem_univ x)
    · exact Finset.le_sup' (fun x => A x w) (Finset.mem_univ x)
  · have h1 : Finset.univ.sup' hne (fun y => A y (v x)) ≤ q x - ‖v x‖ ^ 2 / 2 := by
      refine Finset.sup'_le _ _ fun y _ => ?_
      have := hq y x
      rw [norm_sub_rev] at this
      rw [hAdef]
      linarith
    have h2 := Finset.le_sup' (fun y => A y u) (Finset.mem_univ x)
    rw [hAdef x u] at h2
    linarith [sq_nonneg ‖u - v x‖]

end HDHC
