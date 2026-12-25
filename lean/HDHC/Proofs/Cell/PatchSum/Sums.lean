module

public import HDHC.Defs.Cell.Patch
public import HDHC.Defs.Network.Facts
public import HDHC.Proofs.Cell.PatchPairing.Geometry
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The sums of (3.6)

The overlap of the patches, the two pairings written by components, Cauchy-Schwarz over the patches
and the components, and the absorption at the end of the proof of Proposition (3.6).
-/

public section

open MeasureTheory Set Matrix

namespace HDHC.C6

variable {d : ℕ} {z : Fin d → ℤ} {n N N' : ℕ} {r : ℝ} {ι : Type*} [Fintype ι]
  {ψ : ι → Vec d → ℝ} {O : ι → Box d}

open scoped Classical in
theorem card_filter_le_of_overlap (h : IsPatchCover (unitCell z) N N' r ψ O) (x : Vec d) :
    (Finset.univ.filter fun i => x ∈ (O i).closedSet).card ≤ N := by
  have h1 := h.overlap x
  rwa [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] at h1

/-- A terminal is on at most `N` of the patches. -/
theorem sum_cutTerminals_le (h : IsPatchCover (unitCell z) N N' r ψ O) (g : Terminal d n → ℝ)
    (hg : ∀ x, 0 ≤ g x) :
    ∑ i, ∑ x ∈ cutTerminals (unitCell z) n (O i), g x ≤ N * ∑ x, g x := by
  classical
  have e : ∀ i, ∑ x ∈ cutTerminals (unitCell z) n (O i), g x =
      ∑ x, if x ∈ cutTerminals (unitCell z) n (O i) then g x else 0 := fun i => by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (hg x)
  refine le_trans (Finset.card_le_card fun i hi => ?_)
    (card_filter_le_of_overlap h ((unitCell z).position x))
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨Finset.mem_univ _, (mem_cutTerminals.1 hi.2 (position_mem_square z x)).1⟩

/-- A point of the cell is in at most `N` of the patches. -/
theorem sum_integral_le (h : IsPatchCover (unitCell z) N N' r ψ O)
    (hsub : ∀ i, (O i).toSet ⊆ (unitCell z).toBox.toSet) {f : Vec d → ℝ}
    (hf : Integrable f (volume.restrict (unitCell z).toBox.toSet))
    (hf0 : ∀ᵐ x ∂volume.restrict (unitCell z).toBox.toSet, 0 ≤ f x) :
    ∑ i, ∫ x in (O i).toSet, f x ≤ N * ∫ x in (unitCell z).toBox.toSet, f x := by
  classical
  have e : ∀ i, ∫ x in (O i).toSet, f x =
      ∫ x in (unitCell z).toBox.toSet, (O i).toSet.indicator f x := fun i => by
    rw [setIntegral_indicator (O i).measurableSet_toSet, inter_eq_right.2 (hsub i)]
  have hi : ∀ i ∈ Finset.univ, Integrable ((O i).toSet.indicator f)
      (volume.restrict (unitCell z).toBox.toSet) := fun i _ =>
    hf.indicator (O i).measurableSet_toSet
  rw [Finset.sum_congr rfl fun i _ => e i, ← integral_finsetSum _ hi, ← integral_const_mul]
  refine integral_mono_ae (integrable_finsetSum _ hi) (hf.const_mul _) ?_
  filter_upwards [hf0] with x hx
  have e2 : ∑ i, (O i).toSet.indicator f x =
      ((Finset.univ.filter fun i => x ∈ (O i).toSet).card : ℝ) * f x := by
    simp only [indicator_apply]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [e2]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) hx
  refine le_trans (Finset.card_le_card fun i hi => ?_) (card_filter_le_of_overlap h x)
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, (O i).toSet_subset_closedSet hi.2⟩

/-- `⟨ψ v, Λ' w⟩`, by components. -/
theorem pairing_cutVoltage {m : ℕ} {Q : Cube d} {O : Box d} {J : Type*} [Fintype J]
    (Λ' : Matrix (cutTerminals Q n O ⊕ J) (cutTerminals Q n O ⊕ J) ℝ) (ψ : Vec d → ℝ)
    (v : Terminal d n → EuclideanSpace ℝ (Fin m))
    (w : cutTerminals Q n O ⊕ J → EuclideanSpace ℝ (Fin m)) :
    pairing Λ' (cutVoltage Q n O J ψ v) w =
      ∑ c, ∑ x : cutTerminals Q n O,
        ψ (Q.position x.1) * (v x.1 c * (Λ' *ᵥ fun ξ => w ξ c) (Sum.inl x)) := by
  unfold pairing
  rw [Fintype.sum_sum_type]
  have h0 : ∑ j : J, ∑ η, Λ' (Sum.inr j) η *
      inner ℝ (cutVoltage Q n O J ψ v (Sum.inr j)) (w η) = 0 :=
    Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun η _ => by simp [cutVoltage]
  rw [h0, add_zero, Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e : ∀ η, inner ℝ (cutVoltage Q n O J ψ v (Sum.inl x)) (w η) =
      ∑ c, ψ (Q.position x.1) * (v x.1 c * w η c) := fun η => by
    change inner ℝ (ψ (Q.position x.1) • v x.1) (w η) = _
    rw [real_inner_smul_left, PiLp.inner_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [RCLike.inner_apply, conj_trivial, mul_comm (w η c)]
  simp only [e, mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun η _ => by ring

/-- `⟨ψ Λ v, w⟩` on the old terminals, by components. -/
theorem old_eq {m : ℕ} {Q : Cube d} {O : Box d} {J : Type*} (Λ : CellMap d n)
    (v : Terminal d n → EuclideanSpace ℝ (Fin m)) (ψ : Vec d → ℝ)
    (w : cutTerminals Q n O ⊕ J → EuclideanSpace ℝ (Fin m)) :
    ∑ x : cutTerminals Q n O, ψ (Q.position x.1) *
        inner ℝ (∑ x', Λ x.1 x' • v x') (w (Sum.inl x)) =
      ∑ c, ∑ x : cutTerminals Q n O,
        ψ (Q.position x.1) * ((Λ *ᵥ fun x => v x c) x.1 * w (Sum.inl x) c) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have e : (∑ x', Λ x.1 x' • v x') c = (Λ *ᵥ fun x => v x c) x.1 := by
    simp [mulVec, dotProduct]
  rw [RCLike.inner_apply, conj_trivial, e, mul_comm (w _ c)]

/-- Cauchy-Schwarz over the patches and the components. -/
theorem cauchy_schwarz_patches {m : ℕ} {N ρ H A S Wn : ℝ} {X Y Nv Nw : ι → Fin m → ℝ}
    (hρ : 0 < ρ) (hH : 1 ≤ H) (hA : 0 ≤ A) (hN : 0 ≤ N)
    (hX : ∀ i c, 0 ≤ X i c) (hY : ∀ i c, 0 ≤ Y i c) (hv : ∀ i c, 0 ≤ Nv i c)
    (hw : ∀ i c, 0 ≤ Nw i c) (hXs : ∑ i, ∑ c, X i c ≤ 2 * N / ρ)
    (hYs : ∑ i, ∑ c, Y i c ≤ 2 * S) (hvs : ∑ i, ∑ c, Nv i c ≤ N * A * H)
    (hws : ∑ i, ∑ c, Nw i c ≤ Wn) :
    ∑ i, ∑ c, (ρ * (√(X i c) * √(Y i c)) +
        √ρ * (√(Nv i c) * √(Y i c) + √(Nw i c) * √(X i c))) ≤
      (2 * √N + √(2 * N * A) + √(2 * N)) * √H * (√(ρ * S) + √Wn) := by
  have cs : ∀ (f g : ι → Fin m → ℝ) (F G : ℝ), (∀ i c, 0 ≤ f i c) → (∀ i c, 0 ≤ g i c) →
      ∑ i, ∑ c, f i c ≤ F → ∑ i, ∑ c, g i c ≤ G →
      ∑ i, ∑ c, √(f i c) * √(g i c) ≤ √F * √G := by
    intro f g F G hf hg hF hG
    rw [← Fintype.sum_prod_type'] at hF hG ⊢
    refine (Real.sum_sqrt_mul_sqrt_le _ (fun p : ι × Fin m => hf p.1 p.2)
      fun p => hg p.1 p.2).trans ?_
    exact mul_le_mul (Real.sqrt_le_sqrt hF) (Real.sqrt_le_sqrt hG) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
  have h1 := cs X Y _ _ hX hY hXs hYs
  have h2 := cs Nv Y _ _ hv hY hvs hYs
  have h3 := cs Nw X _ _ hw hX hws hXs
  have split : ∑ i, ∑ c, (ρ * (√(X i c) * √(Y i c)) +
        √ρ * (√(Nv i c) * √(Y i c) + √(Nw i c) * √(X i c))) =
      ρ * (∑ i, ∑ c, √(X i c) * √(Y i c)) +
        √ρ * ((∑ i, ∑ c, √(Nv i c) * √(Y i c)) + ∑ i, ∑ c, √(Nw i c) * √(X i c)) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [split]
  refine (add_le_add (mul_le_mul_of_nonneg_left h1 hρ.le)
    (mul_le_mul_of_nonneg_left (add_le_add h2 h3) (Real.sqrt_nonneg _))).trans ?_
  have hsρ := Real.sq_sqrt hρ.le
  have hsρ0 : √ρ ≠ 0 := (Real.sqrt_pos.2 hρ).ne'
  have e1 : √(2 * N / ρ) = √(2 * N) / √ρ := Real.sqrt_div (by positivity) _
  have e2 : √(2 * S) = √2 * √S := Real.sqrt_mul zero_le_two _
  have e3 : √(2 * N) = √2 * √N := Real.sqrt_mul zero_le_two _
  have e4 : √(N * A * H) = √N * √A * √H := by
    rw [Real.sqrt_mul (mul_nonneg hN hA), Real.sqrt_mul hN]
  have e5 : √(2 * N * A) = √2 * √N * √A := by
    rw [Real.sqrt_mul (by positivity), e3]
  have e6 : √(ρ * S) = √ρ * √S := Real.sqrt_mul hρ.le _
  have key : ρ * (√(2 * N / ρ) * √(2 * S)) +
      √ρ * (√(N * A * H) * √(2 * S) + √Wn * √(2 * N / ρ)) =
      2 * √N * (√ρ * √S) + √2 * √N * √A * √H * (√ρ * √S) + √2 * √N * √Wn := by
    have h22 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
    have hρρ : ρ / √ρ = √ρ := Real.div_sqrt
    rw [e1, e2, e3, e4]
    calc ρ * (√2 * √N / √ρ * (√2 * √S)) +
          √ρ * (√N * √A * √H * (√2 * √S) + √Wn * (√2 * √N / √ρ))
        = (√2 * √2) * √N * √S * (ρ / √ρ) + √2 * √N * √A * √H * (√ρ * √S) +
            √2 * √N * √Wn * (√ρ / √ρ) := by ring
      _ = _ := by rw [h22, hρρ, div_self hsρ0]; ring
  rw [key, e5, e6, e3]
  have hH1 : 1 ≤ √H := Real.one_le_sqrt.2 hH
  have a1 : 2 * √N * (√ρ * √S) ≤ 2 * √N * √H * (√ρ * √S) :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hH1) (by positivity)
  have a3 : √2 * √N * √Wn ≤ √2 * √N * √H * √Wn :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hH1) (by positivity)
  have n1 : 0 ≤ 2 * √N * √H * √Wn := by positivity
  have n2 : 0 ≤ √2 * √N * √A * √H * √Wn := by positivity
  have n3 : 0 ≤ √2 * √N * √H * (√ρ * √S) := by positivity
  have e7 : (2 * √N + √2 * √N * √A + √2 * √N) * √H * (√ρ * √S + √Wn) =
      2 * √N * √H * (√ρ * √S) + √2 * √N * √A * √H * (√ρ * √S) + √2 * √N * √H * √Wn +
        (2 * √N * √H * √Wn + √2 * √N * √A * √H * √Wn + √2 * √N * √H * (√ρ * √S)) := by
    ring
  rw [e7]
  linarith only [a1, a3, n1, n2, n3]

/-- The absorption at the end of the proof of (3.6). -/
theorem absorb {S C1 H e r γ ρ κ M : ℝ} (hρ : 1 ≤ ρ) (hH : 1 ≤ H) (he : 1 ≤ e) (hC : 0 ≤ C1)
    (hκ : 0 ≤ κ) (hM : 0 ≤ M) (hr0 : 0 < r) (hr1 : r ≤ 1) (hγ : 0 ≤ γ) (hS : 0 ≤ S)
    (h : S ≤ C1 * H ^ e * r ^ (-((1 + γ) / 2)) * (√(ρ * S) + κ * √(M * H))) :
    S ≤ (C1 ^ 2 + 2 * C1 * κ * √M) * H ^ (2 * e) * ρ * r ^ (-(1 + γ)) := by
  have hρ0 : 0 ≤ ρ := le_trans zero_le_one hρ
  have hH0 : 0 < H := lt_of_lt_of_le zero_lt_one hH
  set t : ℝ := r ^ (-((1 + γ) / 2)) with ht
  have ht0 : 0 ≤ t := Real.rpow_nonneg hr0.le _
  have ht2 : r ^ (-(1 + γ)) = t ^ 2 := by
    rw [ht, ← Real.rpow_mul_natCast hr0.le]; congr 1; push_cast; ring
  have ht1 : 1 ≤ t :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 hr1 (by linarith)
  have hHe : H ^ (2 * e) = (H ^ e) ^ 2 := by
    rw [← Real.rpow_mul_natCast hH0.le]; congr 1; push_cast; ring
  set α : ℝ := C1 * H ^ e * t * √ρ with hα
  set β : ℝ := C1 * H ^ e * t * (κ * √(M * H)) with hβ
  have h1 : S ≤ α * √S + β := by
    refine h.trans (le_of_eq ?_)
    rw [hα, hβ, Real.sqrt_mul hρ0]; ring
  have h2 : S ≤ α ^ 2 + 2 * β := by
    have h3 := sq_nonneg (√S - α)
    have h4 := Real.sq_sqrt hS
    nlinarith only [h1, h3, h4]
  have h5 : α ^ 2 = C1 ^ 2 * H ^ (2 * e) * ρ * t ^ 2 := by
    rw [hα, hHe, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hρ0]; ring
  have h6 : H ^ e * √H ≤ H ^ (2 * e) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hH0]
    exact Real.rpow_le_rpow_of_exponent_le hH (by linarith)
  have h7 : t ≤ ρ * t ^ 2 := by
    have h8 : t ≤ t ^ 2 := by rw [sq]; exact le_mul_of_one_le_left ht0 ht1
    exact h8.trans (le_mul_of_one_le_left (sq_nonneg _) hρ)
  have h9 : β ≤ C1 * κ * √M * H ^ (2 * e) * ρ * t ^ 2 := by
    have e1 : β = C1 * κ * √M * (H ^ e * √H) * t := by
      rw [hβ, Real.sqrt_mul hM]; ring
    have e2 : C1 * κ * √M * H ^ (2 * e) * ρ * t ^ 2 =
        C1 * κ * √M * H ^ (2 * e) * (ρ * t ^ 2) := by ring
    rw [e1, e2]
    have h10 : 0 ≤ C1 * κ * √M := mul_nonneg (mul_nonneg hC hκ) (Real.sqrt_nonneg _)
    exact mul_le_mul (mul_le_mul_of_nonneg_left h6 h10) h7 ht0
      (mul_nonneg h10 (Real.rpow_nonneg hH0.le _))
  rw [ht2]
  refine h2.trans ?_
  rw [h5]
  have e3 : (C1 ^ 2 + 2 * C1 * κ * √M) * H ^ (2 * e) * ρ * t ^ 2 =
      C1 ^ 2 * H ^ (2 * e) * ρ * t ^ 2 + 2 * (C1 * κ * √M * H ^ (2 * e) * ρ * t ^ 2) := by ring
  rw [e3]
  linarith only [h9]

end HDHC.C6
