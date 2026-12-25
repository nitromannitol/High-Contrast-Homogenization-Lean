module

public import HDHC.Proofs.Exterior.Neighborhood
public import HDHC.Proofs.Exterior.RankBound
public import HDHC.Proofs.Exterior.ChargeBound.Cutoff

/-!
# Tools for the exit laws in the norm of the charge

The maximum principle for the exit laws, the room between the sets of cells, the number of the
exits, and the sum over the depths with the rank bound.
-/

public section

open Module

namespace HDHC.ExtF.Exits

/-- The maximum principle for `(𝖠 + k) w = 0` on a finite set, with `k` positive there. -/
theorem abs_le_one_of_solves {ι V : Type*} (L : RateNetwork ι V) {N : Set V} (hN : N.Finite)
    {k w : V → ℝ} (hk : ∀ x ∈ N, 0 < k x) (hw : ∀ x ∈ N, L.op w x + k x * w x = 0)
    (hb : ∀ x ∉ N, |w x| ≤ 1) (x : V) : |w x| ≤ 1 := by
  have one : ∀ u : V → ℝ, (∀ x ∈ N, L.op u x + k x * u x = 0) → (∀ x ∉ N, u x ≤ 1) →
      ∀ x, u x ≤ 1 := by
    intro u hu hu1 x
    by_contra hx
    have hxN : x ∈ N := by_contra fun h => hx (hu1 x h)
    obtain ⟨y, hy, hmax⟩ := Set.exists_max_image N u hN ⟨x, hxN⟩
    have h1 : 1 < u y := lt_of_lt_of_le (not_le.1 hx) (hmax x hxN)
    have hall : ∀ v, u v ≤ u y := fun v => by
      by_cases hv : v ∈ N
      · exact hmax v hv
      · exact (hu1 v hv).trans h1.le
    have h2 : 0 ≤ L.op u y :=
      tsum_nonneg fun e => mul_nonneg (NNReal.coe_nonneg _) (sub_nonneg.2 (hall _))
    have h3 : 0 < k y * u y := mul_pos (hk y hy) (zero_lt_one.trans h1)
    have := hu y hy
    linarith
  have hneg : ∀ x, L.op (-w) x = -L.op w x := fun x => by
    simp only [RateNetwork.op, Pi.neg_apply]
    rw [← tsum_neg]
    exact tsum_congr fun e => by ring
  refine abs_le.2 ⟨?_, one w hw (fun x hx => (abs_le.1 (hb x hx)).2) x⟩
  have := one (-w) (fun x hx => by rw [hneg, Pi.neg_apply]; linarith [hw x hx])
    (fun x hx => by rw [Pi.neg_apply]; linarith [(abs_le.1 (hb x hx)).1]) x
  rw [Pi.neg_apply] at this
  linarith

/-! ### The sets of cells -/

variable {n : ℕ}

/-- The cell of a terminal near the center of `C_z` is near `z`. -/
theorem cell_near {x : Contact 4 n} {z c : Fin 4 → ℤ} {a : Terminal 4 n} (hx : glue c a = x)
    {r : ℕ} (h : ‖x.point - intVec z‖ ≤ r) (i : Fin 4) : |c i - z i| ≤ r := by
  have h1 := (norm_le_pi_norm ((glue c a).point - intVec c) i).trans
    (WalkW5.norm_glue_point_sub_le c a)
  have h2 := (norm_le_pi_norm (x.point - intVec z) i).trans h
  subst hx
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le] at h1 h2
  have h3 : |(c i : ℝ) - z i| < r + 1 := by
    simp only [intVec] at h1 h2
    rw [abs_lt]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have h4 : |c i - z i| < r + 1 := by exact_mod_cast h3
  omega

theorem card_terminal_le : Fintype.card (Terminal 4 n) ≤ 8 * 81 ^ n := by
  have h := Fintype.card_le_of_injective (β := Fin 4 × Bool × (Fin 4 → Fin (3 ^ n)))
    (fun a : Terminal 4 n => (a.dir, a.positive,
      fun j => if h : j ≠ a.dir then a.idx ⟨j, h⟩ else 0)) (by
    rintro ⟨i, p, s⟩ ⟨i', p', s'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, h⟩ := h
    have : s = s' := by
      funext ⟨j, hj⟩
      have := congrFun h j
      simpa only [dite_eq_left_of_eq_true (eq_true hj)] using this
    rw [this])
  refine h.trans (le_of_eq ?_)
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_fun]
  rw [← pow_mul, show (81 : ℕ) = 3 ^ 4 by norm_num, ← pow_mul, mul_comm n 4]
  ring

theorem contacts_finite_card {B : Set (Fin 4 → ℤ)} (hB : B.Finite) :
    (contactsOf n B).Finite ∧ (contactsOf n B).ncard ≤ B.ncard * (8 * 81 ^ n) := by
  have hsub : contactsOf n B ⊆
      (fun q : (Fin 4 → ℤ) × Terminal 4 n => glue q.1 q.2) '' (B ×ˢ Set.univ) := by
    rintro x ⟨z, hz, a, rfl⟩
    exact ⟨(z, a), ⟨hz, trivial⟩, rfl⟩
  have hfin : (B ×ˢ (Set.univ : Set (Terminal 4 n))).Finite := hB.prod Set.finite_univ
  refine ⟨(hfin.image _).subset hsub, ?_⟩
  refine (Set.ncard_le_ncard hsub (hfin.image _)).trans ((Set.ncard_image_le hfin).trans ?_)
  rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card]
  exact Nat.mul_le_mul_left _ card_terminal_le

theorem inner_subset_contacts (B : Set (Fin 4 → ℤ)) : innerContacts n B ⊆ contactsOf n B := by
  intro x hx
  have e : glue x.1 (⟨x.2.1, true, x.2.2⟩ : Terminal 4 n) = x := by
    simp [glue]
  exact ⟨x.1, hx _ _ e, _, e⟩

/-! ### The sum over the depths -/

theorem norm_le_of_abs_le {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : (ι → ℝ) →ₗ[ℝ] E) {Q : ℝ} (hT : ∀ φ : ι → ℝ, (∀ i, |φ i| ≤ 1) → ‖T φ‖ ≤ Q)
    {c : ℝ} (hc : 0 < c) {ψ : ι → ℝ} (hψ : ∀ i, |ψ i| ≤ c) : ‖T ψ‖ ≤ c * Q := by
  have h := hT (c⁻¹ • ψ) fun i => by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hc), inv_mul_le_iff₀ hc,
      mul_one]
    exact hψ i
  rwa [map_smul, norm_smul, Real.norm_of_nonneg (inv_pos.2 hc).le, inv_mul_le_iff₀ hc] at h

private theorem sum_small (M : ℕ) : ∑ j ∈ Finset.range M, (1 / 243 : ℝ) ^ (j + 1) ≤ 1 := by
  have h : ∀ j ∈ Finset.range M, (1 / 243 : ℝ) ^ (j + 1) ≤ 1 / 2 * (1 / 2) ^ j := fun j _ => by
    rw [← pow_succ']
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  refine (Finset.sum_le_sum h).trans ?_
  rw [← Finset.mul_sum]
  linarith [sum_geometric_two_le M]

/-- The sum of `‖T e_i‖` over all directions, from corrections `B_j` of rank `N 81^{j+1}` after
which `T` is small. -/
theorem rank_telescope {ι : Type} [Fintype ι] [DecidableEq ι] {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (T : (ι → ℝ) →ₗ[ℝ] E) {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    (B : ℕ → (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) {P Q : ℝ} (hP : 0 ≤ P)
    (hT : ∀ φ : ι → ℝ, (∀ i, |φ i| ≤ 1) → ‖T φ‖ ≤ Q)
    (hrank : ∀ j < n, finrank ℝ (LinearMap.range (B j)) ≤ N * 81 ^ (j + 1))
    (hsize : ∀ j < n, ∀ φ : ι → ℝ, (∀ i, |φ i| ≤ 1) → ∀ i, |B j φ i| ≤ (N * 81 ^ (j + 1) : ℕ))
    (hdec : ∀ j < n, ∀ φ : ι → ℝ, (∀ i, |φ i| ≤ 1) →
      ‖T (φ - B j φ)‖ ≤ (1 + (N * 81 ^ (j + 1) : ℕ)) * P * (1 / 3 ^ 13) ^ (j + 1))
    (hι : Fintype.card ι ≤ N * (8 * 81 ^ n)) :
    ∑ i, ‖T (Pi.single i 1)‖ ≤ (N : ℝ) ^ 2 * (6561 * Q + 344 * P) := by
  have rb := (RankBound.proof ι).1 E
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsmall : ∀ j < n, ∀ φ : ι → ℝ, (∀ i, |φ i| ≤ 1) →
      ‖T (φ - B j φ)‖ ≤ 2 * N * P * (1 / 19683) ^ (j + 1) := by
    intro j hj φ hφ
    refine (hdec j hj φ hφ).trans ?_
    have h81 : (1 : ℝ) ≤ N * 81 ^ (j + 1) :=
      one_le_mul_of_one_le_of_one_le hN1 (one_le_pow₀ (by norm_num))
    have e : (1 / 19683 : ℝ) = 81 * (1 / 3 ^ 13) := by norm_num
    rw [e, mul_pow]
    push_cast
    calc (1 + (N : ℝ) * 81 ^ (j + 1)) * P * (1 / 3 ^ 13) ^ (j + 1)
        ≤ (2 * ((N : ℝ) * 81 ^ (j + 1))) * P * (1 / 3 ^ 13) ^ (j + 1) := by gcongr; linarith
      _ = _ := by ring
  have first : ∑ i, ‖(T ∘ₗ B 0) (Pi.single i 1)‖ ≤ (N : ℝ) ^ 2 * (6561 * Q) := by
    have h := rb (T ∘ₗ B 0) (N * 81) ((N * 81 : ℕ) * Q) (by
      rw [LinearMap.range_comp]
      exact (Submodule.finrank_map_le _ _).trans (by simpa using hrank 0 (by omega)))
      (fun φ hφ => norm_le_of_abs_le T hT (by positivity) fun i => by
        simpa using hsize 0 (by omega) φ hφ i)
    refine h.trans (le_of_eq ?_)
    push_cast
    ring
  have middle : ∀ j ∈ Finset.range (n - 1),
      ∑ i, ‖(T ∘ₗ (B (j + 1) - B j)) (Pi.single i 1)‖ ≤
        (N : ℝ) ^ 2 * P * 328 * (1 / 243) ^ (j + 1) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have h := rb (T ∘ₗ (B (j + 1) - B j)) (N * 81 ^ (j + 2) + N * 81 ^ (j + 1))
      (2 * N * P * (1 / 19683) ^ (j + 1) + 2 * N * P * (1 / 19683) ^ (j + 2)) (by
      rw [LinearMap.range_comp]
      refine (Submodule.finrank_map_le _ _).trans ?_
      have hle : LinearMap.range (B (j + 1) - B j) ≤
          LinearMap.range (B (j + 1)) ⊔ LinearMap.range (B j) := by
        rintro y ⟨x, rfl⟩
        exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨x, rfl⟩)
          (Submodule.mem_sup_right ⟨x, rfl⟩)
      refine (Submodule.finrank_mono hle).trans
        ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_)
      exact Nat.add_le_add (hrank (j + 1) (by omega)) (hrank j (by omega)))
      (fun φ hφ => by
        have e : (T ∘ₗ (B (j + 1) - B j)) φ = T (φ - B j φ) - T (φ - B (j + 1) φ) := by
          simp only [LinearMap.comp_apply, LinearMap.sub_apply, map_sub]
          abel
        rw [e]
        exact (norm_sub_le _ _).trans
          (add_le_add (hsmall j (by omega) φ hφ) (hsmall (j + 1) (by omega) φ hφ)))
    refine h.trans ?_
    have h2 : (1 / 19683 : ℝ) ^ (j + 2) ≤ (1 / 19683) ^ (j + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have e : (81 : ℝ) ^ (j + 1) * (1 / 19683) ^ (j + 1) = (1 / 243) ^ (j + 1) := by
      rw [← mul_pow]
      norm_num
    calc ((N * 81 ^ (j + 2) + N * 81 ^ (j + 1) : ℕ) : ℝ) *
          (2 * N * P * (1 / 19683) ^ (j + 1) + 2 * N * P * (1 / 19683) ^ (j + 2))
        ≤ ((N * 81 ^ (j + 2) + N * 81 ^ (j + 1) : ℕ) : ℝ) *
          (2 * N * P * (1 / 19683) ^ (j + 1) + 2 * N * P * (1 / 19683) ^ (j + 1)) := by
          gcongr
      _ = (N : ℝ) ^ 2 * P * 328 * ((81 : ℝ) ^ (j + 1) * (1 / 19683) ^ (j + 1)) := by
          push_cast
          rw [pow_succ (81 : ℝ) (j + 1)]
          ring
      _ = _ := by rw [e]
  have last : ∑ i, ‖(T - T ∘ₗ B (n - 1)) (Pi.single i 1)‖ ≤ (N : ℝ) ^ 2 * (16 * P) := by
    have h := rb (T - T ∘ₗ B (n - 1)) (N * (8 * 81 ^ n)) (2 * N * P * (1 / 19683) ^ n)
      ((LinearMap.finrank_range_le _).trans (by rwa [Module.finrank_fintype_fun_eq_card]))
      (fun φ hφ => by
        have h := hsmall (n - 1) (by omega) φ hφ
        rw [Nat.sub_add_cancel hn, map_sub] at h
        exact h)
    refine h.trans ?_
    have e : (81 : ℝ) ^ n * (1 / 19683) ^ n ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    calc ((N * (8 * 81 ^ n) : ℕ) : ℝ) * (2 * N * P * (1 / 19683) ^ n)
        = (N : ℝ) ^ 2 * (16 * P) * ((81 : ℝ) ^ n * (1 / 19683) ^ n) := by push_cast; ring
      _ ≤ (N : ℝ) ^ 2 * (16 * P) * 1 := by gcongr
      _ = _ := mul_one _
  have split : ∀ i, ‖T (Pi.single i 1)‖ ≤ ‖(T ∘ₗ B 0) (Pi.single i 1)‖ +
      ∑ j ∈ Finset.range (n - 1), ‖(T ∘ₗ (B (j + 1) - B j)) (Pi.single i 1)‖ +
      ‖(T - T ∘ₗ B (n - 1)) (Pi.single i 1)‖ := by
    intro i
    set v : ι → ℝ := Pi.single i 1
    have e : T v = (T ∘ₗ B 0) v + ∑ j ∈ Finset.range (n - 1), (T ∘ₗ (B (j + 1) - B j)) v +
        (T - T ∘ₗ B (n - 1)) v := by
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, map_sub]
      rw [Finset.sum_range_sub (fun j => T (B j v))]
      abel
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add le_rfl (norm_sum_le _ _))) le_rfl)
  refine (Finset.sum_le_sum fun i _ => split i).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm]
  have hmid := (Finset.sum_le_sum middle).trans (le_of_eq (Finset.mul_sum _ _ _).symm)
  have hmid2 := hmid.trans (mul_le_of_le_one_right (by positivity) (sum_small _))
  refine (add_le_add (add_le_add first hmid2) last).trans (le_of_eq ?_)
  ring

end HDHC.ExtF.Exits
