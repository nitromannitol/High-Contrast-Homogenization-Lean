module

public import HDHC.Statements.Cell.CutLimit
public import HDHC.Proofs.Cell.PatchTests.Algebra
public import HDHC.Proofs.Cell.PatchTests.Energy
public import HDHC.Proofs.Cell.PatchTests.Limit

/-!
# Helpers for `PatchTests`: Step 4 of Lemma 3.1 for the normalized voltage

Proof of Lemma `c:pl3.1` after the scaling: `E_P(z) = 1`, `φ_i(0) = 0` and `|φ_i(a) - φ_i(b)| ≤ (1 +
|a| + |b|)|a - b|`. The conclusion of `PatchSum` for the voltage `v = (1, z)` is a hypothesis here;
`CutLimit` is applied to each box with one common index.
-/

public section

open MeasureTheory Matrix Filter

namespace HDHC.PatchTestsAux

set_option linter.unusedSectionVars false in
/-- The bound of `PatchSum` at the voltage `v`, for every choice of new contacts, with the constant
`K` and `R = r^{-ζ}`. -/
@[expose] def SumBound {d n m : ℕ} (z : Fin d → ℤ) (a : CoeffSpace d) (Λ : CellMap d n)
    {ι : Type} [Fintype ι] (ψ : ι → Vec d → ℝ) (O : ι → Box d) (ρ K R : ℝ)
    (v : Terminal d n → Volt m) : Prop :=
  ∀ (J : ι → Type) [∀ i, Fintype (J i)] (P : ∀ i, J i → Set (Vec d)) (τ : ∀ i, J i → ℝ)
    (Λ' : ∀ i, Matrix (cutTerminals (unitCell z) n (O i) ⊕ J i)
      (cutTerminals (unitCell z) n (O i) ⊕ J i) ℝ),
    (∀ i, (cutContacts (unitCell z) n (O i) (P i) (τ i)).IsValid (O i)) →
    (∀ i, IsRobinMap (O i) (cutContacts (unitCell z) n (O i) (P i) (τ i)) a.field (Λ' i)) →
    let y := fun i => cutVoltage (unitCell z) n (O i) (J i) (ψ i) v
    (∀ w : ∀ i, cutTerminals (unitCell z) n (O i) ⊕ J i → Volt m,
      ∑ i, |pairing (Λ' i) (y i) (w i) + ∑ x : cutTerminals (unitCell z) n (O i),
          ψ i ((unitCell z).position x.1) * inner ℝ (∑ x', Λ x.1 x' • v x') (w i (Sum.inl x))| ≤
        K * R * (√(ρ * ∑ i, energy (Λ' i) (w i)) +
          √(∑ i, ∑ x : cutTerminals (unitCell z) n (O i),
            contactArea d n * ‖w i (Sum.inl x)‖ ^ 2))) ∧
      ∑ i, energy (Λ' i) (y i) ≤ K * ρ * R ^ 2

variable {d n k m N N' : ℕ}

theorem core_bound (hNet : RobinNetwork.Stmt) (hE : RobinEnergy.Stmt) (hC : CellContacts.Stmt)
    (hCut : CutLimit.Stmt) [NeZero d] (z : Fin d → ℤ) (a : CoeffSpace d) (hk : k ≤ n)
    {Λ : CellMap d n} (hΛ : IsCellRobinMap a.field z Λ)
    {ι : Type} [Fintype ι] {ψ : ι → Vec d → ℝ} {O : ι → Box d}
    (hcov : IsPatchCover (unitCell z) N N' (mesh k) ψ O) {κ : ℝ} (hκ : 0 ≤ κ)
    (hψ : ∀ i, IsPatchFunction (unitCell z) κ (mesh k) (ψ i))
    {ρ K R W : ℝ} (hρ : 1 ≤ ρ) (hK : 0 ≤ K) (hR : 0 ≤ R)
    (Z : Terminal d n → Volt m) (hE1 : energy (ρ • Λ) Z = 1) (hW : areaNormSq Z ≤ W)
    (φ : ι → Volt m → ℝ) (h0 : ∀ i, φ i 0 = 0)
    (hφ : ∀ i s t, |φ i s - φ i t| ≤ (1 + ‖s‖ + ‖t‖) * ‖s - t‖)
    (hsum : SumBound z a Λ ψ O ρ K R fun x => hat (Z x)) :
    ∑ i, |pairing Λ (fun x => ψ i ((unitCell z).position x)) (fun x => φ i (Z x))| ≤
      K * R * (√(25 * (N + 1)) + √(25 * N * W)) + 10 * √(2 * (2 * N + 1) * K) * R +
        10 * κ * N + 1 := by
  obtain ⟨hΛn, -⟩ := robin_isNetwork hNet hC a z hΛ
  have hρ0 : 0 < ρ := by linarith
  set ψ' : ι → Terminal d n → ℝ := fun i x => ψ i ((unitCell z).position x) with hψ'
  set v : Terminal d n → Volt (m + 1) := fun x => hat (Z x) with hv
  set g : ι → Terminal d n → Volt (m + 1) := fun i x => quot (φ i) (Z x) with hg
  have hG : ∀ i s t, ‖quot (φ i) s - quot (φ i) t‖ ≤ 5 * ‖s - t‖ := fun i =>
    norm_quot_sub_le (h0 i) (hφ i)
  have hSZ : energy Λ Z = ρ⁻¹ := by
    rw [energy_smul] at hE1
    exact eq_inv_of_mul_eq_one_right hE1
  have hzero : ∀ i x, x ∉ cutTerminals (unitCell z) n (O i) → ψ' i x = 0 := fun i x hx =>
    cover_eq_zero hcov hk i x hx
  have hrestrict : ∀ i (f : Terminal d n → ℝ), (∀ x, x ∉ cutTerminals (unitCell z) n (O i) →
      f x = 0) → ∑ x : cutTerminals (unitCell z) n (O i), f x.1 = ∑ x, f x := fun i f hf => by
    rw [Finset.sum_coe_sort (cutTerminals (unitCell z) n (O i)) f]
    exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx => hf x hx
  -- the cut patches
  have hcut := fun i => hCut d z a n k N' hk Λ hΛ (O i) (hcov.nondegenerate i)
    (hcov.isCellUnion i)
  choose J P τ Λ' Rm hcut1 hcut2 using hcut
  have hsub : ∀ i, (O i).toSet ⊆ (unitCell z).toBox.closedSet := fun i x hx j => by
    have h := toSet_subset_of_isCellUnion (hcov.isCellUnion i) (hcov.nondegenerate i) hx j
    exact ⟨h.1.le, h.2.le⟩
  have hnet' : ∀ i s, IsNetwork (Λ' i s) := fun i s =>
    ((hNet d (O i) (hcov.nondegenerate i) a.field
      (isEllipticOn_of_subset_cell a z (measurableSet_boxSet _) (hsub i))
      (cutTerminals (unitCell z) n (O i) ⊕ Fin (J i s))
      (cutContacts (unitCell z) n (O i) (P i s) (τ i s)) (hcut1 i s).1).2 _ (hcut1 i s).2.1).1
  have hold : ∀ i s x, ∀ (f : Terminal d n → Volt (m + 1)),
      avg (Rm i s) f (.inl x) = f x.1 := fun i s x f =>
    avg_of_mulVec (fun h => (hcut1 i s).2.2.2.2 h x) f
  have holdZ : ∀ i s x, avg (Rm i s) Z (.inl x) = Z x.1 := fun i s x =>
    avg_of_mulVec (fun h => (hcut1 i s).2.2.2.2 h x) Z
  set y : ∀ i s, cutTerminals (unitCell z) n (O i) ⊕ Fin (J i s) → Volt (m + 1) :=
    fun i s => cutVoltage (unitCell z) n (O i) (Fin (J i s)) (ψ i) v with hy
  set w : ∀ i s, cutTerminals (unitCell z) n (O i) ⊕ Fin (J i s) → Volt (m + 1) :=
    fun i s ξ => quot (φ i) (avg (Rm i s) Z ξ) with hw
  set dd : ∀ i s, cutTerminals (unitCell z) n (O i) ⊕ Fin (J i s) → Volt (m + 1) :=
    fun i s ξ => w i s ξ - avg (Rm i s) (g i) ξ with hdd
  have hwold : ∀ i s x, w i s (.inl x) = g i x.1 := fun i s x => by simp only [hw, hg, holdZ]
  -- the three parts of the identity (24)
  set A : ι → ℝ := fun i => ∑ x : cutTerminals (unitCell z) n (O i),
    ψ' i x.1 * inner ℝ (∑ x', Λ x.1 x' • v x') (g i x.1) with hA
  set B : ι → ℝ := fun i => pairing Λ (fun x => ψ' i x • v x) (g i) with hB
  set Cr : ι → ℝ := fun i => ∑ x, ∑ x', Λ x x' * ψ' i x * inner ℝ (v x - v x') (g i x - g i x')
    with hCr
  have hid : ∀ i, pairing Λ (ψ' i) (fun x => φ i (Z x)) = A i + B i + Cr i := fun i => by
    have h := pairing_product hΛn (ψ' i) v (g i)
    have e : (fun x => inner ℝ (v x) (g i x)) = fun x => φ i (Z x) :=
      funext fun x => inner_hat_quot (φ i) (Z x)
    rw [e] at h
    rw [h]
    simp only [hA, hB, hCr]
    rw [hrestrict i (fun x => ψ' i x * inner ℝ (∑ x', Λ x x' • v x') (g i x))
      (fun x hx => by simp [hzero i x hx])]
  have hsplit : ∀ i s, pairing Λ (ψ' i) (fun x => φ i (Z x)) =
      (pairing (Λ' i s) (y i s) (w i s) + A i) - pairing (Λ' i s) (y i s) (dd i s) +
        (B i - pairing (Λ' i s) (y i s) (avg (Rm i s) (g i))) + Cr i := fun i s => by
    rw [hid i, hdd, pairing_sub_right]
    ring
  -- the limit of the second part
  have hBlim : ∀ i, Tendsto (fun s => pairing (Λ' i s) (y i s) (avg (Rm i s) (g i))) atTop
      (nhds (B i)) := fun i => by
    have h := tendsto_pairing_avg (J := fun s => Fin (J i s))
      (T := cutTerminals (unitCell z) n (O i)) Subtype.val (Λ' i) (Rm i) Λ
      (fun f x => (hcut2 i f).1 x) (y i) (fun x => ψ' i x.1 • v x.1) (fun _ _ => rfl)
      (fun _ _ => rfl) (g i)
    have e : ∑ x : cutTerminals (unitCell z) n (O i),
        inner ℝ (ψ' i x.1 • v x.1) (∑ x', Λ x.1 x' • g i x') = B i := by
      rw [hrestrict i (fun x => inner ℝ (ψ' i x • v x) (∑ x', Λ x x' • g i x'))
        (fun x hx => by simp [hzero i x hx])]
      exact (pairing_eq_sum_inner _ _ _).symm
    rwa [e] at h
  have h3 : ∀ᶠ s in atTop,
      ∑ i, |B i - pairing (Λ' i s) (y i s) (avg (Rm i s) (g i))| < 1 := by
    have h : Tendsto (fun s => ∑ i, |B i - pairing (Λ' i s) (y i s) (avg (Rm i s) (g i))|) atTop
        (nhds (∑ i : ι, |B i - B i|)) :=
      tendsto_finsetSum _ fun i _ => (tendsto_const_nhds.sub (hBlim i)).abs
    simp only [sub_self, abs_zero, Finset.sum_const_zero] at h
    exact h.eventually_lt_const one_pos
  -- the energies of the averaged voltages
  have hfe : ∀ c : Fin m, ∃ (u : H1Function (unitCell z).toSet) (g' : Vec d → ℝ),
      IsForwardExtension (unitCell z).toBox ((unitCell z).contacts n (mesh n)⁻¹) a.field
        (fun x => Z x c) u g' := fun c => by
    obtain ⟨u, g', h, -⟩ := hΛ fun x => Z x c
    exact ⟨u, g', h⟩
  choose uf gf huf using hfe
  have hSlim : Tendsto (fun s => ∑ i, energy (Λ' i s) (avg (Rm i s) Z)) atTop
      (nhds (∑ i, ∑ c, patchEnergy a z n (O i) (fun x => Z x c) (uf c) (gf c))) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    have e : ∀ s, energy (Λ' i s) (avg (Rm i s) Z) =
        ∑ c, energy (Λ' i s) (Rm i s *ᵥ fun x => Z x c) := fun s => by
      rw [energy_eq_sum_components]
      simp only [avg_apply]
    simp only [e]
    exact tendsto_finsetSum _ fun c _ => (hcut2 i _).2 _ _ (huf c)
  have hSle : ∑ i, ∑ c, patchEnergy a z n (O i) (fun x => Z x c) (uf c) (gf c) ≤ N * ρ⁻¹ := by
    rw [Finset.sum_comm, ← hSZ, energy_eq_sum_components, Finset.mul_sum]
    exact Finset.sum_le_sum fun c _ =>
      sum_patchEnergy_le hE hC hcov a hΛ _ _ _ (huf c)
  have h1 : ∀ᶠ s in atTop, ∑ i, energy (Λ' i s) (avg (Rm i s) Z) < (N + 1) * ρ⁻¹ := by
    refine hSlim.eventually_lt_const (hSle.trans_lt ?_)
    exact mul_lt_mul_of_pos_right (by linarith) (inv_pos.2 hρ0)
  -- the rates from the old to the new terminals against `|z - z(x)|²`
  set bx : Terminal d n → Terminal d n → ℝ := fun x x' => ‖Z x' - Z x‖ ^ 2 with hbx
  have hblim : Tendsto (fun s => ∑ i, ∑ x : cutTerminals (unitCell z) n (O i),
        -(Λ' i s *ᵥ (Rm i s *ᵥ bx x.1)) (.inl x)) atTop
      (nhds (∑ i, ∑ x : cutTerminals (unitCell z) n (O i), -(Λ *ᵥ bx x.1) x.1)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun x _ => ((hcut2 i (bx x.1)).1 x).neg
  have hble : ∑ i, ∑ x : cutTerminals (unitCell z) n (O i), -(Λ *ᵥ bx x.1) x.1 ≤
      N * (2 * ρ⁻¹) := by
    set f : Terminal d n → ℝ := fun x => ∑ x', -Λ x x' * ‖Z x - Z x'‖ ^ 2 with hf
    have e : ∀ x, -(Λ *ᵥ bx x) x = f x := fun x => by
      simp only [mulVec, dotProduct, hf, hbx, neg_mul, Finset.sum_neg_distrib, norm_sub_rev (Z x)]
    have f0 : ∀ x, 0 ≤ f x := fun x => Finset.sum_nonneg fun x' _ => by
      rcases eq_or_ne x x' with rfl | h
      · simp
      · exact mul_nonneg (neg_nonneg.2 (hΛn.offDiag_nonpos x x' h)) (sq_nonneg _)
    have fs : ∑ x, f x = 2 * ρ⁻¹ := by
      rw [← hSZ, hΛn.energy_eq]; simp only [hf]; ring
    simp only [e]
    rw [← fs]
    exact sum_cutTerminals_le hcov f0
  have h2 : ∀ᶠ s in atTop, ∑ i, ∑ x : cutTerminals (unitCell z) n (O i),
      -(Λ' i s *ᵥ (Rm i s *ᵥ bx x.1)) (.inl x) < (2 * N + 1) * ρ⁻¹ := by
    refine hblim.eventually_lt_const (hble.trans_lt ?_)
    have := inv_pos.2 hρ0
    nlinarith
  obtain ⟨s, h1, h2, h3⟩ := (h1.and (h2.and h3)).exists
  obtain ⟨hfirst, hSy⟩ := hsum (fun i => Fin (J i s)) (fun i => P i s) (fun i => τ i s)
    (fun i => Λ' i s) (fun i => (hcut1 i s).1) (fun i => (hcut1 i s).2.1)
  -- first part: `PatchSum` for `w`
  have T1 : ∑ i, |pairing (Λ' i s) (y i s) (w i s) + A i| ≤
      K * R * (√(25 * (N + 1)) + √(25 * N * W)) := by
    have h := hfirst fun i => w i s
    have e : ∀ i, (∑ x : cutTerminals (unitCell z) n (O i), ψ i ((unitCell z).position x.1) *
        inner ℝ (∑ x', Λ x.1 x' • v x') (w i s (Sum.inl x))) = A i := fun i => by
      simp only [hA, hψ', hwold]
    simp only [e] at h
    refine h.trans (mul_le_mul_of_nonneg_left (add_le_add (Real.sqrt_le_sqrt ?_)
      (Real.sqrt_le_sqrt ?_)) (mul_nonneg hK hR))
    · have hw' : ∑ i, energy (Λ' i s) (w i s) ≤ 25 * ((N + 1) * ρ⁻¹) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left h1.le (by norm_num))
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        refine (energy_comp_le (hnet' i s) (hG i) _).trans_eq ?_
        norm_num
      refine (mul_le_mul_of_nonneg_left hw' hρ0.le).trans_eq ?_
      field_simp
    · have hg' : ∀ i x, contactArea d n * ‖g i x‖ ^ 2 ≤ 25 * (contactArea d n * ‖Z x‖ ^ 2) :=
        fun i x => by
          have h := pow_le_pow_left₀ (norm_nonneg _) (norm_quot_le (h0 i) (hφ i) (Z x)) 2
          have := contactArea_pos d n
          simp only [hg]
          nlinarith
      have h' : ∑ i, ∑ x : cutTerminals (unitCell z) n (O i), contactArea d n * ‖Z x.1‖ ^ 2 ≤
          N * areaNormSq Z :=
        sum_cutTerminals_le hcov (f := fun x => contactArea d n * ‖Z x‖ ^ 2) fun x =>
          mul_nonneg (contactArea_pos d n).le (sq_nonneg _)
      calc ∑ i, ∑ x : cutTerminals (unitCell z) n (O i), contactArea d n * ‖w i s (.inl x)‖ ^ 2
          ≤ ∑ i, ∑ x : cutTerminals (unitCell z) n (O i),
              25 * (contactArea d n * ‖Z x.1‖ ^ 2) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => by
              rw [hwold]; exact hg' i x.1
        _ = 25 * ∑ i, ∑ x : cutTerminals (unitCell z) n (O i),
              contactArea d n * ‖Z x.1‖ ^ 2 := by simp only [Finset.mul_sum]
        _ ≤ 25 * (N * W) := mul_le_mul_of_nonneg_left
            (h'.trans (mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg _))) (by norm_num)
        _ = 25 * N * W := by ring
  -- second part: the averaging error
  have T2 : ∑ i, |pairing (Λ' i s) (y i s) (dd i s)| ≤ 10 * √(2 * (2 * N + 1) * K) * R := by
    set h : ∀ i, cutTerminals (unitCell z) n (O i) →
        cutTerminals (unitCell z) n (O i) ⊕ Fin (J i s) → ℝ :=
      fun i x => Rm i s *ᵥ bx x.1 with hh
    have hh0 : ∀ i x ξ, 0 ≤ h i x ξ := fun i x ξ =>
      Finset.sum_nonneg fun x' _ => mul_nonneg ((hcut1 i s).2.2.1 ξ x') (sq_nonneg _)
    set rate : ∀ i, cutTerminals (unitCell z) n (O i) → Fin (J i s) → ℝ :=
      fun i x j => -Λ' i s (.inl x) (.inr j) with hrate
    have r0 : ∀ i x j, 0 ≤ rate i x j := fun i x j =>
      neg_nonneg.2 ((hnet' i s).offDiag_nonpos _ _ (by simp))
    set f1 : ι → ℝ := fun i => ∑ x, ∑ j, rate i x j * ‖y i s (.inl x)‖ ^ 2 with hf1
    set f2 : ι → ℝ := fun i => ∑ x, ∑ j, rate i x j * h i x (.inr j) with hf2
    have p1 : ∀ i x j, 0 ≤ rate i x j * ‖y i s (.inl x)‖ ^ 2 := fun i x j =>
      mul_nonneg (r0 i x j) (sq_nonneg _)
    have p2 : ∀ i x j, 0 ≤ rate i x j * h i x (.inr j) := fun i x j =>
      mul_nonneg (r0 i x j) (hh0 i x _)
    have q1 : ∀ i, 0 ≤ f1 i := fun i =>
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun j _ => p1 i x j
    have q2 : ∀ i, 0 ≤ f2 i := fun i =>
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun j _ => p2 i x j
    have each : ∀ i, |pairing (Λ' i s) (y i s) (dd i s)| ≤ 10 * (√(f1 i) * √(f2 i)) := fun i => by
      have dold : ∀ x, dd i s (.inl x) = 0 := fun x => by
        simp only [hdd, hwold, hold, sub_self]
      have dnew : ∀ x j, ‖dd i s (.inr j)‖ ≤ 10 * √(h i x (.inr j)) := fun x j => by
        have h' := norm_comp_avg_sub_le (R := Rm i s) (ξ := .inr j)
          (fun x' => (hcut1 i s).2.2.1 _ x')
          ((hcut1 i s).2.2.2.1 _) (by norm_num : (0 : ℝ) ≤ 5) (hG i) Z x.1
        refine h'.trans_eq ?_
        norm_num [hh, hbx]
      have inner1 : ∀ x, ∑ j, rate i x j * ‖y i s (.inl x)‖ * √(h i x (.inr j)) ≤
          √(∑ j, rate i x j * ‖y i s (.inl x)‖ ^ 2) * √(∑ j, rate i x j * h i x (.inr j)) :=
        fun x => by
          refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_)
            (Real.sum_sqrt_mul_sqrt_le _ (p1 i x) (p2 i x))
          rw [Real.sqrt_mul (r0 i x j), Real.sqrt_mul (r0 i x j), Real.sqrt_sq (norm_nonneg _)]
          have hs := Real.mul_self_sqrt (r0 i x j)
          linear_combination (-(‖y i s (.inl x)‖ * √(h i x (.inr j)))) * hs
      have outer : ∑ x, √(∑ j, rate i x j * ‖y i s (.inl x)‖ ^ 2) *
          √(∑ j, rate i x j * h i x (.inr j)) ≤ √(f1 i) * √(f2 i) :=
        Real.sum_sqrt_mul_sqrt_le _ (fun x => Finset.sum_nonneg fun j _ => p1 i x j)
          fun x => Finset.sum_nonneg fun j _ => p2 i x j
      rw [pairing_old_new (Λ' i s) (y i s) (dd i s) (fun _ => rfl) dold]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum fun x _ => inner1 x).trans outer) (by norm_num))
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      have e : |Λ' i s (.inl x) (.inr j)| = rate i x j := by
        rw [← abs_neg]; exact abs_of_nonneg (r0 i x j)
      rw [abs_mul, e]
      refine (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (dnew x j) (norm_nonneg _))) (r0 i x j)).trans_eq ?_
      ring
    have s1 : ∑ i, f1 i ≤ 2 * (K * ρ * R ^ 2) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hSy (by norm_num))
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => sum_old_new_le (hnet' i s) (y i s) fun _ => rfl
    have s2 : ∑ i, f2 i ≤ (2 * N + 1) * ρ⁻¹ := by
      refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => ?_) h2.le
      refine sum_new_le (hnet' i s) (hh0 i x) ?_
      exact ((hcut1 i s).2.2.2.2 (bx x.1) x).trans (by simp [hbx])
    have s12 : √(∑ i, f1 i) * √(∑ i, f2 i) ≤ √(2 * (2 * N + 1) * K) * R := by
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => q1 i)]
      have e : √(2 * (2 * N + 1) * K) * R = √(2 * (2 * N + 1) * K * R ^ 2) := by
        rw [Real.sqrt_mul' _ (sq_nonneg R), Real.sqrt_sq hR]
      rw [e]
      refine Real.sqrt_le_sqrt ?_
      refine (mul_le_mul s1 s2 (Finset.sum_nonneg fun i _ => q2 i) (by positivity)).trans_eq ?_
      field_simp
    calc ∑ i, |pairing (Λ' i s) (y i s) (dd i s)|
        ≤ ∑ i, 10 * (√(f1 i) * √(f2 i)) := Finset.sum_le_sum fun i _ => each i
      _ = 10 * ∑ i, √(f1 i) * √(f2 i) := by rw [Finset.mul_sum]
      _ ≤ 10 * (√(∑ i, f1 i) * √(∑ i, f2 i)) :=
          mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le _ q1 q2) (by norm_num)
      _ ≤ 10 * (√(2 * (2 * N + 1) * K) * R) := mul_le_mul_of_nonneg_left s12 (by norm_num)
      _ = _ := by ring
  -- fourth part: the quadratic remainder
  have T4 : ∑ i, |Cr i| ≤ 10 * κ * N := by
    have hψsum : ∀ x, ∑ i, |ψ' i x| ≤ κ * N := fun x => by
      classical
      have h : ∀ i, |ψ' i x| ≤ if x ∈ cutTerminals (unitCell z) n (O i) then κ else 0 := fun i => by
        split_ifs with h
        · exact abs_family_le hcov hκ hψ i x
        · rw [hzero i x h, abs_zero]
      refine (Finset.sum_le_sum fun i _ => h i).trans ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_boxes_le hcov x) hκ
    set q : Terminal d n → Terminal d n → ℝ := fun x x' => -Λ x x' * ‖Z x - Z x'‖ ^ 2 with hq
    have q0 : ∀ x x', 0 ≤ q x x' := fun x x' => by
      rcases eq_or_ne x x' with rfl | h
      · simp [hq]
      · exact mul_nonneg (neg_nonneg.2 (hΛn.offDiag_nonpos x x' h)) (sq_nonneg _)
    have term : ∀ i x x', |Λ x x' * ψ' i x * inner ℝ (v x - v x') (g i x - g i x')| ≤
        |ψ' i x| * (5 * q x x') := fun i x x' => by
      rcases eq_or_ne x x' with rfl | hxx
      · simp [hq]
      have e : |Λ x x'| = -Λ x x' := abs_of_nonpos (hΛn.offDiag_nonpos x x' hxx)
      have h1 : |inner ℝ (v x - v x') (g i x - g i x')| ≤ 5 * ‖Z x - Z x'‖ ^ 2 := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [hv]; dsimp only
        rw [norm_hat_sub]
        refine (mul_le_mul_of_nonneg_left (hG i _ _) (norm_nonneg _)).trans_eq ?_
        ring
      rw [abs_mul, abs_mul, e]
      refine (mul_le_mul_of_nonneg_left h1 (mul_nonneg (e ▸ abs_nonneg _) (abs_nonneg _))).trans_eq
        ?_
      simp only [hq]; ring
    have qs : ∑ x, ∑ x', q x x' = 2 * ρ⁻¹ := by
      rw [← hSZ, hΛn.energy_eq]; simp only [hq]; ring
    calc ∑ i, |Cr i| ≤ ∑ i, ∑ x, ∑ x', |ψ' i x| * (5 * q x x') :=
          Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun x _ => (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun x' _ => term i x x'))
      _ = ∑ x, ∑ x', (∑ i, |ψ' i x|) * (5 * q x x') := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          simp only [Finset.sum_mul]
      _ ≤ ∑ x, ∑ x', κ * N * (5 * q x x') :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' _ =>
            mul_le_mul_of_nonneg_right (hψsum x) (mul_nonneg (by norm_num) (q0 x x'))
      _ = κ * N * 5 * (2 * ρ⁻¹) := by
          rw [← qs]; simp only [Finset.mul_sum, mul_assoc]
      _ ≤ κ * N * 5 * (2 * 1) := by
          gcongr
          exact inv_le_one_of_one_le₀ hρ
      _ = 10 * κ * N := by ring
  calc ∑ i, |pairing Λ (ψ' i) (fun x => φ i (Z x))|
      ≤ ∑ i, (|pairing (Λ' i s) (y i s) (w i s) + A i| +
          |pairing (Λ' i s) (y i s) (dd i s)| +
          |B i - pairing (Λ' i s) (y i s) (avg (Rm i s) (g i))| + |Cr i|) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hsplit i s]
        refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
        exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ _ := by
        simp only [Finset.sum_add_distrib]
        linarith [h3.le]

end HDHC.PatchTestsAux
