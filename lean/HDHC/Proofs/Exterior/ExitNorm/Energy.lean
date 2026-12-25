module

public import HDHC.Proofs.Exterior.ExitNorm.Tools
public import HDHC.Proofs.Exterior.EquilibriumCharge
public import HDHC.Proofs.Exterior.ExitGain.Cutoff
public import HDHC.Proofs.Walk.Closing
public import HDHC.Proofs.Walk.AffineResolvent.Geometry

/-!
# The energy of a bounded solution and the total charge

(5.8) for a solution of size one on a set of cells, from `CellEnergyBound`, and the total charge of
the equilibrium function of a plate.
-/

public section

open scoped ENNReal

namespace HDHC.ExtF.Exits

variable {n : ℕ}

private theorem cell_mass_le {m : Contact 4 n → ℝ} (hm : ∀ x, 0 ≤ m x) (z : Fin 4 → ℤ) :
    ∑ a, m (glue z a) ≤ ∑ z' ∈ latticeBox 1 z, faceSum z' m := by
  classical
  have e : ∑ z' ∈ latticeBox 1 z, faceSum z' m =
      ∑ x ∈ latticeBox 1 z ×ˢ (Finset.univ : Finset (FacePlace 4 n)), m x := by
    rw [Finset.sum_product]
    rfl
  rw [e, ← Finset.sum_image (f := m) (g := glue z) fun a _ b _ h => W3.glue_injective z h]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => hm x
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hx
  refine Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩
  rw [latticeBox, Finset.mem_Icc]
  constructor <;> intro i <;> simp only [glue] <;> split
  · simp
  · simp only [Pi.sub_apply, Pi.single_apply]
    split <;> omega
  · simp
  · simp only [Pi.sub_apply, Pi.single_apply]
    split <;> omega

/-- (5.8): a solution of size at most one on `B` has a polynomial energy on the cells well inside
`B`. -/
theorem region_le {U c κ₀ h μ : ℝ} {k : ℕ} {A : (Fin 4 → ℤ) → CellMap 4 n}
    {H : (Fin 4 → ℤ) → ℝ} {m w : Contact 4 n → ℝ} (hN : IsNetworkField U c κ₀ A H)
    (hS : IsSpeedMass c k A H m) (hc : 0 ≤ c) (hh : 0 ≤ h) {B₅ B : Set (Fin 4 → ℤ)}
    (hfin : B₅.Finite) (hroom : latticeNbhd (404 + k) B₅ ⊆ B) (hH : ∀ z ∈ B, H z ≤ h)
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hw1 : ∀ x, |w x| ≤ 1)
    (hw : SolvesOn A m μ w (innerContacts n B)) :
    regionEnergy A m μ w B₅ ≤ (B₅.ncard : ℝ) * (809 ^ 4 * (c * h ^ c)) := by
  have hm : ∀ x, 0 ≤ m x := charge_mass_nonneg hS.area_le
  set M : ℝ := c * h ^ c with hM
  have hM0 : 0 ≤ M := mul_nonneg hc (Real.rpow_nonneg hh _)
  have key : ∀ z ∈ B₅, cellE A z w + μ * ∑ a, m (glue z a) * w (glue z a) ^ 2 ≤
      809 ^ 4 * M := by
    intro z hz
    have face : ∀ z', (∀ i, |z' i - z i| ≤ 404) → faceSum z' m ≤ M := by
      intro z' hz'
      refine hS.mass_le z' h fun z'' hz'' => hH _ (hroom ⟨z, hz, fun i => ?_⟩)
      rw [latticeBox, Finset.mem_Icc] at hz''
      have h1 := hz''.1 i
      have h2 := hz''.2 i
      have h3 := hz' i
      simp only at h1 h2
      rw [abs_le] at h3 ⊢
      push_cast
      omega
    have inbox : ∀ (r : ℕ) (z' : Fin 4 → ℤ), r ≤ 404 → z' ∈ latticeBox r z →
        ∀ i, |z' i - z i| ≤ 404 := by
      intro r z' hr hz' i
      rw [latticeBox, Finset.mem_Icc] at hz'
      have h1 := hz'.1 i
      have h2 := hz'.2 i
      simp only at h1 h2
      rw [abs_le]
      omega
    obtain ⟨φ, hφ, _⟩ := hS.plates_transpose
    have solve : ∀ x, φ z x ≠ 0 → (globalNet A).op w x + μ * m x * w x = 0 := by
      intro x hx
      refine hw x fun c' a ha => hroom (nbhd_mono (a := 400) (by omega) subset_rfl ⟨z, hz, ?_⟩)
      have hlt : ‖x.point - intVec z‖ ≤ (400 : ℕ) := by
        by_contra hge
        refine hx ((hφ z).zero x ?_)
        have := (not_le.1 hge).le
        push_cast at this ⊢
        linarith
      exact cell_near ha hlt
    have h1 := (CellEnergyBound.proof 4 n k U κ₀ c c A H m (by norm_num) hN hS z (φ z) (hφ z)
      w).2 μ hμ.le solve
    have h2 : ∑ z' ∈ latticeBox (101 * 4) z, faceSum z' (fun x => m x * w x ^ 2) ≤
        809 ^ 4 * M := by
      refine (Finset.sum_le_card_nsmul _ _ M fun z' hz' => ?_).trans (le_of_eq ?_)
      · refine (Finset.sum_le_sum fun s _ => ?_).trans (face z' (inbox _ _ (by norm_num) hz'))
        exact mul_le_of_le_one_right (hm _) ((sq_le_one_iff_abs_le_one _).2 (hw1 _))
      · rw [WalkW7.card_latticeBox, nsmul_eq_mul]
        norm_num
    have h3 : ∑ a, m (glue z a) * w (glue z a) ^ 2 ≤ 81 * M := by
      refine (Finset.sum_le_sum fun a _ => mul_le_of_le_one_right (hm _)
        ((sq_le_one_iff_abs_le_one _).2 (hw1 _))).trans ((cell_mass_le hm z).trans ?_)
      refine (Finset.sum_le_card_nsmul _ _ M fun z' hz' =>
        face z' (inbox _ _ (by norm_num) hz')).trans (le_of_eq ?_)
      rw [WalkW7.card_latticeBox, nsmul_eq_mul]
      norm_num
    have h4 : μ * ∑ a, m (glue z a) * w (glue z a) ^ 2 ≤ 81 * M :=
      (mul_le_of_le_one_left
        (Finset.sum_nonneg fun a _ => mul_nonneg (hm _) (sq_nonneg _)) hμ1).trans h3
    refine (add_le_add (h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))) h4).trans ?_
    linarith
  have : Fintype B₅ := hfin.fintype
  rw [regionEnergy, tsum_fintype]
  refine (Finset.sum_le_card_nsmul _ _ (809 ^ 4 * M) fun z _ => key z.1 z.2).trans (le_of_eq ?_)
  rw [nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- The total charge of the equilibrium function of a plate is polynomial. -/
theorem total_charge_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (U c κ₀ h : ℝ)
    (A : (Fin 4 → ℤ) → CellMap 4 n) (H : (Fin 4 → ℤ) → ℝ), IsNetworkField U c κ₀ A H → 0 ≤ c →
    ∀ B₁ B₂ : Set (Fin 4 → ℤ), B₂.Finite → latticeNbhd 3 B₁ ⊆ B₂ → (∀ z ∈ B₂, H z ≤ h) →
    ∀ 𝔥 : Contact 4 n → ℝ, IsEquilibrium A B₁ B₂ 𝔥 →
      ∑' z : B₂, cellE A z.1 𝔥 ≤ 2 * B₂.ncard * (c * h ^ c * K ^ 2) := by
  obtain ⟨K, hK⟩ := exists_cellCutoff
  refine ⟨K, K.coe_nonneg, ?_⟩
  intro n U c κ₀ h A H hN hc B₁ B₂ hB2 h3 hH 𝔥 heq
  have hA : ∀ z, IsNetwork (A z) := fun z => (hN.regular z).isNetwork
  have hi : ∀ z, IsIrreducible (A z) := fun z => (hN.regular z).isIrreducible
  have hB1 : (latticeNbhd 1 B₁).Finite :=
    hB2.subset ((nbhd_mono (by norm_num) subset_rfl).trans h3)
  obtain ⟨χ, _, _, hlip, _, hone, hsupp⟩ := hK _ hB1
  have h12 : contactsOf n (latticeNbhd 1 B₁) ⊆ innerContacts n B₂ := by
    rintro x ⟨z, hz, a, ha⟩ z' a' ha'
    refine h3 (nbhd_nbhd 2 1 B₁ ⟨z, hz, ?_⟩)
    have hx : ‖x.point - intVec z‖ ≤ (1 : ℕ) := by
      subst ha
      exact (WalkW5.norm_glue_point_sub_le z a).trans (by norm_num)
    exact fun i => (cell_near ha' hx i).trans (by norm_num)
  refine ExtF.IsEquilibrium.energy_le_ncard (by norm_num) hA hi hB2 h12 heq (fun x => χ x.point) ?_ ?_
    (U := U) (c := c) K.coe_nonneg ?_ ?_
  · rintro x ⟨z, hz, a, rfl⟩
    refine hone z hz _ fun i => ?_
    have := (norm_le_pi_norm ((glue z a).point - intVec z) i).trans
      (WalkW5.norm_glue_point_sub_le z a)
    simpa only [Pi.sub_apply, Real.norm_eq_abs, intVec] using this
  · intro x hx
    by_contra hχ
    obtain ⟨z, hz, hd⟩ := hsupp _ hχ
    refine hx fun c' a ha => h3 (nbhd_nbhd 2 1 B₁ ⟨z, hz, fun i => ?_⟩)
    have h1 := (norm_le_pi_norm ((glue c' a).point - intVec c') i).trans
      (WalkW5.norm_glue_point_sub_le c' a)
    have h2 := hd i
    rw [ha, Pi.sub_apply, Real.norm_eq_abs, abs_le] at h1
    rw [abs_lt] at h2
    have h4 : |(c' i : ℝ) - z i| < 3 := by
      simp only [intVec] at h1
      rw [abs_lt]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have h5 : |c' i - z i| < 3 := by exact_mod_cast h4
    push_cast
    omega
  · intro z _ a b
    have h1 := hlip.dist_le_mul (glue z a).point (glue z b).point
    rw [Real.dist_eq, dist_eq_norm] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    have e : (glue z a).point - (glue z b).point = a.point - b.point := by
      rw [glue_point, glue_point]
      abel
    rw [e]
    rw [pi_norm_le_iff_of_nonneg (eucDist_nonneg _ _)]
    intro i
    rw [Real.norm_eq_abs, eucDist]
    refine Real.abs_le_sqrt ?_
    rw [vecNormSq, vecDot, sq]
    exact Finset.single_le_sum (f := fun j => (a.point - b.point) j * (a.point - b.point) j)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  · intro z hz
    have hz1 := hN.one_le_H z
    exact (hN.regular z).bounds.mono (hA z) (zero_le_one.trans hN.one_le_U) le_rfl
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (zero_le_one.trans hz1) (hH z hz) hc) hc)

end HDHC.ExtF.Exits
