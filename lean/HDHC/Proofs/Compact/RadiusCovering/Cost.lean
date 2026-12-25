module

public import HDHC.Proofs.Compact.RadiusCovering.Geometry
public import HDHC.Proofs.Network.PriceDuality
public import HDHC.Defs.Cube.Sanity

/-!
# Superposition of corrections

Helper of `RadiusCovering.Stmt`: a sum of corrections is a correction, the cost of a sum of which
only `M` members act on each cell is at most `M` times the sum of the costs, and the same holds for
the infima.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.CompactK2

/-! ## Sums of pairs on one cell -/

section Price

variable {X : Type*} [Fintype X] {Λ : Matrix X X ℝ} {ι : Type*}

theorem energy_sum_le (hn : IsNetwork Λ) (t : Finset ι) (f : ι → X → ℝ) :
    energy Λ (∑ i ∈ t, f i) ≤ t.card * ∑ i ∈ t, energy Λ (f i) := by
  have h1 : ∀ x y, -Λ x y * ‖(∑ i ∈ t, f i) x - (∑ i ∈ t, f i) y‖ ^ 2 ≤
      t.card * ∑ i ∈ t, -Λ x y * ‖f i x - f i y‖ ^ 2 := by
    intro x y
    by_cases hxy : x = y
    · simp [hxy]
    have h0 : 0 ≤ -Λ x y := neg_nonneg.2 (hn.offDiag_nonpos x y hxy)
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (t.card : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ h0
    simp only [Real.norm_eq_abs, sq_abs, Finset.sum_apply, ← Finset.sum_sub_distrib]
    exact sq_sum_le_card_mul_sum_sq
  have h2 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
    Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => h1 x y
  have h3 : ∑ x, ∑ y, (t.card : ℝ) * ∑ i ∈ t, -Λ x y * ‖f i x - f i y‖ ^ 2 =
      t.card * ∑ i ∈ t, ∑ x, ∑ y, -Λ x y * ‖f i x - f i y‖ ^ 2 := by
    simp only [← Finset.mul_sum]
    congr 1
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (s := t)]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
  rw [h3] at h2
  have h4 : ∑ i ∈ t, energy Λ (f i) =
      1 / 2 * ∑ i ∈ t, ∑ x, ∑ y, -Λ x y * ‖f i x - f i y‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hn.energy_eq (f i)
  rw [hn.energy_eq, h4, mul_left_comm]
  exact mul_le_mul_of_nonneg_left h2 (by norm_num)

theorem isZeroTotal_sum (t : Finset ι) {h : ι → X → ℝ} (hh : ∀ i ∈ t, IsZeroTotal (h i)) :
    IsZeroTotal (∑ i ∈ t, h i) := by
  unfold IsZeroTotal
  simp only [Finset.sum_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero hh

/-- The price of a sum of `k` pairs is at most `k` times the sum of the prices. -/
theorem price_sum_le (hn : IsNetwork Λ) (hi : IsIrreducible Λ) (t : Finset ι)
    (f h : ι → X → ℝ) (hh : ∀ i, IsZeroTotal (h i)) :
    price Λ (∑ i ∈ t, f i) (∑ i ∈ t, h i) ≤ t.card * ∑ i ∈ t, price Λ (f i) (h i) := by
  choose s hs using fun i => PriceN2.exists_price_solution hn hi (f i) (hh i)
  have h1 : symPart Λ *ᵥ (∑ i ∈ t, s i) =
      ∑ i ∈ t, h i - antiPart Λ *ᵥ (∑ i ∈ t, f i) := by
    rw [mulVec_sum, mulVec_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => hs i
  rw [PriceN2.price_eq_of_solution hn h1]
  have h2 : ∑ i ∈ t, price Λ (f i) (h i) =
      ∑ i ∈ t, energy Λ (f i) + ∑ i ∈ t, energy Λ (s i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => PriceN2.price_eq_of_solution hn (hs i)
  rw [h2, mul_add]
  exact add_le_add (energy_sum_le hn t f) (energy_sum_le hn t s)

end Price

variable {d n : ℕ} {S : Type*}

theorem isIrreducible_smul {A : CellMap d n} (h : IsIrreducible A) {a : ℝ} (ha : a ≠ 0) :
    IsIrreducible (a • A) := fun f hf =>
  h f (by
    have h1 : energy (a • A) f = a * energy A f := energy_smul a A f
    rw [h1] at hf
    exact (mul_eq_zero.1 hf).resolve_left ha)

/-! ## Sums of corrections -/

theorem glueSum_smul_sum {ι : Type*} (t : Finset ι) (c : ℝ)
    (h : ι → (Fin d → ℤ) → Terminal d n → ℝ) (x : Contact d n) :
    glueSum (c • ∑ i ∈ t, h i) x = c * ∑ i ∈ t, glueSum (h i) x := by
  have hsupp : ∀ (g : (Fin d → ℤ) → Terminal d n → ℝ),
      Summable fun z => ∑ a, if glue z a = x then g z a else 0 := by
    intro g
    refine summable_of_ne_finset_zero (s := {x.1, x.1 + Pi.single x.2.1 1}) fun z hz => ?_
    refine Finset.sum_eq_zero fun a _ => ite_eq_right fun hg => hz ?_
    have h1 : (if a.positive then z else z - Pi.single a.dir 1) = x.1 := congrArg Prod.fst hg
    have h2 : a.dir = x.2.1 := congrArg (fun p : Contact d n => p.2.1) hg
    rw [Finset.mem_insert, Finset.mem_singleton]
    split_ifs at h1
    · exact Or.inl h1
    · exact Or.inr (by rw [← h1, h2, sub_add_cancel])
  unfold glueSum
  rw [← Summable.tsum_finsetSum fun i _ => hsupp (h i), ← tsum_mul_left]
  refine tsum_congr fun z => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs
  · simp [Finset.sum_apply]
  · simp

/-- A multiple of a sum of corrections supported in `Z` is a correction supported in `Z`. -/
theorem isCorrection_smul_sum {ι : Type*} (t : Finset ι) (c : ℝ) {Z : Set (Fin d → ℤ)}
    {y : ι → Contact d n → ℝ} {h : ι → (Fin d → ℤ) → Terminal d n → ℝ}
    (hy : ∀ i ∈ t, IsCorrection Z (y i) (h i)) :
    IsCorrection Z (c • ∑ i ∈ t, y i) (c • ∑ i ∈ t, h i) where
  isCurrentField := by
    refine ⟨fun z => ?_, fun x => ?_⟩
    · have h1 : (c • ∑ i ∈ t, h i) z = c • ∑ i ∈ t, h i z := by
        rw [Pi.smul_apply, Finset.sum_apply]
      rw [h1]
      exact PriceN2.isZeroTotal_smul
        (isZeroTotal_sum t fun i hi => (hy i hi).isCurrentField.1 z) c
    · rw [glueSum_smul_sum, Finset.sum_eq_zero fun i hi => (hy i hi).isCurrentField.2 x, mul_zero]
  current_eq_zero z hz := by
    rw [Pi.smul_apply, Finset.sum_apply,
      Finset.sum_eq_zero fun i hi => (hy i hi).current_eq_zero z hz, smul_zero]
  volt_eq_zero z hz := by
    funext a
    have h1 : ∀ i ∈ t, y i (glue z a) = 0 := fun i hi =>
      congrFun ((hy i hi).volt_eq_zero z hz) a
    simp only [cellVolt, Pi.smul_apply, Finset.sum_apply, Finset.sum_eq_zero h1, smul_zero,
      Pi.zero_apply]

/-! ## Costs of sums -/

private theorem cellVolt_smul_sum {ι : Type*} (t : Finset ι) (c : ℝ) (y : ι → Contact d n → ℝ)
    (z : Fin d → ℤ) : cellVolt (c • ∑ i ∈ t, y i) z = c • ∑ i ∈ t, cellVolt (y i) z := by
  funext a
  simp [cellVolt, Finset.sum_apply]

private theorem areaNormSq_smul_sum_le {ι : Type*} (t : Finset ι) (c : ℝ)
    (f : ι → Terminal d n → ℝ) :
    areaNormSq (c • ∑ i ∈ t, f i) ≤ c ^ 2 * t.card * ∑ i ∈ t, areaNormSq (f i) := by
  unfold areaNormSq
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have h := sq_sum_le_card_mul_sum_sq (s := t) (f := fun i => f i a)
  have h0 : 0 ≤ contactArea d n := (contactArea_pos d n).le
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs,
    ← Finset.mul_sum]
  calc contactArea d n * (c * ∑ i ∈ t, f i a) ^ 2
      = c ^ 2 * contactArea d n * (∑ i ∈ t, f i a) ^ 2 := by ring
    _ ≤ c ^ 2 * contactArea d n * (t.card * ∑ i ∈ t, f i a ^ 2) := by gcongr
    _ = c ^ 2 * t.card * (contactArea d n * ∑ i ∈ t, f i a ^ 2) := by ring

/-- **The cost of a superposition.** If `θ = c Σ θ_i` at the centre of every cell and on every
cell at most `M` of the triples `(θ_i, y_i, h_i)` are nonzero, then the cost of `c Σ (y_i, h_i)` is
at most `c² M λ` times the sum of the costs, where `λ` compares the two area factors. -/
theorem loadCost_smul_sum_le (F : Level d n S) (hU : 1 ≤ F.U) (x : Sample d S)
    (hx : ∀ z, IsNetwork (F.net (x z)) ∧ IsIrreducible (F.net (x z))) (bb : BlockVec d)
    {ι : Type*} [Fintype ι] (θ : Vec d → ℝ) (θs : ι → Vec d → ℝ) (y : ι → Contact d n → ℝ)
    (h : ι → (Fin d → ℤ) → Terminal d n → ℝ) (hh : ∀ i z, IsZeroTotal (h i z))
    {c M lam s₁ s₂ : ℝ} (hM : 0 ≤ M) (hlam : 1 ≤ lam)
    (hs : s₁ ≤ lam * s₂) (hθ : ∀ z, θ (intVec z) = c * ∑ i, θs i (intVec z))
    (hloc : ∀ z, ∃ t : Finset ι, (t.card : ℝ) ≤ M ∧
      ∀ i ∉ t, θs i (intVec z) = 0 ∧ cellVolt (y i) z = 0 ∧ h i z = 0) :
    loadCost F x s₁ (fun w => θ w • bb) (c • ∑ i, y i) (c • ∑ i, h i) ≤
      ENNReal.ofReal (c ^ 2 * M * lam) *
        ∑ i, loadCost F x s₂ (fun w => θs i w • bb) (y i) (h i) := by
  have hsU : 0 < √F.U := Real.sqrt_pos.2 (lt_of_lt_of_le one_pos hU)
  set P : ι → (Fin d → ℤ) → ℝ≥0∞ := fun i z =>
    loadPrice F x (fun w => θs i w • bb) (y i) (h i) z with hP
  set A : ι → (Fin d → ℤ) → ℝ≥0∞ := fun i z =>
    ENNReal.ofReal (areaNormSq (cellVolt (y i) z)) with hA
  have hc2 : 0 ≤ c ^ 2 * M := mul_nonneg (sq_nonneg c) hM
  have key : ∀ z,
      loadPrice F x (fun w => θ w • bb) (c • ∑ i, y i) (c • ∑ i, h i) z ≤
        ENNReal.ofReal (c ^ 2 * M) * ∑ i, P i z ∧
      ENNReal.ofReal (areaNormSq (cellVolt (c • ∑ i, y i) z)) ≤
        ENNReal.ofReal (c ^ 2 * M) * ∑ i, A i z := by
    intro z
    obtain ⟨t, htM, ht⟩ := hloc z
    set Λ := F.field x z with hΛ
    have hn : IsNetwork Λ := (hx z).1.smul (inv_nonneg.2 hsU.le)
    have hi : IsIrreducible Λ := isIrreducible_smul (hx z).2 (inv_ne_zero hsU.ne')
    set V : ι → Terminal d n → ℝ := fun i =>
      cellFlatVolt (θs i (intVec z) • bb).1 + cellVolt (y i) z with hV
    set H : ι → Terminal d n → ℝ := fun i =>
      (√F.U)⁻¹ • (flatCurrent (θs i (intVec z) • bb).2 + h i z) with hH
    have hHz : ∀ i, IsZeroTotal (H i) := fun i =>
      PriceN2.isZeroTotal_smul
        (PriceN2.isZeroTotal_add (isZeroTotal_flatCurrent _) (hh i z)) _
    have hout : ∀ i ∉ t, V i = 0 ∧ H i = 0 := by
      intro i hit
      obtain ⟨h1, h2, h3⟩ := ht i hit
      constructor
      · funext a
        simp [hV, h1, h2, cellFlatVolt, vecDot]
      · funext a
        simp [hH, h1, h3, flatCurrent, vecDot]
    have hsumt : ∀ g : ι → Terminal d n → ℝ, (∀ i ∉ t, g i = 0) → ∑ i, g i = ∑ i ∈ t, g i :=
      fun g hg => (Finset.sum_subset (Finset.subset_univ t) fun i _ hi => hg i hi).symm
    have hVs : cellFlatVolt (θ (intVec z) • bb).1 + cellVolt (c • ∑ i, y i) z =
        c • ∑ i ∈ t, V i := by
      rw [← hsumt V fun i hi => (hout i hi).1, cellVolt_smul_sum]
      funext a
      simp only [hV, hθ z, cellFlatVolt, vecDot, Pi.add_apply, Pi.smul_apply, Prod.smul_fst,
        smul_eq_mul, Finset.sum_apply, Finset.sum_add_distrib, mul_add, Finset.mul_sum,
        Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hHs : (√F.U)⁻¹ • (flatCurrent (θ (intVec z) • bb).2 + (c • ∑ i, h i) z) =
        c • ∑ i ∈ t, H i := by
      rw [← hsumt H fun i hi => (hout i hi).2]
      funext a
      have h1 : flatCurrent (n := n) (θ (intVec z) • bb).2 a =
          c * ∑ i, flatCurrent (θs i (intVec z) • bb).2 a := by
        simp only [hθ z, flatCurrent, vecDot, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      simp only [hH, Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul, h1,
        ← Finset.mul_sum, Finset.sum_add_distrib]
      ring
    have hPi : ∀ i, P i z = ENNReal.ofReal (price Λ (V i) (H i)) := fun i => rfl
    have hp0 : ∀ i, 0 ≤ price Λ (V i) (H i) := fun i => PriceN2.price_nonneg hn hi _ (hHz i)
    constructor
    · have h1 : loadPrice F x (fun w => θ w • bb) (c • ∑ i, y i) (c • ∑ i, h i) z =
          ENNReal.ofReal (price Λ (c • ∑ i ∈ t, V i) (c • ∑ i ∈ t, H i)) := by
        rw [← hVs, ← hHs]
        rfl
      have h2 : price Λ (c • ∑ i ∈ t, V i) (c • ∑ i ∈ t, H i) ≤
          c ^ 2 * M * ∑ i, price Λ (V i) (H i) := by
        rw [PriceN2.price_smul_pair hn hi c _ (isZeroTotal_sum t fun i _ => hHz i), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)
        refine (price_sum_le hn hi t V H hHz).trans ?_
        refine mul_le_mul htM ?_ (Finset.sum_nonneg fun i _ => hp0 i) hM
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ t) fun i _ _ => hp0 i
      simp only [hPi]
      rw [h1, ← ENNReal.ofReal_sum_of_nonneg fun i _ => hp0 i, ← ENNReal.ofReal_mul hc2]
      exact ENNReal.ofReal_le_ofReal h2
    · have h1 : cellVolt (c • ∑ i, y i) z = c • ∑ i ∈ t, cellVolt (y i) z := by
        rw [cellVolt_smul_sum, hsumt _ fun i hi => (ht i hi).2.1]
      have h2 : areaNormSq (c • ∑ i ∈ t, cellVolt (y i) z) ≤
          c ^ 2 * M * ∑ i, areaNormSq (cellVolt (y i) z) := by
        refine (areaNormSq_smul_sum_le t c _).trans ?_
        refine mul_le_mul (mul_le_mul_of_nonneg_left htM (sq_nonneg c)) ?_
          (Finset.sum_nonneg fun i _ => areaNormSq_nonneg _) hc2
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ t)
          fun i _ _ => areaNormSq_nonneg _
      simp only [hA]
      rw [h1, ← ENNReal.ofReal_sum_of_nonneg fun i _ => areaNormSq_nonneg _,
        ← ENNReal.ofReal_mul hc2]
      exact ENNReal.ofReal_le_ofReal h2
  have htsum : ∀ (Q : ι → (Fin d → ℤ) → ℝ≥0∞) (K : ℝ≥0∞),
      ∑' z, K * ∑ i, Q i z = K * ∑ i, ∑' z, Q i z := by
    intro Q K
    rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum fun i _ => ENNReal.summable]
  have h1 : ∑' z, loadPrice F x (fun w => θ w • bb) (c • ∑ i, y i) (c • ∑ i, h i) z ≤
      ENNReal.ofReal (c ^ 2 * M * lam) * ∑ i, ∑' z, P i z := by
    refine (ENNReal.tsum_le_tsum fun z => (key z).1).trans ?_
    rw [htsum]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hc2 hlam)) _
  have h2 : ENNReal.ofReal s₁ *
        ∑' z, ENNReal.ofReal (areaNormSq (cellVolt (c • ∑ i, y i) z)) ≤
      ENNReal.ofReal (c ^ 2 * M * lam) * ∑ i, ENNReal.ofReal s₂ * ∑' z, A i z := by
    refine (mul_le_mul_right (ENNReal.tsum_le_tsum fun z => (key z).2) _).trans ?_
    rw [htsum, ← Finset.mul_sum, ← mul_assoc, ← mul_assoc]
    refine mul_le_mul_left ?_ _
    rw [← ENNReal.ofReal_mul' hc2, ← ENNReal.ofReal_mul (mul_nonneg hc2 (by linarith))]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (mul_le_mul_of_nonneg_right hs hc2).trans (le_of_eq ?_)
    ring
  unfold loadCost
  rw [Finset.sum_add_distrib, mul_add]
  exact add_le_add h1 h2

/-! ## Infima -/

/-- The infimum of the cost over the corrections supported in `Z`. -/
noncomputable def corrInf (F : Level d n S) (x : Sample d S) (s : ℝ) (b : Vec d → BlockVec d)
    (Z : Set (Fin d → ℤ)) : ℝ≥0∞ :=
  ⨅ p : {p : (Contact d n → ℝ) × ((Fin d → ℤ) → Terminal d n → ℝ) //
      IsCorrection Z p.1 p.2}, loadCost F x s b p.1.1 p.1.2

theorem localMin_eq_corrInf (F : Level d n S) (x : Sample d S) (r : ℝ) (x₀ : Vec d)
    (θ : Vec d → ℝ) (b : BlockVec d) (Γ : ℝ) :
    localMin F x r x₀ θ b Γ = (volume (ellipsoid x₀ (r • F.A)))⁻¹ *
      corrInf F x (F.U * r ^ 2)⁻¹ (fun z => θ z • b)
        (cellsMeeting (ellipsoid x₀ ((Γ * r) • F.A))) := by
  rw [localMin, corrInf, iInf_subtype, iInf_prod]

/-- A superposition of competitors bounds the infimum by the infima of the pieces. -/
theorem corrInf_le_sum (F : Level d n S) (x : Sample d S) {ι : Type*} [Fintype ι] {s : ℝ}
    {b : Vec d → BlockVec d} {Z : Set (Fin d → ℤ)} (s' : ℝ) (b' : ι → Vec d → BlockVec d)
    (Z' : ι → Set (Fin d → ℤ)) {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (H : ∀ (y : ι → Contact d n → ℝ) (h : ι → (Fin d → ℤ) → Terminal d n → ℝ),
      (∀ i, IsCorrection (Z' i) (y i) (h i)) → ∃ Y G, IsCorrection Z Y G ∧
        loadCost F x s b Y G ≤ K * ∑ i, loadCost F x s' (b' i) (y i) (h i)) :
    corrInf F x s b Z ≤ K * ∑ i, corrInf F x s' (b' i) (Z' i) := by
  classical
  set C : ι → Type _ := fun i =>
    {p : (Contact d n → ℝ) × ((Fin d → ℤ) → Terminal d n → ℝ) // IsCorrection (Z' i) p.1 p.2}
  have hne : ∀ i, Nonempty (C i) := fun i => ⟨⟨(0, 0), IsCorrection.zero _⟩⟩
  set f : ∀ i, C i → ℝ≥0∞ := fun i p => loadCost F x s' (b' i) p.1.1 p.1.2
  have h2 : ⨅ g : ∀ i, C i, ∑ i, f i (g i) ≤ ∑ i, ⨅ a : C i, f i a := by
    have key : ∀ t : Finset ι, ⨅ g : ∀ i, C i, ∑ i ∈ t, f i (g i) ≤ ∑ i ∈ t, ⨅ a : C i, f i a := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert j t hj ih =>
        rw [Finset.sum_insert hj]
        refine (le_trans ?_ (add_le_add le_rfl ih))
        refine ENNReal.le_iInf_add_iInf fun a g => ?_
        refine (iInf_le _ (Function.update g j a)).trans (le_of_eq ?_)
        rw [Finset.sum_insert hj, Function.update_self]
        refine congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]
    exact key Finset.univ
  refine le_trans ?_ (mul_le_mul_right h2 K)
  rw [ENNReal.mul_iInf' (fun h => absurd h hK) fun _ => inferInstance]
  refine le_iInf fun g => ?_
  obtain ⟨Y, G, hYG, hle⟩ := H (fun i => (g i).1.1) (fun i => (g i).1.2) fun i => (g i).2
  exact (iInf_le _ (⟨(Y, G), hYG⟩ : {p : _ × _ // IsCorrection Z p.1 p.2})).trans hle

end HDHC.CompactK2
