module

public import HDHC.Proofs.Walk.ChangeEstimate.Terms

/-!
# The bounds at one cell, for the change estimate

Helpers for nodes (6.7) and (6.11): the three terms of a flux observation at a cell `z`, the sums
over `P_z` in which the parts with `1 - χ` cancel, and the passage from a real sum over cells to the
sum in `[0, ∞]` over a neighborhood of `O`.
-/

@[expose] public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC.Change

variable {d n : ℕ}

theorem dataCost_flux_nonneg {U t : ℝ} (hU : 0 ≤ U) (a c : (Fin d → ℤ) → Vec d)
    (z : Fin d → ℤ) : 0 ≤ (Observation.flux a c).dataCost U t z :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    add_nonneg (vecNormSq_nonneg' _) (mul_nonneg (inv_nonneg.2 hU) (vecNormSq_nonneg' _))

theorem dataCost_nonneg {U t : ℝ} (hU : 0 ≤ U) (ht : 0 ≤ t) (o : Observation d)
    (z : Fin d → ℤ) : 0 ≤ o.dataCost U t z := by
  cases o with
  | mass r => exact mul_nonneg ht (sq_nonneg _)
  | flux a c => exact dataCost_flux_nonneg hU a c z

theorem faceSum_mul_sq_nonneg {m : Contact d n → ℝ} (hm : ∀ x, 0 ≤ m x) (v : Contact d n → ℝ)
    (z : Fin d → ℤ) : 0 ≤ faceSum z fun x => m x * v x ^ 2 :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (hm _) (sq_nonneg _)

/-- The three parts of the local cost (6.2) are nonnegative and at most the cost. -/
theorem parts_le_cost {κ₀ U t : ℝ} {A : (Fin d → ℤ) → CellMap d n} {m : Contact d n → ℝ}
    (hA : ∀ z, IsNetwork (A z)) (hm : ∀ x, 0 ≤ m x) (hU : 0 ≤ U) (ht : 0 ≤ t)
    (o : Observation d) (z : Fin d → ℤ) :
    energy (A z) (cellVolt (o.adjoint κ₀ U t A m) z - cellFlatVolt (o.slope z)) ≤
        o.cost κ₀ U t A m z ∧
      t⁻¹ * faceSum z (fun x => m x * o.adjoint κ₀ U t A m x ^ 2) ≤ o.cost κ₀ U t A m z ∧
      o.dataCost U t z ≤ o.cost κ₀ U t A m z := by
  have h1 := (hA z).energy_nonneg (cellVolt (o.adjoint κ₀ U t A m) z - cellFlatVolt (o.slope z))
  have h2 := mul_nonneg (inv_nonneg.2 ht)
    (faceSum_mul_sq_nonneg hm (o.adjoint κ₀ U t A m) z)
  have h3 := dataCost_nonneg hU ht o z
  unfold Observation.cost
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem cost_nonneg {κ₀ U t : ℝ} {A : (Fin d → ℤ) → CellMap d n} {m : Contact d n → ℝ}
    (hA : ∀ z, IsNetwork (A z)) (hm : ∀ x, 0 ≤ m x) (hU : 0 ≤ U) (ht : 0 ≤ t)
    (o : Observation d) (z : Fin d → ℤ) : 0 ≤ o.cost κ₀ U t A m z :=
  (dataCost_nonneg hU ht o z).trans (parts_le_cost hA hm hU ht o z).2.2

theorem card_latticeBox_two (z : Fin d → ℤ) : (latticeBox 2 z).card = 5 ^ d := by
  rw [latticeBox, Pi.card_Icc]
  have h : ∀ i, (Finset.Icc (z i - (2 : ℕ)) (z i + (2 : ℕ))).card = 5 := fun i => by
    rw [Int.card_Icc]; omega
  rw [Finset.prod_congr rfl fun i _ => h i]
  simp

/-- `t⁻¹ √a √b ≤ √E √G` if `t⁻¹ a ≤ E` and `t⁻¹ b ≤ G`. -/
theorem inv_mul_sqrt_mul_sqrt_le {t a b E G : ℝ} (ht : 0 ≤ t) (ha : t⁻¹ * a ≤ E)
    (hb : t⁻¹ * b ≤ G) : t⁻¹ * (√a * √b) ≤ √E * √G := by
  have h0 : 0 ≤ t⁻¹ := inv_nonneg.2 ht
  have e : t⁻¹ * (√a * √b) = √(t⁻¹ * a) * √(t⁻¹ * b) := by
    rw [Real.sqrt_mul h0, Real.sqrt_mul h0]
    linear_combination -(√a * √b) * Real.mul_self_sqrt h0
  rw [e]
  exact mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)

/-! ## Sums over `P_z` in which the parts with `1 - χ` cancel -/

/-- `|Σ_{P_z} f (m_a φ - m_b 𝒯φ)| ≤ 2 N s ‖φ‖_{m_a, N_2(z)}`, if `|f| ≤ s` on `P_z`. -/
theorem abs_face_cutoff_le (hd : 1 ≤ d) {O : Set (Fin d → ℤ)} {ma mb φ f : Contact d n → ℝ}
    {z : Fin d → ℤ} (ha : ∀ x, contactArea d n ≤ ma x) (hb : ∀ x, 0 ≤ mb x)
    (heq : z ∉ O → ∀ q, ma (z, q) = mb (z, q)) {N s : ℝ} (hN : 1 ≤ N)
    (hNa : faceSum z ma ≤ N) (hNb : faceSum z mb ≤ N) (hs : 0 ≤ s) (hf : ∀ q, |f (z, q)| ≤ s) :
    |faceSum z fun x => f x * (ma x * φ x - mb x * transfer O φ x)| ≤
      2 * N * s * √(∑ z' ∈ latticeBox 2 z, faceSum z' fun x => ma x * φ x ^ 2) := by
  set R := √(∑ z' ∈ latticeBox 2 z, faceSum z' fun x => ma x * φ x ^ 2) with hR
  have p : ∀ x, 0 ≤ ma x := fun x => (contactArea_pos d n).le.trans (ha x)
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hterm : ∀ q : FacePlace d n,
      |f (z, q) * (ma (z, q) * φ (z, q) - mb (z, q) * transfer O φ (z, q))| ≤
        s * (ma (z, q) * |φ (z, q)| + mb (z, q) * R) := by
    intro q
    set χ := cellCutoff O (Contact.point ((z, q) : Contact d n)) with hχ
    have h0 : (1 - χ) * (ma (z, q) - mb (z, q)) = 0 := by
      by_cases hz : z ∈ O
      · rw [hχ, Interp.cellCutoff_eq_one (Transfer.face_point z q) hz, sub_self, zero_mul]
      · rw [heq hz, sub_self, mul_zero]
    have e : ma (z, q) * φ (z, q) - mb (z, q) * transfer O φ (z, q) =
        χ * (ma (z, q) * φ (z, q) - mb (z, q) * interp φ (Contact.point (z, q))) := by
      simp only [transfer, ← hχ]
      linear_combination (φ (z, q)) * h0
    have hP : |interp φ (Contact.point (z, q))| ≤ R :=
      Interp.abs_interp_le_massNorm hd ha (Transfer.face_point z q)
    rw [abs_mul, e, abs_mul]
    refine mul_le_mul (hf q) ?_ (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hs
    refine (mul_le_of_le_one_left (abs_nonneg _) (Interp.abs_cellCutoff_le_one _ _)).trans
      ((abs_sub _ _).trans (add_le_add ?_ ?_))
    · rw [abs_mul, abs_of_nonneg (p _)]
    · rw [abs_mul, abs_of_nonneg (hb _)]
      exact mul_le_mul_of_nonneg_left hP (hb _)
  have h1 : ∑ q : FacePlace d n, ma (z, q) * |φ (z, q)| ≤ N * R := by
    refine (Transfer.sum_mul_abs_le Finset.univ (fun q => ma (z, q)) (fun q => φ (z, q))
      fun _ => p _).trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) hN0)
    · exact (Real.sqrt_le_left hN0).2 (hNa.trans (le_self_pow₀ hN two_ne_zero))
    · refine Real.sqrt_le_sqrt ?_
      exact Finset.single_le_sum (f := fun z' => faceSum z' fun x => ma x * φ x ^ 2)
        (fun _ _ => faceSum_mul_sq_nonneg p _ _) (Interp.self_mem_latticeBox 2 z)
  have h2 : ∑ q : FacePlace d n, mb (z, q) * R ≤ N * R := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hNb hR0
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun q _ => hterm q).trans ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hs).trans_eq ?_
  ring

/-! ## The terms of a flux observation -/

/-- The constant of `sum_cellE_sub_le`. -/
def shiftConst (d : ℕ) (c₁ : ℝ) : ℝ := 5 ^ d * (2 + 8 * (d : ℝ) ^ 3 * c₁)

theorem one_le_shiftConst (d : ℕ) {c₁ : ℝ} (hc₁ : 0 ≤ c₁) : 1 ≤ shiftConst d c₁ := by
  refine one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) ?_
  have : 0 ≤ 8 * (d : ℝ) ^ 3 * c₁ := mul_nonneg (by positivity) hc₁
  linarith

/-- The energies of `w - l_{C_z}` on the cells near `z`, from the costs. -/
theorem sum_cellE_sub_le {U κ₀ c₁ g : ℝ} {A : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ}
    (f : IsNetworkField U c₁ κ₀ A H) (hc₁ : 1 ≤ c₁) (hg : 1 ≤ g) {z : Fin d → ℤ}
    (hH : ∀ z' ∈ latticeBox 2 z, H z' ≤ g) (w : Contact d n → ℝ) (a : (Fin d → ℤ) → Vec d)
    (cost : (Fin d → ℤ) → ℝ) (cost0 : ∀ y, 0 ≤ cost y)
    (hcost : ∀ y, energy (A y) (cellVolt w y - cellFlatVolt (a y)) ≤ cost y)
    (hadj : ∀ y (i : Fin d) (e : Bool),
      vecNormSq (a y - a (y + Pi.single i (if e then 1 else -1))) ≤ cost y) :
    ∑ z' ∈ latticeBox 2 z, cellE A z' (fun x => w x - vecDot (a z) (x.point - intVec z)) ≤
      shiftConst d c₁ * g ^ c₁ * ∑ z' ∈ latticeBox 2 z, cost z' := by
  set D := ∑ z' ∈ latticeBox 2 z, cost z' with hD
  set N := g ^ c₁ with hN
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun z' _ => cost0 z'
  have hN1 : 1 ≤ N := Real.one_le_rpow hg (by linarith)
  have hN0 : 0 ≤ N := zero_le_one.trans hN1
  have hone : ∀ z' ∈ latticeBox 2 z,
      cellE A z' (fun x => w x - vecDot (a z) (x.point - intVec z)) ≤
        (2 + 8 * (d : ℝ) ^ 3 * c₁) * N * D := by
    intro z' hz'
    have hA := (f.regular z').isNetwork
    have e1 : cellVolt (fun x => w x - vecDot (a z) (x.point - intVec z)) z' = fun b =>
        ((cellVolt w z' - cellFlatVolt (a z') : Terminal d n → ℝ) +
          (cellFlatVolt (a z' - a z) : Terminal d n → ℝ)) b -
          vecDot (a z) (intVec z' - intVec z) := by
      funext b
      simp only [cellVolt, cellFlatVolt, glue_point, vecDot, Pi.add_apply, Pi.sub_apply,
        mul_add, mul_sub, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    rw [cellE, e1, Transfer.energy_sub_const hA]
    refine (energy_add_le hA _ _).trans ?_
    have h1' : cost z' ≤ D := Finset.single_le_sum (fun y _ => cost0 y) hz'
    have h2 : vecNormSq (a z' - a z) ≤ (d : ℝ) ^ 3 * (2 : ℕ) ^ 2 * D :=
      vecNormSq_sub_le_of_adjacent hz' a hD0 fun y hy i e =>
        (hadj y i e).trans (Finset.single_le_sum (fun y _ => cost0 y) hy)
    have h3 : energy (A z') (cellFlatVolt (a z' - a z) : Terminal d n → ℝ) ≤
        c₁ * N * vecNormSq (a z' - a z) := by
      have r := f.regular z'
      refine (energy_le_price r.isNetwork r.isIrreducible _).trans ?_
      have h4 := r.bounds.voltage _ _ (Real.sqrt_nonneg _)
        (hasLipBound_cellFlatVolt (n := n) (a z' - a z))
      rw [Real.sq_sqrt (vecNormSq_nonneg' _)] at h4
      refine h4.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by linarith))
        (vecNormSq_nonneg' _))
      exact Real.rpow_le_rpow (zero_le_one.trans (f.one_le_H z')) (hH z' hz') (by linarith)
    have h5 : c₁ * N * vecNormSq (a z' - a z) ≤
        c₁ * N * ((d : ℝ) ^ 3 * (2 : ℕ) ^ 2 * D) :=
      mul_le_mul_of_nonneg_left h2 (mul_nonneg (by linarith) hN0)
    have h6 : D ≤ N * D := le_mul_of_one_le_left hD0 hN1
    have h7 : (2 + 8 * (d : ℝ) ^ 3 * c₁) * N * D =
        2 * (N * D) + 2 * (c₁ * N * ((d : ℝ) ^ 3 * (2 : ℕ) ^ 2 * D)) := by
      push_cast; ring
    rw [h7]
    linarith [hcost z']
  refine (Finset.sum_le_sum hone).trans_eq ?_
  rw [Finset.sum_const, card_latticeBox_two, nsmul_eq_mul, shiftConst]
  push_cast; ring

/-- The current term at one cell. -/
theorem abs_faceCurrent_sub_transfer_le (hd : 1 ≤ d) (O : Set (Fin d → ℤ))
    (c : (Fin d → ℤ) → Vec d) (u : Contact d n → ℝ) (z : Fin d → ℤ) {b e M : ℝ}
    (hP : ∀ y, y - intVec z ∈ closedCell d → |interp u y - b| ≤ e)
    (hu : √(areaNormSq fun a => cellVolt u z a - b) ≤ e)
    (hc : ∀ i, vecNormSq (c z - c (z + Pi.single i 1)) ≤ M) :
    |faceCurrent c (fun x => u x - transfer O u x) z| ≤ √M * (4 * d * e) := by
  have h1 := sum_face_sub_interp_le hd u z hP hu
  have h2 : ∑ q : FacePlace d n, contactArea d n * |u (z, q) - transfer O u (z, q)| ≤
      4 * d * e := by
    refine le_trans (Finset.sum_le_sum fun q _ => ?_) h1
    refine mul_le_mul_of_nonneg_left ?_ (contactArea_pos d n).le
    have e1 : u (z, q) - transfer O u (z, q) =
        cellCutoff O (Contact.point ((z, q) : Contact d n)) *
          (u (z, q) - interp u (Contact.point (z, q))) := by
      rw [transfer]; ring
    rw [e1, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Interp.abs_cellCutoff_le_one _ _)
  exact (abs_faceCurrent_le c (fun x => u x - transfer O u x) z hc).trans
    (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))

/-- The three bounds for a flux observation at one cell, with abstract `w` and abstract costs. -/
theorem flux_terms_abstract {d k₂ : ℕ} {c₁ cT cI : ℝ} {kT k n : ℕ} (hd : 1 ≤ d) (hc₁ : 1 ≤ c₁)
    (hcT : 1 ≤ cT) (hcI : 1 ≤ cI) (hkT : kT ≤ k) (hk : k₂ + 2 ≤ k) {U κ₀ t g : ℝ}
    {A₁ A₂ : (Fin d → ℤ) → CellMap d n} {H₁ H₂ : (Fin d → ℤ) → ℝ} {m₁ m₂ : Contact d n → ℝ}
    (f₁ : IsNetworkField U c₁ κ₀ A₁ H₁) (f₂ : IsNetworkField U c₁ κ₀ A₂ H₂)
    (s₁ : IsSpeedMass c₁ k₂ A₁ H₁ m₁) (s₂ : IsSpeedMass c₁ k₂ A₂ H₂ m₂)
    {O : Set (Fin d → ℤ)} (hO : ContainsChanges O A₁ A₂ m₁ m₂)
    (a c : (Fin d → ℤ) → Vec d) (u v w : Contact d n → ℝ) (z : Fin d → ℤ)
    (ht : 1 ≤ t) (hW₁ : WeightBound H₁ k z g) (hW₂ : WeightBound H₂ k z g)
    (hT : ∀ (u v : Contact d n → ℝ), WeightBound H₁ kT z g → WeightBound H₂ kT z g →
      |transferCell O A₁ A₂ z u v| ≤ cT * g ^ cT *
        √(U * (∑ z' ∈ latticeBox 2 z, cellE A₂ z' u) * ∑ z' ∈ latticeBox 2 z, cellE A₁ z' v))
    (hI : (∀ y, y - intVec z ∈ closedCell d → |interp u y - boxMean (latticeBox 2 z) u| ≤
          cI * g ^ cI * √(U * ∑ z' ∈ latticeBox 2 z, cellE A₂ z' u)) ∧
        √(areaNormSq fun a => cellVolt u z a - boxMean (latticeBox 2 z) u) ≤
          cI * g ^ cI * √(U * ∑ z' ∈ latticeBox 2 z, cellE A₂ z' u))
    (cost : (Fin d → ℤ) → ℝ) (cost0 : ∀ y, 0 ≤ cost y)
    (hcE : ∀ y, energy (A₁ y) (cellVolt w y - cellFlatVolt (a y)) ≤ cost y)
    (hcM : ∀ y, t⁻¹ * faceSum y (fun x => m₁ x * w x ^ 2) ≤ cost y)
    (hadj : ∀ y (i : Fin d) (e : Bool),
      vecNormSq (a y - a (y + Pi.single i (if e then 1 else -1))) ≤ cost y)
    (hcur : ∀ y (i : Fin d), vecNormSq (c y - c (y + Pi.single i 1)) ≤ U * cost y) :
    |transferCell O A₁ A₂ z u fun x => w x - vecDot (a z) (x.point - intVec z)| +
          t⁻¹ * |transferMass O m₁ m₂ z v w| +
          (√U)⁻¹ * |faceCurrent c (fun x => u x - transfer O u x) z| ≤
        (cT * shiftConst d c₁ + 2 * c₁ + 4 * d * cI) * g ^ (cT * shiftConst d c₁ + 2 * c₁ +
            4 * d * cI + cT + c₁ + cI) * √U *
          √((∑ z' ∈ latticeBox k z, cost z') *
            ∑ z' ∈ latticeBox k z,
              (cellE A₂ z' u + t⁻¹ * faceSum z' fun x => m₂ x * v x ^ 2)) := by
  set C := cT * shiftConst d c₁ + 2 * c₁ + 4 * d * cI + cT + c₁ + cI with hC
  set K₀ := shiftConst d c₁ with hK₀
  have hK1 : 1 ≤ K₀ := one_le_shiftConst d (by linarith)
  have h2k : latticeBox 2 z ⊆ latticeBox k z := Interp.latticeBox_mono (by omega) z
  have hzk : z ∈ latticeBox k z := Interp.self_mem_latticeBox k z
  have hg : 1 ≤ g := (f₁.one_le_H z).trans (hW₁ z hzk)
  have hg0 : 0 ≤ g := zero_le_one.trans hg
  have hU1 := f₁.one_le_U
  have hU : 0 ≤ U := zero_le_one.trans hU1
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hA₁ : ∀ z, IsNetwork (A₁ z) := fun z => (f₁.regular z).isNetwork
  have hA₂ : ∀ z, IsNetwork (A₂ z) := fun z => (f₂.regular z).isNetwork
  have p₁ : ∀ x, 0 ≤ m₁ x := fun x => (contactArea_pos d n).le.trans (s₁.area_le x)
  have p₂ : ∀ x, 0 ≤ m₂ x := fun x => (contactArea_pos d n).le.trans (s₂.area_le x)
  set G := ∑ z' ∈ latticeBox k z, cost z' with hG
  set D := ∑ z' ∈ latticeBox 2 z, cost z' with hD
  have hDG : D ≤ G := Finset.sum_le_sum_of_subset_of_nonneg h2k fun z' _ _ => cost0 z'
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun z' _ => cost0 z'
  have hG0 : 0 ≤ G := hD0.trans hDG
  set E := ∑ z' ∈ latticeBox k z,
    (cellE A₂ z' u + t⁻¹ * faceSum z' fun x => m₂ x * v x ^ 2) with hE
  have e0 : ∀ z', 0 ≤ cellE A₂ z' u := fun z' => (hA₂ z').energy_nonneg _
  have m0 : ∀ z', 0 ≤ t⁻¹ * faceSum z' fun x => m₂ x * v x ^ 2 := fun z' =>
    mul_nonneg (inv_nonneg.2 ht0) (faceSum_mul_sq_nonneg p₂ v z')
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun z' _ => add_nonneg (e0 z') (m0 z')
  have hE2 : ∑ z' ∈ latticeBox 2 z, cellE A₂ z' u ≤ E :=
    (Finset.sum_le_sum fun z' _ => le_add_of_nonneg_right (m0 z')).trans
      (Finset.sum_le_sum_of_subset_of_nonneg h2k fun z' _ _ => add_nonneg (e0 z') (m0 z'))
  set X := √U * √(G * E) with hX
  have hX0 : 0 ≤ X := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsU : 1 ≤ √U := Real.one_le_sqrt.2 hU1
  have hGE : √(G * E) = √G * √E := Real.sqrt_mul hG0 _
  -- the cell term
  have b1 : |transferCell O A₁ A₂ z u fun x => w x - vecDot (a z) (x.point - intVec z)| ≤
      cT * K₀ * g ^ (cT + c₁) * X := by
    have h := hT u (fun x => w x - vecDot (a z) (x.point - intVec z))
      (fun z' hz' => hW₁ z' (Interp.latticeBox_mono hkT z hz'))
      (fun z' hz' => hW₂ z' (Interp.latticeBox_mono hkT z hz'))
    have hSb := sum_cellE_sub_le f₁ hc₁ hg (fun z' hz' => hW₁ z' (h2k hz')) w a cost cost0 hcE hadj
    rw [← hD, ← hK₀] at hSb
    set S := ∑ z' ∈ latticeBox 2 z,
      cellE A₁ z' (fun x => w x - vecDot (a z) (x.point - intVec z)) with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun z' _ => (hA₁ z').energy_nonneg _
    have hN1 : 1 ≤ g ^ c₁ := Real.one_le_rpow hg (by linarith)
    have hKN : 1 ≤ K₀ * g ^ c₁ := one_le_mul_of_one_le_of_one_le hK1 hN1
    have hroot : √(U * (∑ z' ∈ latticeBox 2 z, cellE A₂ z' u) * S) ≤ K₀ * g ^ c₁ * X := by
      have h1 : U * (∑ z' ∈ latticeBox 2 z, cellE A₂ z' u) * S ≤
          (K₀ * g ^ c₁) * (U * (G * E)) := by
        refine (mul_le_mul (mul_le_mul_of_nonneg_left hE2 hU)
          (hSb.trans (mul_le_mul_of_nonneg_left hDG (zero_le_one.trans hKN))) hS0
          (mul_nonneg hU hE0)).trans_eq ?_
        ring
      refine (Real.sqrt_le_sqrt h1).trans ?_
      rw [Real.sqrt_mul (zero_le_one.trans hKN), Real.sqrt_mul hU, ← hX]
      exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_left (zero_le_one.trans hKN)).2
        (le_self_pow₀ hKN two_ne_zero)) hX0
    refine h.trans ((mul_le_mul_of_nonneg_left hroot
      (mul_nonneg (by linarith) (Real.rpow_nonneg hg0 _))).trans_eq ?_)
    rw [Real.rpow_add (zero_lt_one.trans_le hg)]; ring
  -- the mass term
  have b2 : t⁻¹ * |transferMass O m₁ m₂ z v w| ≤ 2 * c₁ * g ^ c₁ * X := by
    set N := c₁ * g ^ c₁ with hN
    have hN1 : 1 ≤ N :=
      one_le_mul_of_one_le_of_one_le hc₁ (Real.one_le_rpow hg (by linarith))
    have hw : ∀ H : (Fin d → ℤ) → ℝ, WeightBound H k z g → WeightBound H k₂ z g :=
      fun H hW z' hz' => hW z' (Interp.latticeBox_mono (by omega) z hz')
    have h := Transfer.abs_transferMass_le hd (O := O) s₁.area_le s₂.area_le (fun h => (hO z h).2)
      hN1 (s₁.mass_le z g (hw H₁ hW₁)) (s₂.mass_le z g (hw H₂ hW₂)) v w
    set a₂ := ∑ z' ∈ latticeBox 2 z, faceSum z' fun x => m₂ x * v x ^ 2 with ha₂
    set a₁ := ∑ z' ∈ latticeBox 2 z, faceSum z' fun x => m₁ x * w x ^ 2 with ha₁
    have q2 : t⁻¹ * a₂ ≤ E := by
      rw [ha₂, Finset.mul_sum]
      exact (Finset.sum_le_sum fun z' _ => le_add_of_nonneg_left (e0 z')).trans
        (Finset.sum_le_sum_of_subset_of_nonneg h2k fun z' _ _ => add_nonneg (e0 z') (m0 z'))
    have q1 : t⁻¹ * a₁ ≤ G := by
      rw [ha₁, Finset.mul_sum]
      exact (Finset.sum_le_sum fun z' _ => hcM z').trans hDG
    have h3 := inv_mul_sqrt_mul_sqrt_le ht0 q2 q1
    have h4 : √E * √G ≤ X := by
      rw [hX, hGE, mul_comm (√E)]
      exact le_mul_of_one_le_left (by positivity) hsU
    refine (mul_le_mul_of_nonneg_left h (inv_nonneg.2 ht0)).trans ?_
    calc t⁻¹ * (2 * N * √a₂ * √a₁) = 2 * N * (t⁻¹ * (√a₂ * √a₁)) := by ring
      _ ≤ 2 * N * X := mul_le_mul_of_nonneg_left (h3.trans h4) (by linarith)
      _ = 2 * c₁ * g ^ c₁ * X := by rw [hN]; ring
  -- the current term
  have b3 : (√U)⁻¹ * |faceCurrent c (fun x => u x - transfer O u x) z| ≤
      4 * d * cI * g ^ cI * X := by
    have h3 : ∀ i, vecNormSq (c z - c (z + Pi.single i 1)) ≤ U * G := fun i =>
      (hcur z i).trans (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun y _ => cost0 y) hzk) hU)
    have h5 := abs_faceCurrent_sub_transfer_le hd O c u z hI.1 hI.2 h3
    have h6 : cI * g ^ cI * √(U * ∑ z' ∈ latticeBox 2 z, cellE A₂ z' u) ≤
        cI * g ^ cI * (√U * √E) := by
      rw [← Real.sqrt_mul hU]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hE2 hU))
        (mul_nonneg (by linarith) (Real.rpow_nonneg hg0 _))
    have h7 := h5.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h6 (show (0 : ℝ) ≤ 4 * d by positivity)) (Real.sqrt_nonneg _))
    refine (mul_le_mul_of_nonneg_left h7 (inv_nonneg.2 (Real.sqrt_nonneg _))).trans_eq ?_
    have hs0 : √U ≠ 0 := (zero_lt_one.trans_le hsU).ne'
    rw [hX, hGE, Real.sqrt_mul hU]
    field_simp
  have hdcI : 0 ≤ 4 * (d : ℝ) * cI := mul_nonneg (by positivity) (by linarith)
  have hcTK : cT ≤ cT * K₀ := le_mul_of_one_le_right (by linarith) hK1
  have hcTK0 : 0 ≤ cT * K₀ := by linarith
  have hmono : ∀ b b' : ℝ, 0 ≤ b → b' ≤ C → b * g ^ b' ≤ b * g ^ C := fun b b' hb h =>
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hg h) hb
  have m1 := hmono (cT * K₀) (cT + c₁) hcTK0 (by linarith)
  have m2 := hmono (2 * c₁) c₁ (by linarith) (by linarith)
  have m3 := hmono (4 * d * cI) cI hdcI (by linarith)
  refine (add_le_add (add_le_add (b1.trans (mul_le_mul_of_nonneg_right m1 hX0))
    (b2.trans (mul_le_mul_of_nonneg_right m2 hX0)))
    (b3.trans (mul_le_mul_of_nonneg_right m3 hX0))).trans_eq ?_
  rw [hX]; ring

/-- The bound of the terms of `𝓕` at one cell, for any voltage `u` of the second sample and any
function `v` in the mass term. -/
theorem flux_terms (hA : AreaOscillation.Stmt) (d k₂ : ℕ) (c₁ : ℝ) (hd : 1 ≤ d) (hc₁ : 1 ≤ c₁) :
    ∃ (C : ℝ) (k : ℕ), 1 ≤ C ∧ k₂ + 2 ≤ k ∧
      ∀ (n : ℕ) (U κ₀ : ℝ) (A₁ A₂ : (Fin d → ℤ) → CellMap d n) (H₁ H₂ : (Fin d → ℤ) → ℝ)
        (m₁ m₂ : Contact d n → ℝ), IsNetworkField U c₁ κ₀ A₁ H₁ → IsNetworkField U c₁ κ₀ A₂ H₂ →
        IsSpeedMass c₁ k₂ A₁ H₁ m₁ → IsSpeedMass c₁ k₂ A₂ H₂ m₂ →
        ∀ O : Set (Fin d → ℤ), ContainsChanges O A₁ A₂ m₁ m₂ →
        ∀ (t : ℝ) (a c : (Fin d → ℤ) → Vec d) (u v : Contact d n → ℝ) (z : Fin d → ℤ) (g : ℝ),
          1 ≤ t → WeightBound H₁ k z g → WeightBound H₂ k z g →
          (|transferCell O A₁ A₂ z u fun x =>
                (Observation.flux a c).adjoint κ₀ U t A₁ m₁ x -
                  vecDot (a z) (x.point - intVec z)| +
              t⁻¹ * |transferMass O m₁ m₂ z v ((Observation.flux a c).adjoint κ₀ U t A₁ m₁)| +
              (√U)⁻¹ * |faceCurrent c (fun x => u x - transfer O u x) z| ≤ C * g ^ C * √U *
              √((∑ z' ∈ latticeBox k z, (Observation.flux a c).cost κ₀ U t A₁ m₁ z') *
                ∑ z' ∈ latticeBox k z,
                  (cellE A₂ z' u + t⁻¹ * faceSum z' fun x => m₂ x * v x ^ 2))) ∧
            (z ∉ latticeNbhd 1 O →
              (transferCell O A₁ A₂ z u fun x =>
                (Observation.flux a c).adjoint κ₀ U t A₁ m₁ x -
                  vecDot (a z) (x.point - intVec z)) = 0 ∧
              transferMass O m₁ m₂ z v ((Observation.flux a c).adjoint κ₀ U t A₁ m₁) = 0 ∧
              faceCurrent c (fun x => u x - transfer O u x) z = 0) := by
  obtain ⟨cT, kT, hcT, hT⟩ := TransferBounds.proof_of hA d k₂ c₁ hd hc₁
  obtain ⟨_, _, _, _, hI⟩ := InterpolationBounds.proof_of hA d hd
  obtain ⟨cI, hcI, hI⟩ := hI c₁ hc₁
  set C₀ := cT * shiftConst d c₁ + 2 * c₁ + 4 * d * cI with hC₀
  have hsh : 1 ≤ shiftConst d c₁ := one_le_shiftConst d (by linarith)
  have hC0 : 1 ≤ C₀ := by
    have h1 : 0 ≤ cT * shiftConst d c₁ := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ 4 * (d : ℝ) * cI := mul_nonneg (by positivity) (by linarith)
    linarith
  refine ⟨C₀ + cT + c₁ + cI, max kT (k₂ + 2), by linarith, le_max_right _ _, ?_⟩
  intro n U κ₀ A₁ A₂ H₁ H₂ m₁ m₂ f₁ f₂ s₁ s₂ O hO t a c u v z g ht hW₁ hW₂
  generalize hw : (Observation.flux a c).adjoint κ₀ U t A₁ m₁ = w
  have hzk : z ∈ latticeBox (max kT (k₂ + 2)) z := Interp.self_mem_latticeBox _ z
  have hg : 1 ≤ g := (f₁.one_le_H z).trans (hW₁ z hzk)
  have hU1 := f₁.one_le_U
  have hU : 0 ≤ U := zero_le_one.trans hU1
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hA₁ : ∀ z, IsNetwork (A₁ z) := fun z => (f₁.regular z).isNetwork
  have p₁ : ∀ x, 0 ≤ m₁ x := fun x => (contactArea_pos d n).le.trans (s₁.area_le x)
  have hparts := fun y => parts_le_cost (κ₀ := κ₀) hA₁ p₁ hU ht0 (Observation.flux a c) y
  have cost0 := fun y => cost_nonneg (κ₀ := κ₀) hA₁ p₁ hU ht0 (Observation.flux a c) y
  simp only [hw] at hparts
  have hn : ∀ (y : Fin d → ℤ) (j : Fin d) (e' : Bool), 0 ≤
      vecNormSq (a y - a (y + Pi.single j (if e' then 1 else -1))) +
        U⁻¹ * vecNormSq (c y - c (y + Pi.single j (if e' then 1 else -1))) := fun _ _ _ =>
    add_nonneg (vecNormSq_nonneg' _) (mul_nonneg (inv_nonneg.2 hU) (vecNormSq_nonneg' _))
  have hdata : ∀ (y : Fin d → ℤ) (i : Fin d) (e : Bool),
      vecNormSq (a y - a (y + Pi.single i (if e then 1 else -1))) +
          U⁻¹ * vecNormSq (c y - c (y + Pi.single i (if e then 1 else -1))) ≤
        (Observation.flux a c).cost κ₀ U t A₁ m₁ y := fun y i e =>
    (le_trans (Finset.single_le_sum (fun e' _ => hn y i e') (Finset.mem_univ e))
      (Finset.single_le_sum
        (f := fun j => ∑ e' : Bool,
          (vecNormSq (a y - a (y + Pi.single j (if e' then 1 else -1))) +
            U⁻¹ * vecNormSq (c y - c (y + Pi.single j (if e' then 1 else -1)))))
        (fun j _ => Finset.sum_nonneg fun e' _ => hn y j e') (Finset.mem_univ i))).trans
      (hparts y).2.2
  have hIu := hI n U κ₀ A₂ H₂ f₂ u z g fun z' hz' =>
    hW₂ z' (Interp.latticeBox_mono (by omega) z hz')
  dsimp only at hIu
  refine ⟨?_, fun hz => ⟨Transfer.transferCell_eq_zero hz (fun h => (hO z h).1) _ _,
    Transfer.transferMass_eq_zero hz (fun h => (hO z h).2) _ _, ?_⟩⟩
  · have key := flux_terms_abstract (d := d) (k₂ := k₂) (c₁ := c₁) (cT := cT) (cI := cI)
      (kT := kT) (k := max kT (k₂ + 2)) (n := n) hd hc₁ hcT hcI (le_max_left _ _)
      (le_max_right _ _) (U := U) (κ₀ := κ₀) (t := t) (g := g) f₁ f₂ s₁ s₂ hO a c u v w z ht hW₁
      hW₂ (fun u v h1 h2 => ((hT n U κ₀ A₁ A₂ H₁ H₂ m₁ m₂ f₁ f₂ s₁ s₂ O hO u v z).1 g h1 h2).1)
      ⟨fun y hy => (hIu.1 y hy).1, hIu.2⟩
      (fun y => (Observation.flux a c).cost κ₀ U t A₁ m₁ y) cost0
      (fun y => (hparts y).1) (fun y => (hparts y).2.1)
      (fun y i e => (le_add_of_nonneg_right
        (mul_nonneg (inv_nonneg.2 hU) (vecNormSq_nonneg' _))).trans (hdata y i e))
      (fun y i => by
        have h := (le_add_of_nonneg_left (vecNormSq_nonneg' _)).trans (hdata y i true)
        rw [inv_mul_le_iff₀ (zero_lt_one.trans_le hU1)] at h
        exact h)
    rw [← hC₀] at key
    refine key.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by linarith) _))
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  · refine Finset.sum_eq_zero fun q _ => ?_
    have h0 : cellCutoff O (Contact.point ((z, q) : Contact d n)) = 0 :=
      Interp.cellCutoff_eq_zero (Transfer.face_point z q) hz
    change _ * (u (z, q) - transfer O u (z, q)) = 0
    rw [Transfer.transfer_apply_of_eq_zero h0, sub_self, mul_zero]

/-! ## From a real sum to the sum in `[0, ∞]` over a neighborhood -/

theorem ofReal_le_tsum_set {ι : Type*} {x K : ℝ} {T R : ι → ℝ} {S : Set ι} (hK : 0 ≤ K)
    (hT : ∀ i, 0 ≤ T i) (hs : Summable T) (hx : |x| ≤ ∑' i, T i) (hin : ∀ i, T i ≤ K * R i)
    (hout : ∀ i ∉ S, T i = 0) :
    ENNReal.ofReal |x| ≤ ENNReal.ofReal K * ∑' i : S, ENNReal.ofReal (R i) := by
  refine (ENNReal.ofReal_le_ofReal hx).trans ?_
  rw [ENNReal.ofReal_tsum_of_nonneg hT hs, ← ENNReal.tsum_mul_left]
  rw [← tsum_subtype_eq_of_support_subset (s := S) (f := fun i => ENNReal.ofReal (T i))]
  · refine ENNReal.tsum_le_tsum fun i => ?_
    rw [← ENNReal.ofReal_mul hK]
    exact ENNReal.ofReal_le_ofReal (hin i)
  · intro i hi
    by_contra h
    exact hi (by simp [hout i h])

end HDHC.Change
