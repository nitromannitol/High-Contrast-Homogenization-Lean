module

public import HDHC.Proofs.ThreeStart.FluxResponse.Gluing
public import HDHC.Proofs.Walk.GlobalNetwork

/-!
# A sample: the minimizer of a cube against a voltage

Helpers of `FluxResponse.Stmt`: the pairing of one cell, the sums for an admissible pair `Y = (y,
j)` on a set `Q` of cells, and the voltage `y - a · x` as a function on the contacts.
-/

public section

open Matrix

namespace HDHC.ThreeT2

variable {d n : ℕ}

/-! ## One cell -/

section Price

variable {X : Type*} [Fintype X] {Λ : Matrix X X ℝ}

/-- `‖j + Λᵀ y‖²_{S⁻¹} = 𝒬(y, j) + 2 y · j`, and the pairing of `(v, Λ v)` with `(y, j)` is bounded
by `E(v)` times this number. -/
theorem sq_pairing_le (hn : IsNetwork Λ) (hi : IsIrreducible Λ) (v y : X → ℝ) {j : X → ℝ}
    (hj : IsZeroTotal j) :
    0 ≤ price Λ y j + 2 * (y ⬝ᵥ j) ∧
      (v ⬝ᵥ j + (Λ *ᵥ v) ⬝ᵥ y) ^ 2 ≤ energy Λ v * (price Λ y j + 2 * (y ⬝ᵥ j)) := by
  obtain ⟨s, hs⟩ := PriceN2.exists_price_solution hn hi y hj
  have hj' : j = symPart Λ *ᵥ s + antiPart Λ *ᵥ y := by rw [hs, sub_add_cancel]
  have hys : y ⬝ᵥ (symPart Λ *ᵥ s) = y ⬝ᵥ j := by
    rw [hs, dotProduct_sub, PriceN2.dot_antiPart_self, sub_zero]
  have hw : energy Λ (s + y) = price Λ y j + 2 * (y ⬝ᵥ j) := by
    rw [PriceN2.price_eq_of_solution hn hs, PriceN2.energy_add, PriceN2.dot_symPart_comm, hys]
    ring
  have hJ : v ⬝ᵥ j + (Λ *ᵥ v) ⬝ᵥ y = v ⬝ᵥ (symPart Λ *ᵥ (s + y)) := by
    have h1 : (Λ *ᵥ v) ⬝ᵥ y = v ⬝ᵥ (Λᵀ *ᵥ y) := by
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
    rw [h1, PriceN2.transpose_mulVec_eq_parts, hj', mulVec_add]
    simp only [dotProduct_add, dotProduct_sub]
    ring
  rw [← hw, hJ]
  refine ⟨hn.energy_nonneg _, ?_⟩
  have hq : ∀ x : ℝ, 0 ≤ energy Λ (s + y) * (x * x) +
      2 * (v ⬝ᵥ (symPart Λ *ᵥ (s + y))) * x + energy Λ v := by
    intro x
    have h := hn.energy_nonneg (v + x • (s + y))
    rw [PriceN2.energy_add, PriceN2.energy_smul_vec, mulVec_smul, dotProduct_smul,
      smul_eq_mul] at h
    linear_combination h
  have h := discrim_le_zero hq
  rw [discrim] at h
  linear_combination (1 / 4 : ℝ) * h

/-- `𝒬(X - Y) ≤ 2 𝒬(X) + 2 𝒬(Y)`. -/
theorem price_sub_le (hn : IsNetwork Λ) (hi : IsIrreducible Λ) (f g : X → ℝ)
    {h k : X → ℝ} (hh : IsZeroTotal h) (hk : IsZeroTotal k) :
    price Λ (f - g) (h - k) ≤ 2 * price Λ f h + 2 * price Λ g k := by
  obtain ⟨s, hs⟩ := PriceN2.exists_price_solution hn hi f hh
  obtain ⟨t, ht⟩ := PriceN2.exists_price_solution hn hi g hk
  have hst : symPart Λ *ᵥ (s - t) = h - k - antiPart Λ *ᵥ (f - g) := by
    rw [mulVec_sub, mulVec_sub, hs, ht]
    abel
  rw [PriceN2.price_eq_of_solution hn hst, PriceN2.price_eq_of_solution hn hs,
    PriceN2.price_eq_of_solution hn ht]
  have h1 := hn.energy_nonneg (f + g)
  have h2 := hn.energy_nonneg (s + t)
  rw [PriceN2.energy_add] at h1 h2
  rw [PriceN2.energy_sub, PriceN2.energy_sub]
  linarith

end Price

/-! ## The voltage minus the flat voltage, on the contacts -/

/-- The voltage `y - a · x` as a function on the contacts; zero off the interior contacts. -/
noncomputable def diffVolt (Q : Finset (Fin d → ℤ)) (a₀ : Vec d)
    (y : (Fin d → ℤ) → Terminal d n → ℝ) (x : Contact d n) : ℝ :=
  if contactCells x ⊆ Q then y x.1 (posT x.2) - flatVolt a₀ x.1 (posT x.2) else 0

section Pair

variable {Q : Finset (Fin d → ℤ)} {a₀ q : Vec d} {y j : (Fin d → ℤ) → Terminal d n → ℝ}

theorem diffVolt_exterior {x : Contact d n} (hx : ¬ contactCells x ⊆ Q) :
    diffVolt Q a₀ y x = 0 := ite_eq_right hx

private theorem sub_shared (H : IsAdmissiblePair Q (a₀, q) y j) :
    ∀ z ∈ Q, ∀ a : Terminal d n, z + a.step ∈ Q →
      y (z + a.step) a.opposite - flatVolt a₀ (z + a.step) a.opposite =
        y z a - flatVolt a₀ z a := fun z hz a ha => by
  rw [H.voltage_shared z hz a ha, flatVolt_step]

private theorem sub_exterior (H : IsAdmissiblePair Q (a₀, q) y j) :
    ∀ z ∈ Q, ∀ a : Terminal d n, z + a.step ∉ Q → y z a - flatVolt a₀ z a = 0 :=
  fun z hz a ha => by rw [H.voltage_exterior z hz a ha, sub_self]

private theorem cur_anti (H : IsAdmissiblePair Q (a₀, q) y j) :
    ∀ z ∈ Q, ∀ a : Terminal d n, z + a.step ∈ Q →
      j (z + a.step) a.opposite - flatCurrent q a.opposite =
        -(j z a - flatCurrent q a) := fun z hz a ha => by
  rw [H.current_shared z hz a ha, flatCurrent_opposite]
  ring

private theorem cur_exterior (H : IsAdmissiblePair Q (a₀, q) y j) :
    ∀ z ∈ Q, ∀ a : Terminal d n, z + a.step ∉ Q → j z a - flatCurrent q a = 0 :=
  fun z hz a ha => by rw [H.current_exterior z hz a ha, sub_self]

theorem cellVolt_diffVolt (H : IsAdmissiblePair Q (a₀, q) y j) {z : Fin d → ℤ} (hz : z ∈ Q) :
    cellVolt (diffVolt Q a₀ y) z = fun a => y z a - flatVolt a₀ z a := by
  funext a
  obtain ⟨i, b, t⟩ := a
  cases b
  · change diffVolt Q a₀ y (glue z (negT ⟨i, t⟩)) =
      y z (negT ⟨i, t⟩) - flatVolt a₀ z (negT ⟨i, t⟩)
    have e : glue z (negT (⟨i, t⟩ : FacePlace d n)) = (z - Pi.single i 1, ⟨i, t⟩) := by
      have := glue_negT (z - Pi.single i 1) (⟨i, t⟩ : FacePlace d n)
      rwa [sub_add_cancel] at this
    have estep : z + (negT (⟨i, t⟩ : FacePlace d n)).step = z - Pi.single i 1 := by
      rw [step_negT, ← sub_eq_add_neg]
    rw [e, diffVolt]
    simp only [contactCells_subset_iff, sub_add_cancel]
    split_ifs with hm
    · have h1 := sub_shared H z hz (negT ⟨i, t⟩) (by rw [estep]; exact hm.1)
      rwa [estep, opposite_negT] at h1
    · exact (sub_exterior H z hz _ (by rw [estep]; exact fun h1 => hm ⟨h1, hz⟩)).symm
  · change diffVolt Q a₀ y (glue z (posT ⟨i, t⟩)) =
      y z (posT ⟨i, t⟩) - flatVolt a₀ z (posT ⟨i, t⟩)
    rw [glue_posT, diffVolt]
    simp only [contactCells_subset_iff]
    split_ifs with hm
    · rfl
    · exact (sub_exterior H z hz (posT ⟨i, t⟩) fun h1 => hm ⟨hz, h1⟩).symm

theorem isZeroTotal_sub_flatCurrent (H : IsAdmissiblePair Q (a₀, q) y j) {z : Fin d → ℤ}
    (hz : z ∈ Q) : IsZeroTotal (j z - flatCurrent q) := by
  have h1 := H.zeroTotal z hz
  have h2 : IsZeroTotal (flatCurrent q : Terminal d n → ℝ) := isZeroTotal_flatCurrent q
  unfold IsZeroTotal at h1 h2 ⊢
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, h1, h2, sub_self]

theorem glueSum_sub_flatCurrent (H : IsAdmissiblePair Q (a₀, q) y j) {x : Contact d n}
    (hx : contactCells x ⊆ Q) : glueSum (fun z => j z - flatCurrent q) x = 0 := by
  obtain ⟨z, t⟩ := x
  rw [contactCells_subset_iff] at hx
  have h := cur_anti H z hx.1 (posT t) (by rw [step_posT]; exact hx.2)
  rw [step_posT, opposite_posT] at h
  rw [glueSum_contact]
  simp only [Pi.sub_apply]
  rw [h, add_neg_cancel]

/-- `Σ y · j = |Q| p · q`. -/
theorem sum_volt_dot_current (H : IsAdmissiblePair Q (a₀, q) y j) :
    ∑ z ∈ Q, y z ⬝ᵥ j z = (Q.card : ℝ) * vecDot a₀ q := by
  have I1 : ∑ z ∈ Q, ∑ a, (y z a - flatVolt a₀ z a) * j z a = 0 :=
    sum_shared_mul_anti Q (fun z a => y z a - flatVolt a₀ z a) j (sub_shared H)
      H.current_shared fun z hz a ha => by rw [sub_exterior H z hz a ha, zero_mul]
  have I2 : ∑ z ∈ Q, ∑ a, flatVolt a₀ z a * (j z a - flatCurrent q a) = 0 :=
    sum_shared_mul_anti Q (flatVolt a₀) (fun z a => j z a - flatCurrent q a)
      (fun z _ a _ => flatVolt_step a₀ z a) (cur_anti H)
      fun z hz a ha => by rw [cur_exterior H z hz a ha, mul_zero]
  have h1 : ∀ z, y z ⬝ᵥ j z =
      (∑ a, (y z a - flatVolt a₀ z a) * j z a) +
        (∑ a, flatVolt a₀ z a * (j z a - flatCurrent q a)) +
        ∑ a, flatVolt a₀ z a * flatCurrent q a := fun z => by
    rw [dotProduct, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h2 : ∀ z : Fin d → ℤ,
      ∑ a : Terminal d n, flatVolt a₀ z a * flatCurrent q a = vecDot a₀ q := fun z => by
    rw [sum_flatVolt_mul a₀ z (isZeroTotal_flatCurrent q), cellMoment_flatCurrent]
  rw [Finset.sum_congr rfl fun z _ => h1 z, Finset.sum_add_distrib, Finset.sum_add_distrib, I1,
    I2, add_zero, zero_add, Finset.sum_congr rfl fun z _ => h2 z, Finset.sum_const, nsmul_eq_mul]

/-- `p · Σ (j_C(Λ v) - D₀ g_C(v))` is the pairing of `(v, Λ v)` with `Y`, minus the pairing of
`Λ v` with `y - p · x`. -/
theorem vecDot_sum_flux (H : IsAdmissiblePair Q (a₀, q) y j) (Λ : (Fin d → ℤ) → CellMap d n)
    (hΛ : ∀ z, IsNetwork (Λ z)) (D₀ : Mat d) (hq : q = -(D₀ᵀ *ᵥ a₀)) (v : Contact d n → ℝ) :
    vecDot a₀ (∑ z ∈ Q, (cellMoment (Λ z *ᵥ cellVolt v z) - D₀ *ᵥ cellSlope (cellVolt v z))) =
      (∑ z ∈ Q, (cellVolt v z ⬝ᵥ j z + (Λ z *ᵥ cellVolt v z) ⬝ᵥ y z)) -
        ∑ z ∈ Q, (Λ z *ᵥ cellVolt v z) ⬝ᵥ fun a => y z a - flatVolt a₀ z a := by
  have I3 : ∑ z ∈ Q, ∑ a, cellVolt v z a * (j z a - flatCurrent q a) = 0 :=
    sum_shared_mul_anti Q (cellVolt v) (fun z a => j z a - flatCurrent q a)
      (fun z _ a _ => by simp only [cellVolt, glue_step_opposite]) (cur_anti H)
      fun z hz a ha => by rw [cur_exterior H z hz a ha, mul_zero]
  have hcell : ∀ z, vecDot a₀
        (cellMoment (Λ z *ᵥ cellVolt v z) - D₀ *ᵥ cellSlope (cellVolt v z)) =
      (cellVolt v z ⬝ᵥ j z + (Λ z *ᵥ cellVolt v z) ⬝ᵥ y z) -
        ((Λ z *ᵥ cellVolt v z) ⬝ᵥ fun a => y z a - flatVolt a₀ z a) -
        ∑ a, cellVolt v z a * (j z a - flatCurrent q a) := by
    intro z
    have h1 : ∑ a, flatVolt a₀ z a * (Λ z *ᵥ cellVolt v z) a =
        vecDot a₀ (cellMoment (Λ z *ᵥ cellVolt v z)) :=
      sum_flatVolt_mul a₀ z (PriceN2.sum_mulVec_of_col_sum (hΛ z).col_sum _)
    have h2 : ∑ a, cellVolt v z a * flatCurrent q a =
        -(a₀ ⬝ᵥ D₀ *ᵥ cellSlope (cellVolt v z)) := by
      rw [sum_mul_flatCurrent, hq]
      change -(D₀ᵀ *ᵥ a₀) ⬝ᵥ cellSlope (cellVolt v z) = _
      rw [neg_dotProduct, mulVec_transpose, ← dotProduct_mulVec]
    have h3 : vecDot a₀ (cellMoment (Λ z *ᵥ cellVolt v z) - D₀ *ᵥ cellSlope (cellVolt v z)) =
        (∑ a, flatVolt a₀ z a * (Λ z *ᵥ cellVolt v z) a) +
          ∑ a, cellVolt v z a * flatCurrent q a := by
      rw [h1, h2, ← sub_eq_add_neg]
      exact dotProduct_sub a₀ _ _
    rw [h3]
    simp only [dotProduct, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hsum : ∀ f : (Fin d → ℤ) → Vec d,
      vecDot a₀ (∑ z ∈ Q, f z) = ∑ z ∈ Q, vecDot a₀ (f z) := fun f => dotProduct_sum a₀ Q f
  rw [hsum, Finset.sum_congr rfl fun z _ => hcell z, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, I3, sub_zero]

/-- The source `𝖠 v = m f` against the voltage `y - p · x`. -/
theorem sum_source (hd : 1 ≤ d) (H : IsAdmissiblePair Q (a₀, q) y j) {U : ℝ}
    {A : (Fin d → ℤ) → CellMap d n} (hA : ∀ z, IsNetwork (A z)) {m f v : Contact d n → ℝ}
    (hf : ∀ x, contactCells x ⊆ Q → (globalNet A).op v x = m x * f x) :
    ∑ z ∈ Q, (physMap U (A z) *ᵥ cellVolt v z) ⬝ᵥ (fun a => y z a - flatVolt a₀ z a) =
      √U * ∑ z ∈ Q, faceSum z fun x =>
        if contactCells x ⊆ Q then m x * diffVolt Q a₀ y x * f x else 0 := by
  have h1 := sum_cells_eq Q fun z a =>
    (physMap U (A z) *ᵥ cellVolt v z) a * (y z a - flatVolt a₀ z a)
  have h2 : (∑ z ∈ Q, ∑ a : Terminal d n, if z + a.step ∈ Q then 0 else
      (physMap U (A z) *ᵥ cellVolt v z) a * (y z a - flatVolt a₀ z a)) = 0 := by
    refine Finset.sum_eq_zero fun z hz => Finset.sum_eq_zero fun a _ => ?_
    split_ifs with ha
    · rfl
    · rw [sub_exterior H z hz a ha, mul_zero]
  rw [h2, add_zero] at h1
  refine h1.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [faceSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hiff : contactCells ((z, t) : Contact d n) ⊆ Q ↔ z + Pi.single t.1 1 ∈ Q := by
    rw [contactCells_subset_iff]
    exact and_iff_right hz
  by_cases hm : z + Pi.single t.1 1 ∈ Q
  · have hwz : diffVolt Q a₀ y (z, t) = y z (posT t) - flatVolt a₀ z (posT t) :=
      ite_eq_left (hiff.2 hm)
    have hδn : y (z + Pi.single t.1 1) (negT t) - flatVolt a₀ (z + Pi.single t.1 1) (negT t) =
        y z (posT t) - flatVolt a₀ z (posT t) := by
      have := sub_shared H z hz (posT t) (by rw [step_posT]; exact hm)
      rwa [step_posT, opposite_posT] at this
    have hop : (globalNet A).op v (z, t) = (A z *ᵥ cellVolt v z) (posT t) +
        (A (z + Pi.single t.1 1) *ᵥ cellVolt v (z + Pi.single t.1 1)) (negT t) := by
      rw [(GlobalNetwork.proof d n hd A hA).2.2.1, glueSum_contact]
    have hΛv : ∀ z' a, (physMap U (A z') *ᵥ cellVolt v z') a =
        √U * (A z' *ᵥ cellVolt v z') a := fun z' a => by
      rw [physMap, smul_mulVec, Pi.smul_apply, smul_eq_mul]
    have heqn := hf (z, t) (hiff.2 hm)
    rw [hop] at heqn
    rw [ite_eq_left hm, ite_eq_left (hiff.2 hm), hwz, hδn, hΛv, hΛv]
    linear_combination (√U * (y z (posT t) - flatVolt a₀ z (posT t))) * heqn
  · rw [ite_eq_right hm, ite_eq_right (mt hiff.1 hm), mul_zero]

end Pair

end HDHC.ThreeT2
