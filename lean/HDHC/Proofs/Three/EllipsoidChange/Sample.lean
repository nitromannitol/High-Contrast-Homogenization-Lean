module

public import HDHC.Defs.Three.Change
public import HDHC.Proofs.Compact.TrialPrice
public import HDHC.Proofs.Walk.AdjointObservation.Glue
public import HDHC.Proofs.Walk.UnitPriceBounds
public import HDHC.Statements.Three.ChangeIdentity

/-!
# The change of a corrected test in two samples

9. The exact identity AC17f, the dual bound (th:dual) and the inequality of Cauchy and Schwarz give
the estimate for two fixed samples.
-/

@[expose] public section

open Matrix

namespace HDHC.EllChange

variable {d n : ℕ}

/-- Cauchy-Schwarz for a sum of terms with square root bounds. -/
theorem abs_sum_le_sqrt {ι : Type*} (s : Finset ι) {f a b : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i)
    (hb : ∀ i ∈ s, 0 ≤ b i) (h : ∀ i ∈ s, |f i| ≤ √(a i * b i)) :
    |∑ i ∈ s, f i| ≤ √((∑ i ∈ s, a i) * ∑ i ∈ s, b i) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h).trans ?_)
  refine Real.le_sqrt_of_sq_le ?_
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s ha hb fun i hi =>
    (Real.sq_sqrt (mul_nonneg (ha i hi) (hb i hi))).le

/-- (th:dual). -/
theorem abs_dual_le (hd : 1 ≤ d) {U c H : ℝ} (hU : 1 ≤ U) (hH : 1 ≤ H) {A : CellMap d n}
    (hA : IsRegularCellMap U c H A) (v l : Terminal d n → ℝ) {k : Terminal d n → ℝ}
    (hk : IsZeroTotal k) :
    |(A *ᵥ v) ⬝ᵥ l + (√U)⁻¹ * (k ⬝ᵥ v)| ≤ √(2 * energy A v * unitPrice U A l k) := by
  obtain ⟨_, -, hP⟩ := UnitPriceBounds.proof d c hd
  obtain ⟨h1, h2, -⟩ := hP n U H hU hH A hA
  have hs : 0 < √U := Real.sqrt_pos.2 (by linarith)
  have hz : IsZeroTotal (√U • A *ᵥ v) := by
    have h : ∑ x, (A *ᵥ v) x = 0 := by
      simp only [mulVec, dotProduct]
      rw [Finset.sum_comm]
      simp [← Finset.sum_mul, hA.isNetwork.col_sum]
    simp only [IsZeroTotal, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, h, mul_zero]
  have h3 := h1 v _ l k hz hk
  rw [h2 v] at h3
  refine le_trans (le_of_eq ?_) h3
  rw [← abs_of_pos hs, ← abs_div, abs_of_pos hs, pairPairing, smul_dotProduct, smul_eq_mul,
    dotProduct_comm v k]
  congr 1
  field_simp
  ring

/-- Cauchy-Schwarz on `P_z`, with the weights `t` and `1 / t`. -/
theorem abs_faceSum_le {m : Contact d n → ℝ} (hm : ∀ x, 0 ≤ m x) {t : ℝ} (ht : 0 < t)
    (g φ : Contact d n → ℝ) (z : Fin d → ℤ) :
    |faceSum z fun y => m y * g y * φ y| ≤
      √((t * faceSum z fun y => m y * g y ^ 2) * (t⁻¹ * faceSum z fun y => m y * φ y ^ 2)) := by
  rw [show (t * faceSum z fun y => m y * g y ^ 2) * (t⁻¹ * faceSum z fun y => m y * φ y ^ 2) =
    (faceSum z fun y => m y * g y ^ 2) * faceSum z fun y => m y * φ y ^ 2 by field_simp]
  refine abs_sum_le_sqrt Finset.univ (fun s _ => mul_nonneg (hm _) (sq_nonneg _))
    (fun s _ => mul_nonneg (hm _) (sq_nonneg _)) fun s _ => le_of_eq ?_
  rw [show m (z, s) * g (z, s) ^ 2 * (m (z, s) * φ (z, s) ^ 2) =
    (m (z, s) * g (z, s) * φ (z, s)) ^ 2 by ring, Real.sqrt_sq_eq_abs]

theorem faceSum_nonneg {f : Contact d n → ℝ} (h : ∀ x, 0 ≤ f x) (z : Fin d → ℤ) :
    0 ≤ faceSum z f := Finset.sum_nonneg fun _ _ => h _

theorem price_nonneg {U c κ₀ t : ℝ} {A : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ}
    {m : Contact d n → ℝ} (hA : IsNetworkField U c κ₀ A H) (hm : ∀ x, 0 ≤ m x) (ht : 0 < t)
    {Y : CorrectedData d n} (hY : ∀ z, IsZeroTotal (Y.k z)) (z : Fin d → ℤ) :
    0 ≤ unitPrice U (A z) (Y.l z) (Y.k z) ∧ 0 ≤ Y.price U t A m z := by
  have h := unitPrice_nonneg (hA.regular z).isNetwork (hA.regular z).isIrreducible U (Y.l z) (hY z)
  exact ⟨h, add_nonneg h (mul_nonneg ht.le
    (faceSum_nonneg (fun x => mul_nonneg (hm x) (sq_nonneg _)) z))⟩

/-- One term of the functional against its price. -/
theorem abs_term_le (hd : 1 ≤ d) {U c κ₀ t : ℝ} {A : (Fin d → ℤ) → CellMap d n}
    {H : (Fin d → ℤ) → ℝ} {m : Contact d n → ℝ} (hA : IsNetworkField U c κ₀ A H)
    (hm : ∀ x, 0 ≤ m x) (ht : 0 < t) {Y : CorrectedData d n} (hY : ∀ z, IsZeroTotal (Y.k z))
    (v φ : Contact d n → ℝ) (z : Fin d → ℤ) :
    |Y.term U A m v φ z| ≤
      √((2 * (cellE A z v + t⁻¹ * faceSum z fun y => m y * φ y ^ 2)) * Y.price U t A m z) := by
  have h1 := abs_dual_le hd hA.one_le_U (hA.one_le_H z) (hA.regular z) (cellVolt v z) (Y.l z) (hY z)
  have h2 := abs_faceSum_le hm ht Y.g φ z
  have hQ := (price_nonneg hA hm ht hY z).1
  have hE : 0 ≤ cellE A z v := (hA.regular z).isNetwork.energy_nonneg _
  have hG : 0 ≤ t * faceSum z fun y => m y * Y.g y ^ 2 :=
    mul_nonneg ht.le (faceSum_nonneg (fun x => mul_nonneg (hm x) (sq_nonneg _)) z)
  have hM : 0 ≤ t⁻¹ * faceSum z fun y => m y * φ y ^ 2 :=
    mul_nonneg (inv_nonneg.2 ht.le) (faceSum_nonneg (fun x => mul_nonneg (hm x) (sq_nonneg _)) z)
  obtain ⟨q, hq⟩ : ∃ q, q = unitPrice U (A z) (Y.l z) (Y.k z) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = cellE A z v := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = t * faceSum z fun y => m y * Y.g y ^ 2 := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = t⁻¹ * faceSum z fun y => m y * φ y ^ 2 := ⟨_, rfl⟩
  have hp : Y.price U t A m z = q + g := by rw [hq, hg]; rfl
  change |_| ≤ √(2 * energy (A z) (cellVolt v z) * _) at h1
  rw [show energy (A z) (cellVolt v z) = e from he.symm, ← hq] at h1
  rw [← hg, ← hμ] at h2
  rw [← hq] at hQ
  rw [← he] at hE
  rw [← hg] at hG
  rw [← hμ] at hM
  rw [hp, ← he, ← hμ]
  have h3 := abs_sum_le_sqrt (Finset.univ : Finset Bool)
    (f := fun i => if i then (A z *ᵥ cellVolt v z) ⬝ᵥ Y.l z + (√U)⁻¹ * (Y.k z ⬝ᵥ cellVolt v z)
      else faceSum z fun y => m y * Y.g y * φ y)
    (a := fun i => if i then 2 * e else 2 * μ) (b := fun i => if i then q else g)
    (fun i _ => by cases i <;> simp <;> linarith) (fun i _ => by cases i <;> simpa)
    fun i _ => by
      cases i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine h2.trans (Real.sqrt_le_sqrt ?_)
        nlinarith [mul_nonneg hM hG]
      · simpa using h1
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true] at h3
  rw [show 2 * (e + μ) = 2 * e + 2 * μ by ring]
  exact h3

/-- A sum over the terminals of a function that vanishes off the cells of `N`. -/
theorem tsum_contact_eq {N : Finset (Fin d → ℤ)} {f : Contact d n → ℝ}
    (h : ∀ z ∉ N, ∀ s, f (z, s) = 0) : ∑' y, f y = ∑ z ∈ N, faceSum z f := by
  classical
  rw [tsum_eq_sum (s := N ×ˢ (Finset.univ : Finset (FacePlace d n))) fun y hy => ?_,
    Finset.sum_product]
  · rfl
  · exact h y.1 (fun hc => hy (Finset.mem_product.2 ⟨hc, Finset.mem_univ _⟩)) y.2

theorem apply_eq_of_cellVolt {v w : Contact d n → ℝ} {z : Fin d → ℤ}
    (h : cellVolt v z = cellVolt w z) (s : FacePlace d n) : v (z, s) = w (z, s) := by
  simpa [cellVolt, glue] using congrFun h ⟨s.1, true, s.2⟩

/-- Steps 8 and 9 of AC17 for two samples. The transferred voltages `u'`, `w'` agree with `u₂`, `w`
off `N`, the data of the two samples agree off `N`, and all energies, masses and prices on `N` are
at most `X` or `Z`. -/
theorem abs_change_le (hId : ChangeIdentity.Stmt) (hd : 1 ≤ d) {U κ₀ c₁ t : ℝ} {k : ℕ}
    {A₁ A₂ : (Fin d → ℤ) → CellMap d n} {H₁ H₂ : (Fin d → ℤ) → ℝ} {m₁ m₂ : Contact d n → ℝ}
    (ht : 1 ≤ t) (hA₁ : IsNetworkField U c₁ κ₀ A₁ H₁) (hA₂ : IsNetworkField U c₁ κ₀ A₂ H₂)
    (hm₁ : IsSpeedMass c₁ k A₁ H₁ m₁) (hm₂ : IsSpeedMass c₁ k A₂ H₂ m₂)
    {N B₀ : Finset (Fin d → ℤ)} (hN : ContainsChanges (N : Set (Fin d → ℤ)) A₁ A₂ m₁ m₂)
    {Y₁ Y₂ : CorrectedData d n} (h0₁ : ∀ z, IsZeroTotal (Y₁.k z)) (h0₂ : ∀ z, IsZeroTotal (Y₂.k z))
    (hB₁ : ∀ z ∉ B₀, Y₁.l z = 0 ∧ Y₁.k z = 0 ∧ ∀ a, Y₁.g (z, a) = 0)
    (hB₂ : ∀ z ∉ B₀, Y₂.l z = 0 ∧ Y₂.k z = 0 ∧ ∀ a, Y₂.g (z, a) = 0)
    (hY : ∀ z ∉ N, Y₁.l z = Y₂.l z ∧ Y₁.k z = Y₂.k z ∧ ∀ a, Y₁.g (z, a) = Y₂.g (z, a))
    (p : Vec d) {u' w' : Contact d n → ℝ}
    (hu : ∀ z ∉ N, cellVolt u' z = cellVolt (affineVolt κ₀ t A₂ m₂ p) z)
    (hw : ∀ z ∉ N, cellVolt w' z = cellVolt (Y₁.adjoint κ₀ U t A₁ m₁) z) {X Z : ℝ}
    (hE₂ : ∑ z ∈ N, cellE A₂ z (affineVolt κ₀ t A₂ m₂ p) ≤ X)
    (hM₂ : t⁻¹ * ∑ z ∈ N, faceSum z (fun x => m₂ x * affineCorr κ₀ t A₂ m₂ p x ^ 2) ≤ X)
    (hE₁ : ∑ z ∈ N, cellE A₁ z u' ≤ X)
    (hM₁ : t⁻¹ * ∑ z ∈ N, faceSum z (fun x => m₁ x * (u' x - vecDot p x.point) ^ 2) ≤ X)
    (hW₂ : t⁻¹ * ∑ z ∈ N, faceSum z (fun x => m₂ x * w' x ^ 2) ≤ Z)
    (hW₁ : t⁻¹ * ∑ z ∈ N, faceSum z (fun x => m₁ x * Y₁.adjoint κ₀ U t A₁ m₁ x ^ 2) ≤ Z)
    (hP₁ : ∑ z ∈ N, Y₁.price U t A₁ m₁ z ≤ Z) (hP₂ : ∑ z ∈ N, Y₂.price U t A₂ m₂ z ≤ Z)
    (hcross : |∑ z ∈ N, ((A₁ z *ᵥ cellVolt u' z) ⬝ᵥ cellVolt (Y₁.adjoint κ₀ U t A₁ m₁) z -
      (A₂ z *ᵥ cellVolt (affineVolt κ₀ t A₂ m₂ p) z) ⬝ᵥ cellVolt w' z)| ≤ √(X * Z)) :
    |(∑ z ∈ B₀, Y₂.term U A₂ m₂ (affineVolt κ₀ t A₂ m₂ p) (affineCorr κ₀ t A₂ m₂ p) z) -
      ∑ z ∈ B₀, Y₁.term U A₁ m₁ (affineVolt κ₀ t A₁ m₁ p) (affineCorr κ₀ t A₁ m₁ p) z| ≤
        7 * √(X * Z) := by
  classical
  have ht0 : 0 < t := by linarith
  have m0₁ : ∀ x, 0 ≤ m₁ x := fun x => (contactArea_pos d n).le.trans (hm₁.area_le x)
  have m0₂ : ∀ x, 0 ≤ m₂ x := fun x => (contactArea_pos d n).le.trans (hm₂.area_le x)
  obtain ⟨u₂, hu₂⟩ : ∃ u₂, u₂ = affineVolt κ₀ t A₂ m₂ p := ⟨_, rfl⟩
  obtain ⟨w, hwdef⟩ : ∃ w, w = Y₁.adjoint κ₀ U t A₁ m₁ := ⟨_, rfl⟩
  have hcorr : affineCorr κ₀ t A₂ m₂ p = fun y => u₂ y - vecDot p y.point := by rw [hu₂]; rfl
  have hfin : {y | u' y ≠ u₂ y ∨ w' y ≠ w y}.Finite := by
    refine (N ×ˢ (Finset.univ : Finset (FacePlace d n))).finite_toSet.subset fun y hy => ?_
    refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩)
    by_contra hc
    rcases hy with h | h
    · exact h (hu₂ ▸ apply_eq_of_cellVolt (hu y.1 hc) y.2)
    · exact h (hwdef ▸ apply_eq_of_cellVolt (hw y.1 hc) y.2)
  have key := hId d n k U κ₀ c₁ t A₁ A₂ H₁ H₂ m₁ m₂ hd ht hA₁ hA₂ hm₁ hm₂ N B₀ hN p Y₁.l Y₂.l
    Y₁.k Y₂.k Y₁.g Y₂.g u' w' (fun z hz => ⟨(hB₁ z hz).1, (hB₂ z hz).1, (hB₁ z hz).2.1,
      (hB₂ z hz).2.1, fun s => ⟨(hB₁ z hz).2.2 s, (hB₂ z hz).2.2 s⟩⟩)
    (by rw [hu₂, hwdef] at hfin; exact hfin)
  dsimp only at key
  obtain ⟨F, hF⟩ : ∃ F, F = (∑ z ∈ B₀, Y₂.term U A₂ m₂ (affineVolt κ₀ t A₂ m₂ p)
      (affineCorr κ₀ t A₂ m₂ p) z) -
    ∑ z ∈ B₀, Y₁.term U A₁ m₁ (affineVolt κ₀ t A₁ m₁ p) (affineCorr κ₀ t A₁ m₁ p) z := ⟨_, rfl⟩
  have key' : F = ∑ z ∈ B₀, (Y₂.term U A₂ m₂ u₂ (fun y => u₂ y - vecDot p y.point) z -
        Y₁.term U A₁ m₁ u' (fun y => u' y - vecDot p y.point) z) +
      ∑' z, ((A₁ z *ᵥ cellVolt u' z) ⬝ᵥ cellVolt w z - (A₂ z *ᵥ cellVolt u₂ z) ⬝ᵥ cellVolt w' z) +
      t⁻¹ * ∑' y, (m₁ y * (u' y - vecDot p y.point) * w y -
        m₂ y * (u₂ y - vecDot p y.point) * w' y) := by
    rw [hF, hu₂, hwdef]
    refine Eq.trans key ?_
    congr 2
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [CorrectedData.term]
    ring
  rw [← hF]
  rw [← hu₂] at hE₂ hcross
  rw [hcorr] at hM₂
  rw [← hwdef] at hW₁ hcross
  -- the data
  have h1 : ∑ z ∈ B₀, (Y₂.term U A₂ m₂ u₂ (fun y => u₂ y - vecDot p y.point) z -
        Y₁.term U A₁ m₁ u' (fun y => u' y - vecDot p y.point) z) =
      ∑ z ∈ N, Y₂.term U A₂ m₂ u₂ (fun y => u₂ y - vecDot p y.point) z -
        ∑ z ∈ N, Y₁.term U A₁ m₁ u' (fun y => u' y - vecDot p y.point) z := by
    rw [← Finset.sum_sub_distrib]
    have e1 : ∀ z ∉ N, Y₂.term U A₂ m₂ u₂ (fun y => u₂ y - vecDot p y.point) z -
        Y₁.term U A₁ m₁ u' (fun y => u' y - vecDot p y.point) z = 0 := by
      intro z hz
      obtain ⟨a1, a2⟩ := hN z hz
      obtain ⟨b1, b2, b3⟩ := hY z hz
      have hu' := hu z hz
      rw [← hu₂] at hu'
      simp only [CorrectedData.term, faceSum, a1, a2, b1, b2, b3, hu',
        apply_eq_of_cellVolt hu', sub_self]
    have e2 : ∀ z ∉ B₀, Y₂.term U A₂ m₂ u₂ (fun y => u₂ y - vecDot p y.point) z -
        Y₁.term U A₁ m₁ u' (fun y => u' y - vecDot p y.point) z = 0 := by
      intro z hz
      obtain ⟨a1, a2, a3⟩ := hB₁ z hz
      obtain ⟨b1, b2, b3⟩ := hB₂ z hz
      simp [CorrectedData.term, faceSum, a1, a2, a3, b1, b2, b3]
    have a1 := tsum_eq_sum (L := SummationFilter.unconditional _) e1
    have a2 := tsum_eq_sum (L := SummationFilter.unconditional _) e2
    exact a2.symm.trans a1
  have h2 : ∑' z, ((A₁ z *ᵥ cellVolt u' z) ⬝ᵥ cellVolt w z -
      (A₂ z *ᵥ cellVolt u₂ z) ⬝ᵥ cellVolt w' z) = ∑ z ∈ N, ((A₁ z *ᵥ cellVolt u' z) ⬝ᵥ
        cellVolt w z - (A₂ z *ᵥ cellVolt u₂ z) ⬝ᵥ cellVolt w' z) := by
    refine tsum_eq_sum fun z hz => ?_
    rw [(hN z hz).1, hu z hz, hw z hz, hu₂, hwdef, sub_self]
  have h3 : ∑' y, (m₁ y * (u' y - vecDot p y.point) * w y -
      m₂ y * (u₂ y - vecDot p y.point) * w' y) =
      ∑ z ∈ N, faceSum z (fun y => m₁ y * (u' y - vecDot p y.point) * w y) -
        ∑ z ∈ N, faceSum z fun y => m₂ y * (u₂ y - vecDot p y.point) * w' y := by
    rw [tsum_contact_eq (N := N), ← Finset.sum_sub_distrib]
    · exact Finset.sum_congr rfl fun z _ => Finset.sum_sub_distrib _ _
    · intro z hz s
      have hu' := apply_eq_of_cellVolt (hu z hz) s
      have hw' := apply_eq_of_cellVolt (hw z hz) s
      rw [(hN z hz).2 s, hu', hw', hu₂, hwdef, sub_self]
  have hti : 0 < t⁻¹ := inv_pos.2 ht0
  have sq0 : ∀ {m : Contact d n → ℝ}, (∀ x, 0 ≤ m x) → ∀ (f : Contact d n → ℝ) z,
      0 ≤ t⁻¹ * faceSum z fun y => m y * f y ^ 2 := fun hm f z =>
    mul_nonneg hti.le (faceSum_nonneg (fun x => mul_nonneg (hm x) (sq_nonneg _)) z)
  have e0 : ∀ {A : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ}, IsNetworkField U c₁ κ₀ A H →
      ∀ (v : Contact d n → ℝ) z, 0 ≤ cellE A z v := fun hA v z =>
    (hA.regular z).isNetwork.energy_nonneg _
  have hX : 0 ≤ X := (Finset.sum_nonneg fun z _ => e0 hA₂ u₂ z).trans hE₂
  have hZ : 0 ≤ Z := (Finset.sum_nonneg fun z _ => (price_nonneg hA₁ m0₁ ht0 h0₁ z).2).trans hP₁
  have hterm : ∀ {A : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ} {m : Contact d n → ℝ}
      {Y : CorrectedData d n} {v : Contact d n → ℝ}, IsNetworkField U c₁ κ₀ A H →
      (∀ x, 0 ≤ m x) → (∀ z, IsZeroTotal (Y.k z)) → ∑ z ∈ N, cellE A z v ≤ X →
      t⁻¹ * ∑ z ∈ N, faceSum z (fun x => m x * (v x - vecDot p x.point) ^ 2) ≤ X →
      ∑ z ∈ N, Y.price U t A m z ≤ Z →
      |∑ z ∈ N, Y.term U A m v (fun y => v y - vecDot p y.point) z| ≤ 2 * √(X * Z) := by
    intro A H m Y v hA hm h0 hE hM hP
    refine (abs_sum_le_sqrt N (fun z _ => ?_) (fun z _ => (price_nonneg hA hm ht0 h0 z).2)
      fun z _ => abs_term_le hd hA hm ht0 h0 v _ z).trans ?_
    · exact mul_nonneg two_pos.le (add_nonneg (e0 hA v z) (sq0 hm _ z))
    · have e4 : ∑ z ∈ N, 2 * (cellE A z v +
          t⁻¹ * faceSum z fun y => m y * (v y - vecDot p y.point) ^ 2) ≤ 4 * X := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        linarith
      calc _ ≤ √(4 * X * Z) := Real.sqrt_le_sqrt (mul_le_mul e4 hP
              (Finset.sum_nonneg fun z _ => (price_nonneg hA hm ht0 h0 z).2) (by linarith))
        _ = _ := by
            rw [mul_assoc, Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
  have hmass : ∀ {m : Contact d n → ℝ} {f g : Contact d n → ℝ}, (∀ x, 0 ≤ m x) →
      t⁻¹ * ∑ z ∈ N, faceSum z (fun x => m x * f x ^ 2) ≤ X →
      t⁻¹ * ∑ z ∈ N, faceSum z (fun x => m x * g x ^ 2) ≤ Z →
      |t⁻¹ * ∑ z ∈ N, faceSum z (fun y => m y * f y * g y)| ≤ √(X * Z) := by
    intro m f g hm hf hg
    rw [Finset.mul_sum] at hf hg ⊢
    refine (abs_sum_le_sqrt N (fun z _ => sq0 hm f z) (fun z _ => sq0 hm g z) fun z _ => ?_).trans
      (Real.sqrt_le_sqrt (mul_le_mul hf hg (Finset.sum_nonneg fun z _ => sq0 hm g z) hX))
    have h := abs_faceSum_le hm ht0 f g z
    rw [abs_mul, abs_of_pos hti]
    refine (mul_le_mul_of_nonneg_left h hti.le).trans (le_of_eq ?_)
    rw [← Real.sqrt_sq hti.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hti.le]
    congr 1
    field_simp
  have c1 := hterm (v := u₂) hA₂ m0₂ h0₂ hE₂ hM₂ hP₂
  have c2 := hterm (v := u') hA₁ m0₁ h0₁ hE₁ hM₁ hP₁
  have c3 := hmass m0₁ hM₁ hW₁
  have c4 := hmass m0₂ hM₂ hW₂
  rw [key', h1, h2, h3, mul_sub]
  rw [abs_le] at *
  constructor <;> linarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2, hcross.1, hcross.2]

end HDHC.EllChange
