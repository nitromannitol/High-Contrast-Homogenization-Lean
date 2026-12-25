module

public import HDHC.Proofs.Three.EllipsoidChange.Sample
public import HDHC.Statements.Three.TransferPair

/-!
# The change estimate for two good samples

The number `q` bounds all losses. `R₁`, `R₂` are the sums of `G₁` in the first and of `G₂` in the
second sample over the enlargement of the changes.
-/

@[expose] public section

open Matrix

namespace HDHC.EllChange

variable {d n : ℕ}

theorem self_mem_box (N : Finset (Fin d → ℤ)) : N ⊆ N.biUnion (latticeBox 3) := fun z hz =>
  Finset.mem_biUnion.2 ⟨z, hz, by simp [latticeBox, Pi.le_def]⟩

/-- The number that bounds all energies, masses and prices. -/
theorem count_le {c q R : ℝ} (hc : 1 ≤ c) (hq : 1 ≤ q) (hR : 0 ≤ R) :
    c * q ^ c * (q * (3 * R)) ≤ 3 * c * q ^ (c + 2) * R ∧ q * R ≤ 3 * c * q ^ (c + 2) * R := by
  have hq0 : 0 < q := by linarith
  have h1 : 1 ≤ q ^ c := Real.one_le_rpow hq (by linarith)
  have h2 : q ^ (c + 2) = q ^ c * (q * q) := by
    rw [Real.rpow_add hq0, Real.rpow_two, sq]
  rw [h2]
  have h3 : q ≤ q * q := le_mul_of_one_le_right hq0.le hq
  have h4 : 0 ≤ c * q ^ c := by positivity
  have h5 : 1 ≤ c * q ^ c := one_le_mul_of_one_le_of_one_le hc h1
  constructor
  · calc c * q ^ c * (q * (3 * R)) = 3 * (c * q ^ c) * R * q := by ring
      _ ≤ 3 * (c * q ^ c) * R * (q * q) := by gcongr
      _ = _ := by ring
  · calc q * R ≤ q * q * R := by gcongr
      _ ≤ 3 * (c * q ^ c) * (q * q * R) := le_mul_of_one_le_left (by positivity) (by linarith)
      _ = _ := by ring

/-- The change estimate for two samples, for the constant `c`: `u` is the massive voltage of the
second sample and `w` the adjoint solution of the first; the smoothings and the corrections of both
are given. -/
def PairBound (d : ℕ) (c₁ c : ℝ) : Prop :=
  ∀ (n : ℕ) (U κ₀ t q R₁ R₂ : ℝ) (k : ℕ)
    (A₁ A₂ : (Fin d → ℤ) → CellMap d n) (H₁ H₂ : (Fin d → ℤ) → ℝ) (m₁ m₂ : Contact d n → ℝ)
    (K : Mat d) (p : Vec d), 1 ≤ t →
    IsNetworkField U c₁ κ₀ A₁ H₁ → IsNetworkField U c₁ κ₀ A₂ H₂ →
    IsSpeedMass c₁ k A₁ H₁ m₁ → IsSpeedMass c₁ k A₂ H₂ m₂ → IsSkewMat K → 1 ≤ q → 0 ≤ R₁ →
    0 ≤ R₂ → ∀ (D : Set (Fin d → ℤ)) (N B₀ : Finset (Fin d → ℤ)),
    ContainsChanges D A₁ A₂ m₁ m₂ → D ⊆ N →
    (∀ z ∈ N.biUnion (latticeBox 3), H₁ z ≤ q ∧ H₂ z ≤ q) →
    ∀ χ : Vec d → ℝ, IsCellCut D N (q / √U) χ → ∀ Y₁ Y₂ : CorrectedData d n,
    (∀ z, IsZeroTotal (Y₁.k z)) → (∀ z, IsZeroTotal (Y₂.k z)) →
    (∀ z ∉ B₀, Y₁.l z = 0 ∧ Y₁.k z = 0 ∧ ∀ a, Y₁.g (z, a) = 0) →
    (∀ z ∉ B₀, Y₂.l z = 0 ∧ Y₂.k z = 0 ∧ ∀ a, Y₂.g (z, a) = 0) →
    (∀ z ∉ N, Y₁.l z = Y₂.l z ∧ Y₁.k z = Y₂.k z ∧ ∀ a, Y₁.g (z, a) = Y₂.g (z, a)) →
    ∀ (y y' : Contact d n → ℝ) (su sw : Vec d → ℝ) (h h' : (Fin d → ℤ) → Terminal d n → ℝ),
    let u := affineVolt κ₀ t A₂ m₂ p
    let w := Y₁.adjoint κ₀ U t A₁ m₁
    IsCutSmoothing K p t (q * (2 * R₂)) χ su m₁ u →
    IsCutSmoothing K 0 t (q * (3 * R₁)) χ sw m₂ w →
    IsSlopeCorrection U t (q * (2 * R₂)) (fun z => (A₁ z)ᵀ) m₁ (cutSlope χ su u)
      (fun z => -(K *ᵥ cutSlope χ su u z)) N y h →
    IsSlopeCorrection U t (q * (3 * R₁)) A₂ m₂ (cutSlope χ sw w)
      (fun z => K *ᵥ cutSlope χ sw w z) N y' h' →
    ∑ z ∈ N.biUnion (latticeBox 3), localEnergy κ₀ t A₂ m₂ p z ≤ R₂ →
    ∑ z ∈ N.biUnion (latticeBox 3), Y₁.cost κ₀ U t A₁ m₁ z ≤ R₁ →
    ∑ z ∈ N, Y₂.price U t A₂ m₂ z ≤ q * R₁ →
    ((∑ z ∈ B₀, Y₂.term U A₂ m₂ (affineVolt κ₀ t A₂ m₂ p) (affineCorr κ₀ t A₂ m₂ p) z) -
      ∑ z ∈ B₀, Y₁.term U A₁ m₁ (affineVolt κ₀ t A₁ m₁ p) (affineCorr κ₀ t A₁ m₁ p) z) ^ 2 ≤
        (21 * c * q ^ (c + 2)) ^ 2 * (R₁ * R₂)

/-- `TransferPair` and the exact identity give the estimate for two samples. -/
theorem exists_pairBound (hId : ChangeIdentity.Stmt) (hTP : TransferPair.Stmt) (hd : 1 ≤ d)
    {c₁ : ℝ} (hc₁ : 1 ≤ c₁) : ∃ c : ℝ, 1 ≤ c ∧ PairBound d c₁ c := by
  classical
  obtain ⟨c, hc, HTP⟩ := hTP d c₁ hd hc₁
  refine ⟨c, hc, ?_⟩
  intro n U κ₀ t q R₁ R₂ k A₁ A₂ H₁ H₂ m₁ m₂ K p ht hA₁ hA₂ hm₁ hm₂ hK hq hR₁ hR₂ D N B₀ hD hDN
    hH χ hχ Y₁ Y₂ h0₁ h0₂ hB₁ hB₂ hY y y' su sw h h' u w hsu hsw hcu hcw hG₂ hG₁ hP₂
  have ht0 : 0 < t := by linarith
  have hti : 0 ≤ t⁻¹ := (inv_pos.2 ht0).le
  have m0₁ : ∀ x, 0 ≤ m₁ x := fun x => (contactArea_pos d n).le.trans (hm₁.area_le x)
  have m0₂ : ∀ x, 0 ≤ m₂ x := fun x => (contactArea_pos d n).le.trans (hm₂.area_le x)
  have e₂ : ∀ z, 0 ≤ cellE A₂ z u := fun z => (hA₂.regular z).isNetwork.energy_nonneg _
  have e₁ : ∀ z, 0 ≤ cellE A₁ z w := fun z => (hA₁.regular z).isNetwork.energy_nonneg _
  have s₂ : ∀ z, 0 ≤ t⁻¹ * faceSum z fun x => m₂ x * affineCorr κ₀ t A₂ m₂ p x ^ 2 := fun z =>
    mul_nonneg hti (faceSum_nonneg (fun x => mul_nonneg (m0₂ x) (sq_nonneg _)) z)
  have s₁ : ∀ z, 0 ≤ t⁻¹ * faceSum z fun x => m₁ x * w x ^ 2 := fun z =>
    mul_nonneg hti (faceSum_nonneg (fun x => mul_nonneg (m0₁ x) (sq_nonneg _)) z)
  have p₁ : ∀ z, 0 ≤ Y₁.price U t A₁ m₁ z := fun z => (price_nonneg hA₁ m0₁ ht0 h0₁ z).2
  have hNN := self_mem_box N
  -- the parts of the sums of `G₁`, `G₂`
  have b₁ : ∑ z ∈ N.biUnion (latticeBox 3), cellE A₂ z u ≤ R₂ :=
    (Finset.sum_le_sum fun z _ => le_add_of_nonneg_right (s₂ z)).trans hG₂
  have b₂ : t⁻¹ * ∑ z ∈ N, faceSum z (fun x => m₂ x * affineCorr κ₀ t A₂ m₂ p x ^ 2) ≤ R₂ := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hNN fun z _ _ => s₂ z).trans ?_
    exact (Finset.sum_le_sum fun z _ => le_add_of_nonneg_left (e₂ z)).trans hG₂
  have b₃ : ∑ z ∈ N.biUnion (latticeBox 3), cellE A₁ z w ≤ R₁ := by
    refine (Finset.sum_le_sum fun z _ => ?_).trans hG₁
    exact (le_add_of_nonneg_right (s₁ z)).trans (le_add_of_nonneg_right (p₁ z))
  have b₄ : t⁻¹ * ∑ z ∈ N, faceSum z (fun x => m₁ x * w x ^ 2) ≤ R₁ := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hNN fun z _ _ => s₁ z).trans ?_
    refine (Finset.sum_le_sum fun z _ => ?_).trans hG₁
    exact (le_add_of_nonneg_left (e₁ z)).trans (le_add_of_nonneg_right (p₁ z))
  have b₅ : ∑ z ∈ N, Y₁.price U t A₁ m₁ z ≤ R₁ := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hNN fun z _ _ => p₁ z).trans ?_
    exact (Finset.sum_le_sum fun z _ => le_add_of_nonneg_left (add_nonneg (e₁ z) (s₁ z))).trans hG₁
  have hR₂' : R₂ ≤ q * (2 * R₂) := by nlinarith
  have hR₁' : R₁ ≤ q * (3 * R₁) := by nlinarith
  obtain ⟨hoff, r₁, r₂, r₃, r₄⟩ := HTP n U κ₀ t q (q * (2 * R₂)) (q * (3 * R₁)) A₁ A₂ H₁ H₂ m₁ m₂ K
    p hA₁ hA₂ hm₁.area_le hm₂.area_le hK ht0 hq (by positivity) (by positivity) D N hD hH χ hχ u w
    y y' su sw h h' hsu hsw hcu hcw (b₁.trans hR₂') (b₂.trans hR₂') (b₃.trans hR₁')
    (b₄.trans hR₁')
  obtain ⟨Θ, hΘ⟩ : ∃ Θ, Θ = 3 * c * q ^ (c + 2) := ⟨_, rfl⟩
  have c₁' := count_le hc hq hR₁
  have c₂' := count_le hc hq hR₂
  rw [← hΘ] at c₁' c₂'
  have hΘ0 : 0 ≤ Θ := by rw [hΘ]; positivity
  have hcq : 0 ≤ c * q ^ c := by positivity
  have c₃ : c * q ^ c * (q * (2 * R₂)) ≤ Θ * R₂ :=
    (mul_le_mul_of_nonneg_left (by nlinarith) hcq).trans c₂'.1
  have hq1 : ∀ {R : ℝ}, 0 ≤ R → R ≤ q * R := fun hR => le_mul_of_one_le_left hR hq
  have hcross : c * q ^ c * √(q * (2 * R₂) * (q * (3 * R₁))) ≤ √(Θ * R₂ * (Θ * R₁)) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc (c * q ^ c) ^ 2 * (q * (2 * R₂) * (q * (3 * R₁))) =
          c * q ^ c * (q * (2 * R₂)) * (c * q ^ c * (q * (3 * R₁))) := by ring
      _ ≤ _ := mul_le_mul c₃ c₁'.1 (by positivity) (by positivity)
  have hfinal := abs_change_le hId hd ht hA₁ hA₂ hm₁ hm₂
    (N := N) (B₀ := B₀) (fun z hz => hD z fun hc => hz (hDN hc)) h0₁ h0₂ hB₁ hB₂ hY p
    (u' := cutVolt χ su u y) (w' := cutVolt χ sw w y') (fun z hz => (hoff z hz).1)
    (fun z hz => (hoff z hz).2) (X := Θ * R₂) (Z := Θ * R₁)
    (((Finset.sum_le_sum_of_subset_of_nonneg hNN fun z _ _ => e₂ z).trans b₁).trans
      ((hq1 hR₂).trans c₂'.2))
    (b₂.trans ((hq1 hR₂).trans c₂'.2)) (r₁.trans c₃) (r₂.trans c₃) (r₃.trans c₁'.1)
    (b₄.trans ((hq1 hR₁).trans c₁'.2)) (b₅.trans ((hq1 hR₁).trans c₁'.2)) (hP₂.trans c₁'.2)
    (r₄.trans hcross)
  refine (sq_le_sq' (abs_le.1 hfinal).1 (abs_le.1 hfinal).2).trans (le_of_eq ?_)
  rw [mul_pow, Real.sq_sqrt (by positivity), hΘ]
  ring

end HDHC.EllChange
