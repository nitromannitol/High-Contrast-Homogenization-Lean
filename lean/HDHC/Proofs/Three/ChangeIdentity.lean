module

public import HDHC.Statements.Three.ChangeIdentity
public import HDHC.Proofs.Walk.ObservationDifference
public import HDHC.Proofs.Walk.Closing

/-!
# `ChangeIdentity.Stmt`: the exact difference of a corrected test between two samples

The first adjoint equation is paired with `v - u₁`, the second affine equation with `w'`. All sums
converge absolutely, because `v` and `u₂` grow at most linearly and `w`, `w'` have all moments.
-/

public section

open Matrix

namespace HDHC.H3

variable {d n : ℕ}

/-- A function that differs from a function of linear growth at finitely many terminals. -/
theorem isLinGrowth_of_finite {u v : Contact d n → ℝ} (hu : Change.IsLinGrowth u)
    (h : {y | v y ≠ u y}.Finite) : Change.IsLinGrowth v := by
  classical
  have h2 : ∀ x, |v x - u x| ≤ ∑ y ∈ h.toFinset, |v y - u y| := fun x => by
    by_cases hx : x ∈ h.toFinset
    · exact Finset.single_le_sum (f := fun y => |v y - u y|) (fun _ _ => abs_nonneg _) hx
    · have : v x = u x := by_contra fun hc => hx (h.mem_toFinset.2 hc)
      rw [this, sub_self, abs_zero]
      exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have e : v = fun x => u x + (v x - u x) := funext fun x => by ring
  rw [e]
  exact hu.add (.of_bounded h2)

/-- The massive equation paired with a function `w` with all moments. -/
theorem tsum_pairing_of_massive {A : (Fin d → ℤ) → CellMap d n} (hA : ∀ z, IsNetwork (A z))
    {κ₀ μ : ℝ} (hr : ∀ z a, A z a a ≤ κ₀ * contactArea d n) {m u f w : Contact d n → ℝ}
    (hm : ∀ x, contactArea d n ≤ m x)
    (he : ∀ x, glueSum (fun z => A z *ᵥ cellVolt u z) x + μ * m x * u x = μ * m x * f x)
    (hw : Change.IsRapid m w) (hu : Change.IsLinGrowth u) (hf : Change.IsLinGrowth f) :
    ∑' z, (A z *ᵥ cellVolt u z) ⬝ᵥ cellVolt w z =
      μ * ∑' x, m x * f x * w x - μ * ∑' x, m x * u x * w x := by
  have hm0 : ∀ x, 0 ≤ m x := fun x => (contactArea_pos d n).le.trans (hm x)
  obtain ⟨-, -, e⟩ := Change.tsum_mul_glueSum (fun z => A z *ᵥ cellVolt u z) w
    (Change.summable_cellMap hA hr hm hw hu).1
  rw [← e, ← tsum_mul_left, ← tsum_mul_left,
    ← ((hw.summable_mul hm0 hf).mul_left μ).tsum_sub ((hw.summable_mul hm0 hu).mul_left μ)]
  exact tsum_congr fun x => by rw [eq_sub_of_add_eq (he x)]; ring

/-- The sum over the terminals of a function that vanishes off the terminals of the cells of `B`. -/
theorem hasSum_faceSum_of_zero_off (B : Finset (Fin d → ℤ)) {g : Contact d n → ℝ}
    (h : ∀ z ∉ B, ∀ s, g (z, s) = 0) : HasSum g (∑ z ∈ B, faceSum z g) := by
  have e : ∑ z ∈ B, faceSum z g = ∑ x ∈ B ×ˢ (Finset.univ : Finset (FacePlace d n)), g x :=
    (Finset.sum_product' B Finset.univ fun z s => g (z, s)).symm
  rw [e]
  refine hasSum_sum_of_ne_finset_zero fun x hx => h x.1 (fun hz => hx ?_) x.2
  exact Finset.mem_product.2 ⟨hz, Finset.mem_univ _⟩

end HDHC.H3

namespace HDHC

open H3 Change in
/-- AC17f: the exact difference of a corrected test between two samples. -/
theorem ChangeIdentity.proof : ChangeIdentity.Stmt := by
  intro d n k U κ₀ c₁ t A₁ A₂ H₁ H₂ m₁ m₂ hd ht f₁ f₂ s₁ s₂ O B hO p l₁ l₂ k₁ k₂ g₁ g₂ v w' hB
    f u₁ u₂ T₁ T₂ w hfin
  set F : (Fin d → ℤ) → Terminal d n → ℝ := fun z => (A₁ z)ᵀ *ᵥ l₁ z + (√U)⁻¹ • k₁ z with hF
  set g : Contact d n → ℝ := fun y => glueSum F y + m₁ y * g₁ y with hg
  have hF0 : ∀ z ∉ B, F z = 0 := fun z hz => by
    obtain ⟨h1, -, h3, -, -⟩ := hB z hz
    rw [hF]
    simp only [h1, h3, mulVec_zero, smul_zero, add_zero]
  have hg0 : ∀ z ∉ B, ∀ s, g₁ (z, s) = 0 := fun z hz s => ((hB z hz).2.2.2.2 s).1
  have hgfin : g.support.Finite := by
    have h1 : (glueSum F).support.Finite :=
      support_glueSum_finite B.finite_toSet fun z hz => hF0 z (by simpa using hz)
    have h2 : (fun y => m₁ y * g₁ y).support.Finite := by
      refine (B ×ˢ (Finset.univ : Finset (FacePlace d n))).finite_toSet.subset fun x hx => ?_
      refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩)
      refine by_contra fun h => hx ?_
      change m₁ x * g₁ (x.1, x.2) = 0
      rw [hg0 _ h, mul_zero]
    exact (h1.union h2).subset (Function.support_add _ _)
  have hA₁ : ∀ z, IsNetwork (A₁ z) := fun z => (f₁.regular z).isNetwork
  have hA₂ : ∀ z, IsNetwork (A₂ z) := fun z => (f₂.regular z).isNetwork
  obtain ⟨hw, hwe⟩ :
      IsRapid m₁ w ∧
        ∀ x, glueSum (fun z => (A₁ z)ᵀ *ᵥ cellVolt w z) x + t⁻¹ * m₁ x * w x = g x :=
    adjoint_facts GlobalNetwork.proof AdjointSolution.proof AdjointObservation.proof hd ht f₁ s₁
      hgfin
  obtain ⟨cR, hR⟩ := affine_facts (d := d) GlobalNetwork.proof AffineResolvent.proof hd
  obtain ⟨he₁, hφ₁⟩ := hR n k U κ₀ c₁ t A₁ H₁ m₁ f₁ s₁ ht p
  obtain ⟨he₂, hφ₂⟩ := hR n k U κ₀ c₁ t A₂ H₂ m₂ f₂ s₂ ht p
  have glf : IsLinGrowth f := isLinGrowth_linear p
  have glu : ∀ (A : (Fin d → ℤ) → CellMap d n) (m : Contact d n → ℝ) (b : ℝ),
      (∀ x, |affineCorr κ₀ t A m p x| ≤ b) → IsLinGrowth (affineVolt κ₀ t A m p) := by
    intro A m b h
    have e : affineVolt κ₀ t A m p = fun x => f x + affineCorr κ₀ t A m p x := by
      funext x
      simp only [f, affineCorr]
      ring
    rw [e]
    exact glf.add (.of_bounded h)
  have glu₁ : IsLinGrowth u₁ := glu A₁ m₁ _ hφ₁
  have glu₂ : IsLinGrowth u₂ := glu A₂ m₂ _ hφ₂
  have glv : IsLinGrowth v := isLinGrowth_of_finite glu₂ (hfin.subset fun y hy => Or.inl hy)
  have p₁ : ∀ x, 0 ≤ m₁ x := fun x => (contactArea_pos d n).le.trans (s₁.area_le x)
  have p₂ : ∀ x, 0 ≤ m₂ x := fun x => (contactArea_pos d n).le.trans (s₂.area_le x)
  have hw' : IsRapid m₂ w' := by
    intro q
    refine (summable_congr_cofinite ?_).1 (hw q)
    refine Filter.eventually_cofinite.2 ?_
    refine (((O ×ˢ (Finset.univ : Finset (FacePlace d n))).finite_toSet).union hfin).subset
      fun x hx => ?_
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.1 h
    have hxO : x.1 ∉ O := fun h' =>
      h1 (Finset.mem_coe.2 (Finset.mem_product.2 ⟨h', Finset.mem_univ _⟩))
    have e1 : m₁ x = m₂ x := (hO x.1 (by simpa using hxO)).2 x.2
    have e2 : w' x = w x := by
      by_contra hc
      exact h2 (Or.inr hc)
    refine hx ?_
    change m₁ x * rho x.1 ^ q * |w x| = m₂ x * rho x.1 ^ q * |w' x|
    rw [e1, e2]
  -- the pairings over the cells
  obtain ⟨-, sa, ea⟩ := tsum_mul_glueSum (fun z => (A₁ z)ᵀ *ᵥ cellVolt w z)
    (fun x => v x - u₁ x) (summable_cellMap hA₁ f₁.rate_le s₁.area_le hw (glv.sub glu₁)).2
  obtain ⟨sv, -, -⟩ := tsum_mul_glueSum (fun z => A₁ z *ᵥ cellVolt v z) w
    (summable_cellMap hA₁ f₁.rate_le s₁.area_le hw glv).1
  obtain ⟨su, -, -⟩ := tsum_mul_glueSum (fun z => A₁ z *ᵥ cellVolt u₁ z) w
    (summable_cellMap hA₁ f₁.rate_le s₁.area_le hw glu₁).1
  obtain ⟨s2, -, -⟩ := tsum_mul_glueSum (fun z => A₂ z *ᵥ cellVolt u₂ z) w'
    (summable_cellMap hA₂ f₂.rate_le s₂.area_le hw' glu₂).1
  have E1 := tsum_pairing_of_massive hA₁ f₁.rate_le s₁.area_le he₁ hw glu₁ glf
  have E2 := tsum_pairing_of_massive hA₂ f₂.rate_le s₂.area_le he₂ hw' glu₂ glf
  have eA : ∑' z, ((A₁ z)ᵀ *ᵥ cellVolt w z) ⬝ᵥ cellVolt (fun x => v x - u₁ x) z =
      ∑' z, (A₁ z *ᵥ cellVolt v z) ⬝ᵥ cellVolt w z -
        ∑' z, (A₁ z *ᵥ cellVolt u₁ z) ⬝ᵥ cellVolt w z := by
    rw [← sv.tsum_sub su]
    refine tsum_congr fun z => ?_
    have e : cellVolt (fun x => v x - u₁ x) z = cellVolt v z - cellVolt u₁ z := rfl
    rw [e, mulVec_transpose, ← dotProduct_mulVec, mulVec_sub, dotProduct_sub,
      dotProduct_comm (cellVolt w z), dotProduct_comm (cellVolt w z)]
  have s1v := hw.summable_mul p₁ glv
  have s1u := hw.summable_mul p₁ glu₁
  have s1f := hw.summable_mul p₁ glf
  have s2u := hw'.summable_mul p₂ glu₂
  have s2f := hw'.summable_mul p₂ glf
  have eg : ∑' x, g x * (v x - u₁ x) =
      ∑' x, (v x - u₁ x) * glueSum (fun z => (A₁ z)ᵀ *ᵥ cellVolt w z) x +
        (t⁻¹ * ∑' x, m₁ x * v x * w x - t⁻¹ * ∑' x, m₁ x * u₁ x * w x) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← (s1v.mul_left t⁻¹).tsum_sub (s1u.mul_left t⁻¹),
      ← sa.tsum_add ((s1v.mul_left t⁻¹).sub (s1u.mul_left t⁻¹))]
    exact tsum_congr fun x => by rw [← hwe x]; ring
  have eM : ∑' y, (m₁ y * (v y - f y) * w y - m₂ y * (u₂ y - f y) * w' y) =
      (∑' x, m₁ x * v x * w x - ∑' x, m₁ x * f x * w x) -
        (∑' x, m₂ x * u₂ x * w' x - ∑' x, m₂ x * f x * w' x) := by
    rw [← s1v.tsum_sub s1f, ← s2u.tsum_sub s2f, ← (s1v.sub s1f).tsum_sub (s2u.sub s2f)]
    exact tsum_congr fun x => by ring
  have key : ∑' x, g x * (v x - u₁ x) =
      ∑' z, ((A₁ z *ᵥ cellVolt v z) ⬝ᵥ cellVolt w z -
          (A₂ z *ᵥ cellVolt u₂ z) ⬝ᵥ cellVolt w' z) +
        t⁻¹ * ∑' y, (m₁ y * (v y - f y) * w y - m₂ y * (u₂ y - f y) * w' y) := by
    rw [eg, ea, eA, E1, sv.tsum_sub s2, E2, eM]
    ring
  -- the same pairing over the cells of `B`
  have hsum : HasSum (fun x => g x * (v x - u₁ x))
      (∑ z ∈ B, F z ⬝ᵥ cellVolt (fun x => v x - u₁ x) z +
        ∑ z ∈ B, faceSum z fun x => m₁ x * g₁ x * (v x - u₁ x)) := by
    have h1 := AdjointObservation.hasSum_glueSum_mul (s := B) hF0 fun x => v x - u₁ x
    have h2 := hasSum_faceSum_of_zero_off B (g := fun x => m₁ x * g₁ x * (v x - u₁ x))
      fun z hz s => by rw [hg0 z hz s, mul_zero, zero_mul]
    exact (h1.add h2).congr_fun fun x => by simp only [hg]; ring
  rw [add_assoc, ← key, hsum.tsum_eq, ← sub_eq_zero]
  have hz : ∀ z, T₂ z u₂ + (faceSum z fun y => m₂ y * g₂ y * (u₂ y - f y)) -
      (T₁ z u₁ + faceSum z fun y => m₁ y * g₁ y * (u₁ y - f y)) =
      (T₂ z u₂ - T₁ z v + (faceSum z fun y => m₂ y * g₂ y * (u₂ y - f y)) -
          faceSum z fun y => m₁ y * g₁ y * (v y - f y)) +
        (F z ⬝ᵥ cellVolt (fun x => v x - u₁ x) z +
          faceSum z fun x => m₁ x * g₁ x * (v x - u₁ x)) := by
    intro z
    have h1 : F z ⬝ᵥ cellVolt (fun x => v x - u₁ x) z = T₁ z v - T₁ z u₁ := by
      have e : cellVolt (fun x => v x - u₁ x) z = cellVolt v z - cellVolt u₁ z := rfl
      have h : ∀ q : Terminal d n → ℝ, F z ⬝ᵥ q =
          (A₁ z *ᵥ q) ⬝ᵥ l₁ z + (√U)⁻¹ * (k₁ z ⬝ᵥ q) := fun q => by
        rw [hF]
        simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
        rw [mulVec_transpose, ← dotProduct_mulVec, dotProduct_comm (l₁ z)]
      rw [e, dotProduct_sub, h, h]
    have h2 : (faceSum z fun x => m₁ x * g₁ x * (v x - u₁ x)) =
        (faceSum z fun y => m₁ y * g₁ y * (v y - f y)) -
          faceSum z fun y => m₁ y * g₁ y * (u₁ y - f y) := by
      simp only [faceSum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [h1, h2]
    ring
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun z _ => hz z, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  ring

end HDHC
