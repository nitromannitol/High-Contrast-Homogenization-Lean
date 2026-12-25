module

public import HDHC.Statements.Exterior.ExitGain
public import HDHC.Proofs.Exterior.ExitGain.Cell
public import HDHC.Proofs.Exterior.ExitGain.Cutoff
public import HDHC.Proofs.Walk.PlateVoltage.Positions

/-!
# The gain for data of mean zero

The equation of `w` is tested with `χ w`, where `χ` is a smooth cutoff which is one on the cells of
`B₀`. The sum is split over the cells: on a cell of `B₀` it is the energy of the cell, and on every
cell it is bounded below by the gain on one cell.
-/

@[expose] public section

open MeasureTheory Matrix

namespace HDHC.ExtF

variable {n : ℕ}

/-- The energy and the product scale with the matrix. -/
private theorem energy_smul_cell (s : ℝ) (Λ : CellMap 4 n) (f : Terminal 4 n → ℝ) :
    energy (s • Λ) f = s * energy Λ f := by
  simp only [energy, pairing_eq_dotProduct, smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- The mass in the cells `T` where `χ = 1` is at most twice the mass weighted with `χ`. -/
private theorem mass_le_weighted {T B : Finset (Fin 4 → ℤ)} {F : Finset (Contact 4 n)}
    (hTB : T ⊆ B) (hB : ∀ z a, glue z a ∈ F → z ∈ B) {χ : Vec 4 → ℝ} (hχ : ∀ x, 0 ≤ χ x)
    (hF : ∀ x : Contact 4 n, χ x.point ≠ 0 → x ∈ F)
    (h1 : ∀ z ∈ T, ∀ a : Terminal 4 n, χ (glue z a).point = 1) {v : Contact 4 n → ℝ} (hv : ∀ x, 0 ≤ v x) :
    ∑ z ∈ T, ∑ a, v (glue z a) ≤ 2 * ∑ x ∈ F, χ x.point * v x := by
  have hsupp : ∀ x ∉ F, χ x.point * v x = 0 := fun x hx => by
    by_contra h
    exact hx (hF x (left_ne_zero_of_mul h))
  have htwo : ∀ x : Contact 4 n, glueSum (fun _ _ => (1 : ℝ)) x = 2 := fun x => by
    rw [W3.glueSum_eq]
    norm_num
  calc ∑ z ∈ T, ∑ a, v (glue z a)
      = ∑ z ∈ T, ∑ a, χ (glue z a).point * v (glue z a) :=
        Finset.sum_congr rfl fun z hz => Finset.sum_congr rfl fun a _ => by rw [h1 z hz a, one_mul]
    _ ≤ ∑ z ∈ B, ∑ a, χ (glue z a).point * v (glue z a) :=
        Finset.sum_le_sum_of_subset_of_nonneg hTB fun z _ _ =>
          Finset.sum_nonneg fun a _ => mul_nonneg (hχ _) (hv _)
    _ = ∑ x ∈ F, χ x.point * v x * glueSum (fun _ _ => (1 : ℝ)) x := by
        rw [W3.sum_mul_glueSum hsupp hB]
        simp only [mul_one]
    _ = 2 * ∑ x ∈ F, χ x.point * v x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by rw [htwo]; ring

/-- The lower bound on one cell for the cutoff of the array, with the matrix of the array. -/
private theorem array_cell_gain {γ c₀ R H : ℝ} {K : NNReal} (hc₀ : 0 ≤ c₀) (hR : 1 ≤ R)
    (hH : 1 ≤ H) {a : CoeffSpace 4} {Λ : CellMap 4 n} (hΛ0 : ∀ f : Terminal 4 n → ℝ, 0 ≤ energy Λ f)
    (hdesc : HasDescendantBound γ (√R) H (unitCell 0) a)
    (hΛ : IsCellRobinMap a.field 0 (√R • Λ)) {Mm : Matrix (InnerNode 4 1 n) (Terminal 4 n) ℝ}
    (hMm : IsInnerMean a.field Mm) {f : Terminal 4 n → ℝ} {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hmz : ∀ p : InnerNode 4 1 n, p.depth = k → (Mm *ᵥ f) p = 0)
    (hgain : ∀ (ρ H : ℝ), 1 ≤ ρ → 1 ≤ H → ∀ a : CoeffSpace 4,
      HasDescendantBound γ ρ H (unitCell 0) a → ∀ (n : ℕ) (Λ : CellMap 4 n),
      IsCellRobinMap a.field 0 Λ → ∀ Mm : Matrix (InnerNode 4 1 n) (Terminal 4 n) ℝ,
      IsInnerMean a.field Mm → ∀ (f : Terminal 4 n → ℝ) (k : ℕ), 1 ≤ k → k ≤ n →
      (∀ p : InnerNode 4 1 n, p.depth = k → (Mm *ᵥ f) p = 0) →
      ∀ χ : Vec 4 → ℝ, (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) → LipschitzWith (K : ℝ).toNNReal χ →
      LipschitzWith (K : ℝ).toNNReal (fderiv ℝ χ) →
        -(c₀ * (ρ * H) * mesh k ^ (1 - γ)) * energy Λ f ≤ ∑ x, χ x.point * f x * (Λ *ᵥ f) x)
    {χ : Vec 4 → ℝ} (hχ : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hlip : LipschitzWith K χ)
    (hlip' : LipschitzWith K (fderiv ℝ χ)) (t : Vec 4) :
    -(c₀ * (R * H) * mesh k ^ (1 - γ)) * energy Λ f ≤
      ∑ x, χ (t + x.point) * f x * (Λ *ᵥ f) x := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hs1 : 1 ≤ √R := Real.one_le_sqrt.2 hR
  have hs0 : 0 < √R := zero_lt_one.trans_le hs1
  have htr : LipschitzWith 1 fun y : Vec 4 => t + y := (isometry_add_left t).lipschitzWith
  have h1 : LipschitzWith (K : ℝ).toNNReal fun y => χ (t + y) := by
    rw [Real.toNNReal_coe]
    simpa only [mul_one, Function.comp_def] using hlip.comp htr
  have h2 : LipschitzWith (K : ℝ).toNNReal (fderiv ℝ fun y => χ (t + y)) := by
    have e : (fderiv ℝ fun y => χ (t + y)) = fun y => fderiv ℝ χ (t + y) :=
      funext fun y => fderiv_comp_add_left t
    rw [e, Real.toNNReal_coe]
    simpa only [mul_one, Function.comp_def] using hlip'.comp htr
  have h := hgain (√R) H hs1 hH a hdesc n _ hΛ Mm hMm f k hk hkn hmz (fun y => χ (t + y))
    (fun x => hχ _) h1 h2
  have hsum : ∑ x : Terminal 4 n, χ (t + x.point) * f x * ((√R • Λ) *ᵥ f) x =
      √R * ∑ x, χ (t + x.point) * f x * (Λ *ᵥ f) x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [smul_mulVec, Pi.smul_apply, smul_eq_mul]
    ring
  rw [energy_smul_cell, hsum] at h
  set X : ℝ := c₀ * H * mesh k ^ (1 - γ) * energy Λ f with hX
  have hX0 : 0 ≤ X := by
    have hm := mesh_pos k
    have := zero_le_one.trans hH
    have := hΛ0 f
    positivity
  have h' : √R * -(√R * X) ≤ √R * ∑ x, χ (t + x.point) * f x * (Λ *ᵥ f) x := by
    refine le_trans (le_of_eq ?_) h
    rw [hX]
    ring
  have h'' := le_of_mul_le_mul_left h' hs0
  have hsR : √R ≤ R := by
    have := Real.mul_self_sqrt hR0
    nlinarith only [this, hs1]
  refine le_trans ?_ h''
  have h3 := mul_le_mul_of_nonneg_right hsR hX0
  have e : -(c₀ * (R * H) * mesh k ^ (1 - γ)) * energy Λ f = -(R * X) := by
    rw [hX]
    ring
  rw [e]
  exact neg_le_neg h3

end HDHC.ExtF

namespace HDHC

open MeasureTheory Matrix

theorem ExitGain.proof : ExitGain.Stmt := by
  classical
  intro γ c₁ k₂ hγ0 hγ1 _
  obtain ⟨K, hcut⟩ := ExtF.exists_cellCutoff
  obtain ⟨c₀, hc₀, hgain⟩ := ExtF.cell_gain hγ0 hγ1 K.coe_nonneg
  refine ⟨max (2 * c₀) 1, 3, zero_le_one.trans (le_max_right _ _), ?_⟩
  intro n R κ₀ A H m hnet hmass B₀ B₁ hB₁ h01 α Mm hrob h μ hH hμ _ w hsol k hk hkn hmz
  set C : ℝ := max (2 * c₀) 1 with hC
  have hA : ∀ z, IsNetwork (A z) := fun z => (hnet.regular z).isNetwork
  have hm0 : ∀ x, 0 ≤ m x := fun x => by
    refine le_trans ?_ (hmass.area_le x)
    unfold contactArea mesh
    positivity
  have hE0 : ∀ z, 0 ≤ cellE A z w := fun z => (hA z).energy_nonneg _
  have hsub : B₀ ⊆ B₁ := fun z hz => h01 ⟨z, hz, fun i => by simp⟩
  have h0 : B₀.Finite := hB₁.subset hsub
  have hreg : ∀ (B : Set (Fin 4 → ℤ)) (hB : B.Finite), regionEnergy A m μ w B =
      ∑ z ∈ hB.toFinset, (cellE A z w + μ * ∑ a, m (glue z a) * w (glue z a) ^ 2) := by
    intro B hB
    have e := Finset.tsum_subtype' hB.toFinset
      fun z => cellE A z w + μ * ∑ a, m (glue z a) * w (glue z a) ^ 2
    rw [hB.coe_toFinset] at e
    exact e
  set T : Finset (Fin 4 → ℤ) := hB₁.toFinset with hT
  set T₀ : Finset (Fin 4 → ℤ) := h0.toFinset with hT₀
  have hTmem : ∀ z, z ∈ T ↔ z ∈ B₁ := fun z => hB₁.mem_toFinset
  have hT0mem : ∀ z, z ∈ T₀ ↔ z ∈ B₀ := fun z => h0.mem_toFinset
  have hT0T : T₀ ⊆ T := fun z hz => (hTmem z).2 (hsub ((hT0mem z).1 hz))
  rw [hreg B₀ h0, hreg B₁ hB₁, ← hT, ← hT₀]
  rcases B₁.eq_empty_or_nonempty with hempty | ⟨z₁, hz₁⟩
  · have e1 : T = ∅ := Finset.eq_empty_of_forall_notMem fun z hz => by
      simpa [hempty] using (hTmem z).1 hz
    have e0 : T₀ = ∅ := Finset.subset_empty.1 (e1 ▸ hT0T)
    simp [e0, e1]
  have hR : 1 ≤ R := hnet.one_le_U
  have hh : 1 ≤ h := (hnet.one_le_H z₁).trans (hH z₁ hz₁)
  have hRh : 1 ≤ R * h := one_le_mul_of_one_le_of_one_le hR hh
  obtain ⟨χ, hχ, -, hlip, hlip', hone, hsupp⟩ := hcut B₀ h0
  set r : ℝ := mesh k ^ (1 - γ) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg (mesh_pos k).le _
  have hone' : ∀ z ∈ B₀, ∀ a : Terminal 4 n, χ (glue z a).point = 1 := fun z hz a =>
    hone z hz _ (W3.abs_point_le z a)
  -- the contacts where the cutoff lives lie inside `B₁`
  have hin : ∀ x : Contact 4 n, χ x.point ≠ 0 → x ∈ innerContacts n B₁ := by
    intro x hx z a hza
    obtain ⟨z₀, hz₀, hd⟩ := hsupp _ hx
    refine h01 ⟨z₀, hz₀, fun i => ?_⟩
    have h1 := abs_le.1 (W3.abs_point_le z a i)
    have h2 := abs_lt.1 (hd i)
    rw [hza] at h1
    have h3 : ((|z i - z₀ i| : ℤ) : ℝ) < 3 := by
      rw [Int.cast_abs, Int.cast_sub, abs_lt]
      constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
    have h4 : |z i - z₀ i| < 3 := by exact_mod_cast h3
    push_cast
    omega
  set F : Finset (Contact 4 n) := T.biUnion fun z => Finset.univ.image (glue z) with hF
  set B : Finset (Fin 4 → ℤ) := T ∪ F.biUnion fun x => {x.1, W3.nextCell x} with hBdef
  have hTB : T ⊆ B := Finset.subset_union_left
  have hBF : ∀ z (a : Terminal 4 n), glue z a ∈ F → z ∈ B := fun z a hza => by
    refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, hza, ?_⟩)
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact ((W3.glue_eq_iff z a _).1 rfl).imp And.left And.left
  have hinF : ∀ x : Contact 4 n, χ x.point ≠ 0 → x ∈ F := fun x hx => by
    refine Finset.mem_biUnion.2 ⟨x.1, (hTmem _).2 (hin x hx _ _ (W3.glue_posTerm x)), ?_⟩
    exact Finset.mem_image.2 ⟨W3.posTerm x, Finset.mem_univ _, W3.glue_posTerm x⟩
  have hsuppw : ∀ x ∉ F, χ x.point * w x = 0 := fun x hx => by
    by_contra hne
    exact hx (hinF x (left_ne_zero_of_mul hne))
  set g : (Fin 4 → ℤ) → ℝ := fun z =>
    ∑ a, χ (glue z a).point * w (glue z a) * (A z *ᵥ cellVolt w z) a with hg
  have htest : ∑ z ∈ T, g z = -(μ * ∑ x ∈ F, χ x.point * (m x * w x ^ 2)) := by
    have h1 : ∑ z ∈ T, g z = ∑ z ∈ B, g z := by
      refine Finset.sum_subset hTB fun z _ hz => Finset.sum_eq_zero fun a _ => ?_
      have : χ (glue z a).point = 0 := by
        by_contra hne
        exact hz ((hTmem z).2 (hin _ hne z a rfl))
      rw [this, zero_mul, zero_mul]
    rw [h1, ← W3.sum_mul_glueSum hsuppw hBF, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← W3.op_globalNet hA w x]
    by_cases hx : χ x.point = 0
    · simp only [hx, zero_mul, mul_zero, neg_zero]
    · have e := hsol x (hin x hx)
      rw [eq_neg_of_add_eq_zero_left e]
      ring
  have hcell : ∀ z ∈ T,
      (if z ∈ T₀ then cellE A z w else 0) - c₀ * (R * h) * r * cellE A z w ≤ g z := by
    intro z hz
    have hzB := (hTmem z).1 hz
    split
    · rename_i hz0
      have e : g z = cellE A z w := by
        rw [cellE, energy, pairing_eq_dotProduct]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hone' z ((hT0mem z).1 hz0) a, one_mul]
        rfl
      rw [e]
      have : 0 ≤ c₀ * (R * h) * r * cellE A z w := by
        have := hE0 z
        have := zero_le_one.trans hRh
        positivity
      linarith only [this]
    · obtain ⟨hdesc, hΛ, hMm⟩ := hrob z hzB
      have h1 := ExtF.array_cell_gain hc₀ hR (hnet.one_le_H z) (hA z).energy_nonneg hdesc hΛ hMm
        hk hkn (hmz z hzB) hgain hχ hlip hlip' (intVec z)
      have e : ∑ x : Terminal 4 n, χ (intVec z + x.point) * cellVolt w z x *
          (A z *ᵥ cellVolt w z) x = g z :=
        Finset.sum_congr rfl fun a _ => by rw [glue_point]; rfl
      rw [e] at h1
      refine le_trans ?_ h1
      have h2 : c₀ * (R * H z) * r * cellE A z w ≤ c₀ * (R * h) * r * cellE A z w := by
        have := hE0 z
        have := zero_le_one.trans hR
        gcongr
        exact hH z hzB
      rw [zero_sub, neg_mul]
      exact neg_le_neg h2
  have hsum := Finset.sum_le_sum hcell
  rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.2 hT0T,
    ← Finset.mul_sum, htest] at hsum
  have hmassle : ∑ z ∈ T₀, ∑ a, m (glue z a) * w (glue z a) ^ 2 ≤
      2 * ∑ x ∈ F, χ x.point * (m x * w x ^ 2) :=
    ExtF.mass_le_weighted (v := fun x => m x * w x ^ 2) (hT0T.trans hTB) hBF (fun x => (hχ x).1)
      hinF (fun z hz a => hone' z ((hT0mem z).1 hz) a) fun x => mul_nonneg (hm0 x) (sq_nonneg _)
  -- the conclusion
  set E₁ : ℝ := ∑ z ∈ T, cellE A z w with hE₁
  set W : ℝ := ∑ x ∈ F, χ x.point * (m x * w x ^ 2) with hW
  have hE10 : 0 ≤ E₁ := Finset.sum_nonneg fun z _ => hE0 z
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun x _ =>
    mul_nonneg (hχ _).1 (mul_nonneg (hm0 x) (sq_nonneg _))
  have hE1le : E₁ ≤ ∑ z ∈ T, (cellE A z w + μ * ∑ a, m (glue z a) * w (glue z a) ^ 2) :=
    Finset.sum_le_sum fun z _ => le_add_of_nonneg_right
      (mul_nonneg hμ.le (Finset.sum_nonneg fun a _ => mul_nonneg (hm0 _) (sq_nonneg _)))
  have hC1 : 1 ≤ C := le_max_right _ _
  have hRhC : R * h ≤ (R * h) ^ C := by
    conv_lhs => rw [← Real.rpow_one (R * h)]
    exact Real.rpow_le_rpow_of_exponent_le hRh hC1
  have h3 : (3 : ℝ) ^ (-((k : ℝ) * (1 - γ))) = r := by
    rw [hr, mesh, Real.inv_rpow (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num)]
  have hlhs : ∑ z ∈ T₀, (cellE A z w + μ * ∑ a, m (glue z a) * w (glue z a) ^ 2) ≤
      2 * (c₀ * (R * h) * r * E₁) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left hmassle hμ.le
    have h2 : 0 ≤ ∑ z ∈ T₀, cellE A z w := Finset.sum_nonneg fun z _ => hE0 z
    linarith only [h1, h2, hsum]
  rw [h3]
  have hRhC0 : 0 ≤ (R * h) ^ C := Real.rpow_nonneg (zero_le_one.trans hRh) _
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  calc ∑ z ∈ T₀, (cellE A z w + μ * ∑ a, m (glue z a) * w (glue z a) ^ 2)
      ≤ (2 * c₀) * (R * h) * r * E₁ := hlhs.trans_eq (by ring)
    _ ≤ C * (R * h) ^ C * r * E₁ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul (le_max_left _ _) hRhC (zero_le_one.trans hRh) hC0) hr0) hE10
    _ ≤ C * (R * h) ^ C * r *
        ∑ z ∈ T, (cellE A z w + μ * ∑ a, m (glue z a) * w (glue z a) ^ 2) :=
        mul_le_mul_of_nonneg_left hE1le (mul_nonneg (mul_nonneg hC0 hRhC0) hr0)

end HDHC
