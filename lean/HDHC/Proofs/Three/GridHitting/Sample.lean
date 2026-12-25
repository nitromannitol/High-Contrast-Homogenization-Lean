module

public import HDHC.Proofs.Three.GridHitting.Region
public import HDHC.Proofs.Three.GridHitting.Price
public import HDHC.Proofs.Three.GridHitting.Duality
public import HDHC.Proofs.Walk.EnvironmentTranspose.Field

/-!
# The hitting bound of one sample

Helpers for `GridHitting.Stmt`: for one sample with a network field and a family of corrections of
the load `(∇g, K ∇g)`, the hitting sum is bounded by the mass of the cells of the region, the price
of the corrected load, and the weights of the cells.
-/

public section

open MeasureTheory Matrix Set
open scoped ContDiff ENNReal

namespace HDHC.GridHit

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {V : CellEnv d S} {G F : Level d n S}
  {c κ r : ℝ}

/-- The cells with a terminal in a cell of `cnt`. -/
@[expose] noncomputable def cnt' (C : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) :=
  C ∪ Finset.univ.biUnion fun i => C.image (· + Pi.single i 1)

theorem card_cnt'_le (C : Finset (Fin d → ℤ)) : (cnt' C).card ≤ (d + 1) * C.card := by
  refine (Finset.card_union_le _ _).trans ?_
  have h : (Finset.univ.biUnion fun i : Fin d => C.image (· + Pi.single i 1)).card ≤
      d * C.card := by
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_sum (g := fun _ => C.card) fun i _ => Finset.card_image_le).trans_eq ?_
    simp
  rw [add_mul, one_mul, add_comm (d * C.card)]
  exact Nat.add_le_add_left h _

/-- The hitting bound of one sample, both orientations. -/
theorem sample_bound (hd : 1 ≤ d) (c₁ : ℝ) : ∃ cu E₀ C₂ : ℝ, 1 ≤ cu ∧ 0 ≤ E₀ ∧ 0 ≤ C₂ ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] (V : CellEnv d S) (G F : Level d n S) (c κ r : ℝ)
      (x : Sample d S) (m : Contact d n → ℝ) (κ₀ t : ℝ) (side : Bool),
    IsLevel V c G → 1 ≤ κ → 0 < r → √G.U ≤ r → 0 < t →
    (∀ u : Vec d, vecNormSq (G.A⁻¹ *ᵥ u) ≤ κ * vecNormSq u) →
    (∀ a : Vec d, vecNormSq (G.Km *ᵥ a) ≤ κ * vecNormSq (G.A *ᵥ a)) →
    (∀ a : Vec d, vecNormSq (G.A *ᵥ a) ≤ κ * G.U * vecNormSq a) →
    IsNetworkField F.U c₁ κ₀ (F.field x) (fun z => V.weight (x z)) →
    (∀ y, contactArea d n ≤ m y) →
    ∀ (a : Fin d → ℤ) (l ρ : ℕ), 1 ≤ l → 16 * κ * d * ((ρ + 2) * l : ℝ) ^ 2 ≤ r ^ 2 →
    ∀ (R Γ : ℝ), 0 ≤ R → 0 ≤ Γ → 4 * R * (Γ + 2) ≤ r →
    ∀ (volt : (Fin d → ℤ) → Contact d n → ℝ)
      (cur : (Fin d → ℤ) → (Fin d → ℤ) → Terminal d n → ℝ) (TP : Finset (Fin d → ℤ)),
    (∀ k ∉ TP, Disjoint (patch (R • G.A) k)
      (tsupport (loadB (r⁻¹ • G.A⁻¹) G.Km (intVec a)))) →
    (∀ k, IsCorrection (patchCells (R • G.A) Γ k) (volt k) (cur k)) →
    (∀ k, Disjoint (patch (R • G.A) k) (tsupport (loadB (r⁻¹ • G.A⁻¹) G.Km (intVec a))) →
      volt k = 0 ∧ cur k = 0) →
    ∑' y, ENNReal.ofReal (m y) *
        (fieldWalk κ₀ (fun z => if side then (F.field x z)ᵀ else F.field x z) m t).prob y
          {p | ∃ q ∈ WalkPath.positions y p,
            q.1 ∈ latticeNbhd ρ (Set.Icc a fun i => a i + l - 1)} ≤
      ENNReal.ofReal (∑ z ∈ cnt G.A r (intVec a), faceSum z m) +
        ENNReal.ofReal (8 * t) * ∑ z ∈ cnt' (cnt G.A r (intVec a)),
          loadPrice F x (loadB (r⁻¹ • G.A⁻¹) G.Km (intVec a)) (fun w => ∑' k, volt k w)
            (fun z a => ∑' k, cur k z a) z +
        ENNReal.ofReal (8 * t * cu * ((C₂ * κ ^ 2 / r ^ 2) ^ 2 +
            2 * d * (E₀ * κ ^ 4 / r ^ 2) ^ 2)) *
          ∑ z ∈ cnt' (cnt G.A r (intVec a)), ENNReal.ofReal (V.weight (x z) ^ cu) := by
  obtain ⟨cu, hcu1, hprice⟩ := price_trial d hd c₁
  obtain ⟨C₂, E₀, hC2, hE0, htrial⟩ := exists_trial_bounds d
  refine ⟨cu, E₀, C₂, hcu1, hE0, hC2, fun n S _ V G F c κ r x m κ₀ t side hG hκ hr hUr ht hinv
    hKm hup hA hm a l ρ hl hbig R Γ hR hΓ hRr volt cur TP hTP hcorr hzero => ?_⟩
  have hκ0 : 0 ≤ κ := le_trans zero_le_one hκ
  set x₀ : Vec d := intVec a
  set M : Mat d := r⁻¹ • G.A⁻¹ with hM
  have hMs : Mᵀ = M := transpose_inv_smul_A hG r
  set b := loadB M G.Km x₀ with hb
  set C := cnt G.A r x₀ with hC
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hρ2 : (2 : ℝ) ≤ (ρ + 2) * l := by
    have : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _
    nlinarith
  have hsmall : 16 * κ * d ≤ r ^ 2 := by
    refine le_trans ?_ hbig
    have h1 : (1 : ℝ) ≤ ((ρ + 2) * l) ^ 2 := one_le_pow₀ (le_trans (by norm_num) hρ2)
    exact le_mul_of_one_le_right (by positivity) h1
  set y : Contact d n → ℝ := fun w => ∑' k, volt k w with hy
  set h' : (Fin d → ℤ) → Terminal d n → ℝ := fun z a => ∑' k, cur k z a with hh'
  -- only the patches in `TP` contribute
  have hy' : ∀ w, y w = ∑ k ∈ TP, volt k w := fun w =>
    tsum_eq_sum fun k hk => by rw [(hzero k (hTP k hk)).1, Pi.zero_apply]
  have hcur' : ∀ z a, h' z a = ∑ k ∈ TP, cur k z a := fun z a =>
    tsum_eq_sum fun k hk => by rw [(hzero k (hTP k hk)).2, Pi.zero_apply, Pi.zero_apply]
  -- a cell with a correction is in `C` and has `|w| > 1`
  have hcell : ∀ z, (z ∉ C ∨ ∃ q ∈ closedCell d, ν (wc G.A r x₀ (intVec z + q)) ≤ 1) →
      ∀ k, cellVolt (volt k) z = 0 := by
    intro z hz k
    by_cases hdis : Disjoint (patch (R • G.A) k) (tsupport b)
    · rw [(hzero k hdis).1]
      rfl
    refine (hcorr k).volt_eq_zero z fun hmem => ?_
    have hk : ¬ Disjoint (patch (R • G.A) k) (annulus M x₀) := fun h =>
      hdis (h.mono_right (tsupport_loadB_subset M G.Km hMs x₀))
    obtain ⟨h1, h2⟩ := patch_cells hinv hG hκ0 hr hsmall x₀ hR hΓ hRr hk hmem
    rcases hz with hz | ⟨q, hq, hz⟩
    · exact hz h1
    · exact (h2 q hq).not_ge hz
  have hy0 : ∀ w : Contact d n, (w.1 ∉ C ∨ ν (wc G.A r x₀ w.point) ≤ 1) → y w = 0 := by
    intro w hw
    have h1 : ∀ k, volt k w = 0 := by
      intro k
      have h2 := congrFun (hcell w.1 (hw.imp_right fun h => ⟨(W3.posTerm w).point,
        fun i => AdjointObservation.abs_point_le _ i, by
          rwa [← glue_point, W3.glue_posTerm]⟩) k) (W3.posTerm w)
      rwa [cellVolt, W3.glue_posTerm] at h2
    rw [hy']
    exact Finset.sum_eq_zero fun k _ => h1 k
  -- the current field
  have hh0 : IsCurrentField h' := by
    constructor
    · intro z
      unfold IsZeroTotal
      simp only [hcur']
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun k _ => (hcorr k).isCurrentField.1 z
    · intro w
      rw [W3.glueSum_eq]
      simp only [hcur']
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [← W3.glueSum_eq]
      exact (hcorr k).isCurrentField.2 w
  set φ : (Fin d → ℤ) → ℝ := fun w => gAt M x₀ (intVec w) with hφ
  set k : (Fin d → ℤ) → Terminal d n → ℝ := fun z a => curr0 G.Km φ z a + h' z a with hk
  have hK : G.Kmᵀ = -G.Km := hG.isMeanMatrix.skew
  have hk0 : ∀ z, IsZeroTotal (k z) := by
    intro z
    have h1 := isZeroTotal_curr0 (n := n) G.Km hK φ z
    have h2 := hh0.1 z
    simp only [IsZeroTotal, hk, Finset.sum_add_distrib] at h1 h2 ⊢
    rw [h1, h2, add_zero]
  have hkf : IsCurrentField k := by
    refine ⟨hk0, fun w => ?_⟩
    have h1 := glueSum_curr0 (n := n) G.Km φ w
    have h2 := hh0.2 w
    rw [W3.glueSum_eq] at h1 h2 ⊢
    simp only [hk]
    linear_combination h1 + h2
  set σ : ℝ := if side then -1 else 1 with hσ
  have hσk : IsCurrentField fun z a => σ * k z a := by
    constructor
    · intro z
      unfold IsZeroTotal
      rw [← Finset.mul_sum, hkf.1 z, mul_zero]
    · intro w
      have h := hkf.2 w
      rw [W3.glueSum_eq] at h ⊢
      rw [← mul_add, h, mul_zero]
  set B : (Fin d → ℤ) → CellMap d n :=
    fun z => if side then (F.field x z)ᵀ else F.field x z with hB
  have hBF : IsNetworkField F.U c₁ κ₀ B (fun z => V.weight (x z)) := by
    rw [hB]
    cases side
    · simpa using hA
    · simpa using hA.transpose
  set Vt : Contact d n → ℝ := fun w => gAt M x₀ w.point + y w with hVt
  set D : Set (Contact d n) :=
    {w | w.1 ∈ latticeNbhd ρ (Set.Icc a fun i => a i + l - 1)} with hD
  set D₀ : Set (Contact d n) := {w | w.1 ∈ C} with hD₀
  -- the points of the box
  have hbox : ∀ w ∈ D, ν (wc G.A r x₀ w.point) ≤ 1 := by
    intro w hw
    obtain ⟨z', hz', hzz⟩ := hw
    have hco : ∀ i, |(w.point - x₀) i| ≤ (ρ + 2) * l := by
      intro i
      have h1 : w.point = intVec w.1 + (W3.posTerm w).point := by
        rw [← glue_point, W3.glue_posTerm]
      have h2 := abs_le.1 (AdjointObservation.abs_point_le (W3.posTerm w) i)
      have h3 := abs_le.1 (hzz i)
      have h4 : a i ≤ z' i := hz'.1 i
      have h5 : z' i ≤ a i + l - 1 := hz'.2 i
      have h6 : -(ρ : ℤ) ≤ w.1 i - a i := by omega
      have h7 : w.1 i - a i ≤ ρ + l - 1 := by omega
      have h8 : -(ρ : ℝ) ≤ (w.1 i : ℝ) - a i := by exact_mod_cast h6
      have h9 : (w.1 i : ℝ) - a i ≤ ρ + l - 1 := by exact_mod_cast h7
      have h10 : (ρ : ℝ) + l + 1 ≤ (ρ + 2) * l := by
        have : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _
        nlinarith
      rw [h1]
      simp only [x₀, Pi.sub_apply, Pi.add_apply, intVec]
      rw [abs_le]
      constructor <;> linarith [h2.1, h2.2]
    refine ν_le zero_le_one ((vecNormSq_M_le hinv _).trans ?_)
    have h1 := vecNormSq_le_of_abs hco
    rw [one_pow, inv_mul_le_iff₀ (by positivity), mul_one]
    refine (mul_le_mul_of_nonneg_left h1 hκ0).trans (le_trans ?_ hbig)
    have h0 : 0 ≤ κ * (d * ((ρ + 2) * l : ℝ) ^ 2) := by positivity
    linarith
  have hDD : D ⊆ D₀ := by
    intro w hw
    by_contra h
    have h1 := five_le_of_notMem hG hr x₀ w h
    exact absurd (h1.trans (hbox w hw)) (by norm_num)
  have hD₀fin : D₀.Finite := by
    refine ((C ×ˢ (Finset.univ : Finset (FacePlace d n))).finite_toSet).subset fun w hw => ?_
    exact Finset.mem_product.2 ⟨hw, Finset.mem_univ _⟩
  have hVD : ∀ w ∈ D, Vt w = 1 := by
    intro w hw
    have h1 := hbox w hw
    have h2 : gAt M x₀ w.point = 1 := by
      refine cut_eq_one ?_
      change vecNormSq (wc G.A r x₀ w.point) ≤ 4
      rw [← ν_sq]
      exact (pow_le_pow_left₀ (ν_nonneg _) h1 2).trans (by norm_num)
    simp only [hVt, h2, hy0 w (Or.inr h1), add_zero]
  have hVD₀ : ∀ w ∉ D₀, Vt w = 0 := by
    intro w hw
    have h1 := five_le_of_notMem hG hr x₀ w hw
    have h2 : gAt M x₀ w.point = 0 := by
      refine cut_eq_zero ?_
      change 9 ≤ vecNormSq (wc G.A r x₀ w.point)
      rw [← ν_sq]
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h1 2)
    simp only [hVt, h2, hy0 w (Or.inl hw), add_zero]
  have hT : ∀ z, ∀ q : Terminal d n, glue z q ∈ D₀ → z ∈ cnt' C := by
    intro z q hq
    rcases (W3.glue_eq_iff z q (glue z q)).1 rfl with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Finset.mem_union_left _ (h1 ▸ hq)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨(glue z q).2.1, Finset.mem_univ _, Finset.mem_image.2 ⟨(glue z q).1, hq, ?_⟩⟩)
      exact h1.symm
  have hbound := sum_prob_le hd hA.one_le_U (κ₀ := κ₀) ht hBF hm hDD hD₀fin hVD hVD₀ hσk
    (cnt' C) hT
  refine hbound.trans ?_
  rw [add_assoc]
  refine add_le_add (le_of_eq ?_) ?_
  · have h1 : hD₀fin.toFinset = C ×ˢ (Finset.univ : Finset (FacePlace d n)) := by
      ext w
      rw [Set.Finite.mem_toFinset]
      exact ⟨fun h => Finset.mem_product.2 ⟨h, Finset.mem_univ _⟩,
        fun h => (Finset.mem_product.1 h).1⟩
    rw [h1]
    congr 1
    exact Finset.sum_product _ _ _
  -- the price
  set Ql : (Fin d → ℤ) → ℝ := fun z => unitPrice F.U (F.field x z)
    (cellFlatVolt (b (intVec z)).1 + cellVolt y z) (flatCurrent (b (intVec z)).2 + h' z) with hQl
  set e : ℝ := (C₂ * κ ^ 2 / r ^ 2) ^ 2 + 2 * d * (E₀ * κ ^ 4 / r ^ 2) ^ 2 with he
  have he0 : 0 ≤ e := by positivity
  have hQ0 : ∀ z, 0 ≤ Ql z := by
    intro z
    have hreg := hA.regular z
    refine PriceN2.price_nonneg hreg.isNetwork hreg.isIrreducible _ ?_
    have h1 := isZeroTotal_flatCurrent (n := n) (b (intVec z)).2
    have h2 := hh0.1 z
    simp only [IsZeroTotal, Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← Finset.mul_sum,
      Finset.sum_add_distrib] at h1 h2 ⊢
    rw [h1, h2, add_zero, mul_zero]
  have hW0 : ∀ z, 0 ≤ V.weight (x z) ^ cu := fun z =>
    Real.rpow_nonneg (zero_le_one.trans (hA.one_le_H z)) _
  obtain ⟨h2, hE1, hE2⟩ := htrial n S V G c κ r x₀ hG hκ hr hUr hinv hKm hup
  have hcellbound : ∀ z, unitPrice F.U (B z) (cellVolt Vt z) (fun a => σ * k z a) ≤
      2 * Ql z + 2 * (cu * V.weight (x z) ^ cu * e) := by
    intro z
    have h3 : unitPrice F.U (B z) (cellVolt Vt z) (fun a => σ * k z a) =
        unitPrice F.U (F.field x z) (cellVolt Vt z) (k z) := by
      cases side
      · simp [hB, hσ]
      · have e1 : (fun a => σ * k z a) = -k z := by
          funext a
          simp [hσ]
        have e2 : B z = (F.field x z)ᵀ := by simp [hB]
        rw [e1, e2, unitPrice, unitPrice, PriceN2.price_transpose, smul_neg, neg_neg]
    have h4 : cellVolt Vt z = fun q => gAt M x₀ (intVec z + q.point) + cellVolt y z q := by
      funext q
      simp only [cellVolt, hVt, glue_point]
    have h5 : k z = curr0 G.Km φ z + h' z := rfl
    rw [h3, h4, h5]
    exact hprice n F.U (V.weight (x z)) hA.one_le_U (hA.one_le_H z) (F.field x z)
      (hA.regular z) (gAt M x₀) (contDiff_gAt M x₀) _ _ (by positivity) h2 G.Km hK z
      (hE1 z) (hE2 z) (cellVolt y z) (h' z) (hh0.1 z)
  have hsum : ∑ z ∈ cnt' C, unitPrice F.U (B z) (cellVolt Vt z) (fun a => σ * k z a) ≤
      2 * ∑ z ∈ cnt' C, Ql z + 2 * cu * e * ∑ z ∈ cnt' C, V.weight (x z) ^ cu := by
    refine (Finset.sum_le_sum fun z _ => hcellbound z).trans_eq ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  have hQs : 0 ≤ ∑ z ∈ cnt' C, Ql z := Finset.sum_nonneg fun z _ => hQ0 z
  have hWs : 0 ≤ ∑ z ∈ cnt' C, V.weight (x z) ^ cu := Finset.sum_nonneg fun z _ => hW0 z
  have hcu0 : 0 ≤ cu := zero_le_one.trans hcu1
  have h8 : (0 : ℝ) ≤ 8 * t := by linarith
  have e1 : ∑ z ∈ cnt' C, loadPrice F x b y h' z = ENNReal.ofReal (∑ z ∈ cnt' C, Ql z) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun z _ => hQ0 z]
    rfl
  have e2 : ∑ z ∈ cnt' C, ENNReal.ofReal (V.weight (x z) ^ cu) =
      ENNReal.ofReal (∑ z ∈ cnt' C, V.weight (x z) ^ cu) :=
    (ENNReal.ofReal_sum_of_nonneg fun z _ => hW0 z).symm
  rw [e1, e2, ← ENNReal.ofReal_mul h8, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (mul_nonneg h8 hQs) (mul_nonneg (by positivity) hWs)]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (mul_le_mul_of_nonneg_left hsum (by linarith : (0 : ℝ) ≤ 4 * t)).trans_eq ?_
  ring

end HDHC.GridHit
