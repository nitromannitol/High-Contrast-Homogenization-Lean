module

public import HDHC.Defs.Compact.SanityCarrier
public import HDHC.Defs.Three.Tests
public import HDHC.Proofs.Compact.EllipsoidCells
public import HDHC.Proofs.Compact.RadiusCovering.Cost
public import HDHC.Proofs.Compact.RandomLoads.Patch
public import HDHC.Proofs.Walk.InterpolationBounds.Corner
public import HDHC.Proofs.Compact.FaceValues

/-!
# The price of a corrected load in a set of cells

Helpers for `CorrectedObservation.Stmt`: the price on a set of cells of a sum of patch corrections,
the volume of a patch against the number of its cells, the bounded overlap, and the inclusion of the
cells of a patch in an enlargement.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.H9

variable {d n : ℕ} {S : Type*}

/-- The part of the cost of one patch that belongs to the cell `z`. -/
noncomputable def patchTerm (F : Level d n S) (x : Sample d S) (m : Contact d n → ℝ) (t : ℝ)
    (b : Vec d → BlockVec d) (y : Contact d n → ℝ) (h : (Fin d → ℤ) → Terminal d n → ℝ)
    (z : Fin d → ℤ) : ℝ≥0∞ :=
  loadPrice F x b y h z + ENNReal.ofReal (t⁻¹ * faceSum z fun y' => m y' * y y' ^ 2)

theorem massCost_zero_eq [MeasurableSpace S] (V : CellEnv d S) (F : Level d n S)
    (m : Contact d n → ℝ) (t : ℝ) (x : Sample d S) (b : Vec d → BlockVec d)
    (y : Contact d n → ℝ) (h : (Fin d → ℤ) → Terminal d n → ℝ) :
    massCost V F m t 0 x b y h = ∑' z, patchTerm F x m t b y h z := by
  refine tsum_congr fun z => ?_
  rw [Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  rfl

/-- The price in one cell of the flat data of `ψ b₁` plus a sum of patch corrections. -/
theorem price_patches_le (F : Level d n S) (x : Sample d S)
    (hx : ∀ z, IsNetwork (F.field x z) ∧ IsIrreducible (F.field x z))
    {m : Contact d n → ℝ} (hm : ∀ y, 0 ≤ m y) {t : ℝ} (ht : 0 < t)
    (K₀ : Finset (Fin d → ℤ)) (C : (Fin d → ℤ) → Set (Fin d → ℤ))
    (bump : (Fin d → ℤ) → Vec d → ℝ) (b : Vec d → BlockVec d) (b₁ : BlockVec d)
    (ψ : (Fin d → ℤ) → ℝ) (hb : ∀ z, b (intVec z) = ψ z • b₁)
    (yk : (Fin d → ℤ) → Contact d n → ℝ) (jk : (Fin d → ℤ) → (Fin d → ℤ) → Terminal d n → ℝ)
    (hc : ∀ k ∈ K₀, IsCorrection (C k) (yk k) (jk k))
    (hbump : ∀ k z, bump k (intVec z) ≠ 0 → z ∈ C k)
    (hsum : ∀ z, ∑ k ∈ K₀, bump k (intVec z) * ψ z = ψ z)
    {ν : ℝ} (z : Fin d → ℤ) (I : Finset (Fin d → ℤ)) (hI : ∀ k, z ∈ C k → k ∈ I)
    (hIν : (I.card : ℝ) ≤ ν) :
    ENNReal.ofReal (unitPrice F.U (F.field x z)
          (cellFlatVolt (ψ z • b₁.1) + cellVolt (∑ k ∈ K₀, yk k) z)
          (flatCurrent (ψ z • b₁.2) + (∑ k ∈ K₀, jk k) z) +
        t⁻¹ * faceSum z fun y' => m y' * (∑ k ∈ K₀, yk k) y' ^ 2) ≤
      ENNReal.ofReal ν * ∑ k ∈ K₀, (C k).indicator
        (fun z => patchTerm F x m t (fun w => bump k w • b w) (yk k) (jk k) z) z := by
  classical
  set J : Finset (Fin d → ℤ) := K₀.filter fun k => z ∈ C k with hJ
  have hJν : (J.card : ℝ) ≤ ν :=
    (Nat.cast_le.2 (Finset.card_le_card fun k hk => hI k (Finset.mem_filter.1 hk).2)).trans hIν
  have hout : ∀ k ∈ K₀, k ∉ J → bump k (intVec z) = 0 ∧ cellVolt (yk k) z = 0 ∧ jk k z = 0 ∧
      ∀ s, yk k (z, s) = 0 := by
    intro k hk hkJ
    have hz : z ∉ C k := fun h => hkJ (Finset.mem_filter.2 ⟨hk, h⟩)
    have hv := (hc k hk).volt_eq_zero z hz
    exact ⟨by_contra fun h => hz (hbump k z h), hv, (hc k hk).current_eq_zero z hz,
      fun s => congrFun hv ⟨s.1, true, s.2⟩⟩
  have hsub : J ⊆ K₀ := Finset.filter_subset _ _
  set f : (Fin d → ℤ) → Terminal d n → ℝ :=
    fun k => cellFlatVolt ((bump k (intVec z) * ψ z) • b₁.1) + cellVolt (yk k) z with hf
  set g : (Fin d → ℤ) → Terminal d n → ℝ :=
    fun k => flatCurrent ((bump k (intVec z) * ψ z) • b₁.2) + jk k z with hg
  have hψ : ∑ k ∈ J, bump k (intVec z) * ψ z = ψ z := by
    rw [Finset.sum_subset hsub fun k hk hkJ => by rw [(hout k hk hkJ).1, zero_mul]]
    exact hsum z
  have hfs : ∑ k ∈ J, f k = cellFlatVolt (ψ z • b₁.1) + cellVolt (∑ k ∈ K₀, yk k) z := by
    funext a
    have h1 : ∑ k ∈ J, yk k (glue z a) = ∑ k ∈ K₀, yk k (glue z a) :=
      Finset.sum_subset hsub fun k hk hkJ => congrFun (hout k hk hkJ).2.1 a
    have h2 : ∑ k ∈ J, cellFlatVolt ((bump k (intVec z) * ψ z) • b₁.1) a =
        cellFlatVolt (ψ z • b₁.1) a := by
      have e : ∀ r : ℝ, cellFlatVolt (r • b₁.1) a = r * cellFlatVolt (n := n) b₁.1 a := by
        intro r
        simp only [cellFlatVolt, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      simp only [e, ← Finset.sum_mul, hψ]
    rw [Finset.sum_apply]
    simp only [hf, Pi.add_apply, Finset.sum_add_distrib, cellVolt, Finset.sum_apply] at h1 h2 ⊢
    rw [h1, h2]
  have hgs : ∑ k ∈ J, g k = flatCurrent (ψ z • b₁.2) + (∑ k ∈ K₀, jk k) z := by
    funext a
    have h1 : ∑ k ∈ J, jk k z a = ∑ k ∈ K₀, jk k z a :=
      Finset.sum_subset hsub fun k hk hkJ => by rw [(hout k hk hkJ).2.2.1, Pi.zero_apply]
    have h2 : ∑ k ∈ J, flatCurrent ((bump k (intVec z) * ψ z) • b₁.2) a =
        flatCurrent (ψ z • b₁.2) a := by
      have e : ∀ r : ℝ, flatCurrent (r • b₁.2) a = r * flatCurrent (n := n) b₁.2 a := by
        intro r
        simp only [flatCurrent, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      simp only [e, ← Finset.sum_mul, hψ]
    rw [Finset.sum_apply]
    simp only [hg, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_apply] at h1 h2 ⊢
    rw [h1, h2]
  have hz0 : ∀ k ∈ J, IsZeroTotal (g k) := by
    intro k hk
    have h1 : ∑ a, flatCurrent (n := n) ((bump k (intVec z) * ψ z) • b₁.2) a = 0 :=
      WalkW10.sum_flatCurrent _
    have h2 : ∑ a, jk k z a = 0 := (hc k (hsub hk)).isCurrentField.1 z
    change ∑ a, (flatCurrent ((bump k (intVec z) * ψ z) • b₁.2) a + jk k z a) = 0
    rw [Finset.sum_add_distrib, h1, h2, add_zero]
  -- the price of the sum
  have hzs : ∀ k, IsZeroTotal (if k ∈ J then (√F.U)⁻¹ • g k else 0) := by
    intro k
    split_ifs with h
    · exact PriceN2.isZeroTotal_smul (hz0 k h) _
    · simp [IsZeroTotal]
  have hprice : unitPrice F.U (F.field x z) (∑ k ∈ J, f k) (∑ k ∈ J, g k) ≤
      J.card * ∑ k ∈ J, unitPrice F.U (F.field x z) (f k) (g k) := by
    have h := CompactK2.price_sum_le (hx z).1 (hx z).2 J f
      (fun k => if k ∈ J then (√F.U)⁻¹ • g k else 0) hzs
    have e1 : ∑ k ∈ J, (if k ∈ J then (√F.U)⁻¹ • g k else 0) = (√F.U)⁻¹ • ∑ k ∈ J, g k := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun k hk => ite_eq_left hk
    have e2 : ∑ k ∈ J, price (F.field x z) (f k) (if k ∈ J then (√F.U)⁻¹ • g k else 0) =
        ∑ k ∈ J, unitPrice F.U (F.field x z) (f k) (g k) :=
      Finset.sum_congr rfl fun k hk => by rw [ite_eq_left hk, unitPrice]
    rwa [e1, e2] at h
  have hmass : faceSum z (fun y' => m y' * (∑ k ∈ K₀, yk k) y' ^ 2) ≤
      J.card * ∑ k ∈ J, faceSum z fun y' => m y' * yk k y' ^ 2 := by
    unfold faceSum
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    have h1 : (∑ k ∈ K₀, yk k) (z, s) = ∑ k ∈ J, yk k (z, s) := by
      rw [Finset.sum_apply]
      exact (Finset.sum_subset hsub fun k hk hkJ => (hout k hk hkJ).2.2.2 s).symm
    change m (z, s) * (∑ k ∈ K₀, yk k) (z, s) ^ 2 ≤ J.card * ∑ k ∈ J, m (z, s) * yk k (z, s) ^ 2
    rw [h1, ← Finset.mul_sum, mul_left_comm]
    exact mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq (hm _)
  have hq0 : ∀ k ∈ J, 0 ≤ unitPrice F.U (F.field x z) (f k) (g k) := fun k hk =>
    PriceN2.price_nonneg (hx z).1 (hx z).2 _ (PriceN2.isZeroTotal_smul (hz0 k hk) _)
  have hw0 : ∀ k, 0 ≤ t⁻¹ * faceSum z fun y' => m y' * yk k y' ^ 2 := fun k =>
    mul_nonneg (inv_nonneg.2 ht.le)
      (Finset.sum_nonneg fun _ _ => mul_nonneg (hm _) (sq_nonneg _))
  have htot : unitPrice F.U (F.field x z) (∑ k ∈ J, f k) (∑ k ∈ J, g k) +
      t⁻¹ * faceSum z (fun y' => m y' * (∑ k ∈ K₀, yk k) y' ^ 2) ≤
      J.card * ∑ k ∈ J, (unitPrice F.U (F.field x z) (f k) (g k) +
        t⁻¹ * faceSum z fun y' => m y' * yk k y' ^ 2) := by
    refine le_of_le_of_eq (b := J.card * ∑ k ∈ J, unitPrice F.U (F.field x z) (f k) (g k) +
      J.card * ∑ k ∈ J, t⁻¹ * faceSum z fun y' => m y' * yk k y' ^ 2) ?_
      (by rw [← mul_add, ← Finset.sum_add_distrib])
    refine add_le_add hprice ?_
    refine (mul_le_mul_of_nonneg_left hmass (inv_nonneg.2 ht.le)).trans_eq ?_
    rw [← Finset.mul_sum, mul_left_comm]
  have hterm : ∀ k ∈ J, ENNReal.ofReal (unitPrice F.U (F.field x z) (f k) (g k) +
        t⁻¹ * faceSum z fun y' => m y' * yk k y' ^ 2) =
      patchTerm F x m t (fun w => bump k w • b w) (yk k) (jk k) z := by
    intro k hk
    have e : bump k (intVec z) • b (intVec z) = (bump k (intVec z) * ψ z) • b₁ := by
      rw [hb, smul_smul]
    rw [ENNReal.ofReal_add (hq0 k hk) (hw0 k), patchTerm, loadPrice, e]
    rfl
  have hR : ∑ k ∈ K₀, (C k).indicator
        (fun z => patchTerm F x m t (fun w => bump k w • b w) (yk k) (jk k) z) z =
      ∑ k ∈ J, patchTerm F x m t (fun w => bump k w • b w) (yk k) (jk k) z := by
    rw [hJ, Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ => by rw [Set.indicator_apply]
  rw [hR, ← hfs, ← hgs, ← Finset.sum_congr rfl hterm,
    ← ENNReal.ofReal_sum_of_nonneg fun k hk => add_nonneg (hq0 k hk) (hw0 k)]
  have hsum0 : 0 ≤ ∑ k ∈ J, (unitPrice F.U (F.field x z) (f k) (g k) +
      t⁻¹ * faceSum z fun y' => m y' * yk k y' ^ 2) :=
    Finset.sum_nonneg fun k hk => add_nonneg (hq0 k hk) (hw0 k)
  rw [← ENNReal.ofReal_mul ((Nat.cast_nonneg _).trans hJν)]
  exact ENNReal.ofReal_le_ofReal (htot.trans (mul_le_mul_of_nonneg_right hJν hsum0))

/-! ## Cells and volumes -/

/-- A set is covered by the cells that meet it, so its volume is at most their number. -/
theorem volume_le_card_cells {D : Set (Vec d)} {T : Finset (Fin d → ℤ)}
    (hT : ∀ z ∈ cellsMeeting D, z ∈ T) : volume D ≤ T.card := by
  have h1 : D ⊆ ⋃ z ∈ T, (fun y => y + (-intVec z)) ⁻¹' closedCell d := by
    intro y hy
    obtain ⟨z, hz⟩ := Interp.exists_mem_closedCell y
    refine Set.mem_biUnion (hT z ⟨y - intVec z, hz, by rwa [add_sub_cancel]⟩) ?_
    rwa [Set.mem_preimage, ← sub_eq_add_neg]
  refine (measure_mono h1).trans ((measure_biUnion_finset_le _ _).trans_eq ?_)
  simp only [measure_preimage_add_right, K9.volume_closedCell, Finset.sum_const,
    nsmul_eq_mul, mul_one]

/-- The sum over finitely many sets of cells with bounded overlap. -/
theorem sum_overlap_le {ι : Type*} (K : Finset ι) (C : ι → Finset (Fin d → ℤ))
    (E : Set (Fin d → ℤ)) (p : (Fin d → ℤ) → ℝ≥0∞) {N : ℝ≥0∞}
    [DecidablePred fun z : Fin d → ℤ => z ∈ E]
    (hE : ∀ k ∈ K, ∀ z ∈ C k, z ∈ E)
    (hN : ∀ z, ((K.filter fun k => z ∈ C k).card : ℝ≥0∞) ≤ N) :
    ∑ k ∈ K, ∑ z ∈ C k, p z ≤ N * ∑' z : E, p z := by
  classical
  have h1 : ∀ k ∈ K, ∑ z ∈ C k, p z = ∑' z, if z ∈ C k then p z else 0 := by
    intro k _
    rw [tsum_eq_sum (s := C k) fun z hz => ite_eq_right hz]
    exact Finset.sum_congr rfl fun z hz => (ite_eq_left hz).symm
  rw [Finset.sum_congr rfl h1, ← Summable.tsum_finsetSum fun _ _ => ENNReal.summable,
    tsum_subtype E p, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun z => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  by_cases hz : z ∈ E
  · rw [Set.indicator_of_mem hz]
    exact mul_le_mul_left (hN z) _
  · have h2 : K.filter (fun k => z ∈ C k) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun k hk h => hz (hE k hk z h)
    rw [h2, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact zero_le

/-! ## The enlargement -/

/-- If the region of the patch `k` contains a cell of `Q`, the cells of a region of radius `a`
of the same patch are in the enlargement of `Q`. -/
theorem mem_enlargeCells_of_patch {L : Mat d} (hL : L.PosDef) (hr : HasRadiusGE L 1)
    {a Γ Γ' : ℝ} (ha : 0 < a) (hΓ : 0 < Γ) (hΓ' : Γ + a + d ≤ Γ') {Q : Set (Fin d → ℤ)}
    {k z z' : Fin d → ℤ} (hz : z ∈ patchCells L Γ k) (hzQ : z ∈ Q) (hz' : z' ∈ patchCells L a k) :
    z' ∈ enlargeCells (Γ' • L) Q := by
  obtain ⟨q, hq, w, hw, he⟩ := hz
  obtain ⟨q', hq', w', hw', he'⟩ := hz'
  have hab : 0 < Γ + a := by linarith
  set v : Vec d := (Γ + a)⁻¹ • (a • w' - Γ • w) with hv
  have hv1 : vecNormSq v < 1 := by
    have h2 : ∀ u : Vec d, vecNormSq u < 1 → ‖WithLp.toLp 2 u‖ < 1 := fun u hu => by
      rw [← sq_lt_one_iff₀ (norm_nonneg _), norm_toLp_sq]; exact hu
    rw [← norm_toLp_sq]
    refine (sq_lt_one_iff₀ (norm_nonneg _)).2 ?_
    have e : WithLp.toLp 2 v = (Γ + a)⁻¹ • (a • WithLp.toLp 2 w' - Γ • WithLp.toLp 2 w) := rfl
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ hab, mul_one]
    refine (norm_sub_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hΓ.le]
    have := mul_lt_mul_of_pos_left (h2 w hw) hΓ
    have := mul_lt_mul_of_pos_left (h2 w' hw') ha
    linarith
  have h1 : intVec z + ((Γ + a) • L) *ᵥ v ∈ ellipsoid (intVec z) ((Γ + a) • L) :=
    ⟨v, hv1, rfl⟩
  have h3 : intVec z' + q' - (intVec z + ((Γ + a) • L) *ᵥ v) = q := by
    have e : ((Γ + a) • L) *ᵥ v = a • (L *ᵥ w') - Γ • (L *ᵥ w) := by
      rw [hv, mulVec_smul, smul_mulVec, smul_smul, inv_mul_cancel₀ hab.ne', one_smul,
        mulVec_sub, mulVec_smul, mulVec_smul]
    have e1 : intVec z + q - (Γ • L) *ᵥ w = patchCenter L k := by
      rw [he, add_sub_cancel_right]
    have e2 : intVec z' + q' = patchCenter L k + a • (L *ᵥ w') := by
      rw [he', smul_mulVec]
    rw [smul_mulVec] at e1
    rw [e, e2, ← e1]
    abel
  have hd2 : (d : ℝ) * (1 / 2) ^ 2 ≤ (d : ℝ) ^ 2 := by
    have : (d : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero d
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have h4 : intVec z' + q' ∈ ellipsoid (intVec z) ((Γ + a + d) • L) :=
    mem_ellipsoid_add hL hr hab (Nat.cast_nonneg d) h1
      (by rw [h3]; exact (vecNormSq_le_of_abs_le hq).trans hd2)
  have h5 := ellipsoid_smul_subset (intVec z) L (by positivity) hΓ' h4
  exact ⟨q', hq', Set.mem_iUnion₂.2 ⟨z, hzQ, h5⟩⟩

end HDHC.H9
