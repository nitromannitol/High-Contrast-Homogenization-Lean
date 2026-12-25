module

public import HDHC.Defs.Compact.Decay
public import HDHC.Proofs.Compact.TailFour.Kernel
public import HDHC.Proofs.Compact.CellSumVariance.Single
public import HDHC.Proofs.Compact.RadiusCovering.Norms

/-!
# The kernel means of the two fields through the field bounds of the cells

Used for `TailFour.Stmt`, node C8: by C4 and Minkowski's inequality, `‖|P F|² + |P J|²‖` has a
moment of order `p` that is polynomial.
-/

public section

open MeasureTheory Matrix
open scoped ContDiff ENNReal

namespace HDHC.K7

variable {d n : ℕ} {S : Type*} [MeasurableSpace S]

/-- The part of the field bound of the cell `z` that is used: the essential supremum of `|F|²` on
the cell and the supremum of `|J_z|²`. -/
@[expose] noncomputable def cellSup (ρ : Vec d → ℝ) (c : Vec d) (G : S → Vec d → Vec d)
    (H : S → (Fin d → ℤ) → Terminal d n → ℝ) (z : Fin d → ℤ) (s : S) : ℝ≥0∞ :=
  essSup (fun y => ENNReal.ofReal (vecNormSq (G s y)))
      (volume.restrict {y | y - intVec z ∈ closedCell d}) +
    ⨆ y, ENNReal.ofReal (vecNormSq (cellFlux ρ c (H s z) z y))

theorem continuous_vecNormSq : Continuous fun v : Vec d => vecNormSq v := by
  unfold vecNormSq vecDot
  fun_prop

theorem measurable_cellSup {ρ : Vec d → ℝ} (hρ : Continuous ρ) (c : Vec d)
    {G : S → Vec d → Vec d} (hG : Measurable fun q : S × Vec d => G q.1 q.2)
    {H : S → (Fin d → ℤ) → Terminal d n → ℝ} (hH : ∀ z a, Measurable fun s => H s z a)
    (z : Fin d → ℤ) : Measurable (cellSup ρ c G H z) := by
  refine Measurable.add ?_ ?_
  · exact measurable_essSup_prod
      (f := fun q : S × Vec d => ENNReal.ofReal (vecNormSq (G q.1 q.2)))
      (continuous_vecNormSq.measurable.comp hG).ennreal_ofReal
  · refine measurable_iSup_of_continuous (fun y => ?_) fun s => ?_
    · exact (continuous_vecNormSq.measurable.comp
        (measurable_cellFlux_apply ρ c (H := fun s => H s z) (hH z) z y)).ennreal_ofReal
    · exact ENNReal.continuous_ofReal.comp
        (continuous_vecNormSq.comp (continuous_cellFlux hρ c (H s z) z))

/-- A countable selection of measurable functions is measurable. -/
theorem measurable_select {α ι γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] {g : ι → α → γ}
    (hg : ∀ i, Measurable (g i)) {c : α → ι} (hc : Measurable c) :
    Measurable fun a => g (c a) a := by
  have h : Measurable fun q : ι × α => g q.1 q.2 := measurable_from_prod_countable_right hg
  exact h.comp (hc.prodMk measurable_id)

/-- A sum over the cells next to the cell of the point is measurable. -/
theorem measurable_sum_neighbours {f : (Fin d → ℤ) → S × Vec d → Vec d}
    (hf : ∀ z, Measurable (f z)) : Measurable fun q : S × Vec d =>
      ∑ z ∈ Fintype.piFinset (fun i => Finset.Icc (cellOf q.2 i - 1) (cellOf q.2 i + 1)),
        f z q :=
  measurable_select
    (g := fun (w : Fin d → ℤ) (q : S × Vec d) =>
      ∑ z ∈ Fintype.piFinset (fun i => Finset.Icc (w i - 1) (w i + 1)), f z q)
    (fun _ => Finset.measurable_sum _ fun z _ => hf z)
    (c := fun q : S × Vec d => cellOf q.2) (measurable_cellOf.comp measurable_snd)

theorem measurable_cellFlux_prod {ρ : Vec d → ℝ} (hρ : Continuous ρ) (c : Vec d)
    {H : S → Terminal d n → ℝ} (hH : ∀ a, Measurable fun s => H s a) (z : Fin d → ℤ) :
    Measurable fun q : S × Vec d => cellFlux ρ c (H q.1) z q.2 := by
  have h : StronglyMeasurable (Function.uncurry fun (y : Vec d) (s : S) =>
      cellFlux ρ c (H s) z y) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun s => continuous_cellFlux hρ c (H s) z)
      (fun y => (measurable_cellFlux_apply ρ c hH z y).stronglyMeasurable)
  exact h.measurable.comp (measurable_swap (α := S) (β := Vec d))

/-- `J` is measurable in the sample and the point. -/
theorem measurable_fluxField {ρ : Vec d → ℝ} (hρ : IsBump ρ) (c : Vec d)
    {H : S → (Fin d → ℤ) → Terminal d n → ℝ} (hH : ∀ z a, Measurable fun s => H s z a) :
    Measurable fun q : S × Vec d => fluxField ρ c (H q.1) q.2 := by
  have h := measurable_sum_neighbours (d := d) (S := S)
    (f := fun z q => cellFlux ρ c (H q.1 z) z q.2)
    fun z => measurable_cellFlux_prod hρ.contDiff.continuous c (H := fun s => H s z) (hH z) z
  have h4 : (fun q : S × Vec d => fluxField ρ c (H q.1) q.2) =
      fun q => ∑ z ∈ Fintype.piFinset (fun i => Finset.Icc (cellOf q.2 i - 1) (cellOf q.2 i + 1)),
        cellFlux ρ c (H q.1 z) z q.2 :=
    funext fun q => fluxField_eq_sum hρ c (H q.1) q.2
  rw [h4]
  exact h

omit [MeasurableSpace S] in
/-- `|F|² + |J|²` at a point is bounded by the suprema of the cells next to its cell. -/
theorem ae_fields_le_cellSup {ρ : Vec d → ℝ} (hρ : IsBump ρ) (c : Vec d) (G : S → Vec d → Vec d)
    (H : S → (Fin d → ℤ) → Terminal d n → ℝ) (s : S) :
    ∀ᵐ y ∂(volume : Measure (Vec d)),
      ENNReal.ofReal (vecNormSq (G s y)) + ENNReal.ofReal (vecNormSq (fluxField ρ c (H s) y)) ≤
        (1 + 3 ^ d) * ∑ z ∈ Fintype.piFinset
          (fun i => Finset.Icc (cellOf y i - 1) (cellOf y i + 1)), cellSup ρ c G H z s := by
  have h1 : ∀ᵐ y ∂(volume : Measure (Vec d)), ∀ z : Fin d → ℤ, y - intVec z ∈ closedCell d →
      ENNReal.ofReal (vecNormSq (G s y)) ≤
        essSup (fun y => ENNReal.ofReal (vecNormSq (G s y)))
          (volume.restrict {y | y - intVec z ∈ closedCell d}) := by
    refine ae_all_iff.2 fun z => ?_
    exact (ae_restrict_iff' (measurableSet_cell z)).1 (ENNReal.ae_le_essSup _)
  filter_upwards [h1] with y hy
  set N := Fintype.piFinset (fun i => Finset.Icc (cellOf y i - 1) (cellOf y i + 1)) with hN
  have hmem : cellOf y ∈ N := Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (by omega)
  have hF : ENNReal.ofReal (vecNormSq (G s y)) ≤ ∑ z ∈ N, cellSup ρ c G H z s :=
    ((hy (cellOf y) (sub_cellOf_mem y)).trans le_self_add).trans
      (Finset.single_le_sum (f := fun z => cellSup ρ c G H z s) (fun _ _ => zero_le) hmem)
  have hJ : ENNReal.ofReal (vecNormSq (fluxField ρ c (H s) y)) ≤
      3 ^ d * ∑ z ∈ N, cellSup ρ c G H z s := by
    rw [fluxField_eq_sum hρ c (H s) y, ← hN]
    refine (ENNReal.ofReal_le_ofReal (vecNormSq_sum_le N _)).trans ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, hN, card_neighbours,
      ← hN, ENNReal.ofReal_sum_of_nonneg fun _ _ => vecNormSq_nonneg' _]
    push_cast
    refine mul_le_mul' le_rfl (Finset.sum_le_sum fun z _ => ?_)
    exact (le_iSup (fun y => ENNReal.ofReal (vecNormSq (cellFlux ρ c (H s z) z y))) y).trans
      le_add_self
  refine (add_le_add hF hJ).trans_eq ?_
  rw [add_mul, one_mul]

/-- The moment of order `p` of `|P F|² + |P J|²`, from the moments of the suprema of the cells. -/
theorem lqNorm_kernelMean_le {Q : Measure S} {ρ χ : Vec d → ℝ} (hρ : IsBump ρ)
    (hχ : IsKernel 2 χ) (c : Vec d) {G : S → Vec d → Vec d}
    (hG : Measurable fun q : S × Vec d => G q.1 q.2)
    {H : S → (Fin d → ℤ) → Terminal d n → ℝ} (hH : ∀ z a, Measurable fun s => H s z a)
    {L : Mat d} (hL : L.PosDef) (x : Vec d) {p : ℝ} (hp : 1 ≤ p) (B : ℝ≥0∞)
    (hB : ∀ z, lqNorm p (cellSup ρ c G H z) Q ≤ B) (Z : Finset (Fin d → ℤ))
    (hZ : ∀ y, χ (L⁻¹ *ᵥ (x - y)) ≠ 0 → cellOf y ∈ Z) :
    lqNorm p (fun s => ENNReal.ofReal (vecNormSq (kernelMean χ L (G s) x)) +
        ENNReal.ofReal (vecNormSq (kernelMean χ L (fun y => fluxField ρ c (H s) y) x))) Q ≤
      2 ^ d * (1 + 3 ^ d) * 2 ^ d * 3 ^ d * B := by
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp
  have hdet : 0 < L.det := hL.det_pos
  set k : Vec d → ℝ := fun y => L.det⁻¹ * χ (L⁻¹ *ᵥ (x - y)) with hk
  have hχc : Continuous χ := hχ.contDiff.continuous
  have hkm : Measurable k := by
    refine (Continuous.measurable ?_)
    refine continuous_const.mul (hχc.comp ?_)
    exact Continuous.matrix_mulVec continuous_const (continuous_const.sub continuous_id)
  set a : Vec d → ℝ≥0∞ := fun y => ENNReal.ofReal |k y| with ha
  have ham : Measurable a := (continuous_abs.measurable.comp hkm).ennreal_ofReal
  -- the mass of the kernel
  have hmass : ∫⁻ y, a y ≤ 2 ^ d := by
    have h1 : ∀ y, a y ≤ (ellipsoid x L).indicator (fun _ => ENNReal.ofReal L.det⁻¹) y := by
      intro y
      by_cases h : χ (L⁻¹ *ᵥ (x - y)) = 0
      · simp [ha, hk, h]
      have hy : y ∈ ellipsoid x L := by
        obtain ⟨w, hw, hxw⟩ := hχ.support (subset_tsupport χ h)
        rw [zero_add, one_mulVec] at hxw
        refine ⟨-w, ?_, ?_⟩
        · have : vecNormSq (-w) = vecNormSq w := by simp [vecNormSq, vecDot]
          rwa [this]
        · have h2 : L *ᵥ (L⁻¹ *ᵥ (x - y)) = x - y := by
            rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet.ne'.isUnit, one_mulVec]
          rw [hxw] at h2
          rw [mulVec_neg, h2]
          abel
      rw [Set.indicator_of_mem hy]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hk]
      simp only
      rw [abs_mul, abs_of_pos (inv_pos.2 hdet)]
      refine mul_le_of_le_one_right (inv_nonneg.2 hdet.le) ?_
      have h3 := hχ.deriv_le 0 (by omega) Fin.elim0 (L⁻¹ *ᵥ (x - y))
      simpa [coordDeriv] using h3
    refine (lintegral_mono h1).trans ((lintegral_indicator_const_le _ _).trans ?_)
    rw [volume_ellipsoid, abs_of_pos hdet, ← mul_assoc, ← ENNReal.ofReal_mul
      (inv_nonneg.2 hdet.le), inv_mul_cancel₀ hdet.ne', ENNReal.ofReal_one, one_mul]
    exact volume_eucBall_le
  -- the cells
  set W : (Fin d → ℤ) → S → ℝ≥0∞ := fun z s =>
    ∑ z' ∈ Fintype.piFinset (fun i => Finset.Icc (z i - 1) (z i + 1)), cellSup ρ c G H z' s
    with hW
  set w : (Fin d → ℤ) → ℝ≥0∞ := fun z => ∫⁻ y in cellOf ⁻¹' {z}, a y with hw
  have hcellm : ∀ z : Fin d → ℤ, MeasurableSet (cellOf ⁻¹' {z} : Set (Vec d)) := fun z =>
    measurable_cellOf (measurableSet_singleton z)
  have hwsum : ∑ z ∈ Z, w z ≤ 2 ^ d := by
    rw [hw, ← lintegral_biUnion_finset (fun z _ z' _ h =>
      (Set.disjoint_singleton.2 h).preimage cellOf) (fun z _ => hcellm z)]
    exact (setLIntegral_le_lintegral _ _).trans hmass
  have hsupm : ∀ z, Measurable (cellSup ρ c G H z) := fun z =>
    measurable_cellSup hρ.contDiff.continuous c hG hH z
  have hWm : ∀ z, Measurable (W z) := fun z => Finset.measurable_sum _ fun z' _ => hsupm z'
  have hfm : ∀ s, Measurable fun y => fluxField ρ c (H s) y := fun s =>
    (measurable_fluxField hρ c hH).comp measurable_prodMk_left
  have hGm : ∀ s, Measurable (G s) := fun s => hG.comp measurable_prodMk_left
  have hpt : ∀ s, ENNReal.ofReal (vecNormSq (kernelMean χ L (G s) x)) +
      ENNReal.ofReal (vecNormSq (kernelMean χ L (fun y => fluxField ρ c (H s) y) x)) ≤
      2 ^ d * (1 + 3 ^ d) * ∑ z ∈ Z, w z * W z s := by
    intro s
    have h1 := ofReal_vecNormSq_integral_le hkm (hGm s)
    have h2 := ofReal_vecNormSq_integral_le hkm (hfm s)
    change ENNReal.ofReal (vecNormSq (∫ y, k y • G s y)) +
      ENNReal.ofReal (vecNormSq (∫ y, k y • fluxField ρ c (H s) y)) ≤ _
    refine (add_le_add h1 h2).trans ?_
    have hm1 : Measurable fun y => a y * ENNReal.ofReal (vecNormSq (G s y)) :=
      ham.mul (continuous_vecNormSq.measurable.comp (hGm s)).ennreal_ofReal
    rw [← mul_add, ← lintegral_add_left hm1]
    have h3 : ∫⁻ y, (a y * ENNReal.ofReal (vecNormSq (G s y)) +
        a y * ENNReal.ofReal (vecNormSq (fluxField ρ c (H s) y))) ≤
        (1 + 3 ^ d) * ∑ z ∈ Z, w z * W z s := by
      have h4 : ∀ᵐ y ∂(volume : Measure (Vec d)),
          a y * ENNReal.ofReal (vecNormSq (G s y)) +
            a y * ENNReal.ofReal (vecNormSq (fluxField ρ c (H s) y)) ≤
          (1 + 3 ^ d) * ∑ z ∈ Z, (cellOf ⁻¹' {z}).indicator (fun y => a y * W z s) y := by
        filter_upwards [ae_fields_le_cellSup hρ c G H s] with y hy
        rw [← mul_add]
        by_cases h0 : a y = 0
        · rw [h0, zero_mul]; exact zero_le
        have hz : cellOf y ∈ Z := by
          refine hZ y fun h => h0 ?_
          simp [ha, hk, h]
        have h5 : (cellOf ⁻¹' {cellOf y}).indicator (fun y' => a y' * W (cellOf y) s) y =
            a y * W (cellOf y) s :=
          Set.indicator_of_mem (show y ∈ cellOf ⁻¹' {cellOf y} from rfl) _
        refine le_trans ?_ (mul_le_mul' le_rfl (h5.symm.le.trans
          (Finset.single_le_sum (f := fun z => (cellOf ⁻¹' {z}).indicator
            (fun y => a y * W z s) y) (fun _ _ => zero_le) hz)))
        refine (mul_le_mul' le_rfl hy).trans_eq ?_
        rw [hW]
        ring
      refine (lintegral_mono_ae h4).trans_eq ?_
      have h6 : ∀ z, Measurable fun y => (cellOf ⁻¹' {z}).indicator (fun y => a y * W z s) y :=
        fun z => (ham.mul_const _).indicator (hcellm z)
      rw [lintegral_const_mul _ (Finset.measurable_sum _ fun z _ => h6 z),
        lintegral_finsetSum _ fun z _ => h6 z]
      congr 1
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [lintegral_indicator (hcellm z), lintegral_mul_const _ ham]
    refine (mul_le_mul' hmass h3).trans_eq ?_
    rw [mul_assoc]
  refine (CompactK2.lqNorm_mono_ae hp0.le (ae_of_all _ hpt)).trans ?_
  rw [CompactK2.lqNorm_const_mul hp0 (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
    (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.pow_ne_top ENNReal.ofNat_ne_top⟩))]
  have hWn : ∀ z, lqNorm p (W z) Q ≤ 3 ^ d * B := by
    intro z
    refine (CompactK2.lqNorm_sum_le hp _ fun z' _ => (hsupm z').aemeasurable).trans ?_
    refine (Finset.sum_le_sum fun z' _ => hB z').trans_eq ?_
    rw [Finset.sum_const, card_neighbours, nsmul_eq_mul]
    push_cast
    rfl
  have hwfin : ∀ z ∈ Z, w z ≠ ⊤ := fun z hz =>
    ((Finset.single_le_sum (f := w) (fun _ _ => zero_le) hz).trans_lt
      (hwsum.trans_lt (ENNReal.pow_lt_top ENNReal.ofNat_lt_top))).ne
  have h7 : lqNorm p (fun s => ∑ z ∈ Z, w z * W z s) Q ≤ 2 ^ d * (3 ^ d * B) := by
    refine (CompactK2.lqNorm_sum_le hp Z fun z _ => ((hWm z).const_mul _).aemeasurable).trans ?_
    have h8 : ∀ z ∈ Z, lqNorm p (fun s => w z * W z s) Q ≤ w z * (3 ^ d * B) := by
      intro z hz
      rw [CompactK2.lqNorm_const_mul hp0 (hwfin z hz)]
      exact mul_le_mul' le_rfl (hWn z)
    refine (Finset.sum_le_sum h8).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul' hwsum le_rfl
  refine (mul_le_mul' le_rfl h7).trans_eq ?_
  ring

end HDHC.K7
