module

public import HDHC.Proofs.Compact.CoordDeriv
public import HDHC.Proofs.Compact.CubeSup
public import HDHC.Proofs.Exterior.BandTail.Moments

/-!
# Moments of sizes

Helper of `BandPrice.Stmt`. Moments of averages along segments and of finite sums; a weight of a
cell is inserted at the price of a higher moment; the supremum over a cell is bounded in mean square
by the derivatives of order at most `d`.
-/

public section

open MeasureTheory Matrix Set
open scoped ENNReal ContDiff

namespace HDHC.X8

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-! ## Averages and sums -/

theorem rpow_lintegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {h : α → ℝ≥0∞} (hh : AEMeasurable h μ) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, h x ∂μ) ^ p ≤ ∫⁻ x, h x ^ p ∂μ := by
  rcases hp.eq_or_lt with rfl | hp1
  · simp
  have hpq := Real.HolderConjugate.conjExponent hp1
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hh (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at h1
  have h2 := ENNReal.rpow_le_rpow h1 (z := p) (by linarith)
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel (by linarith : p ≠ 0), ENNReal.rpow_one] at h2

/-- The moments of an average along segments. -/
theorem lintegral_rpow_segAvg_le {χ : Vec d → ℝ} (hχ : IsBump χ) {L : Mat d} (hL : L.PosDef)
    {Q : Measure Ω} [SFinite Q] {W : Ω → ℝ≥0∞} (hW : Measurable W) {g : Ω → Vec d → ℝ≥0∞}
    (hg : Measurable fun p : Ω × Vec d => g p.1 p.2) {a : Vec d} {B : ℝ≥0∞} {p : ℝ} (hp : 1 ≤ p)
    (hB : ∀ b, ∫⁻ o, W o * g o b ^ p ∂Q ≤ B) :
    ∫⁻ o, W o * X6.segAvg χ L (g o) a ^ p ∂Q ≤ B := by
  set k : Vec d → ℝ≥0∞ := fun w => ENNReal.ofReal (MeanPotential.meanKernel χ L w) with hk
  have hkm : Measurable k :=
    (MeanPotential.contDiff_meanKernel hχ.contDiff L).continuous.measurable.ennreal_ofReal
  have hk1 : ∫⁻ w, k w = 1 := by
    have hi : Integrable (MeanPotential.meanKernel χ L) :=
      (MeanPotential.contDiff_meanKernel hχ.contDiff L).continuous.integrable_of_hasCompactSupport
        (MeanPotential.hasCompactSupport_meanKernel (MeanPotential.hasCompactSupport_bump hχ) hL)
    rw [hk, ← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall (MeanPotential.meanKernel_nonneg hχ hL)),
      MeanPotential.integral_meanKernel hχ hL, ENNReal.ofReal_one]
  have hμ : IsProbabilityMeasure (volume.withDensity k) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hk1]⟩
  have hν : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  set μ := (volume.withDensity k).prod (volume.restrict (Icc (0 : ℝ) 1)) with hμdef
  have h1 : Measurable fun q : Ω × (Vec d × ℝ) => g q.1 (a - q.2.2 • q.2.1) :=
    hg.comp (measurable_fst.prodMk
      (measurable_const.sub (measurable_snd.snd.smul measurable_snd.fst)))
  have e : ∀ o, X6.segAvg χ L (g o) a = ∫⁻ p, g o (a - p.2 • p.1) ∂μ := by
    intro o
    have h2 : Measurable fun p : Vec d × ℝ => g o (a - p.2 • p.1) :=
      h1.comp measurable_prodMk_left
    rw [hμdef, lintegral_prod _ h2.aemeasurable,
      lintegral_withDensity_eq_lintegral_mul _ hkm h2.lintegral_prod_right']
    rfl
  have h3 : ∀ o, W o * X6.segAvg χ L (g o) a ^ p ≤ ∫⁻ q, W o * g o (a - q.2 • q.1) ^ p ∂μ := by
    intro o
    have h2 : Measurable fun q : Vec d × ℝ => g o (a - q.2 • q.1) :=
      h1.comp measurable_prodMk_left
    rw [e o, lintegral_const_mul _ (h2.pow_const p)]
    exact mul_le_mul_right (rpow_lintegral_le h2.aemeasurable hp) _
  refine (lintegral_mono h3).trans ?_
  have h4 : Measurable fun q : Ω × (Vec d × ℝ) => W q.1 * g q.1 (a - q.2.2 • q.2.1) ^ p :=
    (hW.comp measurable_fst).mul (h1.pow_const p)
  rw [lintegral_lintegral_swap h4.aemeasurable]
  refine (lintegral_mono fun q => hB _).trans ?_
  simp

/-- The moments of a finite sum. -/
theorem lintegral_rpow_sum_le {ι : Type*} (s : Finset ι) {Q : Measure Ω} {W : Ω → ℝ≥0∞}
    (hW : Measurable W) {f : ι → Ω → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) {p : ℝ} (hp : 1 ≤ p)
    {B : ℝ≥0∞} (hB : ∀ i ∈ s, ∫⁻ o, W o * f i o ^ p ∂Q ≤ B) :
    ∫⁻ o, W o * (∑ i ∈ s, f i o) ^ p ∂Q ≤ (s.card : ℝ≥0∞) ^ (p - 1) * (s.card * B) := by
  have h : ∀ o, W o * (∑ i ∈ s, f i o) ^ p ≤
      (s.card : ℝ≥0∞) ^ (p - 1) * ∑ i ∈ s, W o * f i o ^ p := by
    intro o
    refine (mul_le_mul_right (ENNReal.rpow_sum_le_const_mul_sum_rpow s (fun i => f i o) hp)
      _).trans_eq ?_
    rw [mul_left_comm, Finset.mul_sum]
  refine (lintegral_mono h).trans ?_
  have hm : ∀ i ∈ s, Measurable fun o => W o * f i o ^ p := fun i hi =>
    hW.mul ((hf i hi).pow_const _)
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
    (ENNReal.natCast_ne_top _)), lintegral_finsetSum _ hm]
  refine mul_le_mul_right ((Finset.sum_le_sum hB).trans_eq ?_) _
  rw [Finset.sum_const, nsmul_eq_mul]

/-! ## Weights -/

/-- A power of a weight is at most `τ`, up to a term that a high moment pays. -/
theorem lintegral_weight_mul_le {Q : Measure Ω} {H X : Ω → ℝ≥0∞} (hH : Measurable H)
    (hX : Measurable X) {p q : ℝ} (hpq : p.HolderConjugate q) {k : ℝ} {τ : ℝ≥0∞} (hτ : τ ≠ 0)
    (hτ' : τ ≠ ⊤) (N : ℕ) :
    ∫⁻ o, H o ^ k * X o ∂Q ≤ τ * ∫⁻ o, X o ∂Q +
      τ⁻¹ ^ N * ((∫⁻ o, X o ^ p ∂Q) ^ (1 / p) *
        (∫⁻ o, ((H o ^ k) ^ (N + 1)) ^ q ∂Q) ^ (1 / q)) := by
  have key : ∀ x : ℝ≥0∞, x ≤ τ + τ⁻¹ ^ N * x ^ (N + 1) := by
    intro x
    rcases le_or_gt x τ with h | h
    · exact h.trans le_self_add
    refine le_trans ?_ le_add_self
    have h1 : 1 ≤ τ⁻¹ * x := by
      rw [← ENNReal.inv_mul_cancel hτ hτ']
      exact mul_le_mul_right h.le _
    have h2 : τ⁻¹ ^ N * x ^ (N + 1) = (τ⁻¹ * x) ^ N * x := by
      rw [mul_pow, pow_succ, mul_assoc]
    rw [h2]
    exact le_mul_of_one_le_left zero_le (one_le_pow₀ h1)
  have hHk : Measurable fun o => (H o ^ k) ^ (N + 1) := (hH.pow_const k).pow_const _
  have h1 : ∀ o, H o ^ k * X o ≤ τ * X o + τ⁻¹ ^ N * (X o * (H o ^ k) ^ (N + 1)) := by
    intro o
    refine (mul_le_mul_left (key (H o ^ k)) _).trans_eq ?_
    ring
  refine (lintegral_mono h1).trans ?_
  have h2 : Measurable fun o => X o * (H o ^ k) ^ (N + 1) := hX.mul hHk
  rw [lintegral_add_left (hX.const_mul τ), lintegral_const_mul _ hX, lintegral_const_mul _ h2]
  refine add_le_add_right (mul_le_mul_right ?_ _) _
  exact ENNReal.lintegral_mul_le_Lp_mul_Lq Q hpq hX.aemeasurable hHk.aemeasurable

/-! ## Derivatives in the coordinates of a matrix -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem coordDeriv_cons (L : Mat d) {k : ℕ} (i : Fin d) (j : Fin k → Fin d) {f : Vec d → E}
    (hf : ContDiff ℝ ∞ f) (x : Vec d) :
    coordDeriv L (Fin.cons i j : Fin (k + 1) → Fin d) f x =
      fderiv ℝ (coordDeriv L j f) x (L *ᵥ Pi.single i 1) := by
  have e : coordDeriv L j f =
      fun y => iteratedFDeriv ℝ k f y fun m => L *ᵥ Pi.single (j m) 1 :=
    funext (coordDeriv_eq_apply L j hf)
  have hd : Differentiable ℝ (iteratedFDeriv ℝ k f) :=
    hf.differentiable_iteratedFDeriv (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top k))
  rw [coordDeriv_eq_apply L _ hf, e, fderiv_continuousMultilinear_apply_const_apply (hd x),
    iteratedFDeriv_succ_apply_left]
  rfl

theorem iteratedFDeriv_cast {a b : ℕ} (h : a = b) (f : Vec d → E) (x : Vec d)
    (w : Fin b → Vec d) :
    iteratedFDeriv ℝ b f x w = iteratedFDeriv ℝ a f x fun i => w (i.cast h) := by
  subst h
  rfl

/-- A derivative of a derivative is a derivative. -/
theorem exists_coordDeriv_comp (L : Mat d) {k : ℕ} (j : Fin k → Fin d) {f : Vec d → E}
    (hf : ContDiff ℝ ∞ f) : ∀ {m : ℕ} (J : Fin m → Fin d), ∃ j' : Fin (m + k) → Fin d,
      coordDeriv L J (coordDeriv L j f) = coordDeriv L j' f := by
  have hg : ContDiff ℝ ∞ (coordDeriv L j f) := contDiff_coordDeriv L j hf
  intro m
  induction m with
  | zero =>
    intro J
    refine ⟨fun i => j (i.cast (Nat.zero_add k)), funext fun x => ?_⟩
    rw [coordDeriv_zero, coordDeriv_eq_apply L j hf, coordDeriv_eq_apply L _ hf]
    exact iteratedFDeriv_cast (Nat.zero_add k) f x fun t => L *ᵥ Pi.single (j t) 1
  | succ m ih =>
    intro J
    obtain ⟨j', hj'⟩ := ih (Fin.tail J)
    refine ⟨fun i => (Fin.cons (J 0) j' : Fin (m + k + 1) → Fin d)
      (i.cast (Nat.succ_add m k)), funext fun x => ?_⟩
    have e : coordDeriv L J (coordDeriv L j f) x =
        coordDeriv L (Fin.cons (J 0) j' : Fin (m + k + 1) → Fin d) f x := by
      conv_lhs => rw [← Fin.cons_self_tail J]
      rw [coordDeriv_cons L _ _ hg, hj', coordDeriv_cons L _ _ hf]
    rw [e, coordDeriv_eq_apply L _ hf, coordDeriv_eq_apply L _ hf]
    exact iteratedFDeriv_cast (Nat.succ_add m k) f x
      fun t => L *ᵥ Pi.single ((Fin.cons (J 0) j' : Fin (m + k + 1) → Fin d) t) 1

/-- Unit derivatives are bounded by the derivatives in the coordinates of `L`. -/
theorem enorm_coordDeriv_one_le {L : Mat d} (hL : L.PosDef) (hrad : HasRadiusGE L 1) {k : ℕ}
    (j : Fin k → Fin d) {f : Vec d → E} (hf : ContDiff ℝ ∞ f) (y : Vec d) :
    ‖coordDeriv 1 j f y‖ₑ ≤ ∑ j' : Fin k → Fin d, ‖coordDeriv L j' f y‖ₑ := by
  have e : ∀ i : Fin k, (1 : Mat d) *ᵥ Pi.single (j i) 1 =
      ∑ l, L⁻¹ l (j i) • (L *ᵥ Pi.single l 1) := by
    intro i
    have h1 : L⁻¹ *ᵥ Pi.single (j i) 1 = ∑ l, L⁻¹ l (j i) • (Pi.single l 1 : Vec d) := by
      rw [mulVec_single_one]
      exact pi_eq_sum_univ' _
    have h2 : (1 : Mat d) *ᵥ Pi.single (j i) 1 = L *ᵥ (L⁻¹ *ᵥ Pi.single (j i) 1) := by
      rw [mulVec_mulVec, mul_nonsing_inv L (isUnit_iff_ne_zero.2 hL.det_pos.ne')]
    rw [h2, h1, mulVec_sum]
    simp only [mulVec_smul]
  have h : coordDeriv 1 j f y =
      ∑ j' : Fin k → Fin d, (∏ i, L⁻¹ (j' i) (j i)) • coordDeriv L j' f y := by
    rw [coordDeriv_eq_apply _ _ hf]
    simp only [e, coordDeriv_eq_apply L _ hf]
    rw [← ContinuousMultilinearMap.coe_coe, MultilinearMap.map_sum]
    exact Finset.sum_congr rfl fun j' _ => MultilinearMap.map_smul_univ _ _ _
  rw [h]
  refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun j' _ => ?_)
  rw [enorm_smul]
  refine mul_le_of_le_one_left zero_le ?_
  rw [← ofReal_norm, ENNReal.ofReal_le_one, Real.norm_eq_abs, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => X6.abs_inv_apply_le hL hrad _ _

/-! ## Suprema over cells -/

/-- `sup_{C(a)} |f|`. -/
@[expose] noncomputable def cellSupE (f : Vec d → E) (a : Vec d) : ℝ≥0∞ := ⨆ y ∈ cellAt a, ‖f y‖ₑ

omit [NormedSpace ℝ E] in
theorem enorm_le_cellSupE (f : Vec d → E) {a y : Vec d} (hy : y ∈ cellAt a) :
    ‖f y‖ₑ ≤ cellSupE f a :=
  le_iSup₂ (f := fun y _ => ‖f y‖ₑ) y hy

omit [NormedSpace ℝ E] in
theorem measurable_cellSupE [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : Ω → Vec d → E} (hf : ∀ o, Continuous (f o)) (hm : ∀ y, Measurable fun o => f o y) :
    Measurable fun p : Ω × Vec d => cellSupE (f p.1) p.2 := by
  obtain ⟨Q, hQc, hQd⟩ := TopologicalSpace.exists_countable_dense (closedCell d)
  have hmem : ∀ (a : Vec d) (q : closedCell d), a + (q : Vec d) ∈ cellAt a := fun a q => by
    rw [mem_cellAt, add_sub_cancel_left]
    exact q.2
  have e : (fun p : Ω × Vec d => cellSupE (f p.1) p.2) =
      fun p => ⨆ q ∈ Q, ‖f p.1 (p.2 + (q : Vec d))‖ₑ := by
    funext p
    refine le_antisymm (iSup₂_le fun y hy => ?_) (iSup₂_le fun q _ =>
      enorm_le_cellSupE _ (hmem p.2 q))
    have hcl : IsClosed {q : closedCell d |
        ‖f p.1 (p.2 + (q : Vec d))‖ₑ ≤ ⨆ q ∈ Q, ‖f p.1 (p.2 + (q : Vec d))‖ₑ} :=
      isClosed_le (((hf p.1).comp (continuous_const.add continuous_subtype_val)).enorm)
        continuous_const
    have hsub : Q ⊆ {q : closedCell d |
        ‖f p.1 (p.2 + (q : Vec d))‖ₑ ≤ ⨆ q ∈ Q, ‖f p.1 (p.2 + (q : Vec d))‖ₑ} :=
      fun q hq => le_iSup₂ (f := fun (q : closedCell d) _ => ‖f p.1 (p.2 + (q : Vec d))‖ₑ) q hq
    have h := closure_minimal hsub hcl (hQd ⟨y - p.2, mem_cellAt.1 hy⟩)
    simpa using h
  rw [e]
  refine Measurable.biSup Q hQc fun q _ => ?_
  have h := TrialLoad.measurable_uncurry_of_continuous hf hm
  exact ((h.comp (measurable_fst.prodMk (measurable_snd.add_const (q : Vec d))) :)).enorm

/-- **The supremum over a cell** of a derivative, in mean square. -/
theorem exists_supMoment (d k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω]
    {Q : Measure Ω} [SFinite Q] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {g : Ω → Vec d → E}, (∀ o, ContDiff ℝ ∞ (g o)) → (∀ y, Measurable fun o => g o y) →
    ∀ {L : Mat d}, L.PosDef → HasRadiusGE L 1 → ∀ {W : Ω → ℝ≥0∞}, Measurable W → ∀ {T : ℝ≥0∞},
    (∀ m ≤ k + d, ∀ (j : Fin m → Fin d) (y : Vec d),
      ∫⁻ o, W o * ‖coordDeriv L j (g o) y‖ₑ ^ 2 ∂Q ≤ T) →
    ∀ i ≤ k, ∀ (j : Fin i → Fin d) (a : Vec d),
      ∫⁻ o, W o * cellSupE (coordDeriv L j (g o)) a ^ 2 ∂Q ≤ ENNReal.ofReal C * T := by
  set c₀ : ℝ := ((2 : ℝ) ^ d * Fintype.card (DerivIndex d)) ^ 2 with hc₀
  set N : ℝ := ((d : ℝ) + 1) ^ d with hN
  refine ⟨c₀ * N ^ 2, by positivity, ?_⟩
  intro Ω _ Q _ E _ _ _ _ _ _ g hg hm L hL hrad W hW T hT i hi j a
  set f : Ω → Vec d → E := fun o => coordDeriv L j (g o) with hf
  have hfs : ∀ o, ContDiff ℝ ∞ (f o) := fun o => contDiff_coordDeriv L j (hg o)
  have hfm : ∀ y, Measurable fun o => f o y := fun y => measurable_coordDeriv L hg hm j y
  have hQ' : SFinite (Q.withDensity W) := inferInstance
  have hdens : ∀ h : Ω → ℝ≥0∞, Measurable h →
      ∫⁻ o, h o ∂Q.withDensity W = ∫⁻ o, W o * h o ∂Q := fun h hh =>
    lintegral_withDensity_eq_lintegral_mul Q hW hh
  have hM : ∀ (I : DerivIndex d), ∀ y ∈ cellAt a,
      ∫⁻ o, ‖coordDeriv 1 I.2 (f o) y‖ₑ ^ (2 : ℝ) ∂Q.withDensity W ≤
        ENNReal.ofReal (N ^ 2) * T := by
    rintro ⟨m, J⟩ y -
    have hmd : (m : ℕ) ≤ d := by omega
    have hD : ∀ J' : Fin m → Fin d, ∫⁻ o, W o * ‖coordDeriv L J' (f o) y‖ₑ ^ 2 ∂Q ≤ T := by
      intro J'
      have h1 : ∀ o, ∃ j' : Fin (m + i) → Fin d, coordDeriv L J' (f o) =
          coordDeriv L j' (g o) := fun o => exists_coordDeriv_comp L j (hg o) J'
      rcases isEmpty_or_nonempty Ω with h | ⟨⟨o₀⟩⟩
      · simp [lintegral_of_isEmpty]
      have h2 : ∃ j' : Fin (m + i) → Fin d, ∀ o, coordDeriv L J' (f o) = coordDeriv L j' (g o) := by
        clear h1
        have key : ∀ {m' : ℕ} (J'' : Fin m' → Fin d), ∃ j' : Fin (m' + i) → Fin d,
            ∀ o, coordDeriv L J'' (f o) = coordDeriv L j' (g o) := by
          intro m'
          induction m' with
          | zero =>
            intro J''
            refine ⟨fun t => j (t.cast (Nat.zero_add i)), fun o => funext fun x => ?_⟩
            rw [coordDeriv_zero, hf]
            change coordDeriv L j (g o) x = _
            rw [coordDeriv_eq_apply L j (hg o), coordDeriv_eq_apply L _ (hg o)]
            exact iteratedFDeriv_cast (Nat.zero_add i) (g o) x fun t => L *ᵥ Pi.single (j t) 1
          | succ m' ih =>
            intro J''
            obtain ⟨j', hj'⟩ := ih (Fin.tail J'')
            refine ⟨fun t => (Fin.cons (J'' 0) j' : Fin (m' + i + 1) → Fin d)
              (t.cast (Nat.succ_add m' i)), fun o => funext fun x => ?_⟩
            have e : coordDeriv L J'' (f o) x =
                coordDeriv L (Fin.cons (J'' 0) j' : Fin (m' + i + 1) → Fin d) (g o) x := by
              conv_lhs => rw [← Fin.cons_self_tail J'']
              rw [coordDeriv_cons L _ _ (hfs o), hj' o, coordDeriv_cons L _ _ (hg o)]
            rw [e, coordDeriv_eq_apply L _ (hg o), coordDeriv_eq_apply L _ (hg o)]
            exact iteratedFDeriv_cast (Nat.succ_add m' i) (g o) x
              fun t => L *ᵥ Pi.single ((Fin.cons (J'' 0) j' : Fin (m' + i + 1) → Fin d) t) 1
        exact key J'
      obtain ⟨j', hj'⟩ := h2
      simp only [hj']
      exact hT (m + i) (by omega) j' y
    have hmeas : ∀ J' : Fin m → Fin d, Measurable fun o => ‖coordDeriv L J' (f o) y‖ₑ := fun J' =>
      (measurable_coordDeriv L hfs hfm J' y).enorm
    have hpt : ∀ o, ‖coordDeriv 1 J (f o) y‖ₑ ^ 2 ≤
        ENNReal.ofReal N * ∑ J' : Fin m → Fin d, ‖coordDeriv L J' (f o) y‖ₑ ^ 2 := by
      intro o
      refine (pow_le_pow_left' (enorm_coordDeriv_one_le hL hrad J (hfs o) y) 2).trans ?_
      refine (X6.sq_sum_le_card_mul _ _).trans (mul_le_mul_left ?_ _)
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        ← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      push_cast
      refine (pow_le_pow_left₀ (Nat.cast_nonneg d) (le_add_of_nonneg_right zero_le_one) m).trans ?_
      exact pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg d)) hmd
    have hcd : Measurable fun o => ‖coordDeriv 1 J (f o) y‖ₑ :=
      (measurable_coordDeriv 1 hfs hfm J y).enorm
    simp only [ENNReal.rpow_two]
    rw [hdens _ (hcd.pow_const 2)]
    refine (lintegral_mono fun o => mul_le_mul_right (hpt o) (W o)).trans ?_
    have e : ∀ o, W o * (ENNReal.ofReal N *
          ∑ J' : Fin m → Fin d, ‖coordDeriv L J' (f o) y‖ₑ ^ 2) =
        ENNReal.ofReal N * ∑ J' : Fin m → Fin d, W o * ‖coordDeriv L J' (f o) y‖ₑ ^ 2 :=
      fun o => by rw [← Finset.mul_sum]; ring
    have hsm : ∀ J' : Fin m → Fin d,
        Measurable fun o => W o * ‖coordDeriv L J' (f o) y‖ₑ ^ 2 := fun J' =>
      hW.mul ((hmeas J').pow_const 2)
    rw [lintegral_congr e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_finsetSum _ fun J' _ => hsm J']
    refine (mul_le_mul_right (Finset.sum_le_sum fun J' _ => hD J') _).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, sq, ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left (mul_le_mul_right ?_ _) _
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    refine (pow_le_pow_left₀ (Nat.cast_nonneg d) (le_add_of_nonneg_right zero_le_one) m).trans ?_
    exact pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg d)) hmd
  have hsup := lintegral_iSup_cell_sq_le (Q := Q.withDensity W) hfs hfm hM
  have hsm : Measurable fun o => cellSupE (f o) a := by
    have h1 : Measurable fun p : Ω × Vec d => cellSupE (f p.1) p.2 :=
      measurable_cellSupE (f := f) (fun o => (hfs o).continuous) hfm
    exact (h1.comp (measurable_prodMk_right (y := a)) :)
  simp only [ENNReal.rpow_two] at hsup
  change ∫⁻ o, W o * cellSupE (f o) a ^ 2 ∂Q ≤ _
  rw [← hdens _ (hsm.pow_const 2)]
  refine hsup.trans_eq ?_
  have e : ((2 : ℝ≥0∞) ^ d * Fintype.card (DerivIndex d)) ^ 2 = ENNReal.ofReal c₀ := by
    rw [hc₀, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  rw [e, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ c₀)]

end HDHC.X8
