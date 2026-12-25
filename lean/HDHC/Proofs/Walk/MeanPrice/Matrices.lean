module

public import HDHC.Proofs.Walk.StationaryCancellation.Pairs
public import HDHC.Proofs.Network.PriceExchange
public import Mathlib.Analysis.Matrix.PosDef

/-!
# The matrices `T_U`, `K_U`

Helpers of packet W10 for nodes (6.20)-(6.23).

* The price of `X_U` and of `X_U^♯` on one cell.
* For a forward solution `u` of slope `p` and an adjoint solution `w` of slope `r` the mean currents
  satisfy `p · 𝔼j(w) = 𝔼j(u) · r`, since the pairing of `(u, h_u)` and `(w, -h_w)` vanishes on
  each cell. So the mean currents are `D p` and `D^T r` for one matrix `D`, without any uniqueness
  of the solutions. `T` and `K` are the symmetric and the skew part of `D`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.WalkW10

/-! ## One cell -/

section Cell

variable {X : Type} [Fintype X] {A : Matrix X X ℝ}

/-- The values on one cell of the pairs `X_U` and `X_U^♯`, from the exchange of a pair. -/
theorem price_exchange_pair (hn : IsNetwork A) (hi : IsIrreducible A) (fp fm : X → ℝ) :
    IsZeroTotal (A *ᵥ fp - Aᵀ *ᵥ fm) ∧ IsZeroTotal (A *ᵥ fp + Aᵀ *ᵥ fm) ∧
      price A (fp + fm) (A *ᵥ fp - Aᵀ *ᵥ fm) = 2 * energy A fp + 2 * energy A fm ∧
      price A (fp - fm) (A *ᵥ fp + Aᵀ *ᵥ fm) = 2 * energy A fp + 2 * energy A fm := by
  have htot : ∀ (B : Matrix X X ℝ), IsNetwork B → ∀ v, ∑ x, (B *ᵥ v) x = 0 := by
    intro B hB v
    simp only [mulVec, dotProduct]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, hB.col_sum]
  have h1 : IsZeroTotal (A *ᵥ fp - Aᵀ *ᵥ fm) := by
    simp only [IsZeroTotal, Pi.sub_apply, Finset.sum_sub_distrib, htot A hn,
      htot Aᵀ hn.transpose, sub_self]
  have h2 : IsZeroTotal (A *ᵥ fp + Aᵀ *ᵥ fm) := by
    simp only [IsZeroTotal, Pi.add_apply, Finset.sum_add_distrib, htot A hn,
      htot Aᵀ hn.transpose, add_zero]
  have hs : symPart A *ᵥ (fp - fm) = (A *ᵥ fp - Aᵀ *ᵥ fm) - antiPart A *ᵥ (fp + fm) := by
    simp only [symPart, antiPart, smul_mulVec, add_mulVec, sub_mulVec, mulVec_add, mulVec_sub]
    module
  obtain ⟨-, -, -, -, h3, h4⟩ := PriceExchange.proof X A hn hi (fp + fm)
    (A *ᵥ fp - Aᵀ *ᵥ fm) (fp - fm) fp fm h1 hs (by module) (by module)
  exact ⟨h1, h2, h4, h3.trans h4⟩

end Cell

/-- The integral of a real function is at most the integral of its positive part. -/
theorem ofReal_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : Integrable f μ) : ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  refine (ENNReal.ofReal_le_ofReal (integral_mono hf hf.pos_part fun x =>
    le_max_left _ _)).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hf.pos_part (ae_of_all _ fun x => le_max_right _ _)]
  refine (lintegral_congr fun x => ?_).le
  rcases le_total (f x) 0 with h | h
  · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
  · rw [max_eq_left h]

/-! ## The mean currents -/

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst}
  {K U c₀ : ℝ}

theorem cellE_transpose (A : (Fin d → ℤ) → CellMap d n) (z : Fin d → ℤ) (v : Contact d n → ℝ) :
    cellE (fun z => (A z)ᵀ) z v = cellE A z v :=
  pairing_transpose _ _ _

theorem meanEnergy_transpose (v : Sample d S → Contact d n → ℝ) :
    E.transpose.meanEnergy v = E.meanEnergy v :=
  lintegral_congr fun x => congrArg ENNReal.ofReal (cellE_transpose (E.field x) 0 (v x))

theorem measurable_cellE (hE : E.IsEnvironment s K U) (z : Fin d → ℤ)
    {v : Sample d S → Contact d n → ℝ} (hv : ∀ y, Measurable fun x => v x y) :
    Measurable fun x => cellE (E.field x) z (v x) := by
  simp only [cellE, energy, pairing_eq_dotProduct, dotProduct, mulVec, cellVolt]
  refine Finset.measurable_sum _ fun a _ => (hv _).mul (Finset.measurable_sum _ fun b _ => ?_)
  exact ((hE.measurable_map a b).comp (measurable_pi_apply z)).mul (hv _)

theorem ae_regular (hE : E.IsEnvironment s K U) :
    ∀ᵐ x ∂E.law, ∀ z, IsNetwork (E.field x z) ∧ IsIrreducible (E.field x z) :=
  hE.isNetworkField.mono fun _ hx z => ⟨(hx.regular z).isNetwork, (hx.regular z).isIrreducible⟩

variable [StandardBorelSpace S] (hsp : StationaryParts.Stmt) (hd : 1 ≤ d) (hK : 1 ≤ K)
  (hU : 1 ≤ U) (hE : E.IsEnvironment s K U)

include hsp hd hK hU hE in
/-- `p · 𝔼 j(w) = 𝔼 j(u) · r` for a forward solution `u` and an adjoint solution `w`. -/
theorem reciprocity {p r : Vec d} {u w : Sample d S → Contact d n → ℝ}
    (hu : E.IsSolution U p u) (hw : E.transpose.IsSolution U r w) :
    vecDot p (∫ x, cellMoment (E.transpose.physCurrent U w x 0) ∂E.law) =
      vecDot (∫ x, cellMoment (E.physCurrent U u x 0) ∂E.law) r := by
  have hY := isStationaryPair_smul (show IsStationaryPair E.law r w
    (E.transpose.physCurrent U w) from hw) 1 (-1)
  rw [one_smul, one_smul] at hY
  have h := (pairing_mean hsp hd hK hU hE hu hY).2
  have h0 : ∀ x, pairPairing (cellVolt (u x) 0) (E.physCurrent U u x 0) (cellVolt (w x) 0)
      (((-1 : ℝ) • E.transpose.physCurrent U w) x 0) = 0 := by
    intro x
    have h1 : ((-1 : ℝ) • E.transpose.physCurrent U w) x 0 =
        -(√U • ((E.field x 0)ᵀ *ᵥ cellVolt (w x) 0)) := neg_one_smul ℝ _
    have h2 : E.physCurrent U u x 0 = √U • (E.field x 0 *ᵥ cellVolt (u x) 0) := rfl
    rw [pairPairing, h1, h2, dotProduct_neg, dotProduct_smul, smul_dotProduct,
      mulVec_transpose, dotProduct_comm (cellVolt (u x) 0), ← dotProduct_mulVec,
      dotProduct_comm (cellVolt (w x) 0), neg_add_cancel]
  have h3 : ∫ x, cellMoment (((-1 : ℝ) • E.transpose.physCurrent U w) x 0) ∂E.law =
      -∫ x, cellMoment (E.transpose.physCurrent U w x 0) ∂E.law := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    funext i
    simp [cellMoment, Finset.sum_neg_distrib]
  simp only [h0, integral_zero, h3] at h
  simp only [vecDot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] at h ⊢
  linarith

include hsp hd hK hU hE in
/-- `p · 𝔼 j(u) = √U 𝒟(u)`, for the currents of any field of maps under the law of `E`. It is used
for `𝖠` and for `𝖠^T`. -/
theorem energy_current (F : Sample d S → (Fin d → ℤ) → CellMap d n)
    (hF : ∀ᵐ x ∂E.law, IsNetwork (F x 0)) {p : Vec d} {u : Sample d S → Contact d n → ℝ}
    (hu : IsStationaryPair E.law p u fun x z => √U • (F x z *ᵥ cellVolt (u x) z)) :
    ENNReal.ofReal (vecDot p (∫ x, cellMoment (√U • (F x 0 *ᵥ cellVolt (u x) 0)) ∂E.law)) =
      ENNReal.ofReal (√U) * ∫⁻ x, ENNReal.ofReal (cellE (F x) 0 (u x)) ∂E.law := by
  obtain ⟨hint, h⟩ := pairing_mean hsp hd hK hU hE hu hu
  have hsU : (0 : ℝ) < √U := Real.sqrt_pos.2 (by linarith)
  have h0 : ∀ x, pairPairing (cellVolt (u x) 0) (√U • (F x 0 *ᵥ cellVolt (u x) 0))
      (cellVolt (u x) 0) (√U • (F x 0 *ᵥ cellVolt (u x) 0)) =
        2 * √U * cellE (F x) 0 (u x) := by
    intro x
    rw [pairPairing, dotProduct_comm (√U • _), cellE, energy, pairing_eq_dotProduct,
      dotProduct_smul, smul_eq_mul]
    ring
  simp only [h0] at hint h
  have hint' : Integrable (fun x => √U * cellE (F x) 0 (u x)) E.law := by
    refine (hint.const_mul (1 / 2)).congr (ae_of_all _ fun x => ?_)
    ring
  have h1 : ∫ x, √U * cellE (F x) 0 (u x) ∂E.law =
      vecDot p (∫ x, cellMoment (√U • (F x 0 *ᵥ cellVolt (u x) 0)) ∂E.law) := by
    have h2 : ∫ x, 2 * √U * cellE (F x) 0 (u x) ∂E.law =
        2 * ∫ x, √U * cellE (F x) 0 (u x) ∂E.law := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    have h3 : ∀ a b : Vec d, vecDot a b = vecDot b a := fun a b => by
      simp only [vecDot, mul_comm]
    rw [h2, h3 _ p] at h
    linarith
  have hnn : 0 ≤ᵐ[E.law] fun x => √U * cellE (F x) 0 (u x) := by
    filter_upwards [hF] with x hx
    exact mul_nonneg hsU.le (hx.energy_nonneg _)
  rw [← h1, ofReal_integral_eq_lintegral_ofReal hint' hnn,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun x => ENNReal.ofReal_mul hsU.le

/-! ## The matrices -/

theorem symm_eq_zero_of_form {M : Mat d} (hs : Mᵀ = M) (h : ∀ x : Vec d, x ⬝ᵥ M *ᵥ x = 0) :
    M = 0 := by
  have h1 : ∀ i j, Pi.single i (1 : ℝ) ⬝ᵥ M *ᵥ Pi.single j 1 = M i j := fun i j => by
    rw [mulVec_single_one, single_one_dotProduct, col_apply]
  ext i j
  have h2 := h (Pi.single i 1 + Pi.single j 1)
  rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, h1, h1, h1, h1] at h2
  have h3 := h (Pi.single i 1)
  have h4 := h (Pi.single j 1)
  rw [h1] at h3 h4
  have h5 : M j i = M i j := by
    conv_lhs => rw [← hs]
    rfl
  rw [h3, h4, h5] at h2
  rw [Matrix.zero_apply]
  linarith

theorem posDef_transpose_eq {T : Mat d} (h : T.PosDef) : Tᵀ = T := by
  simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using h.isHermitian

theorem posDef_form_nonneg {T : Mat d} (h : T.PosDef) (x : Vec d) : 0 ≤ x ⬝ᵥ T *ᵥ x := by
  simpa using h.posSemidef.dotProduct_mulVec_nonneg x

include hsp hd hK hU hE in
/-- Existence and uniqueness of the matrices `T_U`, `K_U`. -/
theorem exists_unique_meanMatrix (hS : E.HasSolutions K U c₀) :
    ∃ T Km, E.IsMeanMatrix U T Km ∧ ∀ T' Km', E.IsMeanMatrix U T' Km' → T' = T ∧ Km' = Km := by
  have hsU : (0 : ℝ) < √U := Real.sqrt_pos.2 (by linarith)
  have hS1 := hS E (Set.mem_insert _ _)
  have hS2 := hS E.transpose (Set.mem_insert_of_mem _ rfl)
  choose u hu hul using hS1
  choose w hw _ using hS2
  set J : (Sample d S → Contact d n → ℝ) → Vec d :=
    fun u => ∫ x, cellMoment (E.physCurrent U u x 0) ∂E.law with hJ
  set J' : (Sample d S → Contact d n → ℝ) → Vec d :=
    fun w => ∫ x, cellMoment (E.transpose.physCurrent U w x 0) ∂E.law with hJ'
  set D : Mat d := Matrix.of fun j i => J' (w (Pi.single j 1)) i with hD
  have hsingle : ∀ (i : Fin d) (v : Vec d), vecDot v (Pi.single i 1) = v i := fun i v => by
    simp [vecDot, Pi.single_apply]
  have hsingle' : ∀ (i : Fin d) (v : Vec d), vecDot (Pi.single i 1) v = v i := fun i v => by
    simp [vecDot, Pi.single_apply]
  have hfw : ∀ p v, E.IsSolution U p v → J v = D *ᵥ p := by
    intro p v hv
    funext j
    have h := reciprocity hsp hd hK hU hE hv (hw (Pi.single j 1))
    rw [hsingle] at h
    rw [show J v j = _ from h.symm]
    simp only [vecDot, mulVec, dotProduct, hD, of_apply, mul_comm, hJ']
  have hbw : ∀ r v, E.transpose.IsSolution U r v → J' v = Dᵀ *ᵥ r := by
    intro r v hv
    funext i
    have h := reciprocity hsp hd hK hU hE (hu (Pi.single i 1)) hv
    rw [hsingle'] at h
    rw [show J' v i = _ from h]
    have h2 := hfw _ _ (hu (Pi.single i 1))
    simp only [hJ] at h2
    rw [h2, mulVec_single_one]
    simp only [vecDot, mulVec, dotProduct, col_apply, transpose_apply]
  set T : Mat d := (1 / 2 : ℝ) • (D + Dᵀ) with hT
  set Km : Mat d := (1 / 2 : ℝ) • (D - Dᵀ) with hKm
  have hTs : Tᵀ = T := by
    rw [hT, transpose_smul, transpose_add, transpose_transpose, add_comm]
  have hKs : Kmᵀ = -Km := by
    rw [hKm, transpose_smul, transpose_sub, transpose_transpose, ← smul_neg, neg_sub]
  have hsum : T + Km = D := by rw [hT, hKm]; module
  have hsub : T - Km = Dᵀ := by rw [hT, hKm]; module
  have hDT : ∀ p : Vec d, p ⬝ᵥ Dᵀ *ᵥ p = p ⬝ᵥ D *ᵥ p := fun p => by
    rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
  have hTform : ∀ p : Vec d, p ⬝ᵥ T *ᵥ p = p ⬝ᵥ D *ᵥ p := fun p => by
    rw [hT, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, hDT, smul_eq_mul]
    ring
  have henergy : ∀ p v, E.IsSolution U p v →
      ENNReal.ofReal (p ⬝ᵥ T *ᵥ p) = ENNReal.ofReal (√U) * E.meanEnergy v := by
    intro p v hv
    have h := energy_current hsp hd hK hU hE E.field
      ((ae_regular hE).mono fun x hx => (hx 0).1) hv
    rw [hTform, ← hfw p v hv]
    exact h
  have henergy' : ∀ p v, E.transpose.IsSolution U p v →
      ENNReal.ofReal (p ⬝ᵥ T *ᵥ p) = ENNReal.ofReal (√U) * E.transpose.meanEnergy v := by
    intro p v hv
    have h := energy_current hsp hd hK hU hE E.transpose.field
      ((ae_regular hE).mono fun x hx => (hx 0).1.transpose) hv
    rw [hTform, ← hDT, ← hbw p v hv]
    exact h
  have hpos : T.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, hTs]
    rw [star_trivial, ← ENNReal.ofReal_pos, henergy x _ (hu x)]
    refine ENNReal.mul_pos (ENNReal.ofReal_pos.2 hsU).ne' fun h0 => ?_
    have h1 := hul x
    rw [h0, mul_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h1
    refine hx (dotProduct_self_eq_zero.1 (le_antisymm h1 ?_))
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hmean : E.IsMeanMatrix U T Km :=
    { posDef := hpos
      skew := hKs
      current := fun p v hv => by rw [hsum]; exact hfw p v hv
      current_transpose := fun p v hv => by rw [hsub]; exact hbw p v hv
      energy := by
        intro E' hE' p v hv
        rcases hE' with h | h
        · subst h; exact henergy p v hv
        · rw [Set.mem_singleton_iff] at h; subst h; exact henergy' p v hv }
  refine ⟨T, Km, hmean, fun T' Km' h' => ?_⟩
  have hTeq : T' = T := by
    refine sub_eq_zero.1 (symm_eq_zero_of_form ?_ fun x => ?_)
    · rw [transpose_sub, posDef_transpose_eq h'.posDef, hTs]
    have h1 := h'.energy E (Set.mem_insert _ _) x _ (hu x)
    rw [← henergy x _ (hu x), ENNReal.ofReal_eq_ofReal_iff (posDef_form_nonneg h'.posDef x)
      (posDef_form_nonneg hpos x)] at h1
    rw [sub_mulVec, dotProduct_sub, h1, sub_self]
  refine ⟨hTeq, ?_⟩
  have h1 : T' + Km' = T + Km := by
    refine Matrix.toLin'.injective (LinearMap.ext fun p => ?_)
    rw [toLin'_apply, toLin'_apply, hsum, ← h'.current p _ (hu p)]
    exact hfw p _ (hu p)
  rw [hTeq] at h1
  exact add_left_cancel h1

end HDHC.WalkW10
