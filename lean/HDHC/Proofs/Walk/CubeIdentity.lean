module

public import HDHC.Statements.Walk.CubeIdentity
public import HDHC.Proofs.Walk.MeanPrice
public import HDHC.Proofs.Cube.PriceForm

/-!
# The quadratic identity on a cube: proof

Target `HDHC.CubeIdentity.Stmt`. It takes the statement of integration by parts `StationaryParts` as
a hypothesis.

On each cell the price is the value of a symmetric bilinear form on currents of total zero, and its
cross term with `X_U` is the pairing with `X_U^♯`. The sum over the cells of the pairing of
`X_U^♯` with `Y - Y_b`, where `Y_b` is the flat pair of the load, vanishes on each sample: at an
exterior terminal the two pairs agree, at an interior one the two cells give opposite terms. The
pairing of `X_U^♯` with `Y_b - X_U` has mean zero since both pairs have the load `b`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

namespace WalkW10

variable {d n : ℕ}

/-- The cross term of the price with the pair `X_U` is the pairing with `X_U^♯`. -/
theorem priceForm_exchange {X : Type*} [Fintype X] [DecidableEq X] {A : Matrix X X ℝ}
    (hn : IsNetwork A) (hi : IsIrreducible A) (fp fm w k : X → ℝ) (hk : IsZeroTotal k) :
    CubeQ1.priceForm A (fp + fm, A *ᵥ fp - Aᵀ *ᵥ fm) (w, k) =
      pairPairing (fp - fm) (A *ᵥ fp + Aᵀ *ᵥ fm) w k := by
  have htr : ∀ a b : X → ℝ, a ⬝ᵥ Aᵀ *ᵥ b = b ⬝ᵥ A *ᵥ a := fun a b => by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have hs : A *ᵥ fp - Aᵀ *ᵥ fm - antiPart A *ᵥ (fp + fm) = symPart A *ᵥ (fp - fm) := by
    simp only [symPart, antiPart, smul_mulVec, add_mulVec, sub_mulVec, mulVec_add, mulVec_sub]
    module
  have hκ : IsZeroTotal (k - antiPart A *ᵥ w) :=
    PriceN2.isZeroTotal_sub hk (PriceN2.isZeroTotal_antiPart_mulVec hn w)
  rw [CubeQ1.priceForm_apply]
  dsimp only
  have hsol : symPart A *ᵥ (fp - fm) ⬝ᵥ (CubeQ1.shifted A)⁻¹ *ᵥ (k - antiPart A *ᵥ w) =
      (fp - fm) ⬝ᵥ (k - antiPart A *ᵥ w) := by
    rw [dotProduct_comm, PriceN2.dot_symPart_comm A _ (fp - fm),
      CubeQ1.symPart_mulVec_inv hn hi hκ]
  rw [hs, hsol]
  simp only [pairPairing, symPart, antiPart, smul_mulVec, add_mulVec, sub_mulVec, mulVec_add,
    dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct, dotProduct_smul,
    smul_eq_mul, htr, dotProduct_comm (_ *ᵥ _)]
  simp only [mulVec_sub, dotProduct_sub]
  ring

/-- The pairing with the pair `X_U^♯` of an admissible pair and of the flat pair of the same load
have the same sum over the cells. -/
theorem sum_pairing_admissible {F : Finset (Fin d → ℤ)} {p q : Vec d}
    {f h : (Fin d → ℤ) → Terminal d n → ℝ} (H : IsAdmissiblePair F (p, q) f h)
    (v : Contact d n → ℝ) {k : (Fin d → ℤ) → Terminal d n → ℝ} (hk : IsCurrentField k) :
    ∑ z ∈ F, pairPairing (f z) (h z) (cellVolt v z) (k z) =
      ∑ z ∈ F, pairPairing (flatVolt p z) (flatCurrent q) (cellVolt v z) (k z) := by
  set g : (Fin d → ℤ) × Terminal d n → ℝ := fun y =>
    (f y.1 y.2 - flatVolt p y.1 y.2) * k y.1 y.2 +
      (h y.1 y.2 - flatCurrent q y.2) * v (glue y.1 y.2) with hg
  have hsum : ∑ z ∈ F, pairPairing (f z) (h z) (cellVolt v z) (k z) -
      ∑ z ∈ F, pairPairing (flatVolt p z) (flatCurrent q) (cellVolt v z) (k z) =
        ∑ y ∈ F ×ˢ Finset.univ, g y := by
    rw [Finset.sum_product, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [pairPairing, dotProduct, cellVolt, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, hg]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [← sub_eq_zero, hsum,
    ← Finset.sum_filter_of_ne (p := fun y => y.1 + y.2.step ∈ F)]
  swap
  · intro y hy hne
    by_contra hex
    have hz := (Finset.mem_product.1 hy).1
    apply hne
    simp only [hg, H.voltage_exterior _ hz _ hex, H.current_exterior _ hz _ hex, sub_self,
      zero_mul, add_zero]
  set D := (F ×ˢ (Finset.univ : Finset (Terminal d n))).filter
    (fun y => y.1 + y.2.step ∈ F) with hD
  have hmem : ∀ y ∈ D, (y.1 + y.2.step, y.2.opposite) ∈ D := by
    intro y hy
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h2, Finset.mem_univ _⟩, ?_⟩
    rw [step_opposite, add_neg_cancel_right]
    exact (Finset.mem_product.1 h1).1
  refine Finset.sum_involution (fun y _ => (y.1 + y.2.step, y.2.opposite)) (fun y hy => ?_)
    (fun y _ _ h => opposite_ne y.2 (congrArg Prod.snd h)) hmem (fun y _ => ?_)
  swap
  · refine Prod.ext ?_ (Terminal.opposite_opposite _)
    simp only [step_opposite, add_neg_cancel_right]
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
  have hz := (Finset.mem_product.1 h1).1
  obtain ⟨z, a⟩ := y
  have hfl : flatVolt p (z + a.step) a.opposite = flatVolt p z a := by
    have h3 := congrArg Contact.point (glue_step z a)
    rw [glue_point, glue_point] at h3
    simp only [flatVolt, h3]
  have hk' : k (z + a.step) a.opposite = -k z a := by
    have h3 := hk.2 (glue z a)
    rw [glueSum_glue] at h3
    linarith
  simp only [hg, H.voltage_shared z hz a h2, H.current_shared z hz a h2, hfl, hk',
    flatCurrent_opposite, glue_step]
  ring

end WalkW10

open WalkW10 in
theorem CubeIdentity.proof_of (hsp : StationaryParts.Stmt) : CubeIdentity.Stmt := by
  intro d s c₀ hd n S _ _ E K U hK hU hE hS T Km hM p q u₁ u₂ hu₁ hu₂ z₀ L f h _hL hfm hhm hadm
    P hfin
  have := hE.isProbabilityMeasure
  have hsU : (0 : ℝ) < √U := Real.sqrt_pos.2 (by linarith)
  obtain ⟨hX, hload, -, -, hmin⟩ :=
    (MeanPrice.proof_of hsp d s c₀ hd n S E K U hK hU hE hS).2 T Km hM p q u₁ u₂ hu₁ hu₂
  have hXs := isStationaryPair_add (show IsStationaryPair E.law _ u₁ (E.physCurrent U u₁) from hu₁)
    (isStationaryPair_smul
      (show IsStationaryPair E.law _ u₂ (E.transpose.physCurrent U u₂) from hu₂) (-1) 1)
  rw [neg_one_smul ℝ u₂, one_smul, ← sub_eq_add_neg] at hXs
  set h₁ := E.physCurrent U u₁ with hh₁
  set h₂ := E.transpose.physCurrent U u₂ with hh₂
  set F := cubeCells z₀ L with hF
  set M : ℝ := meanForm T Km p q with hMdef
  have hMF : 0 ≤ M := add_nonneg (posDef_form_nonneg hM.posDef _)
    (posDef_form_nonneg hM.posDef.inv _)
  have hFcard : F.card = L ^ d := by
    simp [hF, cubeCells, Fintype.card_piFinset]
  have hY := isStationaryPair_flat (Q := E.law) (n := n) p q
  have hqY : ∫ _ : Sample d S, cellMoment (flatCurrent q : Terminal d n → ℝ) ∂E.law = q := by
    rw [integral_const, probReal_univ, one_smul, cellMoment_flatCurrent]
  have hmX := (hmin _ _ hX hload).1
  have hmY := (hmin _ _ hY hqY).1
  -- the two pairings in every cell
  set JX : (Fin d → ℤ) → Sample d S → ℝ := fun z x =>
    pairPairing (cellVolt ((u₁ + u₂) x) z) ((h₁ - h₂) x z) (cellVolt ((u₁ - u₂) x) z)
      ((h₁ + h₂) x z) with hJX
  set JY : (Fin d → ℤ) → Sample d S → ℝ := fun z x =>
    pairPairing (flatVolt p z) (flatCurrent q) (cellVolt ((u₁ - u₂) x) z)
      ((h₁ + h₂) x z) with hJY
  have hflat : ∀ z : Fin d → ℤ,
      cellVolt (fun y : Contact d n => vecDot p y.point) z = flatVolt p z := by
    intro z
    funext a
    simp only [cellVolt, flatVolt, glue_point]
  have hIX : ∀ z, Integrable (JX z) E.law ∧ ∫ x, JX z x ∂E.law = M := by
    intro z
    obtain ⟨i, e⟩ := integral_pairing_cell hsp hd hK hU hE hX hXs z
    exact ⟨i, e.trans hmX⟩
  have hIY : ∀ z, Integrable (JY z) E.law ∧ ∫ x, JY z x ∂E.law = M := by
    intro z
    obtain ⟨i, e⟩ := integral_pairing_cell hsp hd hK hU hE hY hXs z
    simp only [hflat] at i e
    have h0 := hmY
    rw [hflat] at h0
    exact ⟨i, e.trans h0⟩
  -- the three prices in every cell
  set x_ : (Fin d → ℤ) → Sample d S → (Terminal d n → ℝ) × (Terminal d n → ℝ) := fun z x =>
    (cellVolt ((u₁ + u₂) x) z, (√U)⁻¹ • (h₁ - h₂) x z) with hx_
  set y_ : (Fin d → ℤ) → Sample d S → (Terminal d n → ℝ) × (Terminal d n → ℝ) := fun z x =>
    (f x z, (√U)⁻¹ • h x z) with hy_
  set Q : (Fin d → ℤ) → Sample d S → (Terminal d n → ℝ) × (Terminal d n → ℝ) →
      (Terminal d n → ℝ) × (Terminal d n → ℝ) → ℝ :=
    fun z x a b => CubeQ1.priceForm (E.field x z) a b with hQ
  set PX : Sample d S → ℝ := fun x => ∑ z ∈ F, (√U)⁻¹ * JX z x with hPX
  set R : Sample d S → ℝ := fun x => ∑ z ∈ F, (JY z x - JX z x) with hR
  set PY : Sample d S → ℝ := fun x => ∑ z ∈ F, Q z x (y_ z x) (y_ z x) with hPY
  set PW : Sample d S → ℝ :=
    fun x => ∑ z ∈ F, Q z x (y_ z x - x_ z x) (y_ z x - x_ z x) with hPW
  have hzero : ∀ k : Terminal d n → ℝ, IsZeroTotal k → IsZeroTotal ((√U)⁻¹ • k) := by
    intro k hk
    simp only [IsZeroTotal, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hk ⊢
    rw [hk, mul_zero]
  have hpt : ∀ᵐ x ∂E.law, PY x = PX x + 2 * (√U)⁻¹ * R x + PW x ∧ (∀ z ∈ F,
      0 ≤ Q z x (y_ z x) (y_ z x) ∧ 0 ≤ Q z x (y_ z x - x_ z x) (y_ z x - x_ z x) ∧
      unitPrice U (E.field x z) (f x z) (h x z) = Q z x (y_ z x) (y_ z x) ∧
      unitPrice U (E.field x z) (f x z - cellVolt ((u₁ + u₂) x) z) ((h - (h₁ - h₂)) x z) =
        Q z x (y_ z x - x_ z x) (y_ z x - x_ z x)) ∧ 0 ≤ PX x := by
    filter_upwards [ae_regular hE, hX.isCurrentField, hXs.isCurrentField, hadm] with x hreg hcX
      hcXs H
    have hzy : ∀ z ∈ F, IsZeroTotal (y_ z x).2 := fun z hz => hzero _ (H.zeroTotal z hz)
    have hzx : ∀ z, IsZeroTotal (x_ z x).2 := fun z => hzero _ (hcX.1 z)
    have hzw : ∀ z ∈ F, IsZeroTotal (y_ z x - x_ z x).2 := fun z hz =>
      PriceN2.isZeroTotal_sub (hzy z hz) (hzx z)
    -- the cross term
    have hcross : ∀ z, ∀ w k : Terminal d n → ℝ, IsZeroTotal k →
        Q z x (x_ z x) (w, k) = pairPairing (cellVolt ((u₁ - u₂) x) z)
          ((√U)⁻¹ • (h₁ + h₂) x z) w k := by
      intro z w k hk
      have e1 : h₁ x z = √U • (E.field x z *ᵥ cellVolt (u₁ x) z) := rfl
      have e2 : h₂ x z = √U • ((E.field x z)ᵀ *ᵥ cellVolt (u₂ x) z) := rfl
      have em : (√U)⁻¹ • (h₁ - h₂) x z = E.field x z *ᵥ cellVolt (u₁ x) z -
          (E.field x z)ᵀ *ᵥ cellVolt (u₂ x) z := by
        simp only [Pi.sub_apply, e1, e2, ← smul_sub, inv_smul_smul₀ hsU.ne']
      have ep : (√U)⁻¹ • (h₁ + h₂) x z = E.field x z *ᵥ cellVolt (u₁ x) z +
          (E.field x z)ᵀ *ᵥ cellVolt (u₂ x) z := by
        simp only [Pi.add_apply, e1, e2, ← smul_add, inv_smul_smul₀ hsU.ne']
      have hv : x_ z x = (cellVolt (u₁ x) z + cellVolt (u₂ x) z,
          E.field x z *ᵥ cellVolt (u₁ x) z - (E.field x z)ᵀ *ᵥ cellVolt (u₂ x) z) :=
        Prod.ext rfl em
      rw [hv, ep]
      exact priceForm_exchange (hreg z).1 (hreg z).2 _ _ w k hk
    have hpair : ∀ z (v w k : Terminal d n → ℝ),
        pairPairing v ((√U)⁻¹ • (h₁ + h₂) x z) w ((√U)⁻¹ • k) =
          (√U)⁻¹ * pairPairing w k v ((h₁ + h₂) x z) := by
      intro z v w k
      simp only [pairPairing, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      rw [dotProduct_comm v k, dotProduct_comm ((h₁ + h₂) x z) w]
      ring
    have hXX : ∀ z, Q z x (x_ z x) (x_ z x) = (√U)⁻¹ * JX z x := by
      intro z
      exact (hcross z _ _ (hzx z)).trans (hpair z _ _ _)
    have hXW : ∀ z ∈ F, Q z x (x_ z x) (y_ z x - x_ z x) =
        (√U)⁻¹ * (pairPairing (f x z) (h x z) (cellVolt ((u₁ - u₂) x) z) ((h₁ + h₂) x z) -
          JX z x) := by
      intro z hz
      have e : (y_ z x - x_ z x) = (f x z - cellVolt ((u₁ + u₂) x) z,
          (√U)⁻¹ • (h x z - (h₁ - h₂) x z)) := by
        refine Prod.ext rfl ?_
        simp only [hy_, hx_, Prod.snd_sub, smul_sub]
      have hk : IsZeroTotal ((√U)⁻¹ • (h x z - (h₁ - h₂) x z)) :=
        hzero _ (PriceN2.isZeroTotal_sub (H.zeroTotal z hz) (hcX.1 z))
      rw [e, hcross z _ _ hk, hpair]
      congr 1
      simp only [hJX, pairPairing, sub_dotProduct]
      ring
    have hexp : ∀ z, Q z x (y_ z x) (y_ z x) = Q z x (x_ z x) (x_ z x) +
        2 * Q z x (x_ z x) (y_ z x - x_ z x) + Q z x (y_ z x - x_ z x) (y_ z x - x_ z x) := by
      intro z
      have e : y_ z x = x_ z x + (y_ z x - x_ z x) := (add_sub_cancel _ _).symm
      conv_lhs => rw [e]
      simp only [hQ, map_add, LinearMap.add_apply]
      rw [CubeQ1.priceForm_comm _ (y_ z x - x_ z x) (x_ z x)]
      ring
    have hQ0 : ∀ z (w : (Terminal d n → ℝ) × (Terminal d n → ℝ)), IsZeroTotal w.2 →
        0 ≤ Q z x w w := fun z w hw =>
      CubeQ1.priceForm_self_nonneg (hreg z).1 (hreg z).2 _ hw
    have hQp : ∀ z (w : (Terminal d n → ℝ) × (Terminal d n → ℝ)), IsZeroTotal w.2 →
        price (E.field x z) w.1 w.2 = Q z x w w := fun z w hw =>
      CubeQ1.price_eq_priceForm (hreg z).1 (hreg z).2 _ hw
    refine ⟨?_, fun z hz => ⟨hQ0 z _ (hzy z hz), hQ0 z _ (hzw z hz), hQp z _ (hzy z hz), ?_⟩,
      Finset.sum_nonneg fun z _ => (hXX z).symm ▸ hQ0 z _ (hzx z)⟩
    · have hcancel := sum_pairing_admissible H ((u₁ - u₂) x) hcXs
      have hcr : ∑ z ∈ F, Q z x (x_ z x) (y_ z x - x_ z x) = (√U)⁻¹ * R x := by
        rw [Finset.sum_congr rfl hXW, ← Finset.mul_sum, Finset.sum_sub_distrib, hcancel]
        simp only [hR, hJY, Finset.sum_sub_distrib]
      simp only [hPY, hPX, hPW]
      rw [Finset.sum_congr rfl fun z _ => hexp z, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, hcr]
      simp only [hXX]
      ring
    · rw [← hQp z _ (hzw z hz), unitPrice]
      simp only [hy_, hx_, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, smul_sub]
  -- measurability and integrals
  have hIPX : Integrable PX E.law :=
    integrable_finsetSum _ fun z _ => (hIX z).1.const_mul _
  have hIR : Integrable R E.law :=
    integrable_finsetSum _ fun z _ => (hIY z).1.sub (hIX z).1
  have hPXint : ∫ x, PX x ∂E.law = (L : ℝ) ^ d * (M / √U) := by
    rw [integral_finsetSum _ fun z _ => (hIX z).1.const_mul _]
    simp only [integral_const_mul, (hIX _).2, Finset.sum_const, hFcard, nsmul_eq_mul]
    push_cast
    ring
  have hRint : ∫ x, R x ∂E.law = 0 := by
    rw [integral_finsetSum _ fun z _ => ?_]
    · refine Finset.sum_eq_zero fun z _ => ?_
      rw [integral_sub (hIY z).1 (hIX z).1, (hIY z).2, (hIX z).2, sub_self]
    exact (hIY z).1.sub (hIX z).1
  have hym : ∀ z, Measurable fun x => Q z x (y_ z x) (y_ z x) := fun z =>
    CubeQ1.measurable_priceForm (fun a b => (hE.measurable_map a b).comp (measurable_pi_apply z))
      (fun a => hfm z a) (fun a => (hhm z a).const_mul _) (fun a => hfm z a)
      (fun a => (hhm z a).const_mul _)
  have hPYm : Measurable PY := Finset.measurable_sum _ fun z _ => hym z
  have hsum : ∀ (g : Sample d S → ℝ) (t : (Fin d → ℤ) → Sample d S → ℝ),
      (∀ᵐ x ∂E.law, ∀ z ∈ F, 0 ≤ t z x) → (∀ᵐ x ∂E.law, g x = ∑ z ∈ F, t z x) →
      ∫⁻ x, ∑ z ∈ F, ENNReal.ofReal (t z x) ∂E.law = ∫⁻ x, ENNReal.ofReal (g x) ∂E.law := by
    intro g t ht hg
    refine lintegral_congr_ae ?_
    filter_upwards [ht, hg] with x h1 h2
    rw [h2, ENNReal.ofReal_sum_of_nonneg h1]
  have hPfh : P f h = ∫⁻ x, ENNReal.ofReal (PY x) ∂E.law := by
    refine (lintegral_congr_ae ?_).trans (hsum PY (fun z x => Q z x (y_ z x) (y_ z x))
      (hpt.mono fun x hx z hz => (hx.2.1 z hz).1) (ae_of_all _ fun _ => rfl))
    exact hpt.mono fun x hx => Finset.sum_congr rfl fun z hz => by rw [(hx.2.1 z hz).2.2.1]
  have hPfW : P (fun x z => f x z - cellVolt ((u₁ + u₂) x) z) (h - (h₁ - h₂)) =
      ∫⁻ x, ENNReal.ofReal (PW x) ∂E.law := by
    refine (lintegral_congr_ae ?_).trans
      (hsum PW (fun z x => Q z x (y_ z x - x_ z x) (y_ z x - x_ z x))
        (hpt.mono fun x hx z hz => (hx.2.1 z hz).2.1) (ae_of_all _ fun _ => rfl))
    exact hpt.mono fun x hx => Finset.sum_congr rfl fun z hz => by rw [(hx.2.1 z hz).2.2.2]
  have hPY0 : 0 ≤ᵐ[E.law] PY := hpt.mono fun x hx =>
    Finset.sum_nonneg fun z hz => (hx.2.1 z hz).1
  have hPW0 : 0 ≤ᵐ[E.law] PW := hpt.mono fun x hx =>
    Finset.sum_nonneg fun z hz => (hx.2.1 z hz).2.1
  have hIPY : Integrable PY E.law := by
    refine ⟨hPYm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hPY0).2 ?_⟩
    rwa [← hPfh]
  have hPWae : PW =ᵐ[E.law] fun x => PY x - PX x - 2 * (√U)⁻¹ * R x :=
    hpt.mono fun x hx => by
      have := hx.1
      linarith
  have hIPW : Integrable PW E.law :=
    ((hIPY.sub hIPX).sub (hIR.const_mul _)).congr hPWae.symm
  have htot : ∫ x, PY x ∂E.law = (L : ℝ) ^ d * (M / √U) + ∫ x, PW x ∂E.law := by
    have h1 : PY =ᵐ[E.law] fun x => PX x + 2 * (√U)⁻¹ * R x + PW x := hpt.mono fun x hx => hx.1
    have h2 : Integrable (fun x => 2 * (√U)⁻¹ * R x) E.law := hIR.const_mul _
    have h3 : Integrable (fun x => PX x + 2 * (√U)⁻¹ * R x) E.law := hIPX.add h2
    rw [integral_congr_ae h1, integral_add h3 hIPW, integral_add hIPX h2, integral_const_mul,
      hRint, hPXint, mul_zero, add_zero]
  rw [hPfh, hPfW, ← ofReal_integral_eq_lintegral_ofReal hIPY hPY0,
    ← ofReal_integral_eq_lintegral_ofReal hIPW hPW0, htot]
  exact ENNReal.ofReal_add (mul_nonneg (by positivity) (div_nonneg hMF hsU.le))
    (integral_nonneg_of_ae hPW0)

end HDHC
