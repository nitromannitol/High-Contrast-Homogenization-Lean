module

public import HDHC.Defs.Network.CellFacts
public import HDHC.Proofs.Exterior.TrialParts

/-!
# The sum of the priced pairs of the trial

The algebra of the final step: the trial, the exact difference to `X_V`, and the sum of the roots of
the costs.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

variable {d n : ℕ} {S : Type} [MeasurableSpace S]

theorem price_neg (A : CellMap d n) (f h : Terminal d n → ℝ) :
    price A (-f) (-h) = price A f h := by
  have h1 : -h - antiPart A *ᵥ (-f) = -(h - antiPart A *ᵥ f) := by
    rw [mulVec_neg]
    abel
  rw [price, price, h1, PriceN2.dualEnergy_neg, PriceN2.energy_neg]

theorem HasCost.neg {V : CellEnv d S} {F : Level d n S} {z₀ : Fin d → ℤ} {L : ℕ}
    {f h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ} {B : ℝ≥0∞} (hc : HasCost V F z₀ L f h B) :
    HasCost V F z₀ L (fun x z a => -f x z a) (fun x z a => -h x z a) B := by
  obtain ⟨g, h1, h2, h3⟩ := hc
  refine ⟨g, h1, h2, ?_⟩
  filter_upwards [h3] with x hx
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_)) hx
  congr 1
  have e : centerCurrent (fun a => -h x z a) = -centerCurrent (h x z) := by
    funext a
    simp only [centerCurrent, Pi.neg_apply, Finset.sum_neg_distrib]
    ring
  change unitPrice F.U (F.field x z) (-f x z) (centerCurrent fun a => -h x z a) = _
  rw [e, unitPrice, smul_neg, price_neg]
  rfl

/-- **The sum of the pairs.** The pair `(f₀, h₀)` is the trial of E27, with the flat strip `(e,
e')`, the strips `(s_i, s'_i)`, their parts of the first slope `(l_i, l'_i)` and the last means `(p,
p')`; the corrections `(b_j, b'_j)` are the returned bands of E30a, `(m_j, m'_j)` the same bands
with `r - 1` in place of `r`, and `(q, q')` is the last remaining pair. If the pairs cost at most
`t² B₀`, then the mean price of the cube is at most `G + L^{-d} √V (Σ t)² B₀`. -/
theorem cubePrice_le_of_parts [NeZero d] [StandardBorelSpace S] (hloc : LocalPrices.Stmt)
    (hmean : MeanPrice.Stmt) (hid : CubeIdentity.Stmt) {V : CellEnv d S} {s : WalkConst}
    {K c c₀ : ℝ} (hK : 1 ≤ K) {F : Level d n S} (hF : IsLevel V c F)
    {m : Sample d S → Contact d n → ℝ} {κ₀ : ℝ} (hE : (F.walkEnv V m κ₀).IsEnvironment s K F.U)
    (hsol : (F.walkEnv V m κ₀).HasSolutions K F.U c₀) {b : BlockVec d}
    {u₁ u₂ : Sample d S → Contact d n → ℝ} (hu : IsMinimizer V F b u₁ u₂) {z₀ : Fin d → ℤ} {L : ℕ}
    (hL : 1 ≤ L) {k J : ℕ} {f₀ h₀ e e' p p' q q' : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ}
    {σ σ' l l' : Fin k → Sample d S → (Fin d → ℤ) → Terminal d n → ℝ}
    {y₁ y₂ : Fin k → Sample d S → Contact d n → ℝ}
    {g₁ g₂ : Fin k → Sample d S → (Fin d → ℤ) → Terminal d n → ℝ}
    {w w₃ : Fin J → Sample d S → Contact d n → ℝ}
    {w' g₃ μ μ' : Fin J → Sample d S → (Fin d → ℤ) → Terminal d n → ℝ}
    (hf₀ : ∀ z a, Measurable fun x => f₀ x z a) (hh₀ : ∀ z a, Measurable fun x => h₀ x z a)
    (hadm : ∀ᵐ x ∂V.law, IsAdmissiblePair (cubeCells z₀ L) b (f₀ x) (h₀ x))
    (hv : ∀ᵐ x ∂V.law, ∀ z a, f₀ x z a - (u₁ x + u₂ x) (glue z a) =
      e x z a + ∑ i, σ i x z a - p x z a)
    (hj : ∀ᵐ x ∂V.law, ∀ z a, h₀ x z a - pairCurrent F (u₁ x) (u₂ x) x z a =
      e' x z a + ∑ i, σ' i x z a - p' x z a)
    (hb : ∀ᵐ x ∂V.law, ∀ z a,
      -p x z a + ∑ i, cellVolt (w i x) z a = ∑ i, μ i x z a - q x z a ∧
      -p' x z a + ∑ i, w' i x z a = ∑ i, μ' i x z a - q' x z a)
    (h₁ : ∀ i, IsCubeCorrection V z₀ L (y₁ i) (g₁ i))
    (h₂ : ∀ i, IsCubeCorrection V z₀ L (y₂ i) (g₂ i))
    (h₃ : ∀ i, IsCubeCorrection V z₀ L (w₃ i) (g₃ i))
    (h₄ : ∀ i, IsCubeCorrection V z₀ L (w i) (w' i))
    {B₀ T : ℝ} (hB₀ : 0 ≤ B₀) {t₀ t₁ : ℝ} {t₂ t₃ : Fin k → ℝ} {t₄ : Fin J → ℝ} (ht₀ : 0 < t₀)
    (ht₁ : 0 < t₁) (ht₂ : ∀ i, 0 < t₂ i) (ht₃ : ∀ i, 0 < t₃ i) (ht₄ : ∀ i, 0 < t₄ i)
    (hT : t₀ + t₁ + ∑ i, t₂ i + ∑ i, t₃ i + ∑ i, t₄ i ≤ T)
    (c₀' : HasCost V F z₀ L e e' (ENNReal.ofReal (t₀ ^ 2 * B₀)))
    (c₁ : HasCost V F z₀ L q q' (ENNReal.ofReal (t₁ ^ 2 * B₀)))
    (c₂ : ∀ i, HasCost V F z₀ L (fun x z a => σ i x z a - l i x z a + cellVolt (y₁ i x) z a)
      (fun x z a => σ' i x z a - l' i x z a + g₁ i x z a) (ENNReal.ofReal (t₂ i ^ 2 * B₀)))
    (c₃ : ∀ i, HasCost V F z₀ L (fun x z a => l i x z a + cellVolt (y₂ i x) z a)
      (fun x z a => l' i x z a + g₂ i x z a) (ENNReal.ofReal (t₃ i ^ 2 * B₀)))
    (c₄ : ∀ i, HasCost V F z₀ L (fun x z a => μ i x z a + cellVolt (w₃ i x) z a)
      (fun x z a => μ' i x z a + g₃ i x z a) (ENNReal.ofReal (t₄ i ^ 2 * B₀))) :
    ∫⁻ x, ENNReal.ofReal (cubePrice (fun z => F.net (x z)) (cubeCells z₀ L) b) ∂V.law ≤
      ENNReal.ofReal (meanForm F.T F.Km b.1 b.2 +
        ((L : ℝ) ^ d)⁻¹ * (√F.U * (T ^ 2 * B₀))) := by
  have hU := hF.one_le
  have hT0 : 0 ≤ T := by
    have h2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (ht₂ i).le
    have h3 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (ht₃ i).le
    have h4 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (ht₄ i).le
    linarith
  -- the trial
  let ι' := (Fin k ⊕ Fin k) ⊕ (Fin J ⊕ Fin J)
  let Y : ι' → Sample d S → Contact d n → ℝ := Sum.elim (Sum.elim y₁ y₂) (Sum.elim w₃ w)
  let Z : ι' → Sample d S → (Fin d → ℤ) → Terminal d n → ℝ :=
    Sum.elim (Sum.elim g₁ g₂) (Sum.elim g₃ w')
  have hYZ : ∀ i, IsCubeCorrection V z₀ L (Y i) (Z i) := by
    rintro ((i | i) | (i | i))
    · exact h₁ i
    · exact h₂ i
    · exact h₃ i
    · exact h₄ i
  let f : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ := fun x z a =>
    f₀ x z a + ∑ i, cellVolt (Y i x) z a
  let h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ := fun x z a => h₀ x z a + ∑ i, Z i x z a
  have hadm' : ∀ᵐ x ∂V.law, IsAdmissiblePair (cubeCells z₀ L) b (f x) (h x) := by
    filter_upwards [hadm, ae_all_iff.2 fun i => (hYZ i).isCorrection] with x hx hc
    exact hx.add_corrections Finset.univ fun i _ => hc i
  -- the pairs
  let ι := Option (Option ((Fin k ⊕ Fin k) ⊕ Fin J))
  let P : ι → Sample d S → (Fin d → ℤ) → Terminal d n → ℝ := fun i => match i with
    | none => e
    | some none => fun x z a => -q x z a
    | some (some (.inl (.inl i))) => fun x z a => σ i x z a - l i x z a + cellVolt (y₁ i x) z a
    | some (some (.inl (.inr i))) => fun x z a => l i x z a + cellVolt (y₂ i x) z a
    | some (some (.inr i)) => fun x z a => μ i x z a + cellVolt (w₃ i x) z a
  let P' : ι → Sample d S → (Fin d → ℤ) → Terminal d n → ℝ := fun i => match i with
    | none => e'
    | some none => fun x z a => -q' x z a
    | some (some (.inl (.inl i))) => fun x z a => σ' i x z a - l' i x z a + g₁ i x z a
    | some (some (.inl (.inr i))) => fun x z a => l' i x z a + g₂ i x z a
    | some (some (.inr i)) => fun x z a => μ' i x z a + g₃ i x z a
  let t : ι → ℝ := fun i => match i with
    | none => t₀
    | some none => t₁
    | some (some (.inl (.inl i))) => t₂ i
    | some (some (.inl (.inr i))) => t₃ i
    | some (some (.inr i)) => t₄ i
  have ht : ∀ i, 0 < t i := by
    rintro (_ | _ | (i | i) | i)
    exacts [ht₀, ht₁, ht₂ i, ht₃ i, ht₄ i]
  have hcost : ∀ i, HasCost V F z₀ L (P i) (P' i)
      (ENNReal.ofReal (t i ^ 2) * ENNReal.ofReal B₀) := by
    intro i
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    rcases i with _ | _ | (i | i) | i
    exacts [c₀', c₁.neg, c₂ i, c₃ i, c₄ i]
  have hsum : ∀ᵐ x ∂V.law, ∀ z,
      f x z - cellVolt (u₁ x + u₂ x) z = ∑ i, P i x z ∧
      h x z - pairCurrent F (u₁ x) (u₂ x) x z = ∑ i, P' i x z := by
    filter_upwards [hv, hj, hb] with x hv hj hb z
    constructor <;> funext a
    · have h1 := hv z a
      have h2 := (hb z a).1
      simp only [Finset.sum_apply, Pi.sub_apply, f, Y, P, ι, ι', Fintype.sum_option,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib,
        Finset.sum_sub_distrib]
      change _ - (u₁ x + u₂ x) (glue z a) = _
      linarith
    · have h1 := hj z a
      have h2 := (hb z a).2
      simp only [Finset.sum_apply, Pi.sub_apply, h, Z, P', ι, ι', Fintype.sum_option,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib,
        Finset.sum_sub_distrib]
      linarith
  have hst := ((hmean d s c₀ NeZero.one_le n S (F.walkEnv V m κ₀) K F.U hK hU hE hsol).2 F.T F.Km
    (Level.isMeanMatrix_walkEnv hF.isMeanMatrix m κ₀) b.1 b.2 u₁ u₂ hu.forward
    hu.adjoint).1.isCurrentField
  have hzero : ∀ᵐ x ∂V.law, ∀ z ∈ cubeCells z₀ L, IsZeroTotal (∑ i, P' i x z) := by
    filter_upwards [hsum, hadm', hst] with x hx hadm hc z hz
    rw [← (hx z).2]
    refine PriceN2.isZeroTotal_sub (hadm.zeroTotal z hz) ?_
    have h1 := hc.1 z
    have h2 : ((F.walkEnv V m κ₀).physCurrent F.U u₁ -
        (F.walkEnv V m κ₀).transpose.physCurrent F.U u₂) x z = pairCurrent F (u₁ x) (u₂ x) x z :=
      (smul_sub _ _ _).symm
    rwa [h2] at h1
  have hreg : ∀ᵐ x ∂V.law, ∀ z, ∃ H : ℝ, 1 ≤ H ∧
      IsRegularCellMap F.U (max s.c 1) H (F.field x z) := by
    filter_upwards [hE.isNetworkField] with x hx z
    have hr := hx.regular z
    have hH := hx.one_le_H z
    refine ⟨_, hH, hr.isNetwork, hr.isIrreducible, ?_⟩
    refine hr.bounds.mono hr.isNetwork (by linarith) (le_max_left _ _) ?_
    have h1 : (0 : ℝ) ≤ (F.walkEnv V m κ₀).weights x z ^ s.c := Real.rpow_nonneg (by linarith) _
    have h2 : (F.walkEnv V m κ₀).weights x z ^ s.c ≤
        (F.walkEnv V m κ₀).weights x z ^ max s.c 1 :=
      Real.rpow_le_rpow_of_exponent_le hH (le_max_left _ _)
    have h3 : (0 : ℝ) < max s.c 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    exact mul_le_mul (le_max_left _ _) h2 h1 h3.le
  obtain ⟨g, hg, hgB, hgx⟩ := unitCost_sum hloc NeZero.one_le (le_max_right _ _) hU hreg ht hcost
    hzero
  refine cubePrice_le_of_cost hmean hid hK hF hE hsol hu hL (f := f) (h := h) ?_ ?_ hadm'
    (by positivity) ⟨g, hg, ?_, ?_⟩
  · intro z a
    exact (hf₀ z a).add (Finset.measurable_fun_sum _ fun i _ => (hYZ i).measurable_volt (glue z a))
  · intro z a
    exact (hh₀ z a).add (Finset.measurable_fun_sum _ fun i _ => (hYZ i).measurable_current z a)
  · refine hgB.trans ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hB₀)
    refine pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => (ht i).le) ?_ 2
    refine le_trans (le_of_eq ?_) hT
    simp only [ι, t, Fintype.sum_option, Fintype.sum_sum_type]
    ring
  · filter_upwards [hgx, hsum] with x hx hs
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_)) hx
    rw [(hs z).1, (hs z).2]

end HDHC
