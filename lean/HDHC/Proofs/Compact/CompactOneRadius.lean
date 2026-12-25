module

public import HDHC.Proofs.Compact.RadiusCovering
public import HDHC.Proofs.Compact.RadiusCovering.Norms
public import HDHC.Statements.Compact.CompactOneRadius
public import HDHC.Statements.Compact.LocalMinimum

/-!
# One radius exponent is enough

Target `CompactOneRadius.Stmt`.

`LocalMinimum.Stmt` is a hypothesis. It is used for the measurability of the local minima in
Minkowski's inequality, when the exponent goes up.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

open CompactK2

theorem CompactOneRadius.proof_of (hmin : LocalMinimum.Stmt) : CompactOneRadius.Stmt := by
  intro d 𝔟 E₀ β e m₀ hd hE₀ hβ hone c E' hc hE'
  obtain ⟨E, hE, G, hG, hbound⟩ := hone c hc
  have hd1 : 1 ≤ d := by omega
  obtain ⟨CR, hCR, hcov⟩ := RadiusCovering.proof d m₀ hd1
  -- the radius at the exponent `E`
  have hbase : ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S)
      (K : ℝ), 1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
      0 < F.radius β e E K ∧ HasRadiusGE (F.radius β e E K • F.A) 1 := by
    intro n S _ _ V K hn hK hV F hF
    have hU0 : 0 < F.U := lt_of_lt_of_le one_pos hF.one_le
    obtain ⟨hS, hrad, -⟩ := hE₀.one_level β e c E hβ hc hE n S V K hn hK hV F hF
    refine ⟨(Real.rpow_pos_of_pos hU0 β).trans_le hS, fun w => ?_⟩
    have h1 : (1 : ℝ) ≤ 10 * d * F.U ^ β := by
      have h2 : (1 : ℝ) ≤ F.U ^ β := Real.one_le_rpow hF.one_le (by linarith [hβ.half_lt])
      have h3 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      exact one_le_mul_of_one_le_of_one_le (by linarith) h2
    have h4 : 0 ≤ vecNormSq w := by
      rw [vecNormSq_eq_eLen_sq]
      positivity
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one h1 2) h4).trans (hrad w)
  rcases le_total E E' with hEE | hEE
  · -- a larger exponent: cover the large radius by small ones
    refine ⟨G + 2, by linarith, fun q δ hq hδ => ?_⟩
    obtain ⟨C, hC, hbound⟩ := hbound q δ hq hδ
    set a : ℝ := CR ^ 2 * 2 ^ d with ha
    have ha0 : 0 ≤ a := by positivity
    refine ⟨C + (G * d + a), by positivity, ?_⟩
    intro n S _ _ V K hn hK hV F hF x₀ b θ hθ
    obtain ⟨hr, hrad⟩ := hbase n S V K hn hK hV F hF
    have hU0 : 0 < F.U := lt_of_lt_of_le one_pos hF.one_le
    have hK0 : 0 < K := by linarith
    have h2K : (2 : ℝ) < 2 * K := by linarith
    have h1K : (1 : ℝ) ≤ 2 * K := by linarith
    set r : ℝ := F.radius β e E K with hrdef
    set s : ℝ := (2 * K) ^ (E' - E) with hsdef
    have hs : 1 ≤ s := Real.one_le_rpow h1K (by linarith)
    have hs0 : 0 < s := lt_of_lt_of_le one_pos hs
    have hrs : F.radius β e E' K = s * r := Level.radius_add F hK0 β e E E'
    set Γ : ℝ := (2 * K) ^ G with hΓdef
    have hΓ : 1 ≤ Γ := Real.one_le_rpow h1K hG
    have hΓ2 : Γ + 2 ≤ (2 * K) ^ (G + 2) := by
      rw [Real.rpow_add (by positivity), ← hΓdef, Real.rpow_two]
      have h4 : 4 ≤ (2 * K) ^ 2 := by nlinarith
      nlinarith
    rw [Level.L, hrs] at hθ
    obtain ⟨N, k, θs, -, hN, hθs, hcost⟩ :=
      (hcov n S F r Γ x₀ θ hF.one_le hr hrad hΓ).1 s hs hθ
    set xs : Fin N → Vec d := fun i => x₀ + ((4 * √d)⁻¹ * r) • (F.A *ᵥ intVec (k i))
    set X : Fin N → Sample d S → ℝ≥0∞ := fun i x => localMin F x r (xs i) (θs i) b Γ with hX
    set B : ℝ≥0∞ := lossFactor K F.U C δ * ENNReal.ofReal (F.form b) with hB
    have hXm : ∀ i, AEMeasurable (X i) V.law := fun i =>
      (hmin d 𝔟 hd1 n S V K hn hK hV c F hc hF r Γ (xs i) (θs i) b hr hΓ
        (posDef_of_hasRadiusGE F hrad)
        fun y hy => image_eq_zero_of_notMem_tsupport fun h => hy ((hθs i).support h)).1
    have hXb : ∀ i, lqNorm q (X i) V.law ≤ B := fun i =>
      hbound n S V K hn hK hV F hF (xs i) b (θs i) (hθs i)
    set w : ℝ := CR * (Γ + 1) ^ d * (s ^ d)⁻¹ with hw
    have hw0 : 0 ≤ w := by positivity
    have h1 : lqNorm q (fun x => localMin F x (F.radius β e E' K) x₀ θ b ((2 * K) ^ (G + 2)))
        V.law ≤ lqNorm q (fun x => ENNReal.ofReal w * ∑ i, X i x) V.law := by
      refine lqNorm_mono_ae (by linarith) ?_
      filter_upwards [ae_isNetwork_isIrreducible hF] with x hx
      rw [hrs]
      exact (localMin_anti F x (mul_nonneg hs0.le hr.le) (by positivity) hΓ2 x₀ θ b).trans
        (hcost x hx b)
    refine h1.trans ?_
    rw [lqNorm_const_mul (by linarith) ENNReal.ofReal_ne_top]
    have h2 : lqNorm q (fun x => ∑ i, X i x) V.law ≤ ENNReal.ofReal (CR * s ^ d) * B := by
      refine (lqNorm_sum_le hq _ fun i _ => hXm i).trans ?_
      refine (Finset.sum_le_sum fun i _ => hXb i).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      refine mul_le_mul_left ?_ _
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hN
    refine (mul_le_mul_right h2 _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hw0, hB, ← mul_assoc]
    refine mul_le_mul_left (ofReal_mul_lossFactor_le hK0 hU0.le ?_) _
    have h3 : w * (CR * s ^ d) = CR ^ 2 * (Γ + 1) ^ d := by
      rw [hw]
      field_simp
    have h4 : (Γ + 1) ^ d ≤ 2 ^ d * (2 * K) ^ (G * d) := by
      rw [Real.rpow_mul_natCast (by positivity), ← hΓdef, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) d
    rw [h3, Real.rpow_add (by positivity)]
    refine (mul_le_mul_of_nonneg_left h4 (sq_nonneg CR)).trans ?_
    rw [← mul_assoc, ← ha, mul_comm a]
    exact mul_le_mul_of_nonneg_left (le_two_mul_rpow hK.le ha0) (by positivity)
  · -- a smaller exponent: homogeneity
    refine ⟨G + (E - E'), by linarith, fun q δ hq hδ => ?_⟩
    obtain ⟨C, hC, hbound⟩ := hbound q δ hq hδ
    set a : ℝ := (E - E') * (2 * m₀ + d + 2 : ℕ) with ha
    have ha0 : 0 ≤ a := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    refine ⟨C + a, by positivity, ?_⟩
    intro n S _ _ V K hn hK hV F hF x₀ b θ hθ
    obtain ⟨hr, hrad⟩ := hbase n S V K hn hK hV F hF
    have hU0 : 0 < F.U := lt_of_lt_of_le one_pos hF.one_le
    have hK0 : 0 < K := by linarith
    have h1K : (1 : ℝ) ≤ 2 * K := by linarith
    set r : ℝ := F.radius β e E K with hrdef
    set σ : ℝ := (2 * K) ^ (E - E') with hσdef
    have hσ : 1 ≤ σ := Real.one_le_rpow h1K (by linarith)
    have hrs : F.radius β e E' K = r / σ := by
      rw [Level.radius_add F hK0 β e E E', ← hrdef, div_eq_inv_mul, hσdef,
        ← Real.rpow_neg (by positivity), neg_sub]
    set Γ : ℝ := (2 * K) ^ G with hΓdef
    have hΓ : 1 ≤ Γ := Real.one_le_rpow h1K hG
    have hΓσ : (2 * K) ^ (G + (E - E')) = σ * Γ := by
      rw [Real.rpow_add (by positivity), mul_comm]
    rw [Level.L, hrs] at hθ
    obtain ⟨hθ', hcost⟩ := (hcov n S F r Γ x₀ θ hF.one_le hr hrad hΓ).2 σ hσ hθ
    have h1 : lqNorm q
        (fun x => localMin F x (F.radius β e E' K) x₀ θ b ((2 * K) ^ (G + (E - E')))) V.law ≤
        lqNorm q (fun x => ENNReal.ofReal (σ ^ (2 * m₀ + d + 2)) *
          localMin F x r x₀ (fun y => (σ ^ m₀)⁻¹ * θ y) b Γ) V.law := by
      refine lqNorm_mono_ae (by linarith) ?_
      filter_upwards [ae_isNetwork_isIrreducible hF] with x hx
      rw [hrs, hΓσ]
      exact hcost x hx b
    refine h1.trans ?_
    rw [lqNorm_const_mul (by linarith) ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (hbound n S V K hn hK hV F hF x₀ b _ hθ') _).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_left (ofReal_mul_lossFactor_le hK0 hU0.le (le_of_eq ?_)) _
    rw [ha, Real.rpow_mul_natCast (by positivity)]

end HDHC
