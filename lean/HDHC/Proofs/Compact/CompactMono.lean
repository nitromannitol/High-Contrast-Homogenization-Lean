module

public import HDHC.Statements.Compact.CompactMono
public import HDHC.Statements.Compact.LocalMinimum
import HDHC.Defs.Compact.SanityCarrier
import HDHC.Defs.Network.Facts
import HDHC.Proofs.Compact.RadiusCovering
import HDHC.Proofs.Compact.RadiusCovering.Norms
import HDHC.Proofs.Compact.ShapeAxioms.Forms

/-!
# Monotonicity of the closed proposition

Target `CompactMono.Stmt`. It uses `RadiusCovering.proof` (C1b) and the statement `LocalMinimum`
(D7, for the measurability in Minkowski's inequality).

One radius is used: `r = S_U` of the shape `(β, e)` with the exponent `E₀(e, c)`. The radius `R` of
the shape `(β', e')` with any `E ≥ E₀(e', c)` is at least `(2K)^(-τ) r`, by the bound
`‖M_U‖ ≤ (2K)^C U` that follows from the shape axioms. If `R ≥ r` the covering of C1b.1 applies,
and if `R < r` the bounded change of radius of C1b.2.
-/

public section

open Matrix MeasureTheory
open scoped ENNReal

namespace HDHC

namespace CompactK1

variable {d n : ℕ}

private theorem lqNorm_le_const_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {q : ℝ}
    (hq : 1 ≤ q) {f g : Ω → ℝ≥0∞} {a : ℝ≥0∞} (ha : a ≠ ∞) (h : ∀ᵐ x ∂μ, f x ≤ a * g x) :
    lqNorm q f μ ≤ a * lqNorm q g μ :=
  (CompactK2.lqNorm_mono_ae (zero_le_one.trans hq) h).trans_eq
    (CompactK2.lqNorm_const_mul (zero_lt_one.trans_le hq) ha g)

private theorem le_opNorm_mul_self (X : Mat d) : opNorm (X * X) ≤ opNorm X * opNorm X := by
  rw [opNorm, opNorm, map_mul]
  exact norm_mul_le _ _

/-- `‖M_U‖ ≤ (2K)^(4C) U`, from the bound for `‖L_U‖` at `e = 1/4`. -/
private theorem opNorm_M_le {S : Type*} [MeasurableSpace S] {F : Level d n S} (hd : 1 ≤ d)
    {β E K C : ℝ} (hK : 1 < K) (hU : 0 < F.U) (hM : F.M.PosDef)
    (h : opNorm (F.L β (1 / 4) E K) ≤ (2 * K) ^ (C + E) * F.U ^ (β + 1 / 2)) :
    0 < opNorm F.M ∧ opNorm F.M ≤ (2 * K) ^ (4 * C) * F.U := by
  have h2K : (0 : ℝ) < 2 * K := by linarith only [hK]
  set m := opNorm F.M with hm
  have hm0 : 0 < m := by
    set i : Fin d := ⟨0, hd⟩
    have h1 := (opNorm_le_iff hM.posSemidef (opNorm_nonneg _)).1 le_rfl (Pi.single i 1)
    have h2 : vecNormSq (Pi.single i 1 : Vec d) = 1 := by
      rw [vecNormSq_eq_dotProduct', single_one_dotProduct, Pi.single_eq_same]
    rw [h2, mul_one, vecDot_eq_dotProduct, matVecMul_eq_mulVec, single_one_dotProduct,
      mulVec_single_one, col_apply] at h1
    exact hM.diag_pos.trans_le h1
  refine ⟨hm0, ?_⟩
  have hsq : √m ≤ opNorm F.A := by
    rw [Real.sqrt_le_left (opNorm_nonneg _), sq]
    refine le_trans (le_of_eq ?_) (le_opNorm_mul_self F.A)
    rw [hm, Level.A, psdSqrt_mul_self hM.posSemidef]
  have hr : F.radius β (1 / 4) E K = (2 * K) ^ E * F.U ^ (β + 1 / 4) * m ^ (-(1 / 4) : ℝ) := rfl
  have hr0 : 0 ≤ F.radius β (1 / 4) E K := by
    rw [hr]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg h2K.le _) (Real.rpow_nonneg hU.le _))
      (Real.rpow_nonneg hm0.le _)
  have h1 : F.radius β (1 / 4) E K * √m ≤ (2 * K) ^ (C + E) * F.U ^ (β + 1 / 2) := by
    refine le_trans ?_ h
    rw [Level.L, opNorm_smul_of_nonneg hr0]
    exact mul_le_mul_of_nonneg_left hsq hr0
  have h3 : F.radius β (1 / 4) E K * √m =
      (2 * K) ^ E * F.U ^ (β + 1 / 4) * m ^ (1 / 4 : ℝ) := by
    rw [hr, Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hm0]
    norm_num
  have h4 : (2 * K) ^ (C + E) * F.U ^ (β + 1 / 2) =
      (2 * K) ^ E * F.U ^ (β + 1 / 4) * ((2 * K) ^ C * F.U ^ (1 / 4 : ℝ)) := by
    rw [Real.rpow_add h2K C E,
      show F.U ^ (β + 1 / 2) = F.U ^ (β + 1 / 4) * F.U ^ (1 / 4 : ℝ) by
        rw [← Real.rpow_add hU]; congr 1; ring]
    ring
  rw [h3, h4] at h1
  have h5 := le_of_mul_le_mul_left h1
    (mul_pos (Real.rpow_pos_of_pos h2K _) (Real.rpow_pos_of_pos hU _))
  have h6 := pow_le_pow_left₀ (Real.rpow_nonneg hm0.le _) h5 4
  have hq : ∀ x : ℝ, 0 ≤ x → (x ^ (1 / 4 : ℝ)) ^ 4 = x := fun x hx => by
    rw [← Real.rpow_mul_natCast hx]; norm_num
  rw [mul_pow, hq m hm0.le, hq F.U hU.le, ← Real.rpow_mul_natCast h2K.le,
    show C * ((4 : ℕ) : ℝ) = 4 * C by push_cast; ring] at h6
  exact h6

/-- The radius of the shape `(β', e')` is not much smaller than the radius of `(β, e)`. -/
private theorem radius_ratio {S : Type*} [MeasurableSpace S] {F : Level d n S}
    {β β' e e' E E' K C : ℝ} (hK : 1 < K) (hU : 1 ≤ F.U) (hC : 0 ≤ C) (hβ : β ≤ β') (he : e ≤ e')
    (he1 : e' - e ≤ 1) (hE' : 0 ≤ E') (hm0 : 0 < opNorm F.M)
    (hm : opNorm F.M ≤ (2 * K) ^ (4 * C) * F.U) :
    (2 * K) ^ (-(E + 4 * C)) * F.radius β e E K ≤ F.radius β' e' E' K := by
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith only [hK]
  have h2K0 : (0 : ℝ) < 2 * K := by linarith only [hK]
  have hU0 : 0 < F.U := zero_lt_one.trans_le hU
  set m := opNorm F.M with hmdef
  set a : ℝ := e' - e with ha
  have ha0 : 0 ≤ a := by rw [ha]; linarith only [he]
  have h1 : (2 * K) ^ (4 * C * -a) * F.U ^ (-a) ≤ m ^ (-a) := by
    rw [Real.rpow_mul h2K0.le, ← Real.mul_rpow (Real.rpow_nonneg h2K0.le _) hU0.le]
    exact Real.rpow_le_rpow_of_nonpos hm0 hm (neg_nonpos.2 ha0)
  have h2 : (2 * K) ^ (-(E + 4 * C)) * F.radius β e E K =
      (2 * K) ^ (-(4 * C)) * F.U ^ (β + e) * m ^ (-e) := by
    rw [Level.radius, ← hmdef, show -(4 * C) = -(E + 4 * C) + E by ring, Real.rpow_add h2K0 _ E]
    ring
  have h3 : F.radius β' e' E' K =
      (2 * K) ^ E' * F.U ^ (β' + e') * m ^ (-e) * m ^ (-a) := by
    rw [Level.radius, ← hmdef, mul_assoc _ (m ^ (-e)), ← Real.rpow_add hm0]
    congr 2; rw [ha]; ring
  have h4 : (2 * K) ^ (-(4 * C)) ≤ (2 * K) ^ E' * (2 * K) ^ (4 * C * -a) := by
    rw [← Real.rpow_add h2K0]
    refine Real.rpow_le_rpow_of_exponent_le h2K ?_
    have := mul_le_mul_of_nonneg_left he1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hC)
    linarith only [this, hE']
  have h5 : F.U ^ (β + e) ≤ F.U ^ (β' + e') * F.U ^ (-a) := by
    rw [← Real.rpow_add hU0]
    refine Real.rpow_le_rpow_of_exponent_le hU ?_
    rw [ha]; linarith only [hβ]
  rw [h2, h3]
  calc (2 * K) ^ (-(4 * C)) * F.U ^ (β + e) * m ^ (-e)
      ≤ (2 * K) ^ E' * (2 * K) ^ (4 * C * -a) * (F.U ^ (β' + e') * F.U ^ (-a)) * m ^ (-e) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul h4 h5 (Real.rpow_nonneg hU0.le _)
          (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg h2K0.le _)))
          (Real.rpow_nonneg hm0.le _)
    _ = (2 * K) ^ E' * F.U ^ (β' + e') * m ^ (-e) *
          ((2 * K) ^ (4 * C * -a) * F.U ^ (-a)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg (Real.rpow_nonneg h2K0.le _)
          (Real.rpow_nonneg hU0.le _)) (Real.rpow_nonneg hm0.le _))

private theorem isCutoff_of_le {L : Mat d} {x₀ : Vec d} {m m' : ℕ} {θ : Vec d → ℝ}
    (h : IsCutoff L x₀ m' θ) (hm : m ≤ m') : IsCutoff L x₀ m θ :=
  ⟨h.contDiff, h.hasCompactSupport, h.support, fun k hk => h.deriv_le k (hk.trans hm)⟩

private theorem ofReal_mul_lossFactor_le {K U a b c δ : ℝ} (hK : 1 < K) (hU : 0 ≤ U) {A : ℝ}
    (hA : A ≤ (2 * K) ^ a) (h : a + b ≤ c) :
    ENNReal.ofReal A * lossFactor K U b δ ≤ lossFactor K U c δ := by
  have h2K : (0 : ℝ) < 2 * K := by linarith only [hK]
  unfold lossFactor
  refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal hA) _).trans ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg h2K.le _), ← mul_assoc, ← Real.rpow_add h2K]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (by linarith only [hK]) h) (Real.rpow_nonneg hU _))

end CompactK1

open CompactK1 in
/-- C1c.2, from the measurability of the local minimum. -/
theorem CompactMono.proof_of (hmin : LocalMinimum.Stmt) : CompactMono.Stmt := by
  intro d 𝔟 E₀ β β' e e' m₀ m₀' hd hth hsh hsh' hβ he hm hbound c E' hc hE'
  set E₁ : ℝ := E₀ e c with hE₁
  have hE₁0 : 0 ≤ E₁ := hth.nonneg e c
  have hE'0 : 0 ≤ E' := (hth.nonneg e' c).trans hE'
  obtain ⟨Gb, hGb0, hGb⟩ := hbound c E₁ hc le_rfl
  obtain ⟨Cc, hCc0, hcv⟩ := RadiusCovering.proof d m₀ (by omega)
  obtain ⟨Cm, hCm0, htwo⟩ := hth.two_levels (1 / 4) c 0 le_rfl (by norm_num) hc
  set τ : ℝ := E₁ + 4 * Cm with hτ
  have hτ0 : 0 ≤ τ := add_nonneg hE₁0 (mul_nonneg (by norm_num) hCm0)
  refine ⟨Gb + τ + 2, by linarith only [hGb0, hτ0], fun q δ hq hδ => ?_⟩
  obtain ⟨Cq, hCq0, hCq⟩ := hGb q δ hq hδ
  set A₁ : ℝ := 2 * Cc + d * (Gb + 1) with hA₁
  set A₂ : ℝ := τ * (2 * m₀ + d + 2 : ℕ) with hA₂
  have hA₁0 : 0 ≤ A₁ := add_nonneg (mul_nonneg zero_le_two hCc0)
    (mul_nonneg (Nat.cast_nonneg d) (by linarith only [hGb0]))
  have hA₂0 : 0 ≤ A₂ := mul_nonneg hτ0 (Nat.cast_nonneg _)
  refine ⟨Cq + A₁ + A₂, by linarith only [hCq0, hA₁0, hA₂0],
    fun n S _ _ V K hn hK hV F hF x₀ b θ hθ => ?_⟩
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith only [hK]
  have h2K0 : (0 : ℝ) < 2 * K := by linarith only [hK]
  have hU : 1 ≤ F.U := hF.one_le
  have hU0 : 0 < F.U := zero_lt_one.trans_le hU
  have hM : F.M.PosDef := hF.isMeanMatrix.posDef.smul (Real.sqrt_pos.2 hU0)
  have hApos : F.A.PosDef := (psdSqrt_posSemidef F.M).posDef_iff_isUnit.2
    ((isUnit_iff_isUnit_det _).2 (isUnit_det_psdSqrt hM))
  have hshq : IsShape β (1 / 4) := ⟨hsh.half_lt, hsh.le_four, le_rfl, by norm_num⟩
  have hL := (htwo β (E₀ (1 / 4) c) hshq le_rfl n S V K hn hK hV F F hF rfl).2.2.2.2.2
  obtain ⟨hm0, hmle⟩ := opNorm_M_le (by omega) hK hU0 hM hL
  set r : ℝ := F.radius β e E₁ K with hr
  set R : ℝ := F.radius β' e' E' K with hR
  obtain ⟨hr1, hrad, -⟩ := hth.one_level β e c E₁ hsh hc le_rfl n S V K hn hK hV F hF
  have hUβ : 1 ≤ F.U ^ β := Real.one_le_rpow hU (by linarith only [hsh.half_lt])
  have hr0 : 0 < r := zero_lt_one.trans_le (hUβ.trans hr1)
  have hge : HasRadiusGE (r • F.A) 1 := fun w => by
    have h10 : (1 : ℝ) ≤ 10 * d * F.U ^ β := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
      exact one_le_mul_of_one_le_of_one_le (by linarith only [this]) hUβ
    refine le_trans ?_ (hrad w)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one h10 2) (vecNormSq_nonneg' w)
  have hratio : (2 * K) ^ (-τ) * r ≤ R :=
    radius_ratio hK hU hCm0 hβ he (by linarith only [hsh.quarter_le, hsh'.le_half]) hE'0 hm0 hmle
  have hR0 : 0 < R := (mul_pos (Real.rpow_pos_of_pos h2K0 _) hr0).trans_le hratio
  set Γ : ℝ := (2 * K) ^ Gb with hΓ
  have hΓ1 : 1 ≤ Γ := Real.one_le_rpow h2K hGb0
  have hΓ0 : 0 ≤ Γ := zero_le_one.trans hΓ1
  have hgood : ∀ᵐ x ∂V.law, ∀ z, IsNetwork (F.net (x z)) ∧ IsIrreducible (F.net (x z)) := by
    filter_upwards [hF.inClass] with x hx z
    exact ⟨InClass.isNetwork (Real.sqrt_pos.2 hU0) (hx z), InClass.isIrreducible (hx z)⟩
  have hθ' : IsCutoff (R • F.A) x₀ m₀ θ := isCutoff_of_le hθ hm
  rcases le_or_gt r R with hcase | hcase
  · set s : ℝ := R / r with hs
    have hs1 : 1 ≤ s := (one_le_div hr0).2 hcase
    have hs0 : 0 < s := zero_lt_one.trans_le hs1
    have hsr : s * r = R := div_mul_cancel₀ R hr0.ne'
    obtain ⟨N, k, θs, -, hN, hcut, hle⟩ :=
      (hcv n S F r Γ x₀ θ hU hr0 hge hΓ1).1 s hs1 (hsr ▸ hθ')
    set xs : Fin N → Vec d := fun i => x₀ + ((4 * √d)⁻¹ * r) • (F.A *ᵥ intVec (k i)) with hxs
    set f : Fin N → Sample d S → ℝ≥0∞ := fun i x => localMin F x r (xs i) (θs i) b Γ with hf
    have hfm : ∀ i, AEMeasurable (f i) V.law := fun i =>
      (hmin d 𝔟 (by omega) n S V K hn hK hV c F hc hF r Γ (xs i) (θs i) b hr0 hΓ1 hApos
        fun y hy => image_eq_zero_of_notMem_tsupport fun h => hy ((hcut i).support h)).1
    set a : ℝ := Cc * (Γ + 1) ^ d * (s ^ d)⁻¹ with ha
    have ha0 : 0 ≤ a := mul_nonneg (mul_nonneg hCc0 (pow_nonneg (by linarith only [hΓ0]) _))
      (inv_nonneg.2 (pow_nonneg hs0.le _))
    have hGG : Γ + 2 ≤ (2 * K) ^ (Gb + τ + 2) := by
      have h4 : (4 : ℝ) ≤ (2 * K) ^ (2 : ℝ) := by
        rw [Real.rpow_two]; nlinarith only [hK]
      calc Γ + 2 ≤ Γ * 4 := by linarith only [hΓ1]
        _ ≤ Γ * (2 * K) ^ (2 : ℝ) := mul_le_mul_of_nonneg_left h4 hΓ0
        _ = (2 * K) ^ (Gb + 2) := by rw [hΓ, ← Real.rpow_add h2K0]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h2K (by linarith only [hτ0])
    have h1 : lqNorm q (fun x => localMin F x R x₀ θ b ((2 * K) ^ (Gb + τ + 2))) V.law ≤
        ENNReal.ofReal a * lqNorm q (fun x => ∑ i, f i x) V.law := by
      refine lqNorm_le_const_mul hq ENNReal.ofReal_ne_top ?_
      filter_upwards [hgood] with x hx
      refine (localMin_anti F x hR0.le (by linarith only [hΓ0]) hGG x₀ θ b).trans ?_
      have := hle x hx b
      rwa [hsr] at this
    have h2 : lqNorm q (fun x => ∑ i, f i x) V.law ≤
        (N : ℝ≥0∞) * (lossFactor K F.U Cq δ * ENNReal.ofReal (F.form b)) := by
      refine (CompactK2.lqNorm_sum_le hq _ fun i _ => hfm i).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ _ fun i _ =>
        hCq n S V K hn hK hV F hF (xs i) b (θs i) (hcut i)).trans_eq ?_
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have haN : a * N ≤ (2 * K) ^ A₁ := by
      have hC : Cc ≤ (2 * K) ^ Cc := by
        refine le_trans ?_ (Real.rpow_le_rpow zero_le_two (by linarith only [hK]) hCc0)
        rcases le_total Cc 1 with h1 | h1
        · exact h1.trans (Real.one_le_rpow one_le_two hCc0)
        · have h := one_add_mul_self_le_rpow_one_add (s := 1) (by norm_num) h1
          rw [show (1 + 1 : ℝ) = 2 by norm_num] at h
          linarith only [h]
      have hΓd : (Γ + 1) ^ d ≤ (2 * K) ^ (d * (Gb + 1)) := by
        have h1' : Γ + 1 ≤ (2 * K) ^ (Gb + 1) := by
          rw [Real.rpow_add h2K0, Real.rpow_one, ← hΓ]
          have := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ 2 * K by linarith only [hK]) hΓ0
          linarith only [this, hΓ1]
        refine (pow_le_pow_left₀ (by linarith only [hΓ0]) h1' d).trans_eq ?_
        rw [← Real.rpow_mul_natCast h2K0.le, mul_comm (Gb + 1)]
      have h3 : a * N ≤ Cc * (Γ + 1) ^ d * Cc := by
        have hsd : 0 < s ^ d := pow_pos hs0 _
        calc a * N ≤ a * (Cc * s ^ d) := mul_le_mul_of_nonneg_left hN ha0
          _ = Cc * (Γ + 1) ^ d * Cc := by
            rw [ha]
            field_simp
      refine h3.trans ?_
      rw [hA₁, show 2 * Cc + d * (Gb + 1) = Cc + d * (Gb + 1) + Cc by ring,
        Real.rpow_add h2K0, Real.rpow_add h2K0]
      exact mul_le_mul (mul_le_mul hC hΓd (pow_nonneg (by linarith only [hΓ0]) _)
        (Real.rpow_nonneg h2K0.le _)) hC hCc0
        (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg h2K0.le _))
    refine h1.trans ((mul_le_mul_right h2 _).trans ?_)
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul ha0]
    exact mul_le_mul_left (ofReal_mul_lossFactor_le hK hU0.le haN
      (by linarith only [hA₂0])) _
  · set σ : ℝ := r / R with hσ
    have hσ1 : 1 ≤ σ := (one_le_div hR0).2 hcase.le
    have hσ0 : 0 ≤ σ := zero_le_one.trans hσ1
    have hrσ : r / σ = R := by
      rw [hσ, div_div_cancel₀ hr0.ne']
    have hστ : σ ≤ (2 * K) ^ τ := by
      rw [hσ, div_le_iff₀ hR0]
      have := mul_le_mul_of_nonneg_left hratio (Real.rpow_nonneg h2K0.le τ)
      rwa [← mul_assoc, ← Real.rpow_add h2K0, add_neg_cancel, Real.rpow_zero, one_mul] at this
    obtain ⟨hcut, hle⟩ := (hcv n S F r Γ x₀ θ hU hr0 hge hΓ1).2 σ hσ1 (hrσ.symm ▸ hθ')
    have hGG : σ * Γ ≤ (2 * K) ^ (Gb + τ + 2) := by
      calc σ * Γ ≤ (2 * K) ^ τ * (2 * K) ^ Gb := mul_le_mul_of_nonneg_right hστ hΓ0
        _ = (2 * K) ^ (τ + Gb) := (Real.rpow_add h2K0 _ _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h2K (by linarith only)
    have h1 : lqNorm q (fun x => localMin F x R x₀ θ b ((2 * K) ^ (Gb + τ + 2))) V.law ≤
        ENNReal.ofReal (σ ^ (2 * m₀ + d + 2)) * lqNorm q
          (fun x => localMin F x r x₀ (fun y => (σ ^ m₀)⁻¹ * θ y) b Γ) V.law := by
      refine lqNorm_le_const_mul hq ENNReal.ofReal_ne_top ?_
      filter_upwards [hgood] with x hx
      refine (localMin_anti F x hR0.le (mul_nonneg hσ0 hΓ0) hGG x₀ θ b).trans ?_
      have := hle x hx b
      rwa [hrσ] at this
    have hσA : σ ^ (2 * m₀ + d + 2) ≤ (2 * K) ^ A₂ := by
      refine (pow_le_pow_left₀ hσ0 hστ _).trans_eq ?_
      rw [← Real.rpow_mul_natCast h2K0.le]
    refine h1.trans ((mul_le_mul_right (hCq n S V K hn hK hV F hF x₀ b _ hcut) _).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_left (ofReal_mul_lossFactor_le hK hU0.le hσA
      (by linarith only [hA₁0])) _

end HDHC
