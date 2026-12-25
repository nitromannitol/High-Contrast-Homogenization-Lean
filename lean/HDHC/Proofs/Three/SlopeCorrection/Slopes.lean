module

public import HDHC.Proofs.Three.SlopeCorrection.Chain
public import HDHC.Proofs.Three.SlopeCorrection.Loads

/-!
# The pieces of the slope and their derivatives

Helpers for `SlopeCorrection.Stmt`: the slope `a = χ∇w_0 + (w_0 - c_C)∇χ` is the sum of `χ∇w_0`, of
the pieces `(w_{i-1} - w_i)∇χ`, `i ≤ N`, and of `(w_N - c_C)∇χ`. Here are the integrals over `𝒰` of
the squared derivatives of `A ∇` times these pieces.
-/

public section

open MeasureTheory Matrix HDHC.CompactK2
open scoped ENNReal ContDiff

namespace HDHC.H11

variable {d n : ℕ} {S : Type*}

/-- The piece `i` of the slope: `χ∇w_0` for `i = 0`, and `(w_{i-1} - w_i)∇χ`. -/
@[expose] noncomputable def piece (χ : Vec d → ℝ) (w : ℕ → Vec d → ℝ) (i : ℕ) (y : Vec d) :
    Vec d :=
  if i = 0 then χ y • vecGrad (w 0) y else (w (i - 1) y - w i y) • vecGrad χ y

theorem sum_piece (χ : Vec d → ℝ) (w : ℕ → Vec d → ℝ) (N : ℕ) (y : Vec d) :
    ∑ i ∈ Finset.range (N + 1), piece χ w i y =
      χ y • vecGrad (w 0) y + (w 0 y - w N y) • vecGrad χ y := by
  rw [Finset.sum_range_succ']
  have h : ∀ i ∈ Finset.range N, piece χ w (i + 1) y = (w i y - w (i + 1) y) • vecGrad χ y :=
    fun i _ => by
      rw [piece, ite_eq_right (Nat.succ_ne_zero i), Nat.add_sub_cancel]
  rw [Finset.sum_congr rfl h, ← Finset.sum_smul, Finset.sum_range_sub' fun i => w i y, add_comm]
  rfl

theorem contDiff_piece {χ : Vec d → ℝ} (hχ : ContDiff ℝ ∞ χ) {w : ℕ → Vec d → ℝ}
    (hw : ∀ i, ContDiff ℝ ∞ (w i)) (i : ℕ) : ContDiff ℝ ∞ (piece χ w i) := by
  unfold piece
  split_ifs
  · exact hχ.smul (TrialLoad.contDiff_vecGrad_of_smooth (hw 0))
  · exact ((hw _).sub (hw _)).smul (TrialLoad.contDiff_vecGrad_of_smooth hχ)

theorem vecGrad_eq_zero_of_notMem {χ : Vec d → ℝ} {y : Vec d} (hy : y ∉ tsupport χ) :
    vecGrad χ y = 0 := by
  have h : fderiv ℝ χ y = 0 := by
    by_contra h
    exact hy (support_fderiv_subset ℝ h)
  funext i
  change fderiv ℝ χ y (Pi.single i 1) = 0
  rw [h, _root_.zero_apply]

theorem tsupport_piece_subset (χ : Vec d → ℝ) (w : ℕ → Vec d → ℝ) (i : ℕ) :
    tsupport (piece χ w i) ⊆ tsupport χ := by
  refine closure_minimal (fun y hy => ?_) (isClosed_tsupport _)
  by_contra h
  refine hy ?_
  unfold piece
  rw [vecGrad_eq_zero_of_notMem h, image_eq_zero_of_notMem_tsupport h]
  split_ifs <;> simp

theorem norm_le_eLen (v : Vec d) : ‖v‖ ≤ eLen v := by
  refine (pi_norm_le_iff_of_nonneg (eLen_nonneg v)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  exact abs_apply_le_eLen v i

theorem eLen_le_norm (hd : 1 ≤ d) (v : Vec d) : eLen v ≤ d * ‖v‖ := by
  rw [eLen_le_iff (by positivity)]
  refine (vecNormSq_le_norm v).trans ?_
  have h : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [mul_pow, sq (d : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg _) h) (Nat.cast_nonneg _)

theorem norm_mulVec_le_of_eLen (hd : 1 ≤ d) {M : Mat d} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (h : ∀ u : Vec d, eLen (M *ᵥ u) ≤ Λ * eLen u) (u : Vec d) : ‖M *ᵥ u‖ ≤ Λ * d * ‖u‖ := by
  refine (norm_le_eLen _).trans ((h u).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (eLen_le_norm hd u) hΛ

/-- A change from the coordinates of `L` to those of `L'`. -/
theorem jet_change (hd : 1 ≤ d) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Vec d → E} (hf : ContDiff ℝ ∞ f) {L L' : Mat d} (hL : L.det ≠ 0) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (h : ∀ u : Vec d, eLen (L⁻¹ *ᵥ (L' *ᵥ u)) ≤ Λ * eLen u) (k : ℕ) (x : Vec d) :
    jet L' f k x ≤ jet L f k x * (Λ * d) ^ k := by
  have e : L' = L * (L⁻¹ * L') := by
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hL), Matrix.one_mul]
  conv_lhs => rw [e]
  refine jet_mul hf L _ (mul_nonneg hΛ (Nat.cast_nonneg _)) ?_ k x
  refine norm_mulVec_le_of_eLen hd hΛ fun u => ?_
  rw [← mulVec_mulVec]
  exact h u

/-- The integral of the squared jets from the integrals of the squares of all derivatives. -/
theorem lintegral_sqJets_le {G : Vec d → Vec d} (hG : ContDiff ℝ ∞ G) (L : Mat d) (h : ℕ)
    (𝒰 : Set (Vec d)) {B : ℝ≥0∞}
    (hB : ∀ l ≤ h, ∀ j : Fin l → Fin d,
      ∫⁻ y in 𝒰, ENNReal.ofReal (vecNormSq (coordDeriv L j G y)) ≤ B) :
    ∫⁻ y in 𝒰, ENNReal.ofReal (sqJets L h G y) ≤
      ((∑ l ∈ Finset.range (h + 1), d ^ (2 * l) : ℕ) : ℝ≥0∞) * B := by
  have hc : ∀ l (j : Fin l → Fin d), Continuous fun y => coordDeriv L j G y :=
    fun l j => K11.continuous_coordDeriv hG L j
  have hm : ∀ l (j : Fin l → Fin d),
      Measurable fun y => ENNReal.ofReal (vecNormSq (coordDeriv L j G y)) := fun l j => by
    refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
    unfold vecNormSq vecDot
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp (hc l j)).mul ((continuous_apply i).comp (hc l j))
  have hpt : ∀ y, ENNReal.ofReal (sqJets L h G y) ≤ ∑ l ∈ Finset.range (h + 1),
      ((d ^ l : ℕ) : ℝ≥0∞) *
        ∑ j : Fin l → Fin d, ENNReal.ofReal (vecNormSq (coordDeriv L j G y)) := by
    intro y
    unfold sqJets
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    refine Finset.sum_le_sum fun l _ => ?_
    have h1 : jet L G l y ^ 2 ≤
        (d ^ l : ℕ) * ∑ j : Fin l → Fin d, vecNormSq (coordDeriv L j G y) := by
      refine (pow_le_pow_left₀ (jet_nonneg _ _ _ _) (jet_le_sum L G l y) 2).trans ?_
      refine sq_sum_le_card_mul_sum_sq.trans ?_
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (Nat.cast_nonneg _)
      rw [vecNormSq_eq_eLen_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_eLen _) 2
    refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => vecNormSq_nonneg _]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_finsetSum _ fun l _ =>
    (Finset.measurable_fun_sum _ fun j _ => hm l j).const_mul _, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun l hl => ?_
  rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun j _ => hm l j),
    lintegral_finsetSum _ fun j _ => hm l j]
  refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun j _ =>
    hB l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)) j)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, two_mul, pow_add, Nat.cast_mul]

/-- The sum of the squared jets of a multiple of `g` by `c`, with bounds for the jets of one of the
two factors. -/
theorem sqJets_le_of_jets {L : Mat d} {h : ℕ} {G : Vec d → Vec d} {x : Vec d} {B : ℝ}
    {q : ℕ → ℝ} (hG : ∀ k ≤ h, jet L G k x ≤ B * ∑ l ∈ Finset.range (h + 1), q l) :
    sqJets L h G x ≤ ((h + 1 : ℕ) : ℝ) ^ 2 * B ^ 2 * ∑ l ∈ Finset.range (h + 1), q l ^ 2 := by
  unfold sqJets
  have h1 : ∀ k ∈ Finset.range (h + 1), jet L G k x ^ 2 ≤
      B ^ 2 * (((h + 1 : ℕ) : ℝ) * ∑ l ∈ Finset.range (h + 1), q l ^ 2) := by
    intro k hk
    refine (pow_le_pow_left₀ (jet_nonneg _ _ _ _)
      (hG k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))) 2).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    refine sq_sum_le_card_mul_sum_sq.trans_eq ?_
    rw [Finset.card_range]
  refine (Finset.sum_le_sum h1).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- The top piece `χ∇w_0`. -/
theorem sqJets_top_le {χ : Vec d → ℝ} (hχ : ContDiff ℝ ∞ χ) {s : Vec d → ℝ}
    (hs : ContDiff ℝ ∞ s) (A L : Mat d) {h : ℕ} {Cχ : ℝ} (x : Vec d)
    (hC : ∀ k ≤ h, jet L χ k x ≤ Cχ) :
    sqJets L h (fun y => A *ᵥ (χ y • vecGrad s y)) x ≤
      ((h + 1 : ℕ) : ℝ) ^ 2 * (Cχ * 2 ^ h) ^ 2 * sqJets L h (fun y => A *ᵥ vecGrad s y) x := by
  have hG : ContDiff ℝ ∞ fun y => A *ᵥ vecGrad s y :=
    (mclm A).contDiff.comp (TrialLoad.contDiff_vecGrad_of_smooth hs)
  have e : (fun y => A *ᵥ (χ y • vecGrad s y)) = fun y => χ y • (A *ᵥ vecGrad s y) :=
    funext fun y => mulVec_smul _ _ _
  rw [e]
  exact sqJets_le_of_jets fun k hk => jet_smul_le_of_bound hχ hG L hk x hC

/-- The squared jets of one difference `g = w_{i-1} - w_i` of two smoothings. -/
theorem sum_sq_jet_diff_le (hd : 1 ≤ d) {s₁ s₂ : Vec d → ℝ} (h₁ : ContDiff ℝ ∞ s₁)
    (h₂ : ContDiff ℝ ∞ s₂) {A₁ A₂ : Mat d} (hA₁ : A₁ᵀ = A₁) (hA₂ : A₂ᵀ = A₂) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hdet : (r₁ • A₁).det ≠ 0) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hstep : ∀ u : Vec d, eLen ((r₁ • A₁)⁻¹ *ᵥ ((r₂ • A₂) *ᵥ u)) ≤ Λ * eLen u)
    (h : ℕ) (x : Vec d) (b : ℝ) :
    ∑ l ∈ Finset.range (h + 1), jet (r₂ • A₂) (fun y => s₁ y - s₂ y) l x ^ 2 ≤
      2 * (b - s₁ x) ^ 2 + 2 * (b - s₂ x) ^ 2 +
      2 * d ^ 2 * ((Λ * d) ^ (2 * h) * r₁ ^ 2 *
          sqJets (r₁ • A₁) h (fun y => A₁ *ᵥ vecGrad s₁ y) x +
        r₂ ^ 2 * sqJets (r₂ • A₂) h (fun y => A₂ *ᵥ vecGrad s₂ y) x) := by
  have hΛd : 1 ≤ Λ * d := one_le_mul_of_one_le_of_one_le hΛ (by exact_mod_cast hd)
  have hsm : ContDiff ℝ ∞ fun y => s₁ y - s₂ y := h₁.sub h₂
  rw [Finset.sum_range_succ']
  have h0 : jet (r₂ • A₂) (fun y => s₁ y - s₂ y) 0 x ^ 2 ≤
      2 * (b - s₁ x) ^ 2 + 2 * (b - s₂ x) ^ 2 := by
    rw [jet_zero, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (b - s₁ x + (b - s₂ x))]
  set q₁ : ℕ → ℝ := fun l => jet (r₁ • A₁) (fun y => A₁ *ᵥ vecGrad s₁ y) l x with hq₁
  set q₂ : ℕ → ℝ := fun l => jet (r₂ • A₂) (fun y => A₂ *ᵥ vecGrad s₂ y) l x with hq₂
  have hstep' : ∀ l ∈ Finset.range h, jet (r₂ • A₂) (fun y => s₁ y - s₂ y) (l + 1) x ^ 2 ≤
      2 * d ^ 2 * ((Λ * d) ^ (2 * h) * r₁ ^ 2 * q₁ l ^ 2 + r₂ ^ 2 * q₂ l ^ 2) := by
    intro l hl
    have hlh : l + 1 ≤ h := Finset.mem_range.1 hl
    have e1 : jet (r₂ • A₂) s₁ (l + 1) x ≤ r₁ * d * q₁ l * (Λ * d) ^ h := by
      refine (jet_change hd h₁ hdet (le_trans zero_le_one hΛ) hstep (l + 1) x).trans ?_
      exact mul_le_mul (jet_succ_le h₁ hA₁ hr₁ l x) (pow_le_pow_right₀ hΛd hlh)
        (pow_nonneg (le_trans zero_le_one hΛd) _)
        (mul_nonneg (mul_nonneg hr₁ (Nat.cast_nonneg _)) (jet_nonneg _ _ _ _))
    have e2 : jet (r₂ • A₂) s₂ (l + 1) x ≤ r₂ * d * q₂ l := jet_succ_le h₂ hA₂ hr₂ l x
    have e3 := (jet_sub_le h₁ h₂ (r₂ • A₂) (l + 1) x).trans (add_le_add e1 e2)
    refine (pow_le_pow_left₀ (jet_nonneg _ _ _ _) e3 2).trans ?_
    refine (add_sq_le).trans_eq ?_
    rw [two_mul h, pow_add]
    ring
  have hsum : ∀ (q : ℕ → ℝ), ∑ l ∈ Finset.range h, q l ^ 2 ≤ ∑ l ∈ Finset.range (h + 1), q l ^ 2 :=
    fun q => by
      rw [Finset.sum_range_succ]
      exact le_add_of_nonneg_right (sq_nonneg _)
  have h1 := Finset.sum_le_sum hstep'
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
  refine (add_le_add h1 h0).trans ?_
  rw [add_comm]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (hsum q₁) ?_) (mul_le_mul_of_nonneg_left (hsum q₂) (sq_nonneg _)))
    (by positivity))
  exact mul_nonneg (pow_nonneg (le_trans zero_le_one hΛd) _) (sq_nonneg _)

end HDHC.H11
