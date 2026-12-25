module

public import HDHC.Statements.Three.GridHitting
public import HDHC.Statements.Compact.LowerLevelLoads
public import HDHC.Proofs.Three.GridHitting.Sample
public import HDHC.Proofs.Three.EllipsoidDecay.Levels
public import HDHC.Proofs.Compact.ListGeometry
public import HDHC.Proofs.Walk.AffineEnvironment.Moments

/-!
# The hitting bound on a grid

Target `GridHitting.Stmt`: The inputs `LowerLevelLoads` (the loads of the lower level) and
`LevelDecay` (a mass on the lower level, hence the bounds (6.22) of its matrices) are hypotheses.

The proof compares with the paper as follows. The flux of `K_Z ∇g` through the faces is replaced by
a discrete divergence-free current, so no divergence theorem is needed; see
`HDHC/Proofs/Three/GridHitting/Current.lean`.
-/

public section

open MeasureTheory Matrix Set
open scoped ENNReal
open HDHC.CompactK2 (eLen eLen_nonneg vecNormSq_eq_eLen_sq)

namespace HDHC

namespace GridHit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {q : ℝ}

private theorem lqNorm_add {f g : Ω → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hq : 1 ≤ q) : lqNorm q (fun x => f x + g x) μ ≤ lqNorm q f μ + lqNorm q g μ :=
  ENNReal.lintegral_Lp_add_le hf.aemeasurable hg.aemeasurable hq

private theorem lqNorm_sum {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) (hq : 1 ≤ q) :
    lqNorm q (fun x => ∑ i ∈ s, f i x) μ ≤ ∑ i ∈ s, lqNorm q (f i) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hq0 : (0 : ℝ) < q := by linarith
    simp [lqNorm, ENNReal.zero_rpow_of_pos hq0, hq0]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (lqNorm_add (hf i) (Finset.measurable_sum _ fun j _ => hf j) hq).trans
      (add_le_add le_rfl ih)

private theorem lqNorm_const_mul_le {f : Ω → ℝ≥0∞} (hf : Measurable f) (c : ℝ≥0∞) (hq : 1 ≤ q) :
    lqNorm q (fun x => c * f x) μ ≤ c * lqNorm q f μ :=
  WalkW7.lqNorm_le_of_ae_le hq hf (Filter.Eventually.of_forall fun _ => le_rfl)

private theorem natCast_le_two_pow (N : ℕ) {K : ℝ} (hK : 1 ≤ K) : (N : ℝ) ≤ (2 * K) ^ (N : ℝ) := by
  have h1 : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self.le
  rw [Real.rpow_natCast]
  exact h1.trans (pow_le_pow_left₀ (by norm_num) (by linarith) N)

/-- The moment of a power of the weight of a cell. -/
private theorem lqNorm_weight_le {d n : ℕ} {S : Type*} [MeasurableSpace S] {E : WalkEnv d n S}
    {s : WalkConst} {K U : ℝ} (hE : E.IsEnvironment s K U) (hK : 1 ≤ K) (z : Fin d → ℤ) {a q : ℝ}
    (ha : 1 ≤ a) (hq : 1 ≤ q) (h0 : ∀ᵐ x ∂E.law, 0 ≤ E.weights x z) :
    lqNorm q (fun x => ENNReal.ofReal (E.weights x z ^ a)) E.law ≤
      ENNReal.ofReal ((2 * K) ^ |s.cH (a * q)|) := by
  have hq0 : 0 < q := by linarith
  have haq : 1 ≤ a * q := one_le_mul_of_one_le_of_one_le ha hq
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h1 : ∫⁻ x, ENNReal.ofReal (E.weights x z ^ a) ^ q ∂E.law ≤
      ENNReal.ofReal ((2 * K) ^ |s.cH (a * q)|) := by
    refine le_trans (le_of_eq (lintegral_congr_ae ?_))
      ((WalkW7.lintegral_weights_rpow_le hE z haq).trans
        (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le h2K (le_abs_self _))))
    filter_upwards [h0] with x hx
    rw [← ENNReal.ofReal_rpow_of_nonneg hx (by linarith), ← ENNReal.rpow_mul]
  refine (ENNReal.rpow_le_rpow h1 (by positivity)).trans ?_
  refine (ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.2
    (Real.one_le_rpow h2K (abs_nonneg _))) ?_).trans_eq (ENNReal.rpow_one _)
  rw [div_le_one hq0]
  exact hq

/-- The norm of a sum of the three parts of the hitting bound. -/
private theorem norm_parts {ι κ τ η : Type*} (hq : 1 ≤ q) {Z : Ω → ℝ≥0∞}
    (C : Finset ι) (B : ι → Finset κ) (w : κ → Ω → ℝ≥0∞) (TP : Finset τ) (I : τ → ℝ≥0∞)
    (Y : τ → Ω → ℝ≥0∞) (Tc : Finset η) (w' : η → Ω → ℝ≥0∞) (a b c L I₀ : ℝ≥0∞)
    (hw : ∀ k, Measurable (w k)) (hY : ∀ k, Measurable (Y k)) (hw' : ∀ z, Measurable (w' z))
    (hwn : ∀ k, lqNorm q (w k) μ ≤ L) (hYn : ∀ k, lqNorm q (Y k) μ ≤ L)
    (hw'n : ∀ z, lqNorm q (w' z) μ ≤ L) (hI : ∑ k ∈ TP, I k ≤ I₀)
    (h : ∀ᵐ x ∂μ, Z x ≤ (∑ z ∈ C, ∑ k ∈ B z, a * w k x) + b * (∑ k ∈ TP, I k * Y k x) +
      c * ∑ z ∈ Tc, w' z x) :
    lqNorm q Z μ ≤ L * ((∑ z ∈ C, (B z).card * a) + b * I₀ + c * Tc.card) := by
  have hXm : Measurable fun x => ∑ z ∈ C, ∑ k ∈ B z, a * w k x :=
    Finset.measurable_sum _ fun z _ => Finset.measurable_sum _ fun k _ => (hw k).const_mul _
  have hYm : Measurable fun x => ∑ k ∈ TP, I k * Y k x :=
    Finset.measurable_sum _ fun k _ => (hY k).const_mul _
  have hWm : Measurable fun x => ∑ z ∈ Tc, w' z x := Finset.measurable_sum _ fun z _ => hw' z
  have hX : lqNorm q (fun x => ∑ z ∈ C, ∑ k ∈ B z, a * w k x) μ ≤
      L * ∑ z ∈ C, ((B z).card : ℝ≥0∞) * a := by
    refine (lqNorm_sum C (fun z => Finset.measurable_sum _ fun k _ => (hw k).const_mul _)
      hq).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    refine (lqNorm_sum _ (fun k => (hw k).const_mul _) hq).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => a * L) fun k _ =>
      (lqNorm_const_mul_le (hw k) _ hq).trans (mul_le_mul_right (hwn k) _)).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  have hYb : lqNorm q (fun x => ∑ k ∈ TP, I k * Y k x) μ ≤ L * I₀ := by
    refine (lqNorm_sum TP (fun k => (hY k).const_mul _) hq).trans ?_
    refine (Finset.sum_le_sum (g := fun k => I k * L) fun k _ =>
      (lqNorm_const_mul_le (hY k) _ hq).trans (mul_le_mul_right (hYn k) _)).trans ?_
    rw [← Finset.sum_mul, mul_comm]
    exact mul_le_mul_right hI _
  have hW : lqNorm q (fun x => ∑ z ∈ Tc, w' z x) μ ≤ L * Tc.card := by
    refine (lqNorm_sum Tc hw' hq).trans ((Finset.sum_le_sum fun z _ => hw'n z).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  refine (WalkW7.lqNorm_le_of_ae_le (C := 1) hq ((hXm.add (hYm.const_mul b)).add
    (hWm.const_mul c)) (by simpa only [one_mul, Pi.add_apply] using h)).trans ?_
  rw [one_mul]
  refine (lqNorm_add (hXm.add (hYm.const_mul b)) (hWm.const_mul c) hq).trans ?_
  refine (add_le_add (lqNorm_add hXm (hYm.const_mul b) hq) le_rfl).trans ?_
  rw [mul_add, mul_add]
  refine add_le_add (add_le_add hX ?_) ?_
  · refine (lqNorm_const_mul_le hYm _ hq).trans ((mul_le_mul_right hYb _).trans_eq ?_)
    ring
  · refine (lqNorm_const_mul_le hWm _ hq).trans ((mul_le_mul_right hW _).trans_eq ?_)
    ring

/-- The choice of the length `r = Γ l` of the cutoff. -/
private theorem lengths {d ρ l : ℕ} {K κ C₁ GY R : ℝ} (hK : 1 ≤ K) (hκ : 0 ≤ κ) (hC₁ : 0 ≤ C₁)
    (hGY : 0 ≤ GY) (hrad : R ≤ (2 * K) ^ C₁ * l) :
    let N₀ : ℕ := 16 * d * (ρ + 2) ^ 2 + 12
    let r : ℝ := (2 * K) ^ (κ + C₁ + GY + N₀) * l
    4 * R * ((2 * K) ^ GY + 2) ≤ r ∧ 16 * (2 * K) ^ κ * d * ((ρ + 2) * l : ℝ) ^ 2 ≤ r ^ 2 := by
  intro N₀ r
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hN₀K : (N₀ : ℝ) ≤ (2 * K) ^ (N₀ : ℝ) := natCast_le_two_pow N₀ hK
  have h12 : (12 : ℝ) ≤ N₀ := by exact_mod_cast Nat.le_add_left 12 _
  have h16 : (16 * d * (ρ + 2) ^ 2 : ℝ) ≤ N₀ := by
    have : (16 * d * (ρ + 2) ^ 2 : ℕ) ≤ N₀ := Nat.le_add_right _ _
    exact_mod_cast this
  set lam : ℝ := (2 * K) ^ κ with hlam
  set A : ℝ := (2 * K) ^ C₁ with hA
  set B : ℝ := (2 * K) ^ GY with hB
  set P : ℝ := (2 * K) ^ (N₀ : ℝ) with hP
  have hlam1 : 1 ≤ lam := Real.one_le_rpow h2K hκ
  have hA1 : 1 ≤ A := Real.one_le_rpow h2K hC₁
  have hB1 : 1 ≤ B := Real.one_le_rpow h2K hGY
  have hP1 : 1 ≤ P := Real.one_le_rpow h2K (Nat.cast_nonneg _)
  have hr : r = lam * A * B * P * l := by
    simp only [r, hlam, hA, hB, hP, Real.rpow_add h2K0]
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hlam0 : 0 ≤ lam := zero_le_one.trans hlam1
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  have hP0 : 0 ≤ P := zero_le_one.trans hP1
  constructor
  · have h1 : 4 * R * (B + 2) ≤ 4 * (A * l) * (3 * B) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hrad (by norm_num)) (by linarith) (by linarith)
        (mul_nonneg (by norm_num) (mul_nonneg hA0 hl0))
    have h2 : A * 12 ≤ lam * A * P :=
      mul_le_mul (le_mul_of_one_le_left hA0 hlam1) (h12.trans hN₀K) (by norm_num)
        (mul_nonneg hlam0 hA0)
    have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hB0 hl0)
    rw [hr]
    refine h1.trans (le_trans (le_of_eq (by ring)) (h3.trans_eq (by ring)))
  · have h1 : (16 * d * (ρ + 2) ^ 2 : ℝ) ≤ P := h16.trans hN₀K
    have h2 : lam * P ≤ lam * A * B * P :=
      mul_le_mul_of_nonneg_right (le_trans (le_mul_of_one_le_right hlam0 hA1)
        (le_mul_of_one_le_right (mul_nonneg hlam0 hA0) hB1)) hP0
    have h3 : lam * (16 * d * (ρ + 2) ^ 2) ≤ (lam * A * B * P) ^ 2 := by
      have h4 : P ≤ lam * A * B * P := (le_mul_of_one_le_left hP0 hlam1).trans h2
      have h5 : lam ≤ lam * A * B * P := (le_mul_of_one_le_right hlam0 hP1).trans h2
      rw [sq (lam * A * B * P)]
      exact mul_le_mul h5 (h1.trans h4) (by positivity) (hlam0.trans h5)
    have h6 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (l : ℝ))
    rw [hr]
    linear_combination h6

/-- The three parts of the bound are below `H`. -/
private theorem arith {d l : ℕ} (hd : 2 ≤ d) {U t r Γ lam det v cs box CL cu C₂ E₁ Ccard Tcard : ℝ}
    (hl : 1 ≤ (l : ℝ)) (hU : 0 < U) (hUl : U ≤ (l : ℝ) ^ 2) (ht : 0 < t) (hr : r = Γ * l)
    (hΓ : 1 ≤ Γ) (hlam : 1 ≤ lam) (hdet : 0 < det) (hv : 0 ≤ v) (hcs : 0 ≤ cs) (hbox : 0 ≤ box)
    (hCL : 0 ≤ CL) (hcu : 0 ≤ cu) (hCcard : Ccard ≤ (6 * r) ^ d * det * v)
    (hTcard : Tcard ≤ (d + 1) * Ccard) :
    cs * box * Ccard + 8 * t * (CL * (r ^ d * det / (r ^ 2 * U))) +
      8 * t * cu * ((C₂ * lam ^ 2 / r ^ 2) ^ 2 + 2 * d * (E₁ * lam ^ 4 / r ^ 2) ^ 2) * Tcard ≤
    (cs * box * (6 ^ d * v) + 8 * CL +
        8 * cu * (C₂ ^ 2 + 2 * d * E₁ ^ 2) * ((d + 1) * (6 ^ d * v))) *
      (lam ^ 8 * (Γ ^ d * det) * ((l : ℝ) ^ d + t * (l : ℝ) ^ (d - 2) / U)) := by
  set P : ℝ := Γ ^ d * det with hP
  set W : ℝ := (l : ℝ) ^ d + t * (l : ℝ) ^ (d - 2) / U with hW
  set Ce : ℝ := C₂ ^ 2 + 2 * d * E₁ ^ 2 with hCe
  have hl0 : (0 : ℝ) < l := by linarith
  have hr0 : 0 < r := by rw [hr]; exact mul_pos (by linarith) hl0
  have hlr : (l : ℝ) ≤ r := by rw [hr]; exact le_mul_of_one_le_left hl0.le hΓ
  have hP0 : 0 ≤ P := mul_nonneg (pow_nonneg (by linarith) _) hdet.le
  have hlam0 : 0 ≤ lam := by linarith
  have hlam8 : 1 ≤ lam ^ 8 := one_le_pow₀ hlam
  have h8 : (0 : ℝ) ≤ 8 * t := by linarith
  have htl : 0 ≤ t * (l : ℝ) ^ (d - 2) / U :=
    div_nonneg (mul_nonneg ht.le (pow_nonneg hl0.le _)) hU.le
  have hld0 : 0 ≤ (l : ℝ) ^ d := pow_nonneg hl0.le _
  have hW0 : 0 ≤ W := add_nonneg hld0 htl
  have hldW : (l : ℝ) ^ d ≤ W := le_add_of_nonneg_right htl
  have htW : t * (l : ℝ) ^ (d - 2) / U ≤ W := le_add_of_nonneg_left hld0
  have hld2 : (l : ℝ) ^ d = (l : ℝ) ^ (d - 2) * (l : ℝ) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  have hCcard' : Ccard ≤ 6 ^ d * v * P * (l : ℝ) ^ d := by
    refine hCcard.trans_eq ?_
    rw [hP, hr, mul_pow, mul_pow]
    ring
  have h6v : (0 : ℝ) ≤ 6 ^ d * v := mul_nonneg (by positivity) hv
  have T1 : cs * box * Ccard ≤ cs * box * (6 ^ d * v) * (lam ^ 8 * P * W) := by
    have h1 : Ccard ≤ 6 ^ d * v * (lam ^ 8 * P * W) := by
      refine hCcard'.trans ?_
      have h2 : P * (l : ℝ) ^ d ≤ lam ^ 8 * P * W :=
        mul_le_mul (le_mul_of_one_le_left hP0 hlam8) hldW hld0
          (mul_nonneg (pow_nonneg hlam0 _) hP0)
      exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h2 h6v)
    exact (mul_le_mul_of_nonneg_left h1 (mul_nonneg hcs hbox)).trans_eq (by ring)
  have T2 : 8 * t * (CL * (r ^ d * det / (r ^ 2 * U))) ≤ 8 * CL * (lam ^ 8 * P * W) := by
    have h1 : r ^ d * det / (r ^ 2 * U) ≤ P * (l : ℝ) ^ (d - 2) / U := by
      have h2 : r ^ d * det = P * (l : ℝ) ^ (d - 2) * (l : ℝ) ^ 2 := by
        rw [hP, hr, mul_pow, hld2]
        ring
      rw [h2, div_le_div_iff₀ (mul_pos (pow_pos hr0 2) hU) hU]
      have h3 : (l : ℝ) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hl0.le hlr 2
      have h4 : 0 ≤ P * (l : ℝ) ^ (d - 2) := mul_nonneg hP0 (pow_nonneg hl0.le _)
      have h5 := mul_le_mul_of_nonneg_left h3 (mul_nonneg h4 hU.le)
      linear_combination h5
    have h6 : 8 * t * (CL * (r ^ d * det / (r ^ 2 * U))) ≤
        8 * CL * (P * (t * (l : ℝ) ^ (d - 2) / U)) := by
      have h7 := mul_le_mul_of_nonneg_left h1 (mul_nonneg h8 hCL)
      refine le_trans (le_of_eq (by ring)) (h7.trans_eq ?_)
      ring
    refine h6.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) hCL))
    exact mul_le_mul (le_mul_of_one_le_left hP0 hlam8) htW htl
      (mul_nonneg (pow_nonneg hlam0 _) hP0)
  have T3 : 8 * t * cu * ((C₂ * lam ^ 2 / r ^ 2) ^ 2 + 2 * d * (E₁ * lam ^ 4 / r ^ 2) ^ 2) *
      Tcard ≤ 8 * cu * Ce * ((d + 1) * (6 ^ d * v)) * (lam ^ 8 * P * W) := by
    set er : ℝ := (C₂ * lam ^ 2 / r ^ 2) ^ 2 + 2 * d * (E₁ * lam ^ 4 / r ^ 2) ^ 2 with her
    have her0 : 0 ≤ er := by positivity
    have hCe0 : 0 ≤ Ce := by positivity
    have h1 : er ≤ Ce * lam ^ 8 / (l : ℝ) ^ 4 := by
      have h2 : er = (C₂ ^ 2 * lam ^ 4 + 2 * d * E₁ ^ 2 * lam ^ 8) / r ^ 4 := by
        rw [her]
        ring
      have h3 : C₂ ^ 2 * lam ^ 4 + 2 * d * E₁ ^ 2 * lam ^ 8 ≤ Ce * lam ^ 8 := by
        have h4 : lam ^ 4 ≤ lam ^ 8 := pow_le_pow_right₀ hlam (by norm_num)
        rw [hCe, add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left h4 (sq_nonneg _)) le_rfl
      rw [h2]
      exact div_le_div₀ (mul_nonneg hCe0 (pow_nonneg hlam0 _)) h3 (pow_pos hl0 4)
        (pow_le_pow_left₀ hl0.le hlr 4)
    have h5 : Tcard ≤ (d + 1) * (6 ^ d * v * P * (l : ℝ) ^ d) :=
      hTcard.trans (mul_le_mul_of_nonneg_left hCcard' (by positivity))
    have h7 : t * ((l : ℝ) ^ d / (l : ℝ) ^ 4) ≤ W := by
      refine le_trans ?_ htW
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ ht.le
      rw [div_le_div_iff₀ (pow_pos hl0 4) hU, hld2]
      have h8' := mul_le_mul_of_nonneg_left hUl
        (show 0 ≤ (l : ℝ) ^ (d - 2) * (l : ℝ) ^ 2 from
          mul_nonneg (pow_nonneg hl0.le _) (pow_nonneg hl0.le _))
      linear_combination h8'
    have hcu8 : 0 ≤ 8 * t * cu := mul_nonneg h8 hcu
    have hb : 0 ≤ Ce * lam ^ 8 / (l : ℝ) ^ 4 :=
      div_nonneg (mul_nonneg hCe0 (pow_nonneg hlam0 _)) (pow_nonneg hl0.le _)
    have h9 : 8 * t * cu * er * Tcard ≤ 8 * t * cu * (Ce * lam ^ 8 / (l : ℝ) ^ 4) *
        ((d + 1) * (6 ^ d * v * P * (l : ℝ) ^ d)) :=
      (mul_le_mul_of_nonneg_left h5 (mul_nonneg hcu8 her0)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hcu8)
          (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg h6v hP0) hld0)))
    refine h9.trans ?_
    have h10 : 0 ≤ 8 * cu * Ce * ((d + 1) * (6 ^ d * v)) * (lam ^ 8 * P) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hcu) hCe0)
        (mul_nonneg (by positivity) h6v)) (mul_nonneg (pow_nonneg hlam0 _) hP0)
    have h11 := mul_le_mul_of_nonneg_left h7 h10
    refine le_trans (le_of_eq (by ring)) (h11.trans_eq (by ring))
  rw [add_mul, add_mul]
  exact add_le_add (add_le_add T1 T2) T3

/-- The bounds of the matrices of a level with `λ = (2K)^{2 κ₁}`. -/
private theorem level_facts {d n : ℕ} {S : Type} [MeasurableSpace S] {V : CellEnv d S}
    {G : Level d n S} {c K κ₁ : ℝ} (hd : 1 ≤ d) (hG : IsLevel V c G) (hK : 1 < K) (hκ₁ : 0 ≤ κ₁)
    (h : ∀ a : Vec d, eLen (G.A *ᵥ a) ≤ (2 * K) ^ κ₁ * √G.U * eLen a ∧
      eLen (G.A⁻¹ *ᵥ a) ≤ (2 * K) ^ κ₁ * eLen a ∧
      eLen (G.Km *ᵥ a) ≤ (2 * K) ^ κ₁ * eLen (G.A *ᵥ a)) :
    let lam : ℝ := (2 * K) ^ (2 * κ₁)
    (∀ u : Vec d, vecNormSq (G.A⁻¹ *ᵥ u) ≤ lam * vecNormSq u) ∧
      (∀ a : Vec d, vecNormSq (G.Km *ᵥ a) ≤ lam * vecNormSq (G.A *ᵥ a)) ∧
      (∀ a : Vec d, vecNormSq (G.A *ᵥ a) ≤ lam * G.U * vecNormSq a) ∧
      (2 * K) ^ (-(2 * κ₁ * d)) ≤ G.A.det ∧ 0 < opNorm G.M := by
  intro lam
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hlam0 : 0 < lam := Real.rpow_pos_of_pos h2K0 _
  have hlamsq : lam = ((2 * K) ^ κ₁) ^ 2 := by
    rw [sq, ← Real.rpow_add h2K0]
    simp only [lam, two_mul]
  have hGU : 0 < G.U := by linarith [hG.one_le]
  have hsq : ∀ (u w : Vec d) (t : ℝ), eLen u ≤ t * eLen w →
      vecNormSq u ≤ t ^ 2 * vecNormSq w := by
    intro u w t h
    rw [vecNormSq_eq_eLen_sq, vecNormSq_eq_eLen_sq, ← mul_pow]
    exact pow_le_pow_left₀ (eLen_nonneg _) h 2
  have hinv : ∀ u : Vec d, vecNormSq (G.A⁻¹ *ᵥ u) ≤ lam * vecNormSq u := fun u => by
    rw [hlamsq]
    exact hsq _ _ _ (h u).2.1
  refine ⟨hinv, fun a => ?_, fun a => ?_, ?_, ?_⟩
  · rw [hlamsq]
    exact hsq _ _ _ (h a).2.2
  · refine (hsq _ _ _ (h a).1).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt hGU.le, hlamsq]
  · refine EllDecay.det_A_ge hG hK (by linarith) fun a => ?_
    rw [Real.rpow_neg h2K0.le]
    change lam⁻¹ * _ ≤ _
    rw [inv_mul_le_iff₀ hlam0]
    have h' := hinv (G.A *ᵥ a)
    have hA : IsUnit G.A.det := (isUnit_iff_isUnit_det _).1 hG.posDef_A.isUnit
    rwa [mulVec_mulVec, nonsing_inv_mul _ hA, one_mulVec] at h'
  · set w : Vec d := Pi.single ⟨0, hd⟩ 1 with hw
    have hw1 : vecNormSq w = 1 := by
      simp [vecNormSq, vecDot, hw, Pi.single_apply]
    have h2 := (opNorm_le_iff hG.posDef_M.posSemidef (opNorm_nonneg _)).1 le_rfl w
    rw [vecDot_eq_dotProduct, matVecMul_eq_mulVec, hw1, mul_one] at h2
    refine lt_of_lt_of_le ?_ h2
    have h3 := hG.posDef_M.dotProduct_mulVec_pos (x := w) fun h => by
      have := congrFun h ⟨0, hd⟩
      simp [hw] at this
    simpa using h3

private theorem level_of_chain {d n : ℕ} {S : Type*} [MeasurableSpace S] {V : CellEnv d S}
    {κ c : ℝ} {G : Level d n S} (N : ℕ) :
    ∀ F : Level d n S, IsLevel V c F → IsChainBelow V κ c N F G → IsLevel V c G := by
  induction N with
  | zero =>
    intro F hF h
    have h' : G = F := h
    rwa [h']
  | succ N ih =>
    intro F _ h
    obtain ⟨F', hF', -, h'⟩ := h
    exact ih F' hF' h'

private theorem hitMass_side {d n : ℕ} {S : Type*} [MeasurableSpace S] (F : Level d n S)
    (V : CellEnv d S) (m : Sample d S → Contact d n → ℝ) (κ₀ t : ℝ) (side : Bool)
    (D : Set (Fin d → ℤ)) (x : Sample d S) :
    (F.sideEnv V m κ₀ side).hitMass t D x =
      ∑' y, ENNReal.ofReal (m x y) *
        (fieldWalk κ₀ (fun z => if side then (F.field x z)ᵀ else F.field x z) (m x) t).prob y
          {p | ∃ q ∈ WalkPath.positions y p, q.1 ∈ D} := by
  have hset : ∀ y : Contact d n,
      {p : List (WalkStep (Fin d → ℤ) (Contact d n)) |
        ∃ z ∈ WalkPath.visited Prod.fst y p, z ∈ D} =
      {p | ∃ q ∈ WalkPath.positions y p, q.1 ∈ D} := by
    intro y
    ext p
    constructor
    · rintro ⟨z, ⟨q, hq, rfl⟩, hz⟩
      exact ⟨q, hq, hz⟩
    · rintro ⟨q, hq, hz⟩
      exact ⟨q.1, ⟨q, hq, rfl⟩, hz⟩
  unfold WalkEnv.hitMass
  refine tsum_congr fun y => ?_
  rw [hset]
  cases side <;> rfl

/-- The mass of the cells of `C` is below the powers of the weights near them. -/
private theorem faceSum_le {d n : ℕ} {cs : ℝ} (hcs : 0 ≤ cs) {k : ℕ}
    {A : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ} {m : Contact d n → ℝ}
    (hm : IsSpeedMass cs k A H m) (C : Finset (Fin d → ℤ)) :
    ENNReal.ofReal (∑ z ∈ C, faceSum z m) ≤
      ∑ z ∈ C, ∑ z' ∈ latticeBox k z, ENNReal.ofReal cs * ENNReal.ofReal (H z' ^ cs) := by
  rw [ENNReal.ofReal_sum_of_nonneg (f := fun z => faceSum z m) fun z _ =>
    Finset.sum_nonneg fun s _ => (contactArea_pos d n).le.trans (hm.area_le _)]
  refine Finset.sum_le_sum fun z _ => ?_
  have hne : (latticeBox k z).Nonempty := by
    refine Finset.card_pos.1 ?_
    rw [WalkW7.card_latticeBox]
    positivity
  obtain ⟨z₁, hz₁, hmax⟩ := Finset.exists_max_image (latticeBox k z) H hne
  have h3 := hm.mass_le z (H z₁) hmax
  refine (ENNReal.ofReal_le_ofReal h3).trans ?_
  rw [ENNReal.ofReal_mul hcs]
  exact Finset.single_le_sum (f := fun z' => ENNReal.ofReal cs * ENNReal.ofReal (H z' ^ cs))
    (fun _ _ => zero_le) hz₁

end GridHit

open GridHit in
/-- `GridHitting` from the loads of the lower level and the decay on the levels. -/
theorem GridHitting.proof_of (hlow : LowerLevelLoads.Stmt) (hdec : LevelDecay.Stmt) :
    GridHitting.Stmt := by
  intro d 𝔟 E₀ β e m₀ c E M hstd s N ρ C₁ hC₁
  have hd3 := hstd.three_le
  have hd : 1 ≤ d := by omega
  obtain ⟨GY, pY, r₀, hGY, hlow⟩ := hlow d 𝔟 E₀ β e m₀ hd3 hstd.compare hstd.threshold hstd.shape
    hstd.two_le hstd.compact c E hstd.one_le_class hstd.radius
  obtain ⟨κ₁, hκ₁, hlev⟩ := TrialLoad.exists_level_bounds hdec MeanComparison.proof d 𝔟 c hd3
    hstd.one_le_class
  obtain ⟨cu, E₁, C₂, hcu, hE₁, hC₂, hsample⟩ := sample_bound hd (max s.c 1)
  obtain ⟨CL, hCL, hpatch⟩ := exists_patch_bound d (m₀ + d + 1) hd
  have hv0 : 0 ≤ (volume (eucBall d)).toReal := ENNReal.toReal_nonneg
  set v : ℝ := (volume (eucBall d)).toReal with hv
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = max s.c 1 * ((2 * s.k + 1) ^ d : ℕ) * (6 ^ d * v) + 8 * CL +
      8 * cu * (C₂ ^ 2 + 2 * d * E₁ ^ 2) * ((d + 1) * (6 ^ d * v)) := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = 2 * κ₁ + C₁ + GY + (16 * d * (ρ + 2) ^ 2 + 12 : ℕ) := ⟨_, rfl⟩
  obtain ⟨Cf, hCf⟩ : ∃ Cf : ℝ, Cf = ⌈K₀⌉₊ + 8 * (2 * κ₁) + γ * d + 2 * κ₁ * d := ⟨_, rfl⟩
  have hγ0 : 0 ≤ γ := by
    rw [hγ]
    positivity
  have hCf0 : 0 ≤ Cf := by
    rw [hCf]
    positivity
  refine ⟨Cf, fun q δ => |pY s N 0 0 q δ| + |s.cH (max s.c 1 * q)| + |s.cH (cu * q)|, hCf0,
    fun n S _ _ V K hn hK F G m κ₀ hm hchain l t hl hrad hUl ht htT => ?_⟩
  have hG : IsLevel V c G := level_of_chain N F hm.level hchain
  have hK1 : 1 ≤ K := hK.le
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hGU : 0 < G.U := by linarith [hG.one_le]
  obtain ⟨hinv, hKm, hup, hdet, hop⟩ :=
    level_facts hd hG hK hκ₁ (hlev n S V K hn hK hm.cellEnv G hG)
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = (2 * K) ^ (2 * κ₁) := ⟨_, rfl⟩
  rw [← hlam] at hinv hKm hup
  have hlam1 : 1 ≤ lam := hlam ▸ Real.one_le_rpow h2K (by linarith)
  have hdet0 : 0 < G.A.det := hG.posDef_A.det_pos
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast (le_trans (by norm_num) hl : 1 ≤ l)
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : ℝ, Γ = (2 * K) ^ γ := ⟨_, rfl⟩
  have hΓ1 : 1 ≤ Γ := hΓ ▸ Real.one_le_rpow h2K hγ0
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Γ * l := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hr]
    exact mul_pos (by linarith) (by linarith)
  have hlr : (l : ℝ) ≤ r := by
    rw [hr]
    exact le_mul_of_one_le_left (by linarith) hΓ1
  have hUr : √G.U ≤ r := hUl.trans hlr
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = G.radius β e E K := ⟨_, rfl⟩
  have hR0 : 0 < R := by
    rw [hR, Level.radius]
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos h2K0 _) (Real.rpow_pos_of_pos hGU _))
      (Real.rpow_pos_of_pos hop _)
  have hΓY1 : 1 ≤ (2 * K) ^ GY := Real.one_le_rpow h2K hGY
  obtain ⟨hRr, hbig⟩ : 4 * R * ((2 * K) ^ GY + 2) ≤ r ∧
      16 * lam * d * ((ρ + 2) * l : ℝ) ^ 2 ≤ r ^ 2 := by
    have h := lengths (d := d) (ρ := ρ) (l := l) (κ := 2 * κ₁) hK1 (by linarith) hC₁ hGY
      (hR ▸ hrad)
    simp only at h
    rwa [← hγ, ← hΓ, ← hr, ← hlam] at h
  have hRler : R ≤ r := by
    refine le_trans ?_ hRr
    nlinarith
  -- the loads of `G`
  obtain ⟨Y, hY, hYload⟩ := hlow n S V K hn hK hm.cellEnv G hG
  obtain ⟨Z, hZ, -, hload⟩ := hYload s N 0 0 F m κ₀ (F.U * R ^ 2) le_rfl le_rfl hm hchain
    (by rw [neg_zero, Real.rpow_zero, one_mul, hR])
    (mul_pos (by linarith [hm.level.one_le]) (pow_pos hR0 2))
  intro H
  have hFU : 1 ≤ F.U := hm.level.one_le
  have hUT : F.U ≤ F.timeBound K M := by
    have h1 : 1 ≤ 2 * K * F.U := one_le_mul_of_one_le_of_one_le h2K hFU
    have h2 := Real.rpow_le_rpow_of_exponent_le h1 hstd.one_le_range
    rw [Real.rpow_one] at h2
    refine le_trans ?_ h2
    exact le_mul_of_one_le_left (by linarith) h2K
  have hT1 : 1 ≤ F.timeBound K M := hFU.trans hUT
  have ht0 : 0 < t := by linarith
  have hHdef : H = (2 * K) ^ Cf * G.A.det *
      ((l : ℝ) ^ d + t * (l : ℝ) ^ (d - 2) / G.U) := rfl
  have hW1 : 1 ≤ (l : ℝ) ^ d + t * (l : ℝ) ^ (d - 2) / G.U :=
    le_add_of_le_of_nonneg (one_le_pow₀ hl1)
      (div_nonneg (mul_nonneg ht0.le (pow_nonneg (by linarith) _)) hGU.le)
  have hH1 : 1 ≤ H := by
    have h1 : (2 * K) ^ (2 * κ₁ * d) * (2 * K) ^ (-(2 * κ₁ * d)) = 1 := by
      rw [← Real.rpow_add h2K0, add_neg_cancel, Real.rpow_zero]
    have h2 : (2 * K) ^ (2 * κ₁ * d) ≤ (2 * K) ^ Cf := by
      refine Real.rpow_le_rpow_of_exponent_le h2K ?_
      have : 0 ≤ (⌈K₀⌉₊ : ℝ) + 8 * (2 * κ₁) + γ * d := by positivity
      rw [hCf]
      linarith
    have h3 : 1 ≤ (2 * K) ^ Cf * G.A.det := by
      rw [← h1]
      exact mul_le_mul h2 hdet (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg h2K0.le _)
    rw [hHdef]
    exact one_le_mul_of_one_le_of_one_le h3 hW1
  refine ⟨hH1, fun side a => ?_⟩
  -- the patches of the box `a`
  obtain ⟨TP, hTP, hTP0, hTPsum⟩ := hpatch n S V G c hG r R (intVec a) hr0 hR0 hRler
  have hbL : IsLoadField (m₀ + d + 1) (loadB (r⁻¹ • G.A⁻¹) G.Km (intVec a)) :=
    isLoadField_loadB _ _ (transpose_inv_smul_A hG r) (isUnit_det_inv_smul_A hG hr0.ne') _ _
  have hLdef : G.L β e E K = R • G.A := by rw [hR]; rfl
  have hcu0 : 0 ≤ cu := zero_le_one.trans hcu
  have hcs1 : 1 ≤ max s.c 1 := le_max_right _ _
  have hcs0 : 0 ≤ max s.c 1 := zero_le_one.trans hcs1
  obtain ⟨c3, hc3⟩ : ∃ c3 : ℝ, c3 = 8 * t * cu * ((C₂ * lam ^ 2 / r ^ 2) ^ 2 +
      2 * d * (E₁ * lam ^ 4 / r ^ 2) ^ 2) := ⟨_, rfl⟩
  have hc30 : 0 ≤ c3 := by
    rw [hc3]
    exact mul_nonneg (mul_nonneg (by linarith) hcu0) (by positivity)
  -- the bound for one sample
  have hpt : ∀ᵐ x ∂V.law, (F.sideEnv V m κ₀ side).hitMass t
      (latticeNbhd ρ (Set.Icc a fun i => a i + l - 1)) x ≤
        (∑ z ∈ cnt G.A r (intVec a), ∑ z' ∈ latticeBox s.k z,
          ENNReal.ofReal (max s.c 1) * ENNReal.ofReal (V.weight (x z') ^ max s.c 1)) +
        ENNReal.ofReal (8 * t) * (∑ k ∈ TP, patchIntegral G.form (R • G.A) (m₀ + d + 1)
          (loadB (r⁻¹ • G.A⁻¹) G.Km (intVec a)) k * Z k x) +
        ENNReal.ofReal c3 *
          ∑ z ∈ cnt' (cnt G.A r (intVec a)), ENNReal.ofReal (V.weight (x z) ^ cu) := by
    filter_upwards [WalkW7.ae_good hm.environment, hY.isCorrection, hY.eq_zero, hload]
      with x hx hcorr hzero hcost
    have hnet : IsNetworkField F.U (max s.c 1) κ₀ (F.field x) (fun z => V.weight (x z)) := hx.1
    have hmass : IsSpeedMass (max s.c 1) s.k (F.field x) (fun z => V.weight (x z)) (m x) := hx.2
    rw [hLdef] at hcorr hzero
    have h1 := hsample n S V G F c lam r x (m x) κ₀ t side hG hlam1 hr0 hUr ht0 hinv hKm hup
      hnet hmass.area_le a l ρ (le_trans (by norm_num) hl) hbig R ((2 * K) ^ GY) hR0.le
      (zero_le_one.trans hΓY1) hRr (fun k => Y.volt k (loadB (r⁻¹ • G.A⁻¹) G.Km (intVec a)) x)
      (fun k => Y.current k (loadB (r⁻¹ • G.A⁻¹) G.Km (intVec a)) x) TP
      hTP (fun k => hcorr k _ hbL) (fun k hk => hzero k _ hbL hk)
    rw [hitMass_side, hc3]
    refine h1.trans (add_le_add (add_le_add ?_ (mul_le_mul_right ?_ _)) le_rfl)
    · exact faceSum_le hcs0 hmass _
    · have h3 := (hcost _ hbL).1
      have h4 : ∑' k, Z k x * patchIntegral G.form (G.L β e E K) (m₀ + d + 1)
          (loadB (r⁻¹ • G.A⁻¹) G.Km (intVec a)) k =
          ∑ k ∈ TP, patchIntegral G.form (R • G.A) (m₀ + d + 1)
            (loadB (r⁻¹ • G.A⁻¹) G.Km (intVec a)) k * Z k x := by
        rw [hLdef]
        refine (tsum_eq_sum fun k hk => ?_).trans (Finset.sum_congr rfl fun k _ => mul_comm _ _)
        rw [hTP0 k hk, mul_zero]
      rw [h4] at h3
      refine le_trans ?_ h3
      refine le_trans (Finset.sum_le_sum fun z _ => ?_)
        (ENNReal.sum_le_tsum (cnt' (cnt G.A r (intVec a))))
      rw [Real.rpow_zero, ENNReal.ofReal_one, one_mul]
      exact le_self_add
  -- the norms
  intro q δ hq hδ
  obtain ⟨pr, hpr⟩ : ∃ pr : ℝ, pr =
      |pY s N 0 0 q δ| + |s.cH (max s.c 1 * q)| + |s.cH (cu * q)| := ⟨_, rfl⟩
  have hTδ : 1 ≤ F.timeBound K M ^ δ := Real.one_le_rpow hT1 hδ.le
  obtain ⟨Lf, hLf⟩ : ∃ Lf : ℝ, Lf = (2 * K) ^ pr * F.timeBound K M ^ δ := ⟨_, rfl⟩
  have hLf0 : 0 ≤ Lf := by
    rw [hLf]
    exact mul_nonneg (Real.rpow_nonneg h2K0.le _) (by linarith)
  have hwm : ∀ (a' : ℝ) (z : Fin d → ℤ),
      Measurable fun x : Sample d S => ENNReal.ofReal (V.weight (x z) ^ a') := fun a' z =>
    ((WalkW7.measurable_weights hm.environment z).pow_const a').ennreal_ofReal
  have hwn : ∀ (a' : ℝ), 1 ≤ a' → |s.cH (a' * q)| ≤ pr → ∀ z : Fin d → ℤ,
      lqNorm q (fun x => ENNReal.ofReal (V.weight (x z) ^ a')) V.law ≤ ENNReal.ofReal Lf := by
    intro a' ha' hle z
    refine (lqNorm_weight_le hm.environment hK1 z ha' hq ?_).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · filter_upwards [hm.environment.isNetworkField] with x hx
      exact zero_le_one.trans (hx.one_le_H z)
    · rw [hLf]
      exact (Real.rpow_le_rpow_of_exponent_le h2K hle).trans
        (le_mul_of_one_le_right (Real.rpow_nonneg h2K0.le _) hTδ)
  have hp1 := abs_nonneg (pY s N 0 0 q δ)
  have hp2 := abs_nonneg (s.cH (max s.c 1 * q))
  have hp3 := abs_nonneg (s.cH (cu * q))
  have hZn : ∀ k, lqNorm q (Z k) V.law ≤ ENNReal.ofReal Lf := by
    intro k
    refine (hZ.tame k q δ hq hδ).trans ?_
    rw [mul_one, lossFactor, hLf]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul (Real.rpow_le_rpow_of_exponent_le h2K ?_)
      (Real.rpow_le_rpow (by linarith) hUT hδ.le) (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_nonneg h2K0.le _))
    have := le_abs_self (pY s N 0 0 q δ)
    linarith
  have hI₀0 : 0 ≤ CL * (r ^ d * G.A.det / (r ^ 2 * G.U)) :=
    mul_nonneg hCL (div_nonneg (mul_nonneg (pow_nonneg hr0.le _) hdet0.le)
      (mul_nonneg (sq_nonneg _) hGU.le))
  have hlaw : (F.sideEnv V m κ₀ side).law = V.law := by cases side <;> rfl
  rw [hlaw]
  have hsum := norm_parts (μ := V.law) hq (cnt G.A r (intVec a)) (latticeBox s.k)
    (fun z' x => ENNReal.ofReal (V.weight (x z') ^ max s.c 1)) TP _ Z
    (cnt' (cnt G.A r (intVec a))) (fun z x => ENNReal.ofReal (V.weight (x z) ^ cu)) _ _ _ _ _
    (fun z => hwm _ z) hZ.measurable (fun z => hwm cu z)
    (fun z => hwn _ hcs1 (by rw [hpr]; linarith) z) hZn
    (fun z => hwn cu hcu (by rw [hpr]; linarith) z) hTPsum hpt
  refine hsum.trans ?_
  simp only [lossFactor]
  rw [← hpr, ← hLf]
  refine mul_le_mul_right ?_ _
  have h8 : (0 : ℝ) ≤ 8 * t := by linarith
  simp only [Finset.sum_const, WalkW7.card_latticeBox, nsmul_eq_mul]
  obtain ⟨C, hC⟩ : ∃ C : Finset (Fin d → ℤ), C = cnt G.A r (intVec a) := ⟨_, rfl⟩
  rw [← hC]
  have hA0 : (0 : ℝ) ≤ C.card * (max s.c 1 * ((2 * s.k + 1) ^ d : ℕ)) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hcs0 (Nat.cast_nonneg _))
  have e : (C.card : ℝ≥0∞) * (((2 * s.k + 1) ^ d : ℕ) * ENNReal.ofReal (max s.c 1)) =
      ENNReal.ofReal (C.card * (max s.c 1 * ((2 * s.k + 1) ^ d : ℕ))) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul hcs0, ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast, mul_comm (ENNReal.ofReal (max s.c 1))]
  rw [e, ← ENNReal.ofReal_natCast (cnt' C).card, ← ENNReal.ofReal_mul h8,
    ← ENNReal.ofReal_mul hc30, ← ENNReal.ofReal_add hA0 (mul_nonneg h8 hI₀0),
    ← ENNReal.ofReal_add (add_nonneg hA0 (mul_nonneg h8 hI₀0))
      (mul_nonneg hc30 (Nat.cast_nonneg _))]
  refine ENNReal.ofReal_le_ofReal ?_
  -- the arithmetic
  have hCcard : (C.card : ℝ) ≤ (6 * r) ^ d * G.A.det * v := by
    rw [hC]
    refine card_cnt_le hinv hG (by linarith) hr0 (le_trans ?_ hbig) (intVec a)
    have h1 : (1 : ℝ) ≤ ((ρ + 2) * l) ^ 2 := by
      have : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _
      exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith) hl1)
    exact le_mul_of_one_le_right (mul_nonneg (by linarith) (Nat.cast_nonneg _)) h1
  have hUl2 : G.U ≤ (l : ℝ) ^ 2 := by
    rw [← Real.sq_sqrt hGU.le]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hUl 2
  have har := arith (d := d) (l := l) (by omega) (C₂ := C₂) (E₁ := E₁) (cs := max s.c 1)
    (box := ((2 * s.k + 1) ^ d : ℕ)) (Tcard := ((cnt' C).card : ℝ)) hl1 hGU hUl2 ht0 hr hΓ1
    hlam1 hdet0 hv0 hcs0 (Nat.cast_nonneg _) hCL hcu0 hCcard
    (by exact_mod_cast card_cnt'_le C)
  rw [← hK₀, ← hc3] at har
  refine le_trans (le_of_eq (by ring)) (har.trans ?_)
  -- the constants
  have h1 : K₀ ≤ (2 * K) ^ (⌈K₀⌉₊ : ℝ) := (Nat.le_ceil K₀).trans (natCast_le_two_pow _ hK1)
  have h2 : (2 * K) ^ (⌈K₀⌉₊ : ℝ) * (lam ^ 8 * Γ ^ d) ≤ (2 * K) ^ Cf := by
    have e1 : lam ^ 8 = (2 * K) ^ (8 * (2 * κ₁)) := by
      rw [hlam, ← Real.rpow_natCast, ← Real.rpow_mul h2K0.le, mul_comm (2 * κ₁)]
      rfl
    have e2 : Γ ^ d = (2 * K) ^ (γ * d) := by
      rw [hΓ, ← Real.rpow_natCast, ← Real.rpow_mul h2K0.le]
    rw [e1, e2, ← Real.rpow_add h2K0, ← Real.rpow_add h2K0]
    refine Real.rpow_le_rpow_of_exponent_le h2K ?_
    have : 0 ≤ 2 * κ₁ * d := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    rw [hCf]
    linarith
  have hW0 : 0 ≤ (l : ℝ) ^ d + t * (l : ℝ) ^ (d - 2) / G.U := by linarith
  have h3 : 0 ≤ lam ^ 8 * (Γ ^ d * G.A.det) * ((l : ℝ) ^ d + t * (l : ℝ) ^ (d - 2) / G.U) :=
    mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _)
      (mul_nonneg (pow_nonneg (by linarith) _) hdet0.le)) hW0
  refine (mul_le_mul_of_nonneg_right h1 h3).trans ?_
  have h4 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hdet0.le hW0)
  rw [hHdef]
  refine le_trans (le_of_eq (by ring)) (h4.trans_eq (by ring))

end HDHC
