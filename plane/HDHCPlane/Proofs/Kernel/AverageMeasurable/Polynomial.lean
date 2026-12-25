import HDHCPlane.Statements.Kernel.Growth
import HDHCPlane.Defs.Kernel
import HDHCPlane.Proofs.Cube.EllipseFacts
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Polynomial growth of the correctors and the stream functions

Helper of `AverageMeasurable.Stmt`: the convolutions with `g_t` apply to `φ` and `σ`, from the
growth statement `Growth.Stmt`.
-/

open MeasureTheory Set

namespace HDHC.Plane.P9

variable {q : Mat 2} {Λ : ℝ}

theorem ellipse_volume_lt_top (hq : IsShape q Λ) (y : Vec 2) (r : ℝ) :
    volume (ellipse q y r) < ⊤ :=
  (P3.isBounded_ellipse_of_isUnit (P3.isUnit_det_of_isShape hq) y r).measure_lt_top

theorem measureReal_ellipse_le (hq : IsShape q Λ) (hΛ : 0 ≤ Λ) {r : ℝ} (hr : 0 ≤ r)
    (y : Vec 2) : volume.real (ellipse q y r) ≤ (2 * Λ * r) ^ 2 := by
  have hsub : ellipse q y r ⊆
      Set.univ.pi fun i => Set.Icc (y i - Λ * r) (y i + Λ * r) := by
    intro x hx i _
    have h := abs_le.1 (P3.abs_sub_le_of_mem_ellipse hq hΛ hr hx i)
    constructor <;> linarith [h.1, h.2]
  have hfin : volume (Set.univ.pi fun i => Set.Icc (y i - Λ * r) (y i + Λ * r)) ≠ ⊤ :=
    (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top.ne
  refine (measureReal_mono hsub hfin).trans (le_of_eq ?_)
  have h0 : (0 : ℝ) ≤ 2 * Λ * r := by positivity
  have e : ∀ i : Fin 2, y i + Λ * r - (y i - Λ * r) = 2 * Λ * r := fun i => by ring
  rw [measureReal_def, volume_pi_pi]
  simp only [Real.volume_Icc, e, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal h0]

theorem memLp_of_compacts {E : Type*} [NormedAddCommGroup E] {U : Set (Vec 2)}
    (hU : Bornology.IsBounded U) {f : Vec 2 → E}
    (hf : ∀ K : Set (Vec 2), IsCompact K → MemLp f 2 (volume.restrict K)) :
    MemLp f 2 (volume.restrict U) :=
  (hf _ hU.isCompact_closure).mono_measure (Measure.restrict_mono subset_closure le_rfl)

/-- A function in `L²_loc` with `∫_{E_r} (g - k₀)² ≤ A r⁴` for `r ≥ X₀` grows at most
polynomially. -/
theorem growth_of_oscillation (hq : IsShape q Λ) (hΛ : 0 ≤ Λ) {g : Vec 2 → ℝ}
    (hg : ∀ K : Set (Vec 2), IsCompact K → MemLp g 2 (volume.restrict K)) {X₀ A k₀ : ℝ}
    (hX : 1 ≤ X₀) (hA : 0 ≤ A)
    (hk : ∀ r : ℝ, X₀ ≤ r → ∫ x in ellipse q 0 r, (g x - k₀) ^ 2 ≤ A * r ^ 4) :
    ∃ (B : ℝ) (k : ℕ), ∀ r : ℝ, 1 ≤ r → ∫ x in ellipse q 0 r, g x ^ 2 ≤ B * r ^ k := by
  have hbd : ∀ r, Bornology.IsBounded (ellipse q 0 r) := fun r =>
    P3.isBounded_ellipse_of_isUnit (P3.isUnit_det_of_isShape hq) 0 r
  have hm : ∀ r, MemLp g 2 (volume.restrict (ellipse q 0 r)) := fun r =>
    memLp_of_compacts (hbd r) hg
  set B : ℝ := 2 * A + 2 * k₀ ^ 2 * (2 * Λ) ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  have hmain : ∀ r : ℝ, X₀ ≤ r → ∫ x in ellipse q 0 r, g x ^ 2 ≤ B * r ^ 4 := by
    intro r hr
    have hr1 : 1 ≤ r := hX.trans hr
    have hr0 : 0 ≤ r := zero_le_one.trans hr1
    have : IsFiniteMeasure (volume.restrict (ellipse q 0 r)) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact ellipse_volume_lt_top hq 0 r⟩
    have hs : Integrable (fun x => (g x - k₀) ^ 2) (volume.restrict (ellipse q 0 r)) :=
      ((hm r).sub (memLp_const _)).integrable_sq
    have h1 : ∫ x in ellipse q 0 r, g x ^ 2 ≤
        ∫ x in ellipse q 0 r, (2 * (g x - k₀) ^ 2 + 2 * k₀ ^ 2) := by
      refine integral_mono (hm r).integrable_sq ((hs.const_mul 2).add (integrable_const _))
        fun x => ?_
      change g x ^ 2 ≤ 2 * (g x - k₀) ^ 2 + 2 * k₀ ^ 2
      nlinarith [sq_nonneg (g x - 2 * k₀)]
    rw [integral_add (hs.const_mul 2) (integrable_const _), integral_const_mul,
      setIntegral_const, smul_eq_mul] at h1
    have h2 := hk r hr
    have h3 := measureReal_ellipse_le hq hΛ hr0 0
    have h4 : r ^ 2 ≤ r ^ 4 := pow_le_pow_right₀ hr1 (by norm_num)
    have h5 : volume.real (ellipse q 0 r) * (2 * k₀ ^ 2) ≤
        2 * k₀ ^ 2 * (2 * Λ) ^ 2 * r ^ 4 := by
      calc volume.real (ellipse q 0 r) * (2 * k₀ ^ 2)
          ≤ (2 * Λ * r) ^ 2 * (2 * k₀ ^ 2) := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = 2 * k₀ ^ 2 * (2 * Λ) ^ 2 * r ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
    rw [hB, add_mul]
    linarith
  refine ⟨B * X₀ ^ 4, 4, fun r hr => ?_⟩
  have hsub : ellipse q 0 r ⊆ ellipse q 0 (max r X₀) := fun x hx =>
    lt_of_lt_of_le hx (pow_le_pow_left₀ (zero_le_one.trans hr) (le_max_left _ _) 2)
  refine (setIntegral_mono_set (hm _).integrable_sq (ae_of_all _ fun _ => sq_nonneg _)
    hsub.eventuallyLE).trans ((hmain (max r X₀) (le_max_right _ _)).trans ?_)
  have h1 : max r X₀ ≤ X₀ * r :=
    max_le (le_mul_of_one_le_left (zero_le_one.trans hr) hX)
      (le_mul_of_one_le_right (zero_le_one.trans hX) hr)
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (le_trans (zero_le_one.trans hr) (le_max_left _ _)) h1 4) hB0

/-- The correctors and the stream functions of a sample have polynomial growth. -/
theorem hasGrowth_of_growth (hG : Growth.Stmt) {c : Consts} (hc : c.IsValid) {sbar : Mat 2}
    {a : CoeffSpace 2} {φ σ : Potential} {X H : (Fin 2 → ℤ) → ℝ}
    (h : IsHomSample c Λ sbar a φ σ X H) :
    HasGrowth (shape sbar) φ ∧ HasGrowth (shape sbar) σ := by
  obtain ⟨m, C, hC, hG⟩ := hG c hc
  set q := shape sbar with hq
  have hsh : IsShape q Λ := h.isHomMatrix.isShape
  have hΛ : 0 ≤ Λ := zero_le_one.trans h.isHomMatrix.one_le
  have hval : ∀ (g : Potential) (i : Fin 2), g.valAt (Pi.single i 1) = g.val i := by
    intro g i
    funext x
    simp [Potential.valAt, Pi.single_apply]
  have key : ∀ i : Fin 2,
      (∃ (B : ℝ) (k : ℕ), ∀ r : ℝ, 1 ≤ r → ∫ x in ellipse q 0 r, φ.val i x ^ 2 ≤ B * r ^ k) ∧
      ∃ (B : ℝ) (k : ℕ), ∀ r : ℝ, 1 ≤ r → ∫ x in ellipse q 0 r, σ.val i x ^ 2 ≤ B * r ^ k := by
    intro i
    obtain ⟨c₁, c₂, h12⟩ := hG Λ sbar a φ σ X H h 0 (Pi.single i 1)
    set A : ℝ := C * Λ ^ m * vecNormSq (Pi.single i 1 : Vec 2) with hA
    have hA0 : 0 ≤ A := by
      have := vecNormSq_nonneg (Pi.single i 1 : Vec 2)
      have : 0 ≤ C := zero_le_one.trans hC
      positivity
    have hgφ : ∀ K : Set (Vec 2), IsCompact K → MemLp (φ.val i) 2 (volume.restrict K) :=
      fun K hK => (h.isH1Loc i).memL2 K hK (subset_univ _)
    have hgσ : ∀ K : Set (Vec 2), IsCompact K → MemLp (σ.val i) 2 (volume.restrict K) :=
      fun K hK => (h.stream_isH1Loc i).memL2 K hK (subset_univ _)
    have both : ∀ r : ℝ, X (nearest 1 0) ≤ r →
        ∫ x in ellipse q 0 r, (φ.val i x - c₁) ^ 2 ≤ A * r ^ 4 ∧
        ∫ x in ellipse q 0 r, (σ.val i x - c₂) ^ 2 ≤ A * r ^ 4 := by
      intro r hr
      have h1 := h12 r hr
      simp only [hval] at h1
      rw [← hq] at h1
      have hbd : Bornology.IsBounded (ellipse q 0 r) :=
        P3.isBounded_ellipse_of_isUnit (P3.isUnit_det_of_isShape hsh) 0 r
      have : IsFiniteMeasure (volume.restrict (ellipse q 0 r)) :=
        ⟨by
          rw [Measure.restrict_apply_univ]
          exact ellipse_volume_lt_top hsh 0 r⟩
      have i1 : Integrable (fun x => (φ.val i x - c₁) ^ 2) (volume.restrict (ellipse q 0 r)) :=
        ((memLp_of_compacts hbd hgφ).sub (memLp_const _)).integrable_sq
      have i2 : Integrable (fun x => (σ.val i x - c₂) ^ 2) (volume.restrict (ellipse q 0 r)) :=
        ((memLp_of_compacts hbd hgσ).sub (memLp_const _)).integrable_sq
      rw [integral_add i1 i2] at h1
      have n1 : 0 ≤ ∫ x in ellipse q 0 r, (φ.val i x - c₁) ^ 2 :=
        integral_nonneg fun _ => sq_nonneg _
      have n2 : 0 ≤ ∫ x in ellipse q 0 r, (σ.val i x - c₂) ^ 2 :=
        integral_nonneg fun _ => sq_nonneg _
      exact ⟨by linarith, by linarith⟩
    exact ⟨growth_of_oscillation hsh hΛ hgφ (h.one_le_X _) hA0 fun r hr => (both r hr).1,
      growth_of_oscillation hsh hΛ hgσ (h.one_le_X _) hA0 fun r hr => (both r hr).2⟩
  exact ⟨⟨h.isH1Loc, fun i => (key i).1⟩, ⟨h.stream_isH1Loc, fun i => (key i).2⟩⟩

end HDHC.Plane.P9
