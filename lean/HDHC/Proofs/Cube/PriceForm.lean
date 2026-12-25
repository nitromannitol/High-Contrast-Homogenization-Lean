module

public import HDHC.Proofs.Network.PriceAttained
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# The price of a zero-total pair as a quadratic form

Helpers for the finite cube problem, node D2.8-wp. For an irreducible network the symmetric part `S`
plus the matrix of ones is invertible, and on currents of total zero the price `𝒬_Λ(f, h)` is the
value of an explicit symmetric bilinear form in `(f, h)`, whose coefficients are measurable
functions of `Λ`.
-/

@[expose] public section

open Matrix

namespace HDHC.CubeQ1

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X] {Λ : Matrix X X ℝ}

/-- `S + J`, with `J` the matrix of ones. -/
def shifted (Λ : Matrix X X ℝ) : Matrix X X ℝ := symPart Λ + Matrix.of fun _ _ => 1

/-- The bilinear form `⟨f, S f'⟩ + ⟨h - 𝖪 f, (S + J)⁻¹ (h' - 𝖪 f')⟩` on pairs. -/
def priceForm (Λ : Matrix X X ℝ) : LinearMap.BilinForm ℝ ((X → ℝ) × (X → ℝ)) :=
  LinearMap.mk₂ ℝ (fun y y' => y.1 ⬝ᵥ (symPart Λ *ᵥ y'.1) +
      (y.2 - antiPart Λ *ᵥ y.1) ⬝ᵥ ((shifted Λ)⁻¹ *ᵥ (y'.2 - antiPart Λ *ᵥ y'.1)))
    (fun y₁ y₂ y' => by
      simp only [Prod.fst_add, Prod.snd_add, mulVec_add, add_sub_add_comm, add_dotProduct]; ring)
    (fun c y y' => by
      simp only [Prod.smul_fst, Prod.smul_snd, mulVec_smul, ← smul_sub, smul_dotProduct,
        smul_add])
    (fun y y'₁ y'₂ => by
      simp only [Prod.fst_add, Prod.snd_add, mulVec_add, add_sub_add_comm, dotProduct_add]; ring)
    (fun c y y' => by
      simp only [Prod.smul_fst, Prod.smul_snd, mulVec_smul, ← smul_sub, dotProduct_smul,
        smul_add])

theorem priceForm_apply (Λ : Matrix X X ℝ) (y y' : (X → ℝ) × (X → ℝ)) :
    priceForm Λ y y' = y.1 ⬝ᵥ (symPart Λ *ᵥ y'.1) +
      (y.2 - antiPart Λ *ᵥ y.1) ⬝ᵥ ((shifted Λ)⁻¹ *ᵥ (y'.2 - antiPart Λ *ᵥ y'.1)) :=
  rfl

theorem priceForm_comm (Λ : Matrix X X ℝ) (y y' : (X → ℝ) × (X → ℝ)) :
    priceForm Λ y y' = priceForm Λ y' y := by
  have hS : (shifted Λ)ᵀ = shifted Λ := by
    rw [shifted, transpose_add, PriceN2.symPart_transpose]
    rfl
  have h : ∀ a b : X → ℝ, a ⬝ᵥ ((shifted Λ)⁻¹ *ᵥ b) = b ⬝ᵥ ((shifted Λ)⁻¹ *ᵥ a) := fun a b => by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_nonsing_inv, hS, dotProduct_comm]
  rw [priceForm_apply, priceForm_apply, PriceN2.dot_symPart_comm, h]

omit [DecidableEq X] in
theorem shifted_mulVec (v : X → ℝ) :
    shifted Λ *ᵥ v = symPart Λ *ᵥ v + fun _ => ∑ y, v y := by
  funext x
  simp [shifted, mulVec, dotProduct, add_mul, Finset.sum_add_distrib]

theorem isUnit_det_shifted (hn : IsNetwork Λ) (hi : IsIrreducible Λ) : IsUnit (shifted Λ).det := by
  have key : ∀ v : X → ℝ, shifted Λ *ᵥ v = 0 → v = 0 := by
    intro v hv
    have h1 : v ⬝ᵥ (shifted Λ *ᵥ v) = energy Λ v + (∑ y, v y) ^ 2 := by
      rw [shifted_mulVec, dotProduct_add, PriceN2.energy_eq_dot_symPart, sq]
      simp [dotProduct, ← Finset.sum_mul]
    rw [hv, dotProduct_zero] at h1
    have h2 := hn.energy_nonneg v
    have h3 : energy Λ v = 0 := by nlinarith [sq_nonneg (∑ y, v y)]
    have h4 : ∑ y, v y = 0 := by nlinarith [sq_nonneg (∑ y, v y)]
    funext x
    rw [Finset.sum_congr rfl fun y _ => hi v h3 y x] at h4
    have : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨x⟩).ne'
    simpa [this] using h4
  rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  exact fun v w h => sub_eq_zero.1 (key _ (by rw [mulVec_sub]; exact sub_eq_zero.2 h))

/-- `(S + J)⁻¹ k` solves `S s = k` for a current `k` of total zero. -/
theorem symPart_mulVec_inv (hn : IsNetwork Λ) (hi : IsIrreducible Λ) {k : X → ℝ}
    (hk : IsZeroTotal k) : symPart Λ *ᵥ ((shifted Λ)⁻¹ *ᵥ k) = k := by
  set s := (shifted Λ)⁻¹ *ᵥ k with hs
  have h1 : shifted Λ *ᵥ s = k := by
    rw [hs, mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_shifted hn hi), one_mulVec]
  rw [shifted_mulVec] at h1
  have h2 : ∑ y, s y = 0 := by
    cases isEmpty_or_nonempty X
    · simp
    · have h3 := congrArg (fun v : X → ℝ => ∑ x, v x) h1
      simp only [Pi.add_apply, Finset.sum_add_distrib] at h3
      rw [PriceN2.isZeroTotal_symPart_mulVec hn s, hk] at h3
      simpa [Fintype.card_ne_zero] using h3
  rw [h2] at h1
  rwa [show (fun _ : X => (0 : ℝ)) = 0 from rfl, add_zero] at h1

theorem priceForm_self_eq_energy (hn : IsNetwork Λ) (hi : IsIrreducible Λ) (f : X → ℝ)
    {h : X → ℝ} (hh : IsZeroTotal h) :
    priceForm Λ (f, h) (f, h) =
      energy Λ f + energy Λ ((shifted Λ)⁻¹ *ᵥ (h - antiPart Λ *ᵥ f)) := by
  have hk : IsZeroTotal (h - antiPart Λ *ᵥ f) :=
    PriceN2.isZeroTotal_sub hh (PriceN2.isZeroTotal_antiPart_mulVec hn f)
  rw [priceForm_apply, ← PriceN2.energy_eq_dot_symPart,
    PriceN2.energy_eq_dot_symPart Λ ((shifted Λ)⁻¹ *ᵥ _), symPart_mulVec_inv hn hi hk,
    dotProduct_comm (h - antiPart Λ *ᵥ f)]

/-- On currents of total zero the price is the form `priceForm`. -/
theorem price_eq_priceForm (hn : IsNetwork Λ) (hi : IsIrreducible Λ) (f : X → ℝ) {h : X → ℝ}
    (hh : IsZeroTotal h) : price Λ f h = priceForm Λ (f, h) (f, h) := by
  have hk : IsZeroTotal (h - antiPart Λ *ᵥ f) :=
    PriceN2.isZeroTotal_sub hh (PriceN2.isZeroTotal_antiPart_mulVec hn f)
  rw [priceForm_self_eq_energy hn hi f hh,
    PriceN2.price_eq_of_solution hn (symPart_mulVec_inv hn hi hk)]

theorem priceForm_self_nonneg (hn : IsNetwork Λ) (hi : IsIrreducible Λ) (f : X → ℝ)
    {h : X → ℝ} (hh : IsZeroTotal h) : 0 ≤ priceForm Λ (f, h) (f, h) := by
  rw [priceForm_self_eq_energy hn hi f hh]
  exact add_nonneg (hn.energy_nonneg _) (hn.energy_nonneg _)

/-- A zero-total pair of price zero has a constant voltage and no current. -/
theorem const_of_priceForm_self_eq_zero (hn : IsNetwork Λ) (hi : IsIrreducible Λ) {f h : X → ℝ}
    (hh : IsZeroTotal h) (h0 : priceForm Λ (f, h) (f, h) = 0) :
    (∀ x x', f x = f x') ∧ h = 0 := by
  have hk : IsZeroTotal (h - antiPart Λ *ᵥ f) :=
    PriceN2.isZeroTotal_sub hh (PriceN2.isZeroTotal_antiPart_mulVec hn f)
  rw [priceForm_self_eq_energy hn hi f hh] at h0
  set s := (shifted Λ)⁻¹ *ᵥ (h - antiPart Λ *ᵥ f) with hs
  have e1 := hn.energy_nonneg f
  have e2 := hn.energy_nonneg s
  have hf : ∀ x x', f x = f x' := hi f (by linarith)
  have hs' : ∀ x x', s x = s x' := hi s (by linarith)
  refine ⟨hf, ?_⟩
  have hconst : ∀ g : X → ℝ, (∀ x x', g x = g x') → symPart Λ *ᵥ g = 0 ∧ antiPart Λ *ᵥ g = 0 := by
    intro g hg
    cases isEmpty_or_nonempty X with
    | inl _ => exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    | inr hX =>
      obtain ⟨x₀⟩ := hX
      have : g = fun _ => g x₀ := funext fun x => hg x x₀
      rw [this]
      exact ⟨PriceN2.symPart_mulVec_const hn _, PriceN2.antiPart_mulVec_const hn _⟩
  have h1 := symPart_mulVec_inv hn hi hk
  rw [← hs, (hconst s hs').1, eq_comm, sub_eq_zero, (hconst f hf).2] at h1
  exact h1

/-! ## Measurability -/

theorem measurable_matrix_inv :
    Measurable fun A : Matrix X X ℝ => A⁻¹ := by
  have e : (fun A : Matrix X X ℝ => A⁻¹) = fun A => A.det⁻¹ • A.adjugate := by
    funext A
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [e]
  refine Measurable.of_eval_matrix _ fun i j => ?_
  have h1 : Measurable fun A : Matrix X X ℝ => A.det :=
    (continuous_id.matrix_det).measurable
  have h2 : Measurable fun A : Matrix X X ℝ => A.adjugate i j :=
    (continuous_id.matrix_adjugate.matrix_elem i j).measurable
  exact h1.inv.mul h2

/-- The form is a measurable function of the map and the two pairs. -/
theorem measurable_priceForm {α : Type*} [MeasurableSpace α] {Λ : α → Matrix X X ℝ}
    {y y' : α → (X → ℝ) × (X → ℝ)} (hΛ : ∀ i j, Measurable fun a => Λ a i j)
    (h1 : ∀ x, Measurable fun a => (y a).1 x) (h2 : ∀ x, Measurable fun a => (y a).2 x)
    (h1' : ∀ x, Measurable fun a => (y' a).1 x) (h2' : ∀ x, Measurable fun a => (y' a).2 x) :
    Measurable fun a => priceForm (Λ a) (y a) (y' a) := by
  have hsh : Measurable fun a => shifted (Λ a) := by
    refine Measurable.of_eval_matrix _ fun i j => ?_
    simp only [shifted, symPart, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
      Matrix.of_apply, smul_eq_mul]
    exact (((hΛ i j).add (hΛ j i)).const_mul _).add_const _
  have hinv : ∀ i j, Measurable fun a => (shifted (Λ a))⁻¹ i j := fun i j =>
    (measurable_matrix_inv.comp hsh).eval_matrix
  have hS : ∀ i j, Measurable fun a => symPart (Λ a) i j := fun i j => by
    simp only [symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
    exact ((hΛ i j).add (hΛ j i)).const_mul _
  have hK : ∀ i j, Measurable fun a => antiPart (Λ a) i j := fun i j => by
    simp only [antiPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul]
    exact ((hΛ i j).sub (hΛ j i)).const_mul _
  have hmv : ∀ (A : α → Matrix X X ℝ) (v : α → X → ℝ), (∀ i j, Measurable fun a => A a i j) →
      (∀ x, Measurable fun a => v a x) → ∀ x, Measurable fun a => (A a *ᵥ v a) x :=
    fun A v hA hv x => Finset.measurable_sum _ fun j _ => (hA x j).mul (hv j)
  have hdot : ∀ (v w : α → X → ℝ), (∀ x, Measurable fun a => v a x) →
      (∀ x, Measurable fun a => w a x) → Measurable fun a => v a ⬝ᵥ w a :=
    fun v w hv hw => Finset.measurable_sum _ fun j _ => (hv j).mul (hw j)
  have hk : ∀ (z : α → (X → ℝ) × (X → ℝ)), (∀ x, Measurable fun a => (z a).1 x) →
      (∀ x, Measurable fun a => (z a).2 x) →
        ∀ x, Measurable fun a => ((z a).2 - antiPart (Λ a) *ᵥ (z a).1) x :=
    fun z hz1 hz2 x => (hz2 x).sub (hmv _ _ hK hz1 x)
  simp only [priceForm_apply]
  exact (hdot _ _ h1 (hmv _ _ hS h1')).add
    (hdot _ _ (hk y h1 h2) (hmv _ _ hinv (hk y' h1' h2')))

end

end HDHC.CubeQ1
