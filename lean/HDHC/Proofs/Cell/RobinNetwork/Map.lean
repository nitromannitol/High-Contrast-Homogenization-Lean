module

public import HDHC.Proofs.Cell.ForwardExtension.TraceAlgebra
public import HDHC.Statements.Cell.ForwardExtension

/-!
# The Robin map: existence, uniqueness, values and energy

Helpers for `HDHC.RobinNetwork.Stmt` and `HDHC.RobinEnergy.Stmt`. Everything follows from the
well-posedness of the forward problem, `ForwardExtension.Stmt`, which is a hypothesis here.
-/

public section

open MeasureTheory Matrix

namespace HDHC.C3

variable {d : ℕ} {X : Type*} [Fintype X] {O : Box d} {𝒦 : ContactSystem d X} {a : CoeffField d}

/-- Forward extensions of finitely many voltages combine linearly. -/
theorem isForwardExtension_sum (hO : O.IsNondegenerate) (ha : IsEllipticOn O.toSet a)
    {ι : Type*} {f : ι → X → ℝ} {u : ι → H1Function O.toSet} {g : ι → Vec d → ℝ}
    (h : ∀ i, IsForwardExtension O 𝒦 a (f i) (u i) (g i)) (c : ι → ℝ) (s : Finset ι) :
    ∃ U : H1Function O.toSet, IsForwardExtension O 𝒦 a (fun x => ∑ i ∈ s, c i * f i x) U
      fun y => ∑ i ∈ s, c i * g i y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨const O 0, ?_⟩
      simp only [Finset.sum_empty]
      exact isForwardExtension_const hO 0
  | insert i s hi ih =>
      obtain ⟨U, hU⟩ := ih
      refine ⟨add (smul (c i) (u i)) U, ?_⟩
      simp only [Finset.sum_insert hi]
      exact isForwardExtension_add hO ha (isForwardExtension_smul (c i) (h i)) hU

/-- The Robin map exists. -/
theorem exists_isRobinMap {X : Type} [Fintype X] {𝒦 : ContactSystem d X}
    (hF : ForwardExtension.Stmt) [NeZero d] (hO : O.IsNondegenerate)
    (ha : IsEllipticOn O.toSet a) (h𝒦 : 𝒦.IsValid O) :
    ∃ Λ : Matrix X X ℝ, IsRobinMap O 𝒦 a Λ := by
  classical
  have hex := fun y : X => (hF d O hO a ha X 𝒦 h𝒦 (Pi.single y 1)).1
  choose u g hug using hex
  set δ : X → X → ℝ := fun y => Pi.single y 1 with hδ
  refine ⟨Matrix.of fun x y => 𝒦.cond x * ∫ z in 𝒦.patch x, (δ y x - g y z) ∂O.surface,
    fun f => ?_⟩
  obtain ⟨U, hU⟩ := isForwardExtension_sum hO ha hug f Finset.univ
  have hf : (fun x => ∑ y, f y * δ y x) = f := by
    funext x
    simp [hδ, Pi.single_apply]
  have hf' : (fun x => ∑ y, f y * Pi.single (M := fun _ => ℝ) y 1 x) = f := hf
  rw [hf'] at hU
  refine ⟨U, _, hU, fun x => ?_⟩
  have hint : ∀ y, Integrable (fun z => f y * (δ y x - g y z))
      (O.surface.restrict (𝒦.patch x)) := fun y =>
    (((integrable_const _).sub
      (((hug y).trace.memL2.restrict _).integrable one_le_two)).const_mul _)
  have h1 : ∫ z in 𝒦.patch x, (f x - ∑ y, f y * g y z) ∂O.surface =
      ∑ y, f y * ∫ z in 𝒦.patch x, (δ y x - g y z) ∂O.surface := by
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun y _ => hint y]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [mul_sub, Finset.sum_sub_distrib, congrFun hf x]
  rw [h1, Finset.mul_sum]
  simp only [mulVec, dotProduct, of_apply]
  exact Finset.sum_congr rfl fun y _ => by ring

variable {X : Type} [Fintype X] {𝒦 : ContactSystem d X} {Λ : Matrix X X ℝ}

/-- `Λ f(x) = σ_x ∫_{patch x} (f(x) - g)` for every forward extension of `f`. -/
theorem robin_apply (hF : ForwardExtension.Stmt) [NeZero d] (hO : O.IsNondegenerate)
    (ha : IsEllipticOn O.toSet a) (h𝒦 : 𝒦.IsValid O) (hΛ : IsRobinMap O 𝒦 a Λ) {f : X → ℝ}
    {u : H1Function O.toSet} {g : Vec d → ℝ} (h : IsForwardExtension O 𝒦 a f u g) (x : X) :
    (Λ *ᵥ f) x = 𝒦.cond x * ∫ y in 𝒦.patch x, (f x - g y) ∂O.surface := by
  obtain ⟨v, k, hv, hk⟩ := hΛ f
  obtain ⟨-, -, hg⟩ := ((hF d O hO a ha X 𝒦 h𝒦 f).2 v k hv).1 u g h
  rw [hk]
  congr 1
  exact integral_congr_ae (ae_restrict_of_ae (hg.mono fun y hy => by simp only [hy]))

/-- The energy identity `S(f) = ∫_O ∇u · 𝐚 ∇u + Σ_x σ_x ∫_{patch x} |f(x) - g|²` and the bound
`S(f) ≤ Σ_x σ_x |patch x| f(x)²`. -/
theorem robin_energy (hF : ForwardExtension.Stmt) [NeZero d] (hO : O.IsNondegenerate)
    (ha : IsEllipticOn O.toSet a) (h𝒦 : 𝒦.IsValid O) (hΛ : IsRobinMap O 𝒦 a Λ) {f : X → ℝ}
    {u : H1Function O.toSet} {g : Vec d → ℝ} (h : IsForwardExtension O 𝒦 a f u g) :
    energy Λ f = (∫ y in O.toSet, vecDot (u.grad y) (matVecMul (a y) (u.grad y))) +
        ∑ x, 𝒦.cond x * ∫ y in 𝒦.patch x, (f x - g y) ^ 2 ∂O.surface ∧
      energy Λ f ≤ ∑ x, 𝒦.cond x * O.surface.real (𝒦.patch x) * f x ^ 2 := by
  have hweak := h.weak u g h.trace
  have hg : ∀ x, Integrable g (O.surface.restrict (𝒦.patch x)) := fun x =>
    (h.trace.memL2.restrict _).integrable one_le_two
  have hd : ∀ x, MemLp (fun y => f x - g y) 2 (O.surface.restrict (𝒦.patch x)) := fun x =>
    (memLp_const _).sub (h.trace.memL2.restrict _)
  have hgd : ∀ x, Integrable (fun y => g y * (f x - g y)) (O.surface.restrict (𝒦.patch x)) :=
    fun x => integrable_patch h.trace.memL2 h.trace.memL2 _
  have hS : energy Λ f = ∑ x, 𝒦.cond x * ∫ y in 𝒦.patch x, f x * (f x - g y) ∂O.surface := by
    rw [energy, pairing_eq_dotProduct]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [robin_apply hF hO ha h𝒦 hΛ h x, integral_const_mul]
    ring
  have h1 : ∀ x, ∫ y in 𝒦.patch x, f x * (f x - g y) ∂O.surface =
      (∫ y in 𝒦.patch x, (f x - g y) ^ 2 ∂O.surface) +
        ∫ y in 𝒦.patch x, g y * (f x - g y) ∂O.surface := by
    intro x
    rw [← integral_add (hd x).integrable_sq (hgd x)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    ring
  have h2 : ∀ x, ∫ y in 𝒦.patch x, f x * (f x - g y) ∂O.surface =
      O.surface.real (𝒦.patch x) * f x ^ 2 -
        ((∫ y in 𝒦.patch x, g y * (f x - g y) ∂O.surface) +
          ∫ y in 𝒦.patch x, g y ^ 2 ∂O.surface) := by
    intro x
    have hsq : Integrable (fun y => g y ^ 2) (O.surface.restrict (𝒦.patch x)) :=
      (h.trace.memL2.restrict _).integrable_sq
    have hc : ∫ _ in 𝒦.patch x, f x ^ 2 ∂O.surface =
        O.surface.real (𝒦.patch x) * f x ^ 2 := by
      rw [setIntegral_const, smul_eq_mul]
    rw [← hc, ← integral_add (hgd x) hsq]
    have hsum : Integrable (fun y => g y * (f x - g y) + g y ^ 2)
        (O.surface.restrict (𝒦.patch x)) := (hgd x).add hsq
    rw [← integral_sub (integrable_const _) hsum]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    ring
  have hflux : 0 ≤ ∫ y in O.toSet, vecDot (u.grad y) (matVecMul (a y) (u.grad y)) := by
    obtain ⟨-, lam, Lam, hell⟩ := ha
    refine integral_nonneg_of_ae ?_
    filter_upwards [hell] with y hy
    exact (mul_nonneg hy.1.le (vecNormSq_nonneg _)).trans (hy.2.2.1 _)
  constructor
  · rw [hS, hweak]
    simp only [h1, mul_add, Finset.sum_add_distrib]
    rw [add_comm]
  · rw [hS, Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) =>
      show 𝒦.cond x * ∫ y in 𝒦.patch x, f x * (f x - g y) ∂O.surface =
          𝒦.cond x * O.surface.real (𝒦.patch x) * f x ^ 2 -
            (𝒦.cond x * (∫ y in 𝒦.patch x, g y * (f x - g y) ∂O.surface) +
              𝒦.cond x * ∫ y in 𝒦.patch x, g y ^ 2 ∂O.surface) by rw [h2]; ring,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← hweak]
    exact sub_le_self _ (add_nonneg hflux (Finset.sum_nonneg fun x _ =>
      mul_nonneg (h𝒦.cond_pos x).le (integral_nonneg fun y => sq_nonneg _)))

end HDHC.C3
