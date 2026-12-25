module

public import HDHC.Defs.Network.Facts
public import HDHC.Proofs.Exterior.EntropyIdentity
public import HDHC.Proofs.Exterior.ExitProblem

/-!
# Entropy densities of a finite exit problem

At a continuing state the entropy density is the sum of the relative entropies of the laws of the
final label after one step, with the rates as weights. It bounds the square of the gradient of every
expected payoff between `-1` and `1`, hence the energy of a cell. Its sum against a function `h` is
at most the relative entropy at the charge of `h`, with a term from the killing.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace HDHC.ExtF

theorem relEntropy_nonneg {ι : Type*} [Fintype ι] {p q : ι → ℝ} (hp : IsProbVector p)
    (hq : IsProbVector q) (hq0 : ∀ i, 0 < q i) : 0 ≤ relEntropy p q :=
  (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans
    (X10.relEntropy_ge hp hq fun i h => absurd h (hq0 i).ne')

/-- The relative entropy with respect to a vector that is at least `c` where `p` is not zero. -/
theorem relEntropy_le_log {ι : Type*} [Fintype ι] {p q : ι → ℝ} (hp : IsProbVector p) {c : ℝ}
    (hc : 0 < c) (hq : ∀ i, p i ≠ 0 → c ≤ q i) : relEntropy p q ≤ Real.log (1 / c) := by
  have h : ∀ i ∈ Finset.univ, p i * Real.log (p i / q i) ≤ p i * Real.log (1 / c) := by
    intro i hi
    by_cases h0 : p i = 0
    · simp [h0]
    have hpos : 0 < p i := lt_of_le_of_ne (hp.1 i) (Ne.symm h0)
    have h1 : p i ≤ 1 := hp.2 ▸ Finset.single_le_sum (fun j _ => hp.1 j) hi
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hpos (hc.trans_le (hq i h0)))
      (div_le_div₀ zero_le_one h1 hc (hq i h0))) hpos.le
  refine (Finset.sum_le_sum h).trans_eq ?_
  rw [← Finset.sum_mul, hp.2, one_mul]

namespace ExitData

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] (E : ExitData V ι)

/-- All laws of labels are probability vectors, and every continuing state reaches a stop or a
killing. -/
structure IsRegular : Prop where
  stop : ∀ x, IsProbVector (E.stop x)
  killLaw : ∀ x, IsProbVector (E.killLaw x)
  dflt : IsProbVector E.dflt
  reaches : ∀ x ∈ E.cont, E.Reaches x

/-- The expected payoff `Σ_i p_x(i) a_i`. -/
noncomputable def payoff (a : ι → ℝ) (x : V) : ℝ := ∑ i, E.law x i * a i

open Classical in
/-- The entropy density at a continuing state, and zero at the other states. -/
noncomputable def entropy (x : V) : ℝ :=
  if x ∈ E.cont then ∑ y, (E.rate x y : ℝ) * relEntropy (E.law y) (E.law x) +
    (E.kill x : ℝ) * relEntropy (E.killLaw x) (E.law x) else 0

variable {E}

theorem IsRegular.law (hE : E.IsRegular) (x : V) : IsProbVector (E.law x) :=
  ⟨E.law_nonneg (fun y => (hE.stop y).1) (fun y => (hE.killLaw y).1) hE.dflt.1 x,
    E.law_sum_one (fun y => (hE.stop y).2) (fun y => (hE.killLaw y).2) hE.dflt.2 x⟩

theorem IsRegular.abs_payoff_le (hE : E.IsRegular) {a : ι → ℝ} (ha : ∀ i, |a i| ≤ 1) (x : V) :
    |E.payoff a x| ≤ 1 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← (hE.law x).2]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, abs_of_nonneg ((hE.law x).1 i)]
  exact mul_le_of_le_one_right ((hE.law x).1 i) (ha i)

omit [DecidableEq V] in
theorem IsRegular.total_pos (hE : E.IsRegular) {x : V} (hx : x ∈ E.cont) : 0 < E.total x := by
  have h0 : 0 ≤ ∑ y, (E.rate x y : ℝ) := Finset.sum_nonneg fun y _ => (E.rate x y).2
  obtain ⟨y, hy, h⟩ := hE.reaches x hx
  rcases hy.cases_head with rfl | ⟨z, hz, -⟩
  · have hk : (0 : ℝ) < E.kill x := by exact_mod_cast h.resolve_left (not_not.2 hx)
    exact add_pos_of_nonneg_of_pos h0 hk
  · have hr : (0 : ℝ) < E.rate x z := by exact_mod_cast hz.2
    exact add_pos_of_pos_of_nonneg (hr.trans_le
      (Finset.single_le_sum (f := fun y => (E.rate x y : ℝ)) (fun y _ => (E.rate x y).2)
        (Finset.mem_univ z))) (E.kill x).2

theorem entropy_of_mem {x : V} (hx : x ∈ E.cont) :
    E.entropy x = ∑ y, (E.rate x y : ℝ) * relEntropy (E.law y) (E.law x) +
      (E.kill x : ℝ) * relEntropy (E.killLaw x) (E.law x) := by
  rw [entropy, ite_eq_left hx]

/-- The entropy identity at a continuing state. -/
theorem IsRegular.identity (hE : E.IsRegular) {x : V} (hx : x ∈ E.cont) :
    (∀ y, 0 ≤ (E.rate x y : ℝ) * relEntropy (E.law y) (E.law x)) ∧
      0 ≤ (E.kill x : ℝ) * relEntropy (E.killLaw x) (E.law x) ∧
      (∀ q, IsProbVector q → (∀ i, 0 < q i) → E.entropy x =
        ∑ y, (E.rate x y : ℝ) * (relEntropy (E.law y) q - relEntropy (E.law x) q) +
          (E.kill x : ℝ) * (relEntropy (E.killLaw x) q - relEntropy (E.law x) q)) ∧
      ∀ a : ι → ℝ, (∀ i, |a i| ≤ 1) → 1 / 4 * ∑ y, (E.rate x y : ℝ) *
        (∑ i, E.law y i * a i - ∑ i, E.law x i * a i) ^ 2 ≤ E.entropy x := by
  rw [entropy_of_mem hx]
  exact EntropyIdentity.proof V ι (fun y => (E.rate x y : ℝ)) (E.kill x) (E.law x) (E.killLaw x)
    E.law (fun y => (E.rate x y).2) (E.kill x).2 (hE.total_pos hx) (hE.law x) (hE.killLaw x) hE.law
    (E.isSolution_law.eqn x hx (hE.reaches x hx))

theorem IsRegular.entropy_nonneg (hE : E.IsRegular) (x : V) : 0 ≤ E.entropy x := by
  by_cases hx : x ∈ E.cont
  · obtain ⟨h1, h2, -, -⟩ := hE.identity hx
    rw [entropy_of_mem hx]
    exact add_nonneg (Finset.sum_nonneg fun y _ => h1 y) h2
  · rw [entropy, ite_eq_right hx]

/-- The entropy density in terms of the relative entropies with respect to a fixed vector. -/
theorem IsRegular.entropy_eq (hE : E.IsRegular) {q : ι → ℝ} (hq : IsProbVector q)
    (hq0 : ∀ i, 0 < q i) {x : V} (hx : x ∈ E.cont) :
    E.entropy x = ∑ y, (E.rate x y : ℝ) * (relEntropy (E.law y) q - relEntropy (E.law x) q) +
      (E.kill x : ℝ) * (relEntropy (E.killLaw x) q - relEntropy (E.law x) q) := by
  obtain ⟨-, -, h3, -⟩ := hE.identity hx
  exact h3 q hq hq0

theorem IsRegular.gamma_payoff_le (hE : E.IsRegular) {a : ι → ℝ} (ha : ∀ i, |a i| ≤ 1) {x : V}
    (hx : x ∈ E.cont) :
    ∑ y, (E.rate x y : ℝ) * (E.payoff a x - E.payoff a y) ^ 2 ≤ 4 * E.entropy x := by
  obtain ⟨-, -, -, h4⟩ := hE.identity hx
  have h := h4 a ha
  have e : ∑ y, (E.rate x y : ℝ) * (E.payoff a x - E.payoff a y) ^ 2 =
      ∑ y, (E.rate x y : ℝ) * (∑ i, E.law y i * a i - ∑ i, E.law x i * a i) ^ 2 :=
    Finset.sum_congr rfl fun y _ => by simp only [payoff]; ring
  rw [e]
  linarith

/-- The equation of the expected payoff. -/
theorem IsRegular.payoff_eqn (hE : E.IsRegular) (a : ι → ℝ) {x : V} (hx : x ∈ E.cont) :
    E.total x * E.payoff a x =
      ∑ y, (E.rate x y : ℝ) * E.payoff a y + (E.kill x : ℝ) * ∑ i, E.killLaw x i * a i := by
  simp only [payoff, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm (f := fun y i => (E.rate x y : ℝ) * E.law y i * a i),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [E.isSolution_law.eqn x hx (hE.reaches x hx) i, add_mul, Finset.sum_mul]

/-- A solution of the equations is the expected payoff. -/
theorem IsRegular.eq_payoff (hE : E.IsRegular) (a : ι → ℝ) (u : V → ℝ)
    (hstop : ∀ x ∉ E.cont, u x = ∑ i, E.stop x i * a i)
    (heq : ∀ x ∈ E.cont, E.total x * u x =
      ∑ y, (E.rate x y : ℝ) * u y + (E.kill x : ℝ) * ∑ i, E.killLaw x i * a i) :
    u = E.payoff a := by
  have h0 : ∀ x ∉ E.good, u x = E.payoff a x := by
    intro x hx
    have hc : x ∉ E.cont := fun hc => hx ⟨hc, hE.reaches x hc⟩
    rw [hstop x hc, payoff, E.isSolution_law.stopped x hc]
  have h1 : ∀ x ∈ E.good, E.total x * (u x - E.payoff a x) =
      ∑ y, (E.rate x y : ℝ) * (u y - E.payoff a y) := by
    intro x hx
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [heq x hx.1, hE.payoff_eqn a hx.1]
    ring
  funext x
  have ha := E.max_principle (fun y => u y - E.payoff a y)
    (fun y hy => (sub_eq_zero.2 (h0 y hy)).le) (fun y hy => (h1 y hy).le) x
  have hb := E.max_principle (fun y => -(u y - E.payoff a y))
    (fun y hy => by rw [h0 y hy, sub_self, neg_zero])
    (fun y hy => by
      simp only [mul_neg, Finset.sum_neg_distrib]
      exact neg_le_neg (h1 y hy).ge) x
  linarith

/-- Summation by parts. `ν` is at least the charge of `h` for the transposed rates. -/
theorem IsRegular.sum_mul_entropy_le (hE : E.IsRegular) {q : ι → ℝ} (hq : IsProbVector q)
    (hq0 : ∀ i, 0 < q i) {h ν : V → ℝ} (h0 : ∀ x, 0 ≤ h x) (hc : ∀ x ∉ E.cont, h x = 0)
    (hν : ∀ x, ∑ z, h z * (E.rate z x : ℝ) - h x * ∑ y, (E.rate x y : ℝ) ≤ ν x) :
    ∑ x, h x * E.entropy x ≤ ∑ x, ν x * relEntropy (E.law x) q +
      ∑ x, h x * (E.kill x : ℝ) * relEntropy (E.killLaw x) q := by
  have hD : ∀ x, 0 ≤ relEntropy (E.law x) q := fun x => relEntropy_nonneg (hE.law x) hq hq0
  have h1 : ∀ x ∈ Finset.univ, h x * E.entropy x ≤
      ∑ y, h x * (E.rate x y : ℝ) * relEntropy (E.law y) q -
        h x * (∑ y, (E.rate x y : ℝ)) * relEntropy (E.law x) q +
          h x * (E.kill x : ℝ) * relEntropy (E.killLaw x) q := by
    intro x _
    by_cases hx : x ∈ E.cont
    · have e : ∑ y, h x * (E.rate x y : ℝ) * relEntropy (E.law y) q =
          h x * ∑ y, (E.rate x y : ℝ) * relEntropy (E.law y) q := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => mul_assoc _ _ _
      rw [hE.entropy_eq hq hq0 hx, e]
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul]
      refine sub_nonneg.1 ((mul_nonneg (h0 x)
        (mul_nonneg (NNReal.coe_nonneg (E.kill x)) (hD x))).trans_eq ?_)
      ring
    · simp [hc x hx]
  have h2 : ∑ x, ∑ y, h x * (E.rate x y : ℝ) * relEntropy (E.law y) q =
      ∑ x, (∑ z, h z * (E.rate z x : ℝ)) * relEntropy (E.law x) q := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
  have h3 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_right (hν x) (hD x)
  simp only [sub_mul, Finset.sum_sub_distrib] at h3
  have h4 := Finset.sum_le_sum h1
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, h2] at h4
  linarith

omit [DecidableEq V] in
/-- A sum over a part of the states. -/
theorem sum_comp_le {X : Type*} [Fintype X] {g : X → V} (hg : Function.Injective g) {F : V → ℝ}
    (hF : ∀ y, 0 ≤ F y) : ∑ b, F (g b) ≤ ∑ y, F y := by
  refine (Finset.sum_map Finset.univ ⟨g, hg⟩ F).symm.trans_le ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => hF y

/-- The energy of a cell, for the sum of the expected payoffs of two problems. The nodes of the cell
are continuing states `g a`, and the rates of the cell are parts of the rates of both problems. -/
theorem energy_le_entropy {E₁ E₂ : ExitData V ι} (h₁ : E₁.IsRegular) (h₂ : E₂.IsRegular)
    {X : Type*} [Fintype X] {Λ : Matrix X X ℝ} (hΛ : IsNetwork Λ) {g : X → V}
    (hg : Function.Injective g) (hc₁ : ∀ a, g a ∈ E₁.cont) (hc₂ : ∀ a, g a ∈ E₂.cont)
    (hr₁ : ∀ a b, a ≠ b → -Λ a b ≤ E₁.rate (g a) (g b))
    (hr₂ : ∀ a b, a ≠ b → -Λ a b ≤ E₂.rate (g a) (g b))
    {a₁ a₂ : ι → ℝ} (ha₁ : ∀ i, |a₁ i| ≤ 1) (ha₂ : ∀ i, |a₂ i| ≤ 1) {c : ℝ} (hc : |c| ≤ 1) :
    energy Λ (fun a => E₂.payoff a₂ (g a) + c * E₁.payoff a₁ (g a)) ≤
      4 * ∑ a, (E₁.entropy (g a) + E₂.entropy (g a)) := by
  have key : ∀ a ∈ Finset.univ, ∑ b, -Λ a b *
      ‖E₂.payoff a₂ (g a) + c * E₁.payoff a₁ (g a) -
        (E₂.payoff a₂ (g b) + c * E₁.payoff a₁ (g b))‖ ^ 2 ≤
      8 * (E₁.entropy (g a) + E₂.entropy (g a)) := by
    intro a _
    have hb : ∀ b ∈ Finset.univ, -Λ a b *
        ‖E₂.payoff a₂ (g a) + c * E₁.payoff a₁ (g a) -
          (E₂.payoff a₂ (g b) + c * E₁.payoff a₁ (g b))‖ ^ 2 ≤
        2 * ((E₂.rate (g a) (g b) : ℝ) * (E₂.payoff a₂ (g a) - E₂.payoff a₂ (g b)) ^ 2) +
          2 * ((E₁.rate (g a) (g b) : ℝ) * (E₁.payoff a₁ (g a) - E₁.payoff a₁ (g b)) ^ 2) := by
      intro b _
      by_cases hab : a = b
      · subst hab
        simp
      set s := E₂.payoff a₂ (g a) - E₂.payoff a₂ (g b)
      set t := E₁.payoff a₁ (g a) - E₁.payoff a₁ (g b)
      have e : E₂.payoff a₂ (g a) + c * E₁.payoff a₁ (g a) -
          (E₂.payoff a₂ (g b) + c * E₁.payoff a₁ (g b)) = s + c * t := by
        simp only [s, t]
        ring
      have hc2 : c ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one c).2 hc
      have h1 : (s + c * t) ^ 2 ≤ 2 * s ^ 2 + 2 * t ^ 2 := by
        nlinarith [sq_nonneg (s - c * t), mul_le_mul_of_nonneg_right hc2 (sq_nonneg t)]
      have h2 := mul_le_mul_of_nonneg_left h1 (neg_nonneg.2 (hΛ.offDiag_nonpos a b hab))
      have h3 := mul_le_mul_of_nonneg_right (hr₁ a b hab) (sq_nonneg t)
      have h4 := mul_le_mul_of_nonneg_right (hr₂ a b hab) (sq_nonneg s)
      rw [e, Real.norm_eq_abs, sq_abs]
      linarith
    refine (Finset.sum_le_sum hb).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 := (sum_comp_le hg fun y => mul_nonneg (NNReal.coe_nonneg (E₁.rate (g a) y))
      (sq_nonneg (E₁.payoff a₁ (g a) - E₁.payoff a₁ y))).trans (h₁.gamma_payoff_le ha₁ (hc₁ a))
    have h2 := (sum_comp_le hg fun y => mul_nonneg (NNReal.coe_nonneg (E₂.rate (g a) y))
      (sq_nonneg (E₂.payoff a₂ (g a) - E₂.payoff a₂ y))).trans (h₂.gamma_payoff_le ha₂ (hc₂ a))
    linarith
  rw [hΛ.energy_eq]
  have h := Finset.sum_le_sum key
  rw [← Finset.mul_sum] at h
  linarith

theorem entropy_relabel {V' ι' : Type} [Fintype V'] [DecidableEq V'] [Fintype ι']
    (E : ExitData V ι) (e : V' ≃ V) (f : ι' ≃ ι) (x : V') :
    (E.relabel e f).entropy x = E.entropy (e x) := by
  have hl : ∀ y, (E.relabel e f).law y = fun i => E.law (e y) (f i) := fun y =>
    funext fun i => E.law_relabel e f y i
  have hr : ∀ a b : ι → ℝ, relEntropy (fun i => a (f i)) (fun i => b (f i)) = relEntropy a b :=
    fun a b => Equiv.sum_comp f fun i => a i * Real.log (a i / b i)
  by_cases hx : e x ∈ E.cont
  · have hx' : x ∈ (E.relabel e f).cont := hx
    have hk : (E.relabel e f).killLaw x = fun i => E.killLaw (e x) (f i) := rfl
    rw [entropy_of_mem hx, entropy_of_mem hx', hl x, hk, hr (E.killLaw (e x)) (E.law (e x)),
      ← Equiv.sum_comp e fun y => (E.rate (e x) y : ℝ) * relEntropy (E.law y) (E.law (e x))]
    simp only [hl, hr]
    rfl
  · have hx' : x ∉ (E.relabel e f).cont := hx
    rw [entropy, entropy, ite_eq_right hx, ite_eq_right hx']

section Measurable

variable {Ω : Type*} [MeasurableSpace Ω] (F : Ω → ExitData V ι) {C : Set V}

theorem measurable_entropy (hC : ∀ ω, (F ω).cont = C)
    (hr : ∀ x y, Measurable fun ω => (F ω).rate x y) (hk : ∀ x, Measurable fun ω => (F ω).kill x)
    (hs : ∀ x i, Measurable fun ω => (F ω).stop x i)
    (hkl : ∀ x i, Measurable fun ω => (F ω).killLaw x i)
    (hd : ∀ i, Measurable fun ω => (F ω).dflt i) (x : V) :
    Measurable fun ω => (F ω).entropy x := by
  have hl := measurable_law F hC hr hk hs hkl hd
  have hD : ∀ a : Ω → ι → ℝ, (∀ i, Measurable fun ω => a ω i) →
      Measurable fun ω => relEntropy (a ω) ((F ω).law x) := fun a ha =>
    Finset.measurable_sum _ fun i _ => (ha i).mul ((ha i).div (hl x i)).log
  by_cases hx : x ∈ C
  · have e : (fun ω => (F ω).entropy x) = fun ω =>
        ∑ y, ((F ω).rate x y : ℝ) * relEntropy ((F ω).law y) ((F ω).law x) +
          ((F ω).kill x : ℝ) * relEntropy ((F ω).killLaw x) ((F ω).law x) :=
      funext fun ω => entropy_of_mem (by rw [hC]; exact hx)
    rw [e]
    exact (Finset.measurable_sum _ fun y _ =>
      (hr x y).coe_nnreal_real.mul (hD _ (hl y))).add ((hk x).coe_nnreal_real.mul (hD _ (hkl x)))
  · have e : (fun ω => (F ω).entropy x) = fun _ => 0 :=
      funext fun ω => by rw [entropy, ite_eq_right (by rw [hC]; exact hx)]
    rw [e]
    exact measurable_const

end Measurable

end ExitData

end HDHC.ExtF
