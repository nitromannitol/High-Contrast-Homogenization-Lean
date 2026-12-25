module

public import HDHC.Proofs.Three.AdaptiveProjection.Rounds
public import HDHC.Proofs.Three.AdaptiveProjection.Polynomial
public import Mathlib.Data.Nat.Log
public import Mathlib.MeasureTheory.Function.Floor

/-!
# The energy of a family of readings

Helpers for `AdaptiveProjection.Stmt`. For finitely many weighted readings of one array, with `m = 1
+ ⌈log₂ |A|⌉`, `energy ≤ 8 (m+1)² (E F² + E [F² Σ_i p_i 1{p_i > 1}])` (`energy_le`).

`Φ(f) = pairing f` is linear in `f`, `Φ(1) = energy`, and the rounds give
`(∫₀¹ K(t) Φ(e^{-t·}) dt)² ≤ E F² · energy · ∫ K²`. With the reproducing kernel `K` and a
Taylor polynomial of `e^{-t min(·,1)}` this bounds `Φ(1)`.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal Nat

namespace HDHC.AdaptiveProjection

variable {I : Type*} [DecidableEq I] {S : I → Type*} [∀ i, MeasurableSpace (S i)]
  {μ : ∀ i, Measure (S i)} [∀ i, IsProbabilityMeasure (μ i)] {F : (∀ i, S i) → ℝ} {A : Finset I}
  {J : Type*} [Fintype J] {Ξ : J → Type*} [∀ a, MeasurableSpace (Ξ a)]
  {ν : ∀ a, Measure (Ξ a)} [∀ a, IsProbabilityMeasure (ν a)] {w : J → ℝ}
  {L : ∀ a, Ξ a → (∀ i, S i) → List I} [Countable I]

section Pairing

variable (hF : Measurable F) (hF2 : MemLp F 2 (Measure.infinitePi μ)) (hw : ∀ a, 0 ≤ w a)
  (hm : ∀ a l, MeasurableSet {p : Ξ a × ∀ i, S i | L a p.1 p.2 = l})
include hF hF2 hw hm

omit hF2 hw in
theorem measurable_pairing_term {f : ℝ → ℝ} (hf : Measurable f) (a : J) (i : I) :
    Measurable fun p : Ξ a × ∀ i, S i =>
      F p.2 * incr μ F A (L a p.1) i p.2 * f (load ν w L i p.2) :=
  ((hF.comp measurable_snd).mul (measurable_incr_joint hF (hm a) i)).mul
    ((hf.comp (measurable_load hm i)).comp measurable_snd)

omit hF hF2 hm [DecidableEq I] [∀ i, MeasurableSpace (S i)] [∀ i, IsProbabilityMeasure (μ i)]
  [Countable I] in
theorem load_mem_Icc (i : I) (x : ∀ i, S i) : load ν w L i x ∈ Set.Icc 0 (∑ a, w a) :=
  ⟨load_nonneg hw i x, load_le hw i x⟩

omit hF hF2 hm [∀ i, IsProbabilityMeasure (μ i)] [Countable I] in
theorem norm_pairing_term_le {f : ℝ → ℝ} {C : ℝ} (hC : ∀ y ∈ Set.Icc 0 (∑ a, w a), |f y| ≤ C)
    (a : J) (i : I) (p : Ξ a × ∀ i, S i) :
    ‖F p.2 * incr μ F A (L a p.1) i p.2 * f (load ν w L i p.2)‖ ≤
      |F p.2| * envelope μ F A i p.2 * C := by
  rw [norm_mul, norm_mul]
  refine mul_le_mul (mul_le_mul_of_nonneg_left (abs_incr_le _ _ _) (norm_nonneg _))
    (hC _ (load_mem_Icc hw i p.2)) (norm_nonneg _) ?_
  exact mul_nonneg (abs_nonneg _) (envelope_nonneg _ _)

theorem integrable_pairing_term {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ y ∈ Set.Icc 0 (∑ a, w a), |f y| ≤ C) (a : J) (i : I) :
    Integrable (fun p : Ξ a × ∀ i, S i =>
      F p.2 * incr μ F A (L a p.1) i p.2 * f (load ν w L i p.2))
      ((ν a).prod (Measure.infinitePi μ)) :=
  (((hF2.abs.integrable_mul (memLp_envelope hF hF2 i (A := A))).mul_const C).comp_snd (ν a)).mono'
    (measurable_pairing_term hF hm hf a i).aestronglyMeasurable
    (.of_forall (norm_pairing_term_le hw hC a i))

theorem pairing_eq_prod {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ y ∈ Set.Icc 0 (∑ a, w a), |f y| ≤ C) :
    pairing μ F A ν w L f = ∑ a, w a * ∑ i ∈ A,
      ∫ p, F p.2 * incr μ F A (L a p.1) i p.2 * f (load ν w L i p.2)
        ∂(ν a).prod (Measure.infinitePi μ) := by
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (integral_prod _ (integrable_pairing_term hF hF2 hw hm hf hC a i)).symm

/-- Bounded convergence for the pairing. -/
theorem tendsto_pairing {α : Type*} {l : Filter α} [l.IsCountablyGenerated] {f : α → ℝ → ℝ}
    {g : ℝ → ℝ} {C : ℝ} (hfm : ∀ᶠ n in l, Measurable (f n))
    (hfb : ∀ᶠ n in l, ∀ y ∈ Set.Icc 0 (∑ a, w a), |f n y| ≤ C) (hg : Measurable g)
    (hgb : ∀ y ∈ Set.Icc 0 (∑ a, w a), |g y| ≤ C)
    (hlim : ∀ y ∈ Set.Icc 0 (∑ a, w a), Tendsto (fun n => f n y) l (𝓝 (g y))) :
    Tendsto (fun n => pairing μ F A ν w L (f n)) l (𝓝 (pairing μ F A ν w L g)) := by
  have h : Tendsto (fun n => ∑ a, w a * ∑ i ∈ A,
      ∫ p, F p.2 * incr μ F A (L a p.1) i p.2 * f n (load ν w L i p.2)
        ∂(ν a).prod (Measure.infinitePi μ)) l (𝓝 (pairing μ F A ν w L g)) := by
    rw [pairing_eq_prod hF hF2 hw hm hg hgb]
    refine tendsto_finsetSum _ fun a _ => (tendsto_finsetSum _ fun i _ => ?_).const_mul _
    refine tendsto_integral_filter_of_dominated_convergence
      (fun p => |F p.2| * envelope μ F A i p.2 * C) ?_ ?_ ?_ (.of_forall fun p => ?_)
    · filter_upwards [hfm] with n hn
      exact (measurable_pairing_term hF hm hn a i).aestronglyMeasurable
    · filter_upwards [hfb] with n hn
      exact .of_forall (norm_pairing_term_le hw hn a i)
    · exact ((hF2.abs.integrable_mul (memLp_envelope hF hF2 i (A := A))).mul_const C).comp_snd _
    · exact (hlim _ (load_mem_Icc hw i p.2)).const_mul _
  refine h.congr' ?_
  filter_upwards [hfm, hfb] with n h1 h2
  exact (pairing_eq_prod hF hF2 hw hm h1 h2).symm

theorem abs_pairing_le {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ y ∈ Set.Icc 0 (∑ a, w a), |f y| ≤ C) :
    |pairing μ F A ν w L f| ≤ (∑ a, w a * ∑ i ∈ A,
      ∫ p, |F p.2| * envelope μ F A i p.2 ∂(ν a).prod (Measure.infinitePi μ)) * C := by
  rw [pairing_eq_prod hF hF2 hw hm hf hC, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [abs_mul, abs_of_nonneg (hw a), mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => ?_)) (hw a)
  rw [← integral_mul_const, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le
    (((hF2.abs.integrable_mul (memLp_envelope hF hF2 i (A := A))).mul_const C).comp_snd (ν a))
    (.of_forall (norm_pairing_term_le hw hC a i))

theorem pairing_sum {κ : Type*} (s : Finset κ) (c : κ → ℝ) {f : κ → ℝ → ℝ}
    (hf : ∀ j, Measurable (f j)) (C : κ → ℝ)
    (hC : ∀ j, ∀ y ∈ Set.Icc 0 (∑ a, w a), |f j y| ≤ C j) :
    pairing μ F A ν w L (fun y => ∑ j ∈ s, c j * f j y) =
      ∑ j ∈ s, c j * pairing μ F A ν w L (f j) := by
  have hsm : Measurable fun y => ∑ j ∈ s, c j * f j y :=
    Finset.measurable_sum _ fun j _ => (hf j).const_mul _
  have hsb : ∀ y ∈ Set.Icc 0 (∑ a, w a), |∑ j ∈ s, c j * f j y| ≤ ∑ j ∈ s, |c j| * C j := by
    intro y hy
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hC j y hy) (abs_nonneg _)
  rw [pairing_eq_prod hF hF2 hw hm hsm hsb]
  have e : ∀ j, c j * pairing μ F A ν w L (f j) = ∑ a, w a * ∑ i ∈ A,
      ∫ p, c j * (F p.2 * incr μ F A (L a p.1) i p.2 * f j (load ν w L i p.2))
        ∂(ν a).prod (Measure.infinitePi μ) := by
    intro j
    rw [pairing_eq_prod hF hF2 hw hm (hf j) (hC j), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [integral_const_mul, ← Finset.mul_sum]
    ring
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm (s := s)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hint : ∀ j ∈ s, Integrable (fun p : Ξ a × ∀ i, S i =>
      c j * (F p.2 * incr μ F A (L a p.1) i p.2 * f j (load ν w L i p.2)))
      ((ν a).prod (Measure.infinitePi μ)) := fun j _ =>
    (integrable_pairing_term hF hF2 hw hm (hf j) (hC j) a i).const_mul _
  rw [← integral_finsetSum _ hint]
  refine integral_congr_ae (.of_forall fun p => ?_)
  dsimp only
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

omit hw [∀ a, IsProbabilityMeasure (ν a)] in
/-- `Φ(1)` is the energy. -/
theorem pairing_one (hL : ∀ a ξ, IsReading A (L a ξ)) :
    pairing μ F A ν w L (fun _ => 1) = energy μ F A ν w L := by
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (.of_forall fun ξ => ?_)
  simp only [mul_one]
  exact integral_mul_incr hF hF2 (hL a ξ) (fun l => measurable_prodMk_left (x := ξ) (hm a l)) i

/-- The pairing with a function which is small where the load is small. -/
theorem sq_pairing_le {h e : ℝ → ℝ} (hh : Measurable h)
    (he : Measurable e) (hhe : ∀ y ∈ Set.Icc 0 (∑ a, w a), |h y| ≤ e y) {C : ℝ}
    (heC : ∀ y ∈ Set.Icc 0 (∑ a, w a), e y ≤ C) :
    pairing μ F A ν w L h ^ 2 ≤ energy μ F A ν w L *
      ∫ x, F x ^ 2 * ∑ i ∈ A, load ν w L i x * e (load ν w L i x) ^ 2
        ∂Measure.infinitePi μ := by
  classical
  set Q := Measure.infinitePi μ
  have hhC : ∀ y ∈ Set.Icc 0 (∑ a, w a), |h y| ≤ C := fun y hy => (hhe y hy).trans (heC y hy)
  have he0 : ∀ y ∈ Set.Icc 0 (∑ a, w a), |e y| ≤ C := fun y hy => by
    rw [abs_of_nonneg ((abs_nonneg _).trans (hhe y hy))]
    exact heC y hy
  -- the three integrals for one reading and one index
  let G : ∀ a, I → Ξ a × (∀ i, S i) → ℝ := fun a i p =>
    if i ∈ L a p.1 p.2 then F p.2 ^ 2 * e (load ν w L i p.2) ^ 2 else 0
  have hFsq : ∀ a, Integrable (fun p : Ξ a × ∀ i, S i => F p.2 ^ 2 * C ^ 2) ((ν a).prod Q) :=
    fun a => (hF2.integrable_sq.mul_const _).comp_snd (ν a)
  have hbound : ∀ i a (p : Ξ a × ∀ i, S i), ‖G a i p‖ ≤ F p.2 ^ 2 * C ^ 2 := by
    intro i a p
    simp only [G]
    split_ifs
    · rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have := he0 _ (load_mem_Icc hw i p.2 (ν := ν) (L := L))
      exact sq_le_sq' (abs_le.1 this).1 (abs_le.1 this).2
    · rw [norm_zero]
      positivity
  have hGm : ∀ a i, Measurable (G a i) := fun a i =>
    Measurable.ite (measurableSet_mem_reading (hm a) i)
      (((hF.comp measurable_snd).pow_const 2).mul
        (((he.comp (measurable_load hm i)).comp measurable_snd).pow_const 2)) measurable_const
  have hG : ∀ a i, Integrable (G a i) ((ν a).prod Q) := fun a i =>
    (hFsq a).mono' (hGm a i).aestronglyMeasurable (.of_forall (hbound i a))
  have hsq : ∀ a i, Integrable (fun p : Ξ a × ∀ i, S i => incr μ F A (L a p.1) i p.2 ^ 2)
      ((ν a).prod Q) := by
    intro a i
    refine ((memLp_envelope hF hF2 i (A := A)).integrable_sq.comp_snd (ν a)).mono'
      ((measurable_incr_joint hF (hm a) i).pow_const 2).aestronglyMeasurable
      (.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (abs_le.1 (abs_incr_le _ _ _)).1 (abs_le.1 (abs_incr_le _ _ _)).2
  set E : ℝ := ∑ a, w a * ∑ i ∈ A, ∫ p, G a i p ∂(ν a).prod Q with hE
  have hB : energy μ F A ν w L = ∑ a, w a * ∑ i ∈ A,
      ∫ p, incr μ F A (L a p.1) i p.2 ^ 2 ∂(ν a).prod Q := by
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    exact Finset.sum_congr rfl fun i _ => (integral_prod _ (hsq a i)).symm
  have key : ∀ s : ℝ, 0 ≤ energy μ F A ν w L * (s * s) + (-2 * pairing μ F A ν w L h) * s + E := by
    intro s
    have one : ∀ a i, 0 ≤ (s * s) * (∫ p, incr μ F A (L a p.1) i p.2 ^ 2 ∂(ν a).prod Q) +
        (-2 * s) * (∫ p, F p.2 * incr μ F A (L a p.1) i p.2 * h (load ν w L i p.2)
          ∂(ν a).prod Q) + ∫ p, G a i p ∂(ν a).prod Q := by
      intro a i
      have i1 := (hsq a i).const_mul (s * s)
      have i2 := (integrable_pairing_term (A := A) (ν := ν) hF hF2 hw hm hh hhC a i).const_mul
        (-2 * s)
      have i12 : Integrable (fun p : Ξ a × ∀ i, S i =>
          s * s * incr μ F A (L a p.1) i p.2 ^ 2 +
            -2 * s * (F p.2 * incr μ F A (L a p.1) i p.2 * h (load ν w L i p.2)))
          ((ν a).prod Q) := i1.add i2
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2,
        ← integral_add i12 (hG a i)]
      refine integral_nonneg fun p => ?_
      simp only [Pi.zero_apply, G]
      split_ifs with hi
      · have h1 : h (load ν w L i p.2) ^ 2 ≤ e (load ν w L i p.2) ^ 2 := by
          have := hhe _ (load_mem_Icc hw i p.2 (ν := ν) (L := L))
          exact sq_le_sq' (abs_le.1 this).1 (abs_le.1 this).2
        have h2 := sq_nonneg (s * incr μ F A (L a p.1) i p.2 - F p.2 * h (load ν w L i p.2))
        have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (F p.2))
        nlinarith only [h2, h3]
      · rw [incr_of_notMem hi]
        simp
    have total : 0 ≤ ∑ a, w a * ∑ i ∈ A,
        ((s * s) * (∫ p, incr μ F A (L a p.1) i p.2 ^ 2 ∂(ν a).prod Q) +
          (-2 * s) * (∫ p, F p.2 * incr μ F A (L a p.1) i p.2 * h (load ν w L i p.2)
            ∂(ν a).prod Q) + ∫ p, G a i p ∂(ν a).prod Q) :=
      Finset.sum_nonneg fun a _ => mul_nonneg (hw a) (Finset.sum_nonneg fun i _ => one a i)
    refine total.trans_eq ?_
    rw [hB, hE, pairing_eq_prod hF hF2 hw hm hh hhC]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, mul_left_comm (w _)]
    ring
  have := discrim_le_zero key
  rw [discrim] at this
  have hfinal : pairing μ F A ν w L h ^ 2 ≤ energy μ F A ν w L * E := by nlinarith only [this]
  refine hfinal.trans_eq ?_
  congr 1
  -- integrate the seed first
  have inner : ∀ a i, ∫ p, G a i p ∂(ν a).prod Q =
      ∫ x, F x ^ 2 * (ν a).real {ξ | i ∈ L a ξ x} * e (load ν w L i x) ^ 2 ∂Q := by
    intro a i
    rw [integral_prod_symm _ (hG a i)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have hs : MeasurableSet {ξ | i ∈ L a ξ x} :=
      (measurable_prodMk_right (y := x)) (measurableSet_mem_reading (hm a) i)
    have : (fun ξ => G a i (ξ, x)) =
        {ξ | i ∈ L a ξ x}.indicator fun _ => F x ^ 2 * e (load ν w L i x) ^ 2 := by
      funext ξ
      by_cases h : i ∈ L a ξ x <;> simp [G, h]
    change ∫ ξ, G a i (ξ, x) ∂ν a = _
    rw [this, integral_indicator_const _ hs, smul_eq_mul]
    ring
  have hxi : ∀ a i, Integrable
      (fun x => F x ^ 2 * (ν a).real {ξ | i ∈ L a ξ x} * e (load ν w L i x) ^ 2) Q := by
    intro a i
    refine (hF2.integrable_sq.mul_const (C ^ 2)).mono' ?_ (.of_forall fun x => ?_)
    · exact (((hF.pow_const 2).mul (measurable_measure_prodMk_right
        (measurableSet_mem_reading (hm a) i)).ennreal_toReal).mul
        ((he.comp (measurable_load hm i)).pow_const 2)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) measureReal_nonneg)
        (sq_nonneg _))]
      have h1 := he0 _ (load_mem_Icc hw i x (ν := ν) (L := L))
      exact mul_le_mul (mul_le_of_le_one_right (sq_nonneg _) measureReal_le_one)
        (sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2) (sq_nonneg _) (sq_nonneg _)
  have expand : ∀ x, F x ^ 2 * ∑ i ∈ A, load ν w L i x * e (load ν w L i x) ^ 2 =
      ∑ a, w a * ∑ i ∈ A,
        F x ^ 2 * (ν a).real {ξ | i ∈ L a ξ x} * e (load ν w L i x) ^ 2 := by
    intro x
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : load ν w L i x = ∑ a, w a * (ν a).real {ξ | i ∈ L a ξ x} := rfl
    conv_lhs => enter [2, 1]; rw [this]
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only [expand, hE, inner]
  rw [integral_finsetSum _ fun a _ => (integrable_finsetSum _ fun i _ => hxi a i).const_mul (w a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hxi a i]

omit hF2 hm [∀ i, IsProbabilityMeasure (μ i)] [Countable I] [∀ a, IsProbabilityMeasure (ν a)]
  hF hw in
theorem abs_exp_neg_le_one {t y : ℝ} (ht : 0 ≤ t) (hy : 0 ≤ y) : |Real.exp (-(t * y))| ≤ 1 := by
  rw [Real.abs_exp]
  exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ht hy))

theorem continuousOn_pairing_exp :
    ContinuousOn (fun t => pairing μ F A ν w L fun y => Real.exp (-(t * y))) (Set.Icc 0 1) := by
  intro t ht
  refine tendsto_pairing hF hF2 hw hm (C := 1) (.of_forall fun s => by fun_prop) ?_
    (by fun_prop) (fun y hy => abs_exp_neg_le_one ht.1 hy.1) fun y _ => ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs y hy
    exact abs_exp_neg_le_one hs.1 hy.1
  · exact Tendsto.mono_left (Continuous.tendsto (by fun_prop) t) nhdsWithin_le_nhds

/-- The limit of the rounds. -/
theorem sq_integral_kernel_le (hL : ∀ a ξ, IsReading A (L a ξ)) {K : ℝ → ℝ} (hK : Continuous K) :
    (∫ t in (0 : ℝ)..1, K t * pairing μ F A ν w L fun y => Real.exp (-(t * y))) ^ 2 ≤
      (∫ x, F x ^ 2 ∂Measure.infinitePi μ) * energy μ F A ν w L *
        ∫ t in (0 : ℝ)..1, K t ^ 2 := by
  obtain ⟨MK, hMK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hK.continuousOn
  set P0 := ∑ a, w a * ∑ i ∈ A,
    ∫ p, |F p.2| * envelope μ F A i p.2 ∂(ν a).prod (Measure.infinitePi μ) with hP0
  set T := ∫ x, F x ^ 2 ∂Measure.infinitePi μ
  set B := energy μ F A ν w L
  have hP00 : 0 ≤ P0 := Finset.sum_nonneg fun a _ => mul_nonneg (hw a) <|
    Finset.sum_nonneg fun i _ => integral_nonneg fun p =>
      mul_nonneg (abs_nonneg _) (envelope_nonneg _ _)
  set cst : ℕ → ℕ → ℝ := fun n k => K (k / n) with hcst
  set val : ℕ → ℕ → ℝ := fun n k => pairing μ F A ν w L fun y => (1 - y / n) ^ k
  have hfloor : ∀ (n : ℕ), 0 < n → ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      (⌊(n : ℝ) * t⌋₊ : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 := by
    intro n hn t ht
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
    refine ⟨div_nonneg (Nat.cast_nonneg _) hn0.le, (div_le_one hn0).2 ?_⟩
    exact (Nat.floor_le (mul_nonneg hn0.le ht.1.le)).trans (mul_le_of_le_one_right hn0.le ht.2)
  have hbase : ∀ (n : ℕ), 0 < n → ∑ a, w a ≤ n → ∀ y ∈ Set.Icc 0 (∑ a, w a),
      ∀ k : ℕ, |(1 - y / n) ^ k| ≤ 1 := by
    intro n hn hW y hy k
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have h1 : y / n ≤ 1 := (div_le_one hn0).2 (hy.2.trans hW)
    have h2 : 0 ≤ y / n := div_nonneg hy.1 hn0.le
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)
  have hev : ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∑ a, w a ≤ n :=
    (eventually_gt_atTop 0).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop _)
  -- the Riemann sums
  have hineq : ∀ᶠ n : ℕ in atTop,
      (∫ t in (0 : ℝ)..1, cst n ⌊(n : ℝ) * t⌋₊ * val n ⌊(n : ℝ) * t⌋₊) ^ 2 ≤
        T * B * ∫ t in (0 : ℝ)..1, cst n ⌊(n : ℝ) * t⌋₊ ^ 2 := by
    filter_upwards [hev] with n ⟨hn, hW⟩
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have h := sq_sum_pairing_le (ν := ν) hF hF2 hw hL hm hn hW (fun k : Fin n => cst n k)
    rw [Fin.sum_univ_eq_sum_range (fun k => cst n k * val n k),
      Fin.sum_univ_eq_sum_range (fun k => cst n k ^ 2)] at h
    rw [integral_comp_floor (fun k => cst n k * val n k) hn,
      integral_comp_floor (fun k => cst n k ^ 2) hn, div_pow, div_le_iff₀ (pow_pos hn0 2)]
    refine h.trans_eq ?_
    field_simp
    ring
  -- the limits
  have hmeas : ∀ (n : ℕ) (g : ℕ → ℝ),
      AEStronglyMeasurable (fun t : ℝ => g ⌊(n : ℝ) * t⌋₊) (volume.restrict (Set.uIoc 0 1)) :=
    fun n g => (measurable_from_nat.comp
      (Nat.measurable_floor.comp (measurable_const_mul _))).aestronglyMeasurable
  have hKlim : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      Tendsto (fun n : ℕ => cst n ⌊(n : ℝ) * t⌋₊) atTop (𝓝 (K t)) := fun t ht =>
    (hK.tendsto t).comp (tendsto_floor_div ht.1.le)
  have h1 : Tendsto (fun n : ℕ => ∫ t in (0 : ℝ)..1,
      cst n ⌊(n : ℝ) * t⌋₊ * val n ⌊(n : ℝ) * t⌋₊) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, K t * pairing μ F A ν w L fun y => Real.exp (-(t * y)))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => MK * (P0 * 1)) (.of_forall fun n => hmeas n fun k => cst n k * val n k) ?_
      intervalIntegrable_const (.of_forall fun t ht => ?_)
    · filter_upwards [hev] with n ⟨hn, hW⟩
      refine .of_forall fun t ht => ?_
      rw [Set.uIoc_of_le zero_le_one] at ht
      have hb := hMK _ (hfloor n hn t ht)
      rw [norm_mul]
      refine mul_le_mul hb ?_ (norm_nonneg _) ((norm_nonneg _).trans hb)
      rw [Real.norm_eq_abs]
      exact abs_pairing_le hF hF2 hw hm (by fun_prop) fun y hy => hbase n hn hW y hy _
    · rw [Set.uIoc_of_le zero_le_one] at ht
      refine (hKlim t ht).mul (tendsto_pairing hF hF2 hw hm (C := 1)
        (.of_forall fun n => by fun_prop) ?_ (by fun_prop)
        (fun y hy => abs_exp_neg_le_one ht.1.le hy.1)
        fun y _ => tendsto_one_sub_div_pow_floor ht.1.le y)
      filter_upwards [hev] with n ⟨hn, hW⟩ y hy
      exact hbase n hn hW y hy _
  have h2 : Tendsto (fun n : ℕ => ∫ t in (0 : ℝ)..1, cst n ⌊(n : ℝ) * t⌋₊ ^ 2) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, K t ^ 2)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => MK ^ 2) (.of_forall fun n => hmeas n fun k => cst n k ^ 2) ?_
      intervalIntegrable_const (.of_forall fun t ht => ?_)
    · filter_upwards [hev] with n ⟨hn, _⟩
      refine .of_forall fun t ht => ?_
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hMK _ (hfloor n hn t ht)) 2
    · rw [Set.uIoc_of_le zero_le_one] at ht
      exact (hKlim t ht).pow 2
  exact le_of_tendsto_of_tendsto (h1.pow 2) (h2.const_mul (T * B)) hineq

end Pairing

/-- **The energy estimate.** -/
theorem energy_le (hF : Measurable F) (hF2 : MemLp F 2 (Measure.infinitePi μ))
    (hw : ∀ a, 0 ≤ w a) (hA : A.Nonempty) (hL : ∀ a ξ, IsReading A (L a ξ))
    (hm : ∀ a l, MeasurableSet {p : Ξ a × ∀ i, S i | L a p.1 p.2 = l}) :
    energy μ F A ν w L ≤ 8 * ((1 + Nat.clog 2 A.card : ℕ) + 1) ^ 2 *
      ((∫ x, F x ^ 2 ∂Measure.infinitePi μ) +
        ∫ x, F x ^ 2 * ∑ i ∈ A, (if 1 < load ν w L i x then load ν w L i x else 0)
          ∂Measure.infinitePi μ) := by
  set m := 1 + Nat.clog 2 A.card with hmdef
  set Q := Measure.infinitePi μ
  set N := A.card with hN
  have hN1 : 1 ≤ N := hA.card_pos
  set T := ∫ x, F x ^ 2 ∂Q with hT
  set η := ∫ x, F x ^ 2 * ∑ i ∈ A, (if 1 < load ν w L i x then load ν w L i x else 0) ∂Q
    with hη
  set B := energy μ F A ν w L
  have hB0 : 0 ≤ B := energy_nonneg hw
  have hT0 : 0 ≤ T := integral_nonneg fun _ => sq_nonneg _
  have hηpt : ∀ x, 0 ≤ ∑ i ∈ A, (if 1 < load ν w L i x then load ν w L i x else 0) :=
    fun x => Finset.sum_nonneg fun i _ => by
      split_ifs
      · exact load_nonneg hw i x
      · exact le_rfl
  have hη0 : 0 ≤ η := integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hηpt x)
  have hηint : Integrable
      (fun x => F x ^ 2 * ∑ i ∈ A, (if 1 < load ν w L i x then load ν w L i x else 0)) Q := by
    refine (hF2.integrable_sq.mul_const (∑ _i ∈ A, ∑ a, w a)).mono' ?_ (.of_forall fun x => ?_)
    · refine ((hF.pow_const 2).mul (Finset.measurable_sum _ fun i _ => ?_)).aestronglyMeasurable
      exact Measurable.ite (measurableSet_lt measurable_const (measurable_load hm i))
        (measurable_load hm i) measurable_const
    · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hηpt x))]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (sq_nonneg _)
      split_ifs
      · exact load_le hw i x
      · exact Finset.sum_nonneg fun a _ => hw a
  have hfac : 2 ^ m ≤ (m + 1)! := by
    have : ∀ k : ℕ, 2 ^ k ≤ (k + 1)! := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Nat.factorial_succ (k + 1), mul_comm (k + 1 + 1)]
        exact Nat.mul_le_mul ih (by omega)
    exact this m
  have h2N : 2 * N ≤ (m + 1)! := by
    refine le_trans ?_ hfac
    rw [hmdef, pow_add, pow_one]
    exact Nat.mul_le_mul_left 2 (Nat.le_pow_clog one_lt_two N)
  set M : ℝ := ((m + 1)! : ℝ) with hMdef
  have hM0 : 0 < M := by positivity
  have h2NM : 2 * (N : ℝ) ≤ M := by
    simpa [hMdef] using (Nat.cast_le (α := ℝ)).2 h2N
  set V := B * (T + η) with hV
  set D := Real.sqrt V with hD
  have hV0 : 0 ≤ V := mul_nonneg hB0 (add_nonneg hT0 hη0)
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  -- the three functions of `t`
  set Aa : ℝ → ℝ := fun t => pairing μ F A ν w L fun y => Real.exp (-(t * y)) with hAa
  set Ab : ℝ → ℝ := fun t => pairing μ F A ν w L fun y => Real.exp (-(t * min y 1)) with hAb
  set Am : ℝ → ℝ := fun t => pairing μ F A ν w L fun y => taylorExp m (t * min y 1) with hAm
  have hmin : ∀ y ∈ Set.Icc 0 (∑ a, w a), 0 ≤ min y 1 ∧ min y 1 ≤ 1 := fun y hy =>
    ⟨le_min hy.1 zero_le_one, min_le_right _ _⟩
  set term : ℕ → ℝ → ℝ := fun j y => (-min y 1) ^ j / j ! with hterm
  have htm : ∀ j, Measurable (term j) := fun j => by
    simp only [hterm]
    fun_prop
  have htb : ∀ j, ∀ y ∈ Set.Icc 0 (∑ a, w a), |term j y| ≤ 1 := by
    intro j y hy
    obtain ⟨h0, h1⟩ := hmin y hy
    simp only [hterm]
    rw [abs_div, abs_pow, abs_neg, abs_of_nonneg h0, Nat.abs_cast]
    have hj : (1 : ℝ) ≤ j ! := by exact_mod_cast j.factorial_pos
    exact (div_le_one (by positivity)).2 ((pow_le_one₀ h0 h1).trans hj)
  have hAmsum : ∀ t, Am t = ∑ j ∈ Finset.range (m + 1), t ^ j * pairing μ F A ν w L (term j) := by
    intro t
    have e : (fun y => taylorExp m (t * min y 1)) =
        fun y => ∑ j ∈ Finset.range (m + 1), t ^ j * term j y := by
      funext y
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hterm]
      rw [← mul_neg, mul_pow, mul_div_assoc]
    simp only [hAm, e]
    exact pairing_sum hF hF2 hw hm _ _ htm (fun _ => 1) htb
  have hTm : ∀ t, Measurable fun y => taylorExp m (t * min y 1) := fun t => by
    unfold taylorExp
    fun_prop
  -- `A - Ab`
  have d1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |Aa t - Ab t| ≤ D := by
    intro t ht
    set h : ℝ → ℝ := fun y => 1 * Real.exp (-(t * y)) + (-1) * Real.exp (-(t * min y 1)) with hh
    set e : ℝ → ℝ := fun y => if 1 < y then 1 else 0 with he
    have hsub : pairing μ F A ν w L h = Aa t - Ab t := by
      have hs := pairing_sum (ν := ν) (L := L) (A := A) hF hF2 hw hm Finset.univ ![1, -1]
        (f := ![fun y => Real.exp (-(t * y)), fun y => Real.exp (-(t * min y 1))])
        (fun j => by fin_cases j <;> simp <;> fun_prop) (fun _ => 1) (fun j y hy => by
          fin_cases j
          · exact abs_exp_neg_le_one ht.1 hy.1
          · exact abs_exp_neg_le_one ht.1 (hmin y hy).1)
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hs
      rw [hh, hs, hAa, hAb]
      ring
    have hem : Measurable e :=
      Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
        measurable_const
    have hhe : ∀ y ∈ Set.Icc 0 (∑ a, w a), |h y| ≤ e y := by
      intro y hy
      simp only [hh, he]
      split_ifs with h1
      · have a1 := abs_exp_neg_le_one ht.1 hy.1
        have a2 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ht.1 (hmin y hy).1))
        rw [abs_of_nonneg (Real.exp_pos _).le] at a1
        have p1 := Real.exp_pos (-(t * y))
        have p2 := Real.exp_pos (-(t * min y 1))
        exact abs_le.2 ⟨by linarith, by linarith⟩
      · rw [min_eq_left (not_lt.1 h1)]
        simp
    have hs := sq_pairing_le (ν := ν) (L := L) (A := A) (C := 1) hF hF2 hw hm
      (h := h) (e := e) (by fun_prop) hem hhe fun y _ => by
        simp only [he]
        split_ifs <;> norm_num
    have eq : ∫ x, F x ^ 2 * ∑ i ∈ A, load ν w L i x * e (load ν w L i x) ^ 2 ∂Q = η := by
      rw [hη]
      refine integral_congr_ae (.of_forall fun x => ?_)
      dsimp only
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [he]
      split_ifs <;> ring
    rw [eq, hsub] at hs
    refine Real.abs_le_sqrt (hs.trans ?_)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hT0) hB0
  -- `Ab - Am`
  have d2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |Ab t - Am t| ≤ D / 2 := by
    intro t ht
    set h : ℝ → ℝ := fun y => Real.exp (-(t * min y 1)) - taylorExp m (t * min y 1) with hh
    set e : ℝ → ℝ := fun y => min y 1 ^ (m + 1) / M with he
    have hsub : pairing μ F A ν w L h = Ab t - Am t := by
      have htb' : ∀ y ∈ Set.Icc 0 (∑ a, w a),
          |taylorExp m (t * min y 1)| ≤ ∑ _j ∈ Finset.range (m + 1), (1 : ℝ) := by
        intro y hy
        obtain ⟨h0, h1⟩ := hmin y hy
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_div, abs_pow, abs_neg, abs_of_nonneg (mul_nonneg ht.1 h0), Nat.abs_cast]
        have hj : (1 : ℝ) ≤ j ! := by exact_mod_cast j.factorial_pos
        refine (div_le_one (by positivity)).2 ((pow_le_one₀ (mul_nonneg ht.1 h0) ?_).trans hj)
        exact (mul_le_mul ht.2 h1 h0 zero_le_one).trans_eq (mul_one 1)
      have hs := pairing_sum (ν := ν) (L := L) (A := A) hF hF2 hw hm Finset.univ ![1, -1]
        (f := ![fun y => Real.exp (-(t * min y 1)), fun y => taylorExp m (t * min y 1)])
        (fun j => by
          fin_cases j
          · exact show Measurable fun y : ℝ => Real.exp (-(t * min y 1)) by fun_prop
          · exact hTm t)
        ![1, ∑ _j ∈ Finset.range (m + 1), (1 : ℝ)] (fun j y hy => by
          fin_cases j
          · exact abs_exp_neg_le_one ht.1 (hmin y hy).1
          · exact htb' y hy)
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_mul, neg_one_mul, ← sub_eq_add_neg] at hs
      exact hs
    have hhm : Measurable h := by
      simp only [hh]
      exact (show Measurable fun y : ℝ => Real.exp (-(t * min y 1)) by fun_prop).sub (hTm t)
    have hem : Measurable e := by
      simp only [he]
      fun_prop
    have hhe : ∀ y ∈ Set.Icc 0 (∑ a, w a), |h y| ≤ e y := by
      intro y hy
      obtain ⟨h0, h1⟩ := hmin y hy
      refine (abs_exp_neg_sub_taylorExp_le m (mul_nonneg ht.1 h0)).trans ?_
      simp only [he]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg ht.1 h0)
        (mul_le_of_le_one_left h0 ht.2) _) hM0.le
    have hs := sq_pairing_le (ν := ν) (L := L) (A := A) (C := 1 / M) hF hF2 hw hm
      (h := h) (e := e) hhm hem hhe fun y hy => by
        obtain ⟨h0, h1⟩ := hmin y hy
        simp only [he]
        exact div_le_div_of_nonneg_right (pow_le_one₀ h0 h1) hM0.le
    have hpt : ∀ i x, load ν w L i x * e (load ν w L i x) ^ 2 ≤
        (1 + if 1 < load ν w L i x then load ν w L i x else 0) / M ^ 2 := by
      intro i x
      set p := load ν w L i x with hp
      have hp0 : 0 ≤ p := load_nonneg hw i x
      simp only [he, div_pow, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      have hq0 : 0 ≤ min p 1 := le_min hp0 zero_le_one
      have hq1 : (min p 1 ^ (m + 1)) ^ 2 ≤ 1 := by
        rw [← pow_mul]
        exact pow_le_one₀ hq0 (min_le_right _ _)
      split_ifs with h1
      · exact (mul_le_of_le_one_right hp0 hq1).trans (le_add_of_nonneg_left zero_le_one)
      · rw [add_zero]
        exact (mul_le_mul (not_lt.1 h1) hq1 (sq_nonneg _) zero_le_one).trans_eq (mul_one 1)
    have eq : ∫ x, F x ^ 2 * ∑ i ∈ A, load ν w L i x * e (load ν w L i x) ^ 2 ∂Q ≤
        (N * T + η) / M ^ 2 := by
      have hi : Integrable (fun x => (N * F x ^ 2 + F x ^ 2 *
          ∑ i ∈ A, (if 1 < load ν w L i x then load ν w L i x else 0)) / M ^ 2) Q :=
        ((hF2.integrable_sq.const_mul _).add hηint).div_const _
      refine (integral_mono_of_nonneg (.of_forall fun x => ?_) hi
        (.of_forall fun x => ?_)).trans_eq ?_
      · exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ =>
          mul_nonneg (load_nonneg hw i x) (sq_nonneg _))
      · dsimp only
        refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hpt i x)
          (sq_nonneg _)).trans_eq ?_
        rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_one, ← hN]
        ring
      · rw [integral_div, integral_add (hF2.integrable_sq.const_mul _) hηint,
          integral_const_mul]
    rw [hsub] at hs
    have hfin : (N * T + η) / M ^ 2 ≤ (T + η) / 4 := by
      rw [div_le_div_iff₀ (pow_pos hM0 2) four_pos]
      have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      have hM2 : 4 * (N : ℝ) ^ 2 ≤ M ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) h2NM 2
        nlinarith only [this]
      have hNN : (N : ℝ) ≤ N ^ 2 := by nlinarith only [hNr]
      have h4N : 4 * (N : ℝ) ≤ M ^ 2 := by linarith
      have h4 : 4 ≤ M ^ 2 := by linarith
      nlinarith only [mul_le_mul_of_nonneg_left h4N hT0, mul_le_mul_of_nonneg_left h4 hη0]
    have : (Ab t - Am t) ^ 2 ≤ V / 4 := by
      refine hs.trans ?_
      rw [hV, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (eq.trans hfin) hB0
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [div_pow, hD, Real.sq_sqrt hV0]
    linarith
  have d3 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |Aa t - Am t| ≤ 3 / 2 * D := by
    intro t ht
    have := abs_sub_le (Aa t) (Ab t) (Am t)
    linarith [d1 t ht, d2 t ht]
  obtain ⟨K, hK, hmom, hK2⟩ := exists_kernel m
  -- the integral of `|K|`
  have hKabs : ∫ t in (0 : ℝ)..1, |K t| ≤ m + 1 := by
    have hc : (0 : ℝ) < m + 1 := by positivity
    have i1 : IntervalIntegrable (fun t => |K t|) volume 0 1 := hK.abs.intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun t => (K t ^ 2 / (m + 1) + (m + 1)) / 2) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    refine (intervalIntegral.integral_mono_on zero_le_one i1 i2 fun t _ => ?_).trans_eq ?_
    · have h := sq_nonneg (|K t| - (m + 1))
      rw [le_div_iff₀ two_pos, div_add' _ _ _ hc.ne', le_div_iff₀ hc, ← sq_abs (K t)]
      nlinarith only [h]
    · have i3 : IntervalIntegrable (fun t => K t ^ 2 / (m + 1)) volume 0 1 :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      rw [intervalIntegral.integral_div, intervalIntegral.integral_add i3
        intervalIntegrable_const, intervalIntegral.integral_div, hK2,
        intervalIntegral.integral_const]
      rw [sub_zero, one_smul, pow_two, mul_self_div_self]
      ring
  -- the kernel reproduces `Φ(1)` on the polynomial
  have hKAm : ∫ t in (0 : ℝ)..1, K t * Am t = B := by
    have e : ∀ t, K t * Am t = ∑ j ∈ Finset.range (m + 1),
        pairing μ F A ν w L (term j) * (K t * t ^ j) := by
      intro t
      rw [hAmsum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hi : ∀ j ∈ Finset.range (m + 1), IntervalIntegrable
        (fun t => pairing μ F A ν w L (term j) * (K t * t ^ j)) volume 0 1 :=
      fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _
    simp only [e]
    rw [intervalIntegral.integral_finsetSum hi, Finset.sum_eq_single_of_mem 0 (by simp)]
    · rw [intervalIntegral.integral_const_mul, hmom 0 (Nat.zero_le m), ite_eq_left rfl, mul_one]
      have : term 0 = fun _ => 1 := by
        funext y
        simp [hterm]
      rw [this]
      exact pairing_one hF hF2 hm hL
    · intro j hj hj0
      rw [intervalIntegral.integral_const_mul,
        hmom j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)), ite_eq_right hj0, mul_zero]
  have hIA : IntervalIntegrable (fun t => K t * Aa t) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact hK.continuousOn.mul (continuousOn_pairing_exp hF hF2 hw hm)
  have hIm : IntervalIntegrable (fun t => K t * Am t) volume 0 1 := by
    refine Continuous.intervalIntegrable (hK.mul ?_) _ _
    rw [show Am = _ from funext hAmsum]
    fun_prop
  have main : |∫ t in (0 : ℝ)..1, K t * Aa t| ≤ (m + 1) * D := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    refine (sq_integral_kernel_le hF hF2 hw hm hL hK).trans ?_
    rw [hK2, mul_pow, hD, Real.sq_sqrt hV0, mul_comm ((_ : ℝ) ^ 2)]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [hV, mul_comm]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hη0) hB0
  have err : |∫ t in (0 : ℝ)..1, K t * (Aa t - Am t)| ≤ (m + 1) * (3 / 2 * D) := by
    have i1 : IntervalIntegrable (fun t => |K t| * (3 / 2 * D)) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (.of_forall fun t ht => ?_) i1).trans ?_
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (d3 t ⟨ht.1.le, ht.2⟩) (abs_nonneg _)
    · rw [intervalIntegral.integral_mul_const]
      exact mul_le_mul_of_nonneg_right hKabs (by positivity)
  have hBD : B ≤ (m + 1) * (5 / 2 * D) := by
    have e : ∫ t in (0 : ℝ)..1, K t * (Aa t - Am t) =
        (∫ t in (0 : ℝ)..1, K t * Aa t) - B := by
      simp only [mul_sub]
      rw [intervalIntegral.integral_sub hIA hIm, hKAm]
    have h1 := (abs_le.1 main).2
    have h2 := (abs_le.1 (e ▸ err)).1
    linarith
  have hsq : B ^ 2 ≤ ((m : ℝ) + 1) ^ 2 * (25 / 4) * V := by
    have := pow_le_pow_left₀ hB0 hBD 2
    rw [mul_pow, mul_pow, hD, Real.sq_sqrt hV0] at this
    refine this.trans_eq ?_
    ring
  have hfin : B ≤ ((m : ℝ) + 1) ^ 2 * (25 / 4) * (T + η) := by
    rcases hB0.eq_or_lt with h | h
    · rw [← h]
      have := add_nonneg hT0 hη0
      positivity
    · refine le_of_mul_le_mul_left ?_ h
      rw [← pow_two]
      refine hsq.trans_eq ?_
      rw [hV]
      ring
  refine hfin.trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg hT0 hη0))
  have := sq_nonneg ((m : ℝ) + 1)
  linarith

end HDHC.AdaptiveProjection
