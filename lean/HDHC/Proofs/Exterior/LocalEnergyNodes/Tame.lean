module

public import HDHC.Statements.Exterior.PlatePrice
public import HDHC.Proofs.Exterior.LocalEnergyNodes.Density
import HDHC.Proofs.CellFour.NodeCubes
import HDHC.Proofs.Compact.RandomIntegral
import HDHC.Proofs.Exterior.LocalEnergy
import HDHC.Proofs.Exterior.MaxWeightMoments
import HDHC.Proofs.Exterior.SlabBoxes
import HDHC.Proofs.Walk.AdjointObservation.Glue
import HDHC.Proofs.Walk.WalkProjection.Loss

/-!
# The sum of the densities for networks with nodes is tame

The entropy densities of the two stopped problems, summed over the cells of `𝖡₁(y)`, are at most
the logarithm of the number of labels times the price of the plate and the killing mass. The number
of labels is at most a power of `U`, so the logarithm costs a loss only. The bound of the energy
behind the collar, summed over the cells of `𝖡₁(y)`, is a power of the largest weight.

The end of the proof of E39 for `U < R`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.ExtF.LocalEnergyNodes

open CellA.Elimination HDHC.ExtF.CollarDecay
open scoped Classical

/-! ## The number of labels -/

/-- The nodes of depth at most `k` of a larger system are nodes of the system of depth `k`. -/
theorem card_depth_le (d b N k : ℕ) :
    (Finset.univ.filter fun i : InnerNode d b N => i.depth ≤ k).card ≤
      Fintype.card (InnerNode d b k) := by
  rw [← Fintype.card_subtype]
  refine Fintype.card_le_of_injective
    (fun i : {i : InnerNode d b N // i.depth ≤ k} =>
      (⟨⟨i.1.gen, i.2⟩, i.1.idx⟩ : InnerNode d b k)) ?_
  rintro ⟨⟨g, m⟩, h⟩ ⟨⟨g', m'⟩, h'⟩ hpq
  obtain ⟨hg, hm⟩ := InnerNode.mk.inj hpq
  obtain rfl : g = g' := Fin.ext (Fin.mk.inj hg)
  obtain rfl : m = m' := eq_of_heq hm
  rfl

theorem card_nodesOf_le {b N k : ℕ} {B : Finset (Fin 4 → ℤ)}
    {Q : (Fin 4 → ℤ) → InnerNode 4 b N → Prop} (hQ : ∀ z i, Q z i → i.depth ≤ k) :
    (nodesOf B Q).card ≤ B.card * Fintype.card (InnerNode 4 b k) := by
  have h : nodesOf B Q ⊆ (Finset.univ : Finset B) ×ˢ
      (Finset.univ.filter fun i : InnerNode 4 b N => i.depth ≤ k) := fun s hs =>
    Finset.mem_product.2 ⟨Finset.mem_univ _,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hQ _ _ (mem_nodesOf.1 hs)⟩⟩
  refine (Finset.card_le_card h).trans ?_
  rw [Finset.card_product, Finset.card_univ, Fintype.card_coe]
  exact Nat.mul_le_mul_left _ (card_depth_le 4 b N k)

/-- The logarithm of the number of labels is at most `U^δ`, up to a constant. -/
theorem exists_log_labels_le (b : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ δ U k : ℝ, 0 < δ → 1 ≤ U → 0 ≤ k →
    k ≤ U ^ 4 * Fintype.card (InnerNode 4 b (nodeDepth (√U))) →
    Real.log (k + 3) ≤ c * (1 + 1 / δ) * U ^ δ := by
  obtain ⟨c₀, h₀⟩ := (NodeCubes.proof 4 b).2.2
  refine ⟨|c₀| + 4, by positivity, fun δ U k hδ hU hk hkU => ?_⟩
  have hU0 : 0 < U := one_pos.trans_le hU
  have hs : 1 ≤ √U := Real.one_le_sqrt.2 hU
  have hsU : √U ≤ U := Real.sqrt_le_iff.2 ⟨hU0.le, by nlinarith only [hU]⟩
  have ha := abs_nonneg c₀
  have h1 : (Fintype.card (InnerNode 4 b (nodeDepth (√U))) : ℝ) ≤ |c₀| * U ^ |c₀| := by
    refine (h₀ _ hs).trans (mul_le_mul (le_abs_self _) ?_ (by positivity) ha)
    exact (Real.rpow_le_rpow_of_exponent_le hs (le_abs_self _)).trans
      (Real.rpow_le_rpow (by positivity) hsU ha)
  have h2 : k + 3 ≤ (|c₀| + 3) * U ^ (4 + |c₀|) := by
    have h3 : (1 : ℝ) ≤ U ^ (4 + |c₀|) := Real.one_le_rpow hU (by positivity)
    have h4 : U ^ (4 + |c₀|) = U ^ 4 * U ^ |c₀| := by
      rw [Real.rpow_add hU0]
      norm_cast
    have h5 := hkU.trans (mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ U ^ 4))
    have h6 : U ^ 4 * (|c₀| * U ^ |c₀|) = |c₀| * U ^ (4 + |c₀|) := by rw [h4]; ring
    linarith only [h3, h5, h6]
  have h7 : Real.log U ≤ U ^ δ / δ := Real.log_le_rpow_div hU0.le hδ
  have h8 : 1 ≤ U ^ δ := Real.one_le_rpow hU hδ.le
  have h9 : Real.log (|c₀| + 3) ≤ |c₀| + 4 := by
    have := Real.log_le_sub_one_of_pos (x := |c₀| + 3) (by positivity)
    linarith only [this]
  calc Real.log (k + 3) ≤ Real.log ((|c₀| + 3) * U ^ (4 + |c₀|)) :=
        Real.log_le_log (by positivity) h2
    _ = Real.log (|c₀| + 3) + (4 + |c₀|) * Real.log U := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hU0]
    _ ≤ (|c₀| + 4) * U ^ δ + (4 + |c₀|) * (U ^ δ / δ) :=
        add_le_add (h9.trans (le_mul_of_one_le_right (by positivity) h8))
          (mul_le_mul_of_nonneg_left h7 (by positivity))
    _ = _ := by ring

/-! ## Loss profiles -/

/-- The sum of two tame variables is tame. -/
theorem profile_add {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {prof₁ prof₂ : ℝ → ℝ → ℝ}
    {K U : ℝ} {Z₁ Z₂ : Ω → ℝ≥0∞} {Y : ℝ≥0∞} (hK : 1 ≤ K) (hU : 1 ≤ U) (hZ₁ : AEMeasurable Z₁ Q)
    (hZ₂ : AEMeasurable Z₂ Q) (h₁ : HasLossProfile prof₁ K U Z₁ Y Q)
    (h₂ : HasLossProfile prof₂ K U Z₂ Y Q) :
    HasLossProfile (fun r δ => |prof₁ r δ| + |prof₂ r δ| + 1) K U (fun x => Z₁ x + Z₂ x) Y Q := by
  intro r δ hr hδ
  have h2K : 1 ≤ 2 * K := by linarith only [hK]
  have h2K0 : 0 < 2 * K := one_pos.trans_le h2K
  refine (lqNorm_add_le hr hZ₁ hZ₂).trans ((add_le_add (h₁ r δ hr hδ) (h₂ r δ hr hδ)).trans ?_)
  rw [← add_mul]
  refine mul_le_mul_left ?_ _
  set a := |prof₁ r δ| with ha
  set b := |prof₂ r δ| with hb
  have ha0 : 0 ≤ a := abs_nonneg _
  have hb0 : 0 ≤ b := abs_nonneg _
  have hU0 : 0 ≤ U ^ δ := Real.rpow_nonneg (zero_le_one.trans hU) _
  have h1 : (2 * K) ^ prof₁ r δ ≤ (2 * K) ^ (a + b) :=
    Real.rpow_le_rpow_of_exponent_le h2K ((le_abs_self _).trans (le_add_of_nonneg_right hb0))
  have h2 : (2 * K) ^ prof₂ r δ ≤ (2 * K) ^ (a + b) :=
    Real.rpow_le_rpow_of_exponent_le h2K ((le_abs_self _).trans (le_add_of_nonneg_left ha0))
  have h3 : 2 * (2 * K) ^ (a + b) ≤ (2 * K) ^ (a + b + 1) := by
    rw [Real.rpow_add h2K0 (a + b) 1, Real.rpow_one, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [hK]) (Real.rpow_nonneg h2K0.le _)
  unfold lossFactor
  rw [← ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg h2K0.le _) hU0)
    (mul_nonneg (Real.rpow_nonneg h2K0.le _) hU0), ← add_mul]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (by linarith only [h1, h2, h3]) hU0)

/-- The norm of a power. -/
theorem lqNorm_rpow {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} (Z : Ω → ℝ≥0∞) {a r : ℝ}
    (ha : 0 < a) : lqNorm r (fun x => Z x ^ a) Q = lqNorm (a * r) Z Q ^ a := by
  simp only [lqNorm, ← ENNReal.rpow_mul]
  congr 1
  rw [one_div, one_div, mul_inv, mul_comm a⁻¹, mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]

/-- A power of the maximum of the weights over polynomially many cells costs a loss only. -/
theorem exists_profile_maxOver_rpow (s : WalkConst) {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ prof : ℝ → ℝ → ℝ, ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S]
      (E : WalkEnv 4 n S) (K U : ℝ), 1 ≤ K → 1 ≤ U → E.IsEnvironment s K U →
      ∀ A : Finset (Fin 4 → ℤ), (A.card : ℝ) ≤ (2 * K * U) ^ b →
      HasLossProfile prof K U (fun x => (maxOver E A x + 1) ^ a) 1 E.law := by
  have ha0 : 0 < a := one_pos.trans_le ha
  have key : ∀ r δ : ℝ, 1 ≤ r → 0 < δ → ∃ c : ℝ,
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S]
      (E : WalkEnv 4 n S) (K U : ℝ), 1 ≤ K → 1 ≤ U → E.IsEnvironment s K U →
      ∀ A : Finset (Fin 4 → ℤ), (A.card : ℝ) ≤ (2 * K * U) ^ b →
      lqNorm r (fun x => (maxOver E A x + 1) ^ a) E.law ≤ lossFactor K U c δ * 1 := by
    intro r δ hr hδ
    have har : 1 ≤ a * r := one_le_mul_of_one_le_of_one_le ha hr
    obtain ⟨c, q', h⟩ := LossMoments.proof 4 s 1 b 2 (a * r) (δ / a) (by norm_num) le_rfl hb
      (by norm_num) har (div_pos hδ ha0)
    refine ⟨(|c| + 1) * a, ?_⟩
    intro n S _ _ E K U hK hU hE A hA
    have hprob := hE.isProbabilityMeasure
    have h2K0 : 0 ≤ 2 * K := by linarith only [hK]
    have hU0 : 0 ≤ U := zero_le_one.trans hU
    have hYm : Measurable (maxOver E A) := X10.measurable_sup_weight_rpow A hE.measurable_weight
    have h1 : lqNorm (a * r) (fun x => maxOver E A x + 1) E.law ≤
        lossFactor K U (|c| + 1) (δ / a) := by
      refine (lqNorm_add_le har hYm.aemeasurable aemeasurable_const).trans ?_
      rw [lqNorm_const (one_pos.trans_le har)]
      exact (add_le_add_left (((h n S E K U hK hU hE U A hU hA).1).trans
        (W8.lossFactor_mono hK hU (le_abs_self c) le_rfl)) _).trans
        (W8.lossFactor_add_one_le hK hU _ _ (abs_nonneg c) (div_pos hδ ha0).le)
    rw [lqNorm_rpow _ ha0, mul_one]
    refine (ENNReal.rpow_le_rpow h1 ha0.le).trans (le_of_eq ?_)
    unfold lossFactor
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) ha0.le,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul h2K0, ← Real.rpow_mul hU0,
      div_mul_cancel₀ _ ha0.ne']
  choose! prof hprof using key
  exact ⟨prof, fun n S _ _ E K U hK hU hE A hA r δ hr hδ =>
    hprof r δ hr hδ n S E K U hK hU hE A hA⟩

/-! ## The plate -/

section Setting

variable {n b N : ℕ} {S : Type} [MeasurableSpace S] {q : ThinConst} {D : ThinData n S}
  {T : S → RefinedMap 4 n b N}

/-- The networks with nodes of a good sample. -/
theorem nets_facts {l : ℝ} {M : S → ℝ} (hU : 0 < D.F.U) (hl : l = √D.F.U) {x : Sample 4 S}
    (h : ∀ z, IsNodeNetwork l (M (x z)) (T (x z)) (D.F.net (x z))) (z : Fin 4 → ℤ) :
    IsNetwork (nets D T x z) ∧ elim (nets D T x z) = D.env.field x z := by
  refine ⟨isNetwork_cellNet (h z) D.side hU.le, ?_⟩
  have e : D.env.field x z = cellMapOf D.side ((√D.F.U)⁻¹ • D.F.net (x z)) := by
    unfold ThinData.env cellMapOf
    cases D.side <;> rfl
  rw [e]
  exact elim_cellNet (h z) D.side hl hU

/-- An equilibrium function between two boxes for almost every sample, with a measurable price. -/
theorem exists_plate (h : IsThinSetting q D) {B₁ B₂ : Finset (Fin 4 → ℤ)}
    (h12 : contactsOf n (latticeNbhd 1 (B₁ : Set (Fin 4 → ℤ))) ⊆
      innerContacts n (B₂ : Set (Fin 4 → ℤ))) :
    ∃ (𝔥 : Sample 4 S → Contact 4 n → ℝ) (Q : Sample 4 S → ℝ), Measurable Q ∧
      ∀ᵐ x ∂D.V.law, (∀ z, IsNetwork (D.env.field x z)) ∧
        (∀ z, IsIrreducible (D.env.field x z)) ∧ (∀ c, 0 < D.m x c) ∧
        IsEquilibrium (D.env.field x) (B₁ : Set (Fin 4 → ℤ)) (B₂ : Set (Fin 4 → ℤ)) (𝔥 x) ∧
        Q x = ∑' z : (B₂ : Set (Fin 4 → ℤ)), cellE (D.env.field x) z.1 (𝔥 x) := by
  obtain ⟨hE, hlaw, hmass⟩ := env_facts h
  have hprob := hE.isProbabilityMeasure
  obtain ⟨G, hG, hGm, hgood⟩ := (hE.isNetworkField.and hE.isSpeedMass).exists_measurable_mem
  rw [hmass] at hgood
  obtain ⟨x₀, hx₀⟩ := (Filter.Eventually.exists hG : ∃ x, x ∈ G)
  set A : Sample 4 S → (Fin 4 → ℤ) → CellMap 4 n := fun x =>
    if x ∈ G then D.env.field x else D.env.field x₀ with hAdef
  have hAG : ∀ x ∈ G, A x = D.env.field x := fun x hx => ite_eq_left hx
  have hreg : ∀ x z, IsNetwork (A x z) ∧ IsIrreducible (A x z) := by
    intro x z
    by_cases hx : x ∈ G
    · rw [hAG x hx]
      exact ⟨((hgood x hx).1.regular z).isNetwork, ((hgood x hx).1.regular z).isIrreducible⟩
    · simp only [hAdef, ite_eq_right hx]
      exact ⟨((hgood x₀ hx₀).1.regular z).isNetwork, ((hgood x₀ hx₀).1.regular z).isIrreducible⟩
  have hAnet := fun x z => (hreg x z).1
  have hAirr := fun x z => (hreg x z).2
  have hAm : ∀ z a b, Measurable fun x => A x z a b := by
    intro z a b
    have e : (fun x => A x z a b) =
        fun x => if x ∈ G then D.env.field x z a b else D.env.field x₀ z a b := by
      funext x
      simp only [hAdef]
      split_ifs <;> rfl
    rw [e]
    exact Measurable.ite hGm (measurable_field h z a b) measurable_const
  obtain ⟨𝔥, h𝔥m, h𝔥, -⟩ := exists_isEquilibrium (by norm_num) hAnet hAirr hAm
    B₂.finite_toSet h12
  refine ⟨𝔥, fun x => ∑' c, outerCharge (A x) (𝔥 x) c,
    measurable_tsum_outerCharge (by norm_num) hAnet hAirr hAm h𝔥m h12 h𝔥, ?_⟩
  rw [← hlaw]
  filter_upwards [hG] with x hx
  have h2 := (IsEquilibrium.hasSum_outerCharge (by norm_num) (hAnet x) (hAirr x)
    B₂.finite_toSet h12 (h𝔥 x)).tsum_eq
  rw [← hAG x hx]
  exact ⟨hAnet x, hAirr x, fun c =>
    (AdjointObservation.contactArea_pos 4 n).trans_le ((hgood x hx).2.area_le c), h𝔥 x, h2⟩

/-- The sum of the entropy densities of both problems over the cells of the inner box. -/
theorem sum_cellDens_le {B B₁ B₂ : Finset (Fin 4 → ℤ)} {L : (Fin 4 → ℤ) → RefinedMap 4 n b N}
    {A : (Fin 4 → ℤ) → CellMap 4 n} {m κ 𝔥 : Contact 4 n → ℝ} {μ : ℝ}
    {K : Finset (B × InnerNode 4 b N)} (hL : ∀ z, IsNetwork (L z) ∧ elim (L z) = A z)
    (hA : ∀ z, IsNetwork (A z)) (hi : ∀ z, IsIrreducible (A z)) (hm : ∀ x, 0 < m x) (hμ : 0 < μ)
    (hκ : ∀ x, |κ x| ≤ 1) (h2 : B₂ ⊆ B)
    (hbox : contactsOf n (B₂ : Set (Fin 4 → ℤ)) ⊆ innerContacts n (B : Set (Fin 4 → ℤ)))
    (h12 : contactsOf n (latticeNbhd 1 (B₁ : Set (Fin 4 → ℤ))) ⊆
      innerContacts n (B₂ : Set (Fin 4 → ℤ)))
    (heq : IsEquilibrium A (B₁ : Set (Fin 4 → ℤ)) B₂ 𝔥) (hK : ∀ s ∈ K, s.1.1 ∉ B₂) :
    ∑ z ∈ B₁, cellDens B L m μ K κ z ≤
      32 * (Real.log (K.card + 3) * ((∑' z : (B₂ : Set (Fin 4 → ℤ)), cellE A z.1 𝔥) +
        μ * ∑ z ∈ B₂, ∑ a, m (glue z a))) := by
  have h₁ := sum_cellSum_entropy_le (K := K) (k₀ := fun j => if j then 1 else 0) (by norm_num)
    (fun z => (hL z).1) hA hi (fun z => (hL z).2) hm hμ (isProbVector_killOne (B := B))
    (fun _ _ => rfl) h2 hbox h12 heq hK
  have h₂ := sum_cellSum_entropy_le (K := K) (k₀ := fun _ => 1 / 2) (by norm_num)
    (fun z => (hL z).1) hA hi (fun z => (hL z).2) hm hμ (isProbVector_killTwo (B := B) hκ)
    (fun p hp => by
      rcases p with x | s
      · exact absurd hp not_false
      · funext j
        cases j <;> simp [killTwo, mean]) h2 hbox h12 heq hK
  simp only [cellDens, ← Finset.mul_sum, Finset.sum_add_distrib]
  linarith only [h₁, h₂]

end Setting

/-! ## The sum of the densities -/

/-- The numerical end: the logarithm and the power of the weight go into a product. -/
theorem sum_le_far_product {Q M Z g u c₁ c₂ L : ℝ} (hQ : 0 ≤ Q) (hM : 0 ≤ M) (hZ : 0 ≤ Z)
    (hg : 1 ≤ g) (hu : 1 ≤ u) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hL : L ≤ c₁ * u) :
    32 * (L * (Q + M)) + c₂ * Z ≤ (32 * c₁ + c₂) * u * ((Q + (M + Z) + 1) * g) := by
  have hu0 : 0 ≤ u := zero_le_one.trans hu
  have hQM : 0 ≤ Q + M := add_nonneg hQ hM
  have h1 : L * (Q + M) ≤ c₁ * u * (Q + M) := mul_le_mul_of_nonneg_right hL hQM
  have h2 : c₂ * Z ≤ c₂ * u * Z :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc₂ hu) hZ
  have h3 : 0 ≤ c₁ * u * (Z + 1) := by positivity
  have h4 : 0 ≤ c₂ * u * (Q + M + 1) := by positivity
  have h5 : (32 * c₁ + c₂) * u * (Q + (M + Z) + 1) ≤
      (32 * c₁ + c₂) * u * ((Q + (M + Z) + 1) * g) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hg) (by positivity)
  linarith only [h1, h2, h3, h4, h5]

/-- The sum of the densities over `𝖡₁(y)` is `r U^{6κ}`-tame. -/
theorem exists_profile_density (hpp : PlatePrice.Stmt) (q : ThinConst) (hq : q.IsValid)
    (C : ℝ) (hC : 0 ≤ C) : ∃ (prof : ℝ → ℝ → ℝ) (C' : ℝ), 0 ≤ C' ∧
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (D : ThinData n S),
        IsThinSetting q D → (2 * D.K) ^ C' ≤ D.F.U →
        ∀ (N : ℕ) (T : S → RefinedMap 4 n q.b N), (∀ i j, Measurable fun s => T s i j) →
        (∀ᵐ x ∂D.V.law, ∀ z,
          IsNodeNetwork (√D.F.U) (q.c₄ * D.V.weight (x z) ^ q.c₄) (T (x z)) (D.F.net (x z))) →
        ∀ y : Vec 4, HasLossProfile prof D.K D.F.U (fun x => ∑' z : D.box 1 y, density C D T y x z)
          (ENNReal.ofReal (D.F.U ^ (9 / 20 + 6 * Exterior.kap))) D.V.law := by
  obtain ⟨prof₀, hprof₀⟩ := hpp q hq
  obtain ⟨c, hc, hlog⟩ := exists_log_labels_le q.b
  set a := max C 1 with ha
  have ha1 : 1 ≤ a := le_max_right _ _
  have ha0 : 0 < a := one_pos.trans_le ha1
  obtain ⟨prof₁, hprof₁⟩ := exists_profile_maxOver_rpow q.s ha1 (b := 4) (by norm_num)
  have hκ : (0 : ℝ) ≤ Exterior.kap := by norm_num [Exterior.kap]
  set c₂ := 20000 * C with hc₂
  have hc₂0 : 0 ≤ c₂ := by positivity
  have hc₁ : ∀ δ : ℝ, 0 < δ → 0 ≤ c * (1 + 1 / δ) := fun δ hδ => by positivity
  set prof₂ : ℝ → ℝ → ℝ := fun r δ => |prof₀ r δ| + |prof₁ r δ| + 1 with hprof₂
  obtain ⟨prof, hprof⟩ := exists_profile_of_product q.s prof₂
    (fun δ => 32 * (c * (1 + 1 / δ)) + c₂)
    (fun δ hδ => add_nonneg (mul_nonneg (by norm_num) (hc₁ δ hδ)) hc₂0) (b := 4)
    (e := 9 / 20 + 6 * Exterior.kap) (by norm_num) (by linarith only [hκ])
  refine ⟨prof, 2 * 58 ^ 4 * (20 / 9), by positivity, ?_⟩
  intro n S _ _ D h hlarge N T _ hT y
  have hK := h.one_lt
  have hU := h.level.massLevel.level.one_le
  have hU0 : 0 < D.F.U := one_pos.trans_le hU
  have hfinbox := ThinData.finite_box D h.orthonormal
  have hR := le_rpow_of_large (R := 58 ^ 4) (by norm_num) hK hlarge
  obtain ⟨-, -, -, c12, n6, -, ht1, -⟩ :=
    room_of_large h (ρ := 0) (R := 58 ^ 4) (by norm_num) hR y
  have hμ : 0 < D.t⁻¹ := inv_pos.2 (one_pos.trans_le ht1)
  obtain ⟨hE, hlaw, hmass⟩ := env_facts h
  have hprob := hE.isProbabilityMeasure
  obtain ⟨B₁, hB₁⟩ := (hfinbox 1 y).exists_finset_coe
  obtain ⟨B₂, hB₂⟩ := (hfinbox 2 y).exists_finset_coe
  have hB₆ := coe_boxSix h y
  set B₆ := boxSix D y with hB₆'
  have h12 : contactsOf n (latticeNbhd 1 (B₁ : Set (Fin 4 → ℤ))) ⊆
      innerContacts n (B₂ : Set (Fin 4 → ℤ)) := by rw [hB₁, hB₂]; exact c12
  have h26 : B₂ ⊆ B₆ := by
    rw [← Finset.coe_subset, hB₂, hB₆]
    exact ThinData.box_mono D hU0.le (by norm_num) y
  have hbox : contactsOf n (B₂ : Set (Fin 4 → ℤ)) ⊆ innerContacts n (B₆ : Set (Fin 4 → ℤ)) := by
    rw [hB₂, hB₆]
    rintro - ⟨w, hw, i, rfl⟩
    exact ThinData.contactsOf_subset_innerContacts D h.orthonormal hU (j := 2) (ρ := 0)
      (by push_cast; linarith only [hR]) y ⟨w, ⟨w, hw, fun i => by simp⟩, i, rfl⟩
  have hcard : (B₆.card : ℝ) ≤ D.F.U ^ 4 := by
    rwa [← hB₆, Set.ncard_coe_finset] at n6
  have hcard' : (B₆.card : ℝ) ≤ (2 * D.K * D.F.U) ^ (4 : ℝ) := by
    refine hcard.trans ?_
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow hU0.le ?_ (by norm_num)
    exact le_mul_of_one_le_left hU0.le (by linarith only [hK])
  -- the prices of the plate, the mass and the weights
  obtain ⟨𝔥, Q, hQm, hgood⟩ := exists_plate h h12
  set P : Sample 4 S → ℝ≥0∞ := fun x => ENNReal.ofReal D.t⁻¹ *
    ∑' z : D.box 8 y, ∑ i, ENNReal.ofReal (D.m x (glue z.1 i)) with hP
  have hPm : Measurable P := Measurable.const_mul (Measurable.tsum fun z =>
    Finset.measurable_sum _ fun i _ => (measurable_mass h _).ennreal_ofReal) _
  have hWm : Measurable fun x => (maxOver D.env B₆ x + 1) ^ a :=
    ((X10.measurable_sup_weight_rpow B₆ hE.measurable_weight).add_const 1).pow_const a
  have hUe : 1 ≤ D.F.U ^ (9 / 20 + 6 * Exterior.kap) :=
    Real.one_le_rpow hU (by linarith only [hκ])
  have hle : ∀ r δ, prof₀ r δ ≤ prof₂ r δ := fun r δ => by
    have := le_abs_self (prof₀ r δ)
    have := abs_nonneg (prof₁ r δ)
    simp only [hprof₂]
    linarith
  have hY₁ : HasLossProfile prof₂ D.K D.F.U (fun x => ENNReal.ofReal (Q x))
      (ENNReal.ofReal (D.F.U ^ (9 / 20 + 6 * Exterior.kap))) D.V.law := by
    refine HasLossProfile.mono hK hU0.le (fun r δ hr hδ => ?_) hle
    refine le_trans (le_of_eq ?_) ((hprof₀ n S D h y).1 𝔥 ?_ r δ hr hδ)
    · refine congrArg (fun v => v ^ (1 / r)) (lintegral_congr_ae ?_)
      filter_upwards [hgood] with x hx
      obtain ⟨hA, -, -, heq, hQx⟩ := hx
      simp only [IsEquilibrium.energySum_eq hA B₂.finite_toSet heq, hQx]
    · filter_upwards [hgood] with x hx
      rw [← hB₁, ← hB₂]
      exact hx.2.2.2.1
  have hY₂ : HasLossProfile prof₂ D.K D.F.U (fun x => P x + (maxOver D.env B₆ x + 1) ^ a)
      (ENNReal.ofReal (D.F.U ^ (9 / 20 + 6 * Exterior.kap))) D.V.law := by
    refine profile_add hK.le hU hPm.aemeasurable hWm.aemeasurable (fun r δ hr hδ => ?_)
      fun r δ hr hδ => ?_
    · refine ((hprof₀ n S D h y).2 r δ hr hδ).trans (mul_le_mul_right ?_ _)
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_exponent_le hU (by linarith only [hκ]))
    · rw [← hlaw]
      refine (hprof₁ n S D.env D.K D.F.U hK.le hU hE B₆ hcard' r δ hr hδ).trans
        (mul_le_mul_right ?_ _)
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hUe
  rw [← hlaw] at hY₁ hY₂ hgood hT ⊢
  refine hprof n S D.env D.K D.F.U hK.le hU hE B₆ hcard' _ _ _ hQm.ennreal_ofReal
    (hPm.add hWm) hY₁ hY₂ ?_
  intro δ hδ hδ1
  filter_upwards [hgood, hT] with x hx hTx
  obtain ⟨hA, hi, hm, heq, hQx⟩ := hx
  have hL := nets_facts (M := fun s => q.c₄ * D.V.weight s ^ q.c₄) hU0 rfl hTx
  obtain ⟨hfin, hh1, -⟩ := maxOver_facts D.env B₆ x
  set hh := (maxOver D.env B₆ x + 1).toReal with hhdef
  have hh0 : 0 < hh := one_pos.trans_le hh1
  have hκ1 : ∀ i, |exitMean D y i| ≤ 1 := fun i => abs_clip_one_le _
  set M := D.t⁻¹ * ∑ z ∈ B₂, ∑ i, D.m x (glue z i) with hM
  have hM0 : 0 ≤ M := mul_nonneg hμ.le (Finset.sum_nonneg fun z _ => Finset.sum_nonneg
    fun i _ => (hm _).le)
  have hQ0 : 0 ≤ Q x := by
    rw [hQx]
    exact tsum_nonneg fun z => (hA z.1).energy_nonneg _
  have hZ0 : 0 ≤ hh ^ a := Real.rpow_nonneg hh0.le _
  -- the entropy densities
  set Kc := nodesOf (b := q.b) (N := N) B₆ (InCollar D y) with hKc
  have hmain := sum_cellDens_le (K := Kc) (κ := exitMean D y) hL hA hi hm hμ hκ1 h26 hbox h12 heq
    fun s hs hs2 => (mem_nodesOf.1 hs).2.1 (ThinData.box_mono D hU0.le (j := 2)
      (j' := 3) (by norm_num) y (by rw [← hB₂]; exact hs2))
  rw [← hQx, ← hM] at hmain
  have hlab : Real.log (Kc.card + 3) ≤ c * (1 + 1 / δ) * D.F.U ^ δ := by
    refine hlog δ D.F.U _ hδ hU (Nat.cast_nonneg _) ?_
    have h1 : (Kc.card : ℝ) ≤ B₆.card * Fintype.card (InnerNode 4 q.b (nodeDepth (√D.F.U))) := by
      exact_mod_cast card_nodesOf_le (B := B₆) (Q := InCollar D y) fun z i hz => hz.2.2
    exact h1.trans (mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg _))
  -- the bound behind the collar
  have hfar0 : 0 ≤ farBound C D y x := by
    unfold farBound
    exact mul_nonneg two_pos.le (mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hh0.le _))
      (Real.rpow_nonneg hU0.le _))
  have hfar : B₁.card * farBound C D y x ≤ c₂ * hh ^ a := by
    have h1 := ThinData.ncard_box_le D h.orthonormal hU (j := 1) zero_le_one y
    rw [← hB₁, Set.ncard_coe_finset] at h1
    have h2 : hh ^ C ≤ hh ^ a := Real.rpow_le_rpow_of_exponent_le hh1 (le_max_left _ _)
    have h3 : D.F.U ^ (9 / 4 : ℝ) * D.F.U ^ (-(27 / 4) : ℝ) ≤ 1 := by
      rw [← Real.rpow_add hU0]
      exact Real.rpow_le_one_of_one_le_of_nonpos hU (by norm_num)
    calc B₁.card * farBound C D y x
        ≤ ((8 * 1 + 2) ^ 4 * D.F.U ^ (9 / 4 : ℝ)) * farBound C D y x :=
          mul_le_mul_of_nonneg_right h1 hfar0
      _ = c₂ * hh ^ C * (D.F.U ^ (9 / 4 : ℝ) * D.F.U ^ (-(27 / 4) : ℝ)) := by
          rw [farBound, ← hB₆', ← hhdef, hc₂]
          ring
      _ ≤ c₂ * hh ^ C * 1 := mul_le_mul_of_nonneg_left h3
          (mul_nonneg hc₂0 (Real.rpow_nonneg hh0.le _))
      _ ≤ c₂ * hh ^ a := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left h2 hc₂0
  -- the sum
  have hdens0 : ∀ z, 0 ≤ mainDens D T y x z := fun z =>
    cellDens_nonneg (fun w => (hL w).1) hm hμ hκ1 z
  have hX : ∑' z : D.box 1 y, density C D T y x z =
      ENNReal.ofReal (∑ z ∈ B₁, mainDens D T y x z + B₁.card * farBound C D y x) := by
    rw [ENNReal.ofReal_add (Finset.sum_nonneg fun z _ => hdens0 z)
      (mul_nonneg (Nat.cast_nonneg _) hfar0), ENNReal.ofReal_sum_of_nonneg fun z _ => hdens0 z,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← nsmul_eq_mul,
      ← Finset.sum_const, ← Finset.sum_add_distrib, ← hB₁,
      Finset.tsum_subtype' B₁ fun z => density C D T y x z]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [density, Set.indicator_of_mem (by rw [← hB₁]; exact hz)]
  have hMP : ENNReal.ofReal M ≤ P x := by
    rw [hM, ENNReal.ofReal_mul hμ.le]
    refine mul_le_mul_right ?_ _
    rw [ENNReal.ofReal_sum_of_nonneg fun z _ => Finset.sum_nonneg fun i _ => (hm _).le]
    simp only [ENNReal.ofReal_sum_of_nonneg fun i _ => (hm _).le]
    rw [← Finset.tsum_subtype' B₂ fun z => ∑ i, ENNReal.ofReal (D.m x (glue z i)), hB₂]
    have h28 : D.box 2 y ⊆ D.box 8 y := ThinData.box_mono D hU0.le (by norm_num) y
    exact ENNReal.tsum_mono_subtype (fun z => ∑ i, ENNReal.ofReal (D.m x (glue z i))) h28
  have hW : (maxOver D.env B₆ x + 1) ^ a = ENNReal.ofReal (hh ^ a) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg hh0.le ha0.le, hhdef, ENNReal.ofReal_toReal hfin]
  have hc' : 0 ≤ (32 * (c * (1 + 1 / δ)) + c₂) * D.F.U ^ δ :=
    mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (hc₁ δ hδ)) hc₂0)
      (Real.rpow_nonneg hU0.le _)
  have hprod : ENNReal.ofReal ((Q x + (M + hh ^ a) + 1) * hh) =
      (ENNReal.ofReal (Q x) + (ENNReal.ofReal M + (maxOver D.env B₆ x + 1) ^ a) + 1) *
        (maxOver D.env B₆ x + ENNReal.ofReal 1) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) zero_le_one,
      ENNReal.ofReal_add hQ0 (by positivity), ENNReal.ofReal_add hM0 hZ0, hW, ENNReal.ofReal_one,
      ← ENNReal.ofReal_toReal hfin]
  rw [hX]
  refine (ENNReal.ofReal_le_ofReal ((add_le_add hmain hfar).trans
    (sum_le_far_product hQ0 hM0 hZ0 hh1 (Real.one_le_rpow hU hδ.le) (hc₁ δ hδ) hc₂0
      hlab))).trans ?_
  rw [ENNReal.ofReal_mul hc', hprod]
  exact mul_le_mul_right (mul_le_mul_left (add_le_add (add_le_add le_rfl
    (add_le_add hMP le_rfl)) le_rfl) _) _

end HDHC.ExtF.LocalEnergyNodes
