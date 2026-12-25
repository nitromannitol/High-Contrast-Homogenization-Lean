module

public import HDHC.Statements.Exterior.PlatePrice
public import HDHC.Statements.Exterior.ExitNorm
public import HDHC.Proofs.Exterior.LocalEnergyRobin.BoxEntropy
public import HDHC.Proofs.Exterior.LocalEnergyRobin.Moments
import HDHC.Proofs.Exterior.RobinTransfer
import HDHC.Proofs.Exterior.SlabBoxes
import HDHC.Proofs.Exterior.MaxWeightMoments
import HDHC.Proofs.Walk.AdjointObservation.Glue
import HDHC.Proofs.Walk.ConstantMono
import HDHC.Proofs.Three.TripVolume.Cells

/-!
# The sum of the entropy densities is tame

The sum of the densities of the two exit problems in `𝖡₆(y)` over the cells of `𝖡₁(y)` is at most
the price of the plate between `𝖡₁(y)` and `𝖡₂(y)` times the logarithm of the exit norm, plus the
killing mass. `PlatePrice` and `ExitNorm` bound the factors. The equilibrium function is chosen
measurable, for a field that is changed on a null set.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal NNReal

namespace HDHC.ExtF

/-! ## One network -/

section Network

variable {d n : ℕ} {A : (Fin d → ℤ) → CellMap d n} {m : Contact d n → ℝ} {μ : ℝ}
  {B : Finset (Fin d → ℤ)}

/-- Four times the sum of the entropy densities of the two exit problems at the terminals of a
cell. -/
noncomputable def pairEntropy (A : (Fin d → ℤ) → CellMap d n) (m : Contact d n → ℝ) (μ : ℝ)
    (B : Finset (Fin d → ℤ)) (κ : Contact d n → ℝ) (z : Fin d → ℤ) : ℝ :=
  4 * ∑ a, (boxEntropy A m μ B killOne (glue z a) + boxEntropy A m μ B (killMean κ) (glue z a))

/-- The sum over the exits of the norms of the exit probabilities in `L²` of the charge. -/
noncomputable def exitNorm (A : (Fin d → ℤ) → CellMap d n) (𝔥 m : Contact d n → ℝ) (μ : ℝ)
    (B : Finset (Fin d → ℤ)) : ℝ :=
  ∑' i : ↥(contactsOf n (B : Set (Fin d → ℤ)) \ innerContacts n (B : Set (Fin d → ℤ))),
    √(∑' x, outerCharge A 𝔥 x * boxExit A m μ B x i ^ 2)

theorem exitNorm_nonneg (𝔥 : Contact d n → ℝ) : 0 ≤ exitNorm A 𝔥 m μ B :=
  tsum_nonneg fun _ => Real.sqrt_nonneg _

theorem pairEntropy_nonneg (hm : ∀ x, 0 < m x) (hμ : 0 < μ) {κ : Contact d n → ℝ}
    (hκ : ∀ x, |κ x| ≤ 1) (z : Fin d → ℤ) : 0 ≤ pairEntropy A m μ B κ z :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => add_nonneg
    (boxEntropy_nonneg hm hμ killOne_nonneg killOne_sum _)
    (boxEntropy_nonneg hm hμ (killMean_nonneg hκ) (killMean_sum κ) _))

/-- The sum of the densities of both problems over the cells of the inner box. -/
theorem sum_pairEntropy_le (hd : 1 ≤ d) (hA : ∀ z, IsNetwork (A z)) (hi : ∀ z, IsIrreducible (A z))
    (hm : ∀ x, 0 < m x) (hμ : 0 < μ) {κ : Contact d n → ℝ} (hκ : ∀ x, |κ x| ≤ 1)
    {B₁ B₂ : Finset (Fin d → ℤ)} (h2 : B₂ ⊆ B)
    (h12 : contactsOf n (latticeNbhd 1 (B₁ : Set (Fin d → ℤ))) ⊆
      innerContacts n (B₂ : Set (Fin d → ℤ)))
    {𝔥 : Contact d n → ℝ} (h : IsEquilibrium A (B₁ : Set (Fin d → ℤ)) (B₂ : Set (Fin d → ℤ)) 𝔥) :
    ∑ z ∈ B₁, pairEntropy A m μ B κ z ≤
      16 * (1 + (∑' x, outerCharge A 𝔥 x) * Real.log (8 + 4 * exitNorm A 𝔥 m μ B ^ 2) +
        Real.log 4 * (μ * ∑ z ∈ B₂, ∑ a, m (glue z a))) := by
  have h₁ := sum_boxEntropy_le hd hA hi hm hμ (killOne_nonneg (n := n)) killOne_sum h2 h12 h
  have h₂ := sum_boxEntropy_le hd hA hi hm hμ (killMean_nonneg hκ) (killMean_sum κ) h2 h12 h
  simp only [pairEntropy, ← Finset.mul_sum, Finset.sum_add_distrib]
  unfold exitNorm
  linarith only [h₁, h₂]

end Network

/-! ## Measurability -/

section Measurable

variable {Ω : Type} [MeasurableSpace Ω] {d n : ℕ} {A : Ω → (Fin d → ℤ) → CellMap d n}
  {h : Ω → Contact d n → ℝ}

theorem measurable_outerCharge (hA : ∀ ω z, IsNetwork (A ω z))
    (hAm : ∀ z a b, Measurable fun ω => A ω z a b) (hh : ∀ x, Measurable fun ω => h ω x)
    (x : Contact d n) : Measurable fun ω => outerCharge (A ω) (h ω) x := by
  have e : ∀ ω, outerCharge (A ω) (h ω) x = max 0 (-glueSum
      (fun z => (A ω z)ᵀ *ᵥ cellVolt (h ω) z) x) := fun ω => by
    rw [outerCharge, W3.op_globalNet fun z => (hA ω z).transpose]
  have hz : ∀ z a, Measurable fun ω => ((A ω z)ᵀ *ᵥ cellVolt (h ω) z) a := fun z a =>
    Finset.measurable_sum _ fun b _ => (hAm z b a).mul (hh _)
  simp only [e, W3.glueSum_eq]
  exact measurable_const.max ((hz _ _).add (hz _ _)).neg

variable {B₁ B₂ B : Finset (Fin d → ℤ)}

/-- The charge lives on the terminals of the cells of the outer box. -/
theorem tsum_outerCharge_mul (hd : 1 ≤ d) {A : (Fin d → ℤ) → CellMap d n} {𝔥 : Contact d n → ℝ}
    (hA : ∀ z, IsNetwork (A z)) (hi : ∀ z, IsIrreducible (A z))
    (h12 : contactsOf n (latticeNbhd 1 (B₁ : Set (Fin d → ℤ))) ⊆
      innerContacts n (B₂ : Set (Fin d → ℤ)))
    (h : IsEquilibrium A (B₁ : Set (Fin d → ℤ)) (B₂ : Set (Fin d → ℤ)) 𝔥) (f : Contact d n → ℝ) :
    ∑' x, outerCharge A 𝔥 x * f x = ∑ x ∈ boxContacts n B₂, outerCharge A 𝔥 x * f x := by
  refine tsum_eq_sum fun x hx => ?_
  rw [IsEquilibrium.outerCharge_eq_zero hd hA hi B₂.finite_toSet h12 h x fun h' => hx ?_, zero_mul]
  have := h'.1
  rwa [← coe_boxContacts] at this

theorem measurable_tsum_outerCharge (hd : 1 ≤ d) (hA : ∀ ω z, IsNetwork (A ω z))
    (hi : ∀ ω z, IsIrreducible (A ω z)) (hAm : ∀ z a b, Measurable fun ω => A ω z a b)
    (hh : ∀ x, Measurable fun ω => h ω x)
    (h12 : contactsOf n (latticeNbhd 1 (B₁ : Set (Fin d → ℤ))) ⊆
      innerContacts n (B₂ : Set (Fin d → ℤ)))
    (heq : ∀ ω, IsEquilibrium (A ω) (B₁ : Set (Fin d → ℤ)) (B₂ : Set (Fin d → ℤ)) (h ω)) :
    Measurable fun ω => ∑' x, outerCharge (A ω) (h ω) x := by
  have e : ∀ ω, ∑' x, outerCharge (A ω) (h ω) x =
      ∑ x ∈ boxContacts n B₂, outerCharge (A ω) (h ω) x := fun ω => by
    simpa using tsum_outerCharge_mul hd (hA ω) (hi ω) h12 (heq ω) fun _ => 1
  simp only [e]
  exact Finset.measurable_sum _ fun x _ => measurable_outerCharge hA hAm hh x

theorem measurable_exitNorm (hd : 1 ≤ d) (hA : ∀ ω z, IsNetwork (A ω z))
    (hi : ∀ ω z, IsIrreducible (A ω z)) (hAm : ∀ z a b, Measurable fun ω => A ω z a b)
    (hh : ∀ x, Measurable fun ω => h ω x) {m : Ω → Contact d n → ℝ}
    (hm : ∀ x, Measurable fun ω => m ω x) (μ : ℝ)
    (h12 : contactsOf n (latticeNbhd 1 (B₁ : Set (Fin d → ℤ))) ⊆
      innerContacts n (B₂ : Set (Fin d → ℤ)))
    (heq : ∀ ω, IsEquilibrium (A ω) (B₁ : Set (Fin d → ℤ)) (B₂ : Set (Fin d → ℤ)) (h ω)) :
    Measurable fun ω => exitNorm (A ω) (h ω) (m ω) μ B := by
  have hfin : (contactsOf n (B : Set (Fin d → ℤ)) \ innerContacts n (B : Set (Fin d → ℤ))).Finite :=
    ((boxContacts n B).finite_toSet.subset (coe_boxContacts B).ge).subset Set.sdiff_subset
  have := hfin.fintype
  have e : ∀ ω i, ∑' x, outerCharge (A ω) (h ω) x * boxExit (A ω) (m ω) μ B x i ^ 2 =
      ∑ x ∈ boxContacts n B₂, outerCharge (A ω) (h ω) x * boxExit (A ω) (m ω) μ B x i ^ 2 :=
    fun ω i => tsum_outerCharge_mul hd (hA ω) (hi ω) h12 (heq ω) _
  simp only [exitNorm, tsum_fintype, e]
  exact Finset.measurable_sum _ fun i _ => (Finset.measurable_sum _ fun x _ =>
    (measurable_outerCharge hA hAm hh x).mul ((measurable_boxExit hAm hm x i).pow_const 2)).sqrt

end Measurable

/-! ## The density of a thin setting -/

section Setting

variable {n : ℕ} {S : Type} [MeasurableSpace S]

open Classical in
/-- The cells of `𝖡₆(y)`. -/
noncomputable def boxSix (D : ThinData n S) (y : Vec 4) : Finset (Fin 4 → ℤ) :=
  if h : (D.box 6 y).Finite then h.toFinset else ∅

/-- The mean of the second killing law: the linear datum about `y`, divided by its bound. -/
noncomputable def exitMean (D : ThinData n S) (y : Vec 4) (c : Contact 4 n) : ℝ :=
  Exterior.clip 1 (vecDot D.p (c.point - y) / D.datumBound)

/-- The density `J_y`: the entropy densities of two exit problems in `𝖡₆(y)`. -/
noncomputable def robinDensity (D : ThinData n S) (y : Vec 4) (x : Sample 4 S)
    (z : Fin 4 → ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (pairEntropy (D.env.field x) (D.m x) D.t⁻¹ (boxSix D y) (exitMean D y) z)

theorem abs_clip_one_le (r : ℝ) : |Exterior.clip 1 r| ≤ 1 :=
  abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

variable {q : ThinConst} {D : ThinData n S}

theorem coe_boxSix (h : IsThinSetting q D) (y : Vec 4) :
    (boxSix D y : Set (Fin 4 → ℤ)) = D.box 6 y := by
  rw [boxSix, dite_eq_left (ThinData.finite_box D h.orthonormal 6 y), Set.Finite.coe_toFinset]

/-- The environment of the setting in its orientation. -/
theorem env_facts (h : IsThinSetting q D) : D.env.IsEnvironment q.s D.K D.F.U ∧
    D.env.law = D.V.law ∧ D.env.mass = D.m :=
  H3.isEnvironment_side h.level.massLevel.environment D.side

theorem weights_env (D : ThinData n S) (x : Sample 4 S) (z : Fin 4 → ℤ) :
    D.env.weights x z = D.V.weight (x z) := by
  unfold ThinData.env
  cases D.side <;> rfl

theorem measurable_field (h : IsThinSetting q D) (z : Fin 4 → ℤ) (a b : Terminal 4 n) :
    Measurable fun x : Sample 4 S => D.env.field x z a b :=
  ((env_facts h).1.measurable_map a b).comp (measurable_pi_apply z)

theorem measurable_mass (h : IsThinSetting q D) (c : Contact 4 n) :
    Measurable fun x : Sample 4 S => D.m x c := by
  have := (env_facts h).1.measurable_mass c
  rwa [(env_facts h).2.2] at this

/-- The orientation of the field of the setting. -/
theorem field_env (D : ThinData n S) :
    (∀ x, D.env.field x = fun z => D.F.field x z) ∨
      ∀ x, D.env.field x = fun z => (D.F.field x z)ᵀ := by
  unfold ThinData.env
  cases D.side
  · exact Or.inl fun _ => rfl
  · exact Or.inr fun _ => rfl

/-- The room between the boxes and the size of the numbers, at a large level. -/
theorem room_of_large (h : IsThinSetting q D) {ρ : ℕ} {R : ℝ} (hR : 58 ^ 4 + ρ ≤ R)
    (hRU : R ≤ D.F.U ^ (9 / 20 : ℝ)) (y : Vec 4) :
    latticeNbhd ρ (D.box 1 y) ⊆ D.box 2 y ∧ latticeNbhd ρ (D.box 2 y) ⊆ D.box 6 y ∧
      latticeNbhd ρ (D.box 6 y) ⊆ D.box 7 y ∧
      contactsOf n (latticeNbhd 1 (D.box 1 y)) ⊆ innerContacts n (D.box 2 y) ∧
      ((D.box 6 y).ncard : ℝ) ≤ D.F.U ^ 4 ∧ ((D.box 7 y).ncard : ℝ) ≤ D.F.U ^ 4 ∧
      1 ≤ D.t ∧ D.t ≤ D.F.U ^ 3 := by
  have hU := h.level.massLevel.level.one_le
  have hU0 : 0 < D.F.U := one_pos.trans_le hU
  have hρ : (0 : ℝ) ≤ ρ := Nat.cast_nonneg ρ
  have he := h.orthonormal
  have hr : (58 : ℝ) ^ 4 ≤ D.F.U ^ (9 / 20 : ℝ) := by linarith only [hR, hRU, hρ]
  have hcard : ∀ j : ℝ, 0 ≤ j → j ≤ 7 → ((D.box j y).ncard : ℝ) ≤ D.F.U ^ 4 := by
    intro j hj hj7
    refine (ThinData.ncard_box_le D he hU hj y).trans ?_
    have h1 : (8 * j + 2) ^ 4 ≤ D.F.U ^ (9 / 20 : ℝ) :=
      (pow_le_pow_left₀ (by linarith only [hj]) (by linarith only [hj7]) 4).trans hr
    refine (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hU0.le _)).trans ?_
    rw [← Real.rpow_add hU0, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hU (by norm_num)
  have hα : (0 : ℝ) < Exterior.alp ∧ Exterior.alp ≤ 1 / 2 := by
    constructor <;> norm_num [Exterior.alp]
  refine ⟨ThinData.latticeNbhd_box_subset D he hU (by linarith only [hR, hRU]) y,
    ThinData.latticeNbhd_box_subset D he hU (by linarith only [hR, hRU, hρ]) y,
    ThinData.latticeNbhd_box_subset D he hU (by linarith only [hR, hRU]) y,
    ThinData.contactsOf_subset_innerContacts D he hU (by push_cast; linarith only [hr]) y,
    hcard 6 (by norm_num) (by norm_num), hcard 7 (by norm_num) le_rfl,
    (Real.one_le_rpow hU (by linarith only [hα.1])).trans h.le_time, h.time_le.trans ?_⟩
  have h2 : (2 : ℝ) ≤ D.F.U ^ (9 / 20 : ℝ) := by linarith only [hr]
  refine (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hU0.le _)).trans ?_
  rw [← Real.rpow_add hU0, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hU (by push_cast; linarith only [hα.2])

end Setting

/-- The numerical end: a sum with a logarithm is at most a product. -/
theorem sum_le_product {Q M L c w : ℝ} (hQ : 0 ≤ Q) (hM : 0 ≤ M) (hc : 0 ≤ c) (hw : 1 ≤ w)
    (hL : L ≤ c * w) :
    16 * (1 + Q * L + Real.log 4 * M) ≤ 16 * (c + 2) * (w * (Q + M + 1)) := by
  have h4 : Real.log 4 ≤ 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith only [this, Real.log_le_sub_one_of_pos (x := 2) two_pos]
  have h1 : Q * L ≤ Q * (c * w) := mul_le_mul_of_nonneg_left hL hQ
  have h2 : Real.log 4 * M ≤ 2 * M := mul_le_mul_of_nonneg_right h4 hM
  have h3 : M ≤ w * M := le_mul_of_one_le_left hM hw
  have h5 : 0 ≤ c * w := mul_nonneg hc (zero_le_one.trans hw)
  have h6 : 0 ≤ c * w * M := mul_nonneg h5 hM
  have h7 : 0 ≤ w * Q := mul_nonneg (zero_le_one.trans hw) hQ
  linarith only [h1, h2, h3, h5, h6, h7, hw]

/-- The sum of the densities over `𝖡₁(y)` is `r U^{6κ}`-tame. -/
theorem exists_profile_robinDensity (hprice : PlatePrice.Stmt) (hexit : ExitNorm.Stmt)
    (q : ThinConst) (hq : q.IsValid) : ∃ (prof : ℝ → ℝ → ℝ) (C : ℝ), 0 ≤ C ∧
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (D : ThinData n S),
        IsThinSetting q D → (2 * D.K) ^ C ≤ D.F.U → HasRobinMeans q.γ D.V D.F → ∀ y : Vec 4,
          HasLossProfile prof D.K D.F.U (fun x => ∑' z : D.box 1 y, robinDensity D y x z)
            (ENNReal.ofReal (D.F.U ^ (9 / 20 + 6 * Exterior.kap))) D.V.law := by
  classical
  obtain ⟨prof₀, hprof₀⟩ := hprice q hq
  obtain ⟨C₁, ρ, hC₁, hnorm⟩ := hexit q.γ (max 1 q.s.c) q.s.k hq.gamma_nonneg hq.gamma_lt_one
    (le_max_left _ _)
  have hκ : (0 : ℝ) ≤ Exterior.kap := by norm_num [Exterior.kap]
  have hc : ∀ δ : ℝ, 0 < δ → 0 ≤ 8 + 4 * C₁ ^ 2 + 2 * C₁ / δ := fun δ hδ => by positivity
  obtain ⟨prof, hprof⟩ := exists_profile_of_product q.s prof₀
    (fun δ => 16 * (8 + 4 * C₁ ^ 2 + 2 * C₁ / δ + 2))
    (fun δ hδ => by linarith only [hc δ hδ]) (b := 4) (e := 9 / 20 + 6 * Exterior.kap)
    (by norm_num) (by linarith only [hκ])
  have hR0 : (0 : ℝ) ≤ 58 ^ 4 + ρ := by positivity
  refine ⟨prof, 2 * (58 ^ 4 + ρ) * (20 / 9), by positivity, ?_⟩
  intro n S _ _ D h hlarge hrobin y
  have hK := h.one_lt
  have hU := h.level.massLevel.level.one_le
  have hU0 : 0 < D.F.U := one_pos.trans_le hU
  have hfinbox := ThinData.finite_box D h.orthonormal
  obtain ⟨r12, r26, r67, c12, n6, n7, ht1, ht3⟩ :=
    room_of_large h le_rfl (le_rpow_of_large hR0 hK hlarge) y
  have ht0 : 0 < D.t := one_pos.trans_le ht1
  have hμ : 0 < D.t⁻¹ := inv_pos.2 ht0
  obtain ⟨hE, hlaw, hmass⟩ := env_facts h
  have hprob := hE.isProbabilityMeasure
  obtain ⟨B₁, hB₁⟩ := (hfinbox 1 y).exists_finset_coe
  obtain ⟨B₂, hB₂⟩ := (hfinbox 2 y).exists_finset_coe
  obtain ⟨B₇, hB₇⟩ := (hfinbox 7 y).exists_finset_coe
  have hB₆ := coe_boxSix h y
  set B₆ := boxSix D y with hB₆'
  have h12 : contactsOf n (latticeNbhd 1 (B₁ : Set (Fin 4 → ℤ))) ⊆
      innerContacts n (B₂ : Set (Fin 4 → ℤ)) := by rw [hB₁, hB₂]; exact c12
  have h26 : B₂ ⊆ B₆ := by
    rw [← Finset.coe_subset, hB₂, hB₆]
    exact ThinData.box_mono D hU0.le (by norm_num) y
  -- the good event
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
  have hmpos : ∀ x ∈ G, ∀ c, 0 < D.m x c := fun x hx c =>
    (AdjointObservation.contactArea_pos 4 n).trans_le ((hgood x hx).2.area_le c)
  set N : Sample 4 S → ℝ := fun x => exitNorm (A x) (𝔥 x) (D.m x) D.t⁻¹ B₆ with hN
  set Q : Sample 4 S → ℝ := fun x => ∑' c, outerCharge (A x) (𝔥 x) c with hQ
  have hQ0 : ∀ x, 0 ≤ Q x := fun x => tsum_nonneg fun _ => le_max_left _ _
  have hNm : Measurable N := measurable_exitNorm (by norm_num) hAnet hAirr hAm h𝔥m
    (measurable_mass h) _ h12 h𝔥
  have hQm : Measurable Q := measurable_tsum_outerCharge (by norm_num) hAnet hAirr hAm h𝔥m h12 h𝔥
  have hmaxm : Measurable (maxOver D.env B₇) :=
    X10.measurable_sup_weight_rpow B₇ hE.measurable_weight
  -- the exit norm
  have hNle : ∀ᵐ x ∂D.V.law, x ∈ G → N x ≤ C₁ * (D.F.U * (maxOver D.env B₇ x + 1).toReal) ^ C₁ := by
    refine ae_of_robinArray D.V D.F hrobin hU0
      (fun x => x ∈ G → N x ≤ C₁ * (D.F.U * (maxOver D.env B₇ x + 1).toReal) ^ C₁) ?_ ?_
    · refine MeasurableSet.imp hGm (measurableSet_le hNm ?_)
      exact (((hmaxm.add_const 1).ennreal_toReal.const_mul _).pow_const C₁).const_mul C₁
    · intro x hr hrT hx
      have hrA : ∃ α Mm, ∀ B, IsRobinArray q.γ D.F.U B α (D.env.weights x) Mm (A x) := by
        have hw : D.env.weights x = fun z => D.V.weight (x z) := funext (weights_env D x)
        rw [hAG x hx, hw]
        rcases field_env D with hs | hs
        · rw [hs]; exact hr
        · rw [hs]; exact hrT
      obtain ⟨α, Mm, hα⟩ := hrA
      obtain ⟨hnet, hsm⟩ := hgood x hx
      have hc0 := (hnet.regular 0).const_nonneg (hnet.one_le_H 0)
      rw [← hAG x hx] at hnet hsm
      refine hnorm n D.F.U _ (A x) (D.env.weights x) (D.m x) h.mesh
        (hnet.mono_const (le_max_right _ _))
        (hsm.mono_const hc0 hnet.one_le_H (le_max_right _ _))
        (B₁ : Set (Fin 4 → ℤ)) (B₂ : Set (Fin 4 → ℤ)) (B₆ : Set (Fin 4 → ℤ)) B₆.finite_toSet
        (by rw [hB₆]; exact n6) (by rw [hB₁, hB₂]; exact r12) (by rw [hB₂, hB₆]; exact r26)
        α Mm (hα _) _ D.t⁻¹ (fun z hz => (maxOver_facts D.env B₇ x).2.2 z ?_) hμ
        (inv_le_one_of_one_le₀ ht1) (by rw [inv_inv]; exact ht3) (𝔥 x) (h𝔥 x) _
        (isExitLaw_boxExit (hmpos x hx) hμ)
      rw [hB₆] at hz
      rw [← Finset.mem_coe, hB₇]
      exact r67 hz
  -- the two prices
  have hY₁ : HasLossProfile prof₀ D.K D.F.U (fun x => ENNReal.ofReal (Q x))
      (ENNReal.ofReal (D.F.U ^ (9 / 20 + 6 * Exterior.kap))) D.V.law := by
    intro r δ hr hδ
    have hGV : ∀ᵐ x ∂D.V.law, x ∈ G := by rw [← hlaw]; exact hG
    refine le_trans (le_of_eq ?_) ((hprof₀ n S D h y).1 𝔥 ?_ r δ hr hδ)
    · refine congrArg (fun v => v ^ (1 / r)) (lintegral_congr_ae ?_)
      filter_upwards [hGV] with x hx
      have := IsEquilibrium.energySum_eq (hAnet x) B₂.finite_toSet (h𝔥 x)
      have h2 := (IsEquilibrium.hasSum_outerCharge (by norm_num) (hAnet x) (hAirr x)
        B₂.finite_toSet h12 (h𝔥 x)).tsum_eq
      rw [← h2, hAG x hx] at this
      simp only [hQ, hAG x hx, this]
    · filter_upwards [hGV] with x hx
      rw [← hB₁, ← hB₂, ← hAG x hx]
      exact h𝔥 x
  have hY₂ : HasLossProfile prof₀ D.K D.F.U (fun x => ENNReal.ofReal D.t⁻¹ *
      ∑' z : D.box 8 y, ∑ a, ENNReal.ofReal (D.m x (glue z.1 a)))
      (ENNReal.ofReal (D.F.U ^ (9 / 20 + 6 * Exterior.kap))) D.V.law := by
    intro r δ hr hδ
    refine ((hprof₀ n S D h y).2 r δ hr hδ).trans (mul_le_mul_right ?_ _)
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le hU (by linarith only [hκ]))
  rw [← hlaw] at hY₁ hY₂ hNle ⊢
  refine hprof n S D.env D.K D.F.U hK.le hU hE B₇ ?_ _ _ _ hQm.ennreal_ofReal
    (Measurable.const_mul (Measurable.tsum fun z => Finset.measurable_sum _ fun a _ =>
      (measurable_mass h _).ennreal_ofReal) _) hY₁ hY₂ ?_
  · rw [← hB₇, Set.ncard_coe_finset] at n7
    refine n7.trans ?_
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow hU0.le ?_ (by norm_num)
    exact le_mul_of_one_le_left hU0.le (by linarith only [hK])
  · intro δ hδ hδ1
    filter_upwards [hG, hNle] with x hx hNx
    obtain ⟨hfin, hh1, -⟩ := maxOver_facts D.env B₇ x
    set hh := (maxOver D.env B₇ x + 1).toReal with hhdef
    have hκ1 : ∀ c, |exitMean D y c| ≤ 1 := fun c => abs_clip_one_le _
    have hL := log_exitNorm_le hC₁ hδ hδ1 hU hh1 (exitNorm_nonneg (𝔥 x)) (hNx hx)
    have hw : 1 ≤ D.F.U ^ δ * hh :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hU hδ.le) hh1
    set M := D.t⁻¹ * ∑ z ∈ B₂, ∑ a, D.m x (glue z a) with hM
    have hM0 : 0 ≤ M := mul_nonneg hμ.le (Finset.sum_nonneg fun z _ => Finset.sum_nonneg
      fun a _ => (hmpos x hx _).le)
    have hsum := (sum_pairEntropy_le (by norm_num) (hAnet x) (hAirr x) (hmpos x hx) hμ hκ1 h26
      h12 (h𝔥 x)).trans (sum_le_product (hQ0 x) hM0 (hc δ hδ) hw hL)
    have hMY : ENNReal.ofReal M ≤ ENNReal.ofReal D.t⁻¹ *
        ∑' z : D.box 8 y, ∑ a, ENNReal.ofReal (D.m x (glue z.1 a)) := by
      rw [hM, ENNReal.ofReal_mul hμ.le]
      refine mul_le_mul_right ?_ _
      rw [ENNReal.ofReal_sum_of_nonneg fun z _ => Finset.sum_nonneg fun a _ => (hmpos x hx _).le]
      simp only [ENNReal.ofReal_sum_of_nonneg fun a _ => (hmpos x hx _).le]
      rw [← Finset.tsum_subtype' B₂ fun z => ∑ a, ENNReal.ofReal (D.m x (glue z a)), hB₂]
      have h28 : D.box 2 y ⊆ D.box 8 y := ThinData.box_mono D hU0.le (by norm_num) y
      exact ENNReal.tsum_mono_subtype (fun z => ∑ a, ENNReal.ofReal (D.m x (glue z a))) h28
    have hX : ∑' z : D.box 1 y, robinDensity D y x z =
        ENNReal.ofReal (∑ z ∈ B₁, pairEntropy (A x) (D.m x) D.t⁻¹ B₆ (exitMean D y) z) := by
      rw [← hB₁, Finset.tsum_subtype' B₁ fun z => robinDensity D y x z,
        ENNReal.ofReal_sum_of_nonneg fun z _ => pairEntropy_nonneg (hmpos x hx) hμ hκ1 z,
        hAG x hx]
      rfl
    rw [hX]
    refine (ENNReal.ofReal_le_ofReal hsum).trans ?_
    have e : 16 * (8 + 4 * C₁ ^ 2 + 2 * C₁ / δ + 2) * (D.F.U ^ δ * hh * (Q x + M + 1)) =
        16 * (8 + 4 * C₁ ^ 2 + 2 * C₁ / δ + 2) * D.F.U ^ δ * ((Q x + M + 1) * hh) := by ring
    have hc' : 0 ≤ 16 * (8 + 4 * C₁ ^ 2 + 2 * C₁ / δ + 2) * D.F.U ^ δ :=
      mul_nonneg (by linarith only [hc δ hδ]) (Real.rpow_nonneg hU0.le _)
    rw [e, ENNReal.ofReal_mul hc', ENNReal.ofReal_mul (add_nonneg (add_nonneg (hQ0 x) hM0)
      zero_le_one), ENNReal.ofReal_add (add_nonneg (hQ0 x) hM0) zero_le_one,
      ENNReal.ofReal_add (hQ0 x) hM0, hhdef, ENNReal.ofReal_toReal hfin, ENNReal.ofReal_one]
    exact mul_le_mul_right (mul_le_mul_left (add_le_add_left (add_le_add_right hMY _) _) _) _

end HDHC.ExtF
