module

public import HDHC.Proofs.Exterior.OneLevelCube.Costs
public import HDHC.Proofs.Exterior.OneLevelCube.Moments
public import HDHC.Proofs.Exterior.OneLevelCube.Price
public import HDHC.Proofs.Exterior.OneLevelCube.Trial
public import HDHC.Proofs.Compact.FieldBounds.Environment

/-!
# The majorants of the four kinds of pieces on one cell

The facts on the environment are collected in `IsCubeSetting`; then the price of each piece of the
trial on one cell has a majorant with a bounded expectation.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.X4

open PairBounds MeanPotential

variable {d n : ℕ} {S : Type} [MeasurableSpace S]

/-- `g` has a measurable majorant with expectation at most `β`. -/
def CellBound (Q : Measure (Sample d S)) (g : Sample d S → ℝ≥0∞) (β : ℝ≥0∞) : Prop :=
  ∃ G, Measurable G ∧ ∫⁻ x, G x ∂Q ≤ β ∧ ∀ᵐ x ∂Q, g x ≤ G x

/-- A cost from the majorants of the cells where the piece does not vanish. -/
theorem hasCost_of_cellBound {V : CellEnv d S} {F : Level d n S} {z₀ : Fin d → ℤ} {L : ℕ}
    {f h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ} {Z : Finset (Fin d → ℤ)}
    (hZ : Z ⊆ cubeCells z₀ L) {N : ℝ} (hN : (Z.card : ℝ) ≤ N) {β : ℝ≥0∞}
    (h0 : ∀ᵐ x ∂V.law, ∀ z ∈ cubeCells z₀ L, z ∉ Z →
      centeredPrice F.U (F.field x z) (f x z) (h x z) = 0)
    (hb : ∀ z ∈ Z, CellBound V.law
      (fun x => ENNReal.ofReal (centeredPrice F.U (F.field x z) (f x z) (h x z))) β) :
    HasCost V F z₀ L f h (ENNReal.ofReal N * β) := by
  classical
  have : ∀ z : Fin d → ℤ, ∃ G : Sample d S → ℝ≥0∞, z ∈ Z → Measurable G ∧
      ∫⁻ x, G x ∂V.law ≤ β ∧ ∀ᵐ x ∂V.law,
        ENNReal.ofReal (centeredPrice F.U (F.field x z) (f x z) (h x z)) ≤ G x := by
    intro z
    by_cases hz : z ∈ Z
    · obtain ⟨G, hG⟩ := hb z hz
      exact ⟨G, fun _ => hG⟩
    · exact ⟨0, fun h' => absurd h' hz⟩
  choose G hG using this
  refine hasCost_of_cells hZ hN h0 (G := G) (fun z hz => (hG z hz).1) (fun z hz => (hG z hz).2.1) ?_
  refine (ae_ball_iff Z.countable_toSet).2 fun z hz => ?_
  exact (hG z hz).2.2

/-- The bounds that `cellSize` gives near a cell are those of `IsNearBound`. -/
theorem isNearBound_of_cellSize {ρ : Vec d → ℝ} {p q : Vec d} {v : Contact d n → ℝ}
    {H : (Fin d → ℤ) → Terminal d n → ℝ} {z : Fin d → ℤ} {Y : ℝ≥0∞} (hY : Y ≠ ⊤)
    (h : ∀ w ∈ latticeBox 4 z, cellSize ρ p q v (H w) (Fin.elim0 : Fin 0 → Fin d) w ≤ Y) :
    IsNearBound ρ p q v H z (√Y.toReal) := by
  have key : ∀ u : Vec d, ENNReal.ofReal (vecNormSq u) ≤ Y → ‖u‖ ≤ √Y.toReal := by
    intro u hu
    refine Real.le_sqrt_of_sq_le ((norm_sq_le_vecNormSq u).trans ?_)
    have h1 := ENNReal.toReal_mono hY hu
    rwa [ENNReal.toReal_ofReal (vecNormSq_nonneg u)] at h1
  refine ⟨Real.sqrt_nonneg _, fun w hw => ?_, fun w hw y => key _ ?_⟩
  · have hm : MeasurableSet {y : Vec d | y - intVec w ∈ closedCell d} := by
      have e : {y : Vec d | y - intVec w ∈ closedCell d} = cellAt (intVec w) := by
        ext y
        exact mem_cell_iff_cellAt
      rw [e]
      exact MeasurableSet.univ_pi fun _ => measurableSet_Icc
    refine (ae_restrict_iff' hm).1 ?_
    refine (ENNReal.ae_le_essSup fun y => ENNReal.ofReal (vecNormSq (gradField p v y))).mono
      fun y hy => key _ (hy.trans ?_)
    exact le_trans (le_trans le_self_add le_self_add) (h w hw)
  · refine le_trans ?_ (le_trans le_add_self (h w hw))
    refine le_iSup_of_le y (le_of_eq ?_)
    rw [coordDeriv_zero]

theorem areaNormSq_le_of_cellSize {ρ : Vec d → ℝ} {p q : Vec d} {v : Contact d n → ℝ}
    {H : Terminal d n → ℝ} {z : Fin d → ℤ} {Y : ℝ≥0∞} (hY : Y ≠ ⊤)
    (h : cellSize ρ p q v H (Fin.elim0 : Fin 0 → Fin d) z ≤ Y) :
    areaNormSq (fun a => cellVolt v z a - (vecDot p (intVec z) + potential p v (intVec z))) ≤
      2 * Y.toReal + d ^ 3 * vecNormSq p := by
  set c : Terminal d n → ℝ := fun a =>
    v (glue z a) - vecDot p (glue z a).point - potential p v (intVec z) with hc
  have h1 : areaNormSq c ≤ Y.toReal := by
    have h2 : ENNReal.ofReal (areaNormSq c) ≤ Y :=
      le_trans (le_trans le_add_self le_self_add) h
    have h3 := ENNReal.toReal_mono hY h2
    rwa [ENNReal.toReal_ofReal (areaNormSq_nonneg c)] at h3
  have h4 : ∀ a : Terminal d n, |vecDot p a.point| ≤ d * ‖p‖ / 2 := by
    intro a
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h5 : ∀ i ∈ Finset.univ, |p i * a.point i| ≤ ‖p‖ / 2 := fun i _ => by
      rw [abs_mul]
      have h6 : |p i| ≤ ‖p‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_le_pi_norm p i
      exact (mul_le_mul h6 (Terminal.point_mem a i) (abs_nonneg _) (norm_nonneg _)).trans
        (le_of_eq (by ring))
    refine (Finset.sum_le_sum h5).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hA := contactArea_pos' d n
  have h7 : ∀ a ∈ (Finset.univ : Finset (Terminal d n)), contactArea d n *
      ‖cellVolt v z a - (vecDot p (intVec z) + potential p v (intVec z))‖ ^ 2 ≤
      2 * (contactArea d n * ‖c a‖ ^ 2) + contactArea d n * (d ^ 2 * ‖p‖ ^ 2 / 2) := by
    intro a _
    have e : cellVolt v z a - (vecDot p (intVec z) + potential p v (intVec z)) =
        c a + vecDot p a.point := by
      simp only [hc, cellVolt, glue_point, vecDot_add_right']
      ring
    rw [e, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    have h8 : (vecDot p a.point) ^ 2 ≤ (d * ‖p‖ / 2) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h4 a) 2
    have h9 : (c a + vecDot p a.point) ^ 2 ≤ 2 * c a ^ 2 + d ^ 2 * ‖p‖ ^ 2 / 2 := by
      nlinarith [add_sq_le (a := c a) (b := vecDot p a.point), h8]
    nlinarith [mul_le_mul_of_nonneg_left h9 hA.le]
  refine (Finset.sum_le_sum h7).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_contactArea]
  have h10 := norm_sq_le_vecNormSq p
  have h11 : (0 : ℝ) ≤ (d : ℝ) ^ 3 := by positivity
  have e : 2 * (d : ℝ) * (d ^ 2 * ‖p‖ ^ 2 / 2) = d ^ 3 * ‖p‖ ^ 2 := by ring
  have h12 : ∑ a, contactArea d n * ‖c a‖ ^ 2 = areaNormSq c := rfl
  rw [h12, e]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 zero_le_two)
    (mul_le_mul_of_nonneg_left h10 h11)

/-- The facts on the environment and on the minimizing pair that the pieces use. -/
structure IsCubeSetting (E : WalkEnv d n S) (s : WalkConst) (K U cl W Gm cload : ℝ)
    (b : BlockVec d) (u₁ u₂ : Sample d S → Contact d n → ℝ) : Prop where
  env : E.IsEnvironment s K U
  one_le_U : 1 ≤ U
  one_le_cl : 1 ≤ cl
  one_le_W : 1 ≤ W
  U_le : U ≤ W
  Gm_nonneg : 0 ≤ Gm
  cload_nonneg : 0 ≤ cload
  reg : ∀ᵐ x ∂E.law, ∀ z, 1 ≤ E.weights x z ∧
    IsRegularCellMap U (max 1 s.c) (E.weights x z) (E.field x z)
  loc : ∀ (H : ℝ) (A : CellMap d n), 1 ≤ H → IsRegularCellMap U (max 1 s.c) H A →
    IsPriceBound U H cl A ∧ IsProductBound U H cl A
  cur : ∀ᵐ x ∂E.law, IsCurrentField (E.pairCurrent U u₁ u₂ x)
  meas₁ : ∀ y, Measurable fun x => u₁ x y
  meas₂ : ∀ y, Measurable fun x => u₂ x y
  cur_meas : ∀ z a, Measurable fun x => E.pairCurrent U u₁ u₂ x z a
  mom : ∀ z, ∫⁻ x, ENNReal.ofReal (E.weights x z ^ (2 * cl)) ∂E.law ≤ ENNReal.ofReal W
  energy : ∀ z, ∫⁻ x, ENNReal.ofReal (E.weights x z ^ (2 * cl)) *
        ENNReal.ofReal (cellE (E.field x) z (u₁ x)) ∂E.law +
      ∫⁻ x, ENNReal.ofReal (E.weights x z ^ (2 * cl)) *
        ENNReal.ofReal (cellE (E.field x) z (u₂ x)) ∂E.law ≤ ENNReal.ofReal (W * (Gm / 2))
  load : vecNormSq b.1 + vecNormSq b.2 ≤ cload * W * Gm

variable {E : WalkEnv d n S} {s : WalkConst} {K U cl W Gm cload : ℝ} {b : BlockVec d}
  {u₁ u₂ : Sample d S → Contact d n → ℝ} {ρ θ : Vec d → ℝ} {M1 : ℝ}

theorem IsCubeSetting.network (hS : IsCubeSetting E s K U cl W Gm cload b u₁ u₂) :
    ∀ᵐ x ∂E.law, ∀ z, IsNetwork (E.field x z) :=
  hS.reg.mono fun _ hx z => (hx z).2.isNetwork

/-- The constant of the first part. -/
@[expose] noncomputable def constA (d : ℕ) (cl M1 cload : ℝ) : ℝ :=
  2 * (cl * (2 + d * M1)) ^ 2 * (4 + d ^ 3 * cload)

theorem cellBound_partA (hS : IsCubeSetting E s K U cl W Gm cload b u₁ u₂) (hρ : IsBump ρ)
    (hθ : IsCutMultiplier θ M1) (hM1 : 0 ≤ M1) {z : Fin d → ℤ} {Y : Sample d S → ℝ≥0∞}
    (hYm : Measurable Y)
    (hYae : ∀ᵐ x ∂E.law, cellSize ρ b.1 b.2 (u₁ x + u₂ x) (E.pairCurrent U u₁ u₂ x z)
      (Fin.elim0 : Fin 0 → Fin d) z ≤ Y x)
    (hYint : ∫⁻ x, ENNReal.ofReal (E.weights x z ^ (2 * cl)) * Y x ∂E.law ≤
      ENNReal.ofReal (W * Gm)) :
    CellBound E.law (fun x => ENNReal.ofReal (centeredPrice U (E.field x z)
        (partAVolt ρ θ b.1 (u₁ x + u₂ x) z)
        (partACurrent ρ θ (E.pairCurrent U u₁ u₂ x) z)))
      (ENNReal.ofReal (constA d cl M1 cload * W ^ 3 * Gm)) := by
  have hU0 : 0 < U := zero_lt_one.trans_le hS.one_le_U
  have hcl0 : 0 ≤ cl := zero_le_one.trans hS.one_le_cl
  have hW0 : 0 ≤ W := zero_le_one.trans hS.one_le_W
  have hcload := hS.cload_nonneg
  have h𝒢0 := hS.Gm_nonneg
  have hwm := measurable_weight_rpow hS.env z (2 * cl)
  have hcellm : ∀ (u : Sample d S → Contact d n → ℝ), (∀ y, Measurable fun x => u x y) →
      Measurable fun x => ENNReal.ofReal (cellE (E.field x) z (u x)) := fun u hum =>
    (WalkW10.measurable_cellE hS.env z hum).ennreal_ofReal
  set cA : ℝ := 2 * (cl * (2 + d * M1)) ^ 2 * U with hcA
  have hcA0 : 0 ≤ cA := by positivity
  set G : Sample d S → ℝ≥0∞ := fun x => ENNReal.ofReal cA *
    (ENNReal.ofReal (E.weights x z ^ (2 * cl)) *
      (4 * (ENNReal.ofReal (cellE (E.field x) z (u₁ x)) +
          ENNReal.ofReal (cellE (E.field x) z (u₂ x))) +
        2 * Y x + ENNReal.ofReal (d ^ 3 * vecNormSq b.1))) with hG
  have hGm : Measurable G :=
    (hwm.mul ((((hcellm u₁ hS.meas₁).add (hcellm u₂ hS.meas₂)).const_mul 4).add
      (hYm.const_mul 2) |>.add_const _)).const_mul _
  refine ⟨G, hGm, ?_, ?_⟩
  · have m1 : Measurable fun x => ENNReal.ofReal (E.weights x z ^ (2 * cl)) *
        ENNReal.ofReal (cellE (E.field x) z (u₁ x)) := hwm.mul (hcellm u₁ hS.meas₁)
    have m2 : Measurable fun x => ENNReal.ofReal (E.weights x z ^ (2 * cl)) *
        ENNReal.ofReal (cellE (E.field x) z (u₂ x)) := hwm.mul (hcellm u₂ hS.meas₂)
    have m3 : Measurable fun x => ENNReal.ofReal (E.weights x z ^ (2 * cl)) * Y x := hwm.mul hYm
    have m12 : Measurable fun x => 4 * (ENNReal.ofReal (E.weights x z ^ (2 * cl)) *
            ENNReal.ofReal (cellE (E.field x) z (u₁ x)) +
          ENNReal.ofReal (E.weights x z ^ (2 * cl)) *
            ENNReal.ofReal (cellE (E.field x) z (u₂ x))) := (m1.add m2).const_mul 4
    have m123 : Measurable fun x => 4 * (ENNReal.ofReal (E.weights x z ^ (2 * cl)) *
            ENNReal.ofReal (cellE (E.field x) z (u₁ x)) +
          ENNReal.ofReal (E.weights x z ^ (2 * cl)) *
            ENNReal.ofReal (cellE (E.field x) z (u₂ x))) +
        2 * (ENNReal.ofReal (E.weights x z ^ (2 * cl)) * Y x) := m12.add (m3.const_mul 2)
    have e : G = fun x => ENNReal.ofReal cA *
        (4 * (ENNReal.ofReal (E.weights x z ^ (2 * cl)) *
            ENNReal.ofReal (cellE (E.field x) z (u₁ x)) +
          ENNReal.ofReal (E.weights x z ^ (2 * cl)) *
            ENNReal.ofReal (cellE (E.field x) z (u₂ x))) +
        2 * (ENNReal.ofReal (E.weights x z ^ (2 * cl)) * Y x) +
        ENNReal.ofReal (E.weights x z ^ (2 * cl)) *
          ENNReal.ofReal (d ^ 3 * vecNormSq b.1)) := by
      funext x
      simp only [hG]
      ring
    rw [e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left m123,
      lintegral_add_left m12, lintegral_const_mul' _ _ (by simp),
      lintegral_add_left m1, lintegral_const_mul' _ _ (by simp),
      lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul' le_rfl (add_le_add (add_le_add (mul_le_mul' le_rfl (hS.energy z))
      (mul_le_mul' le_rfl hYint)) (mul_le_mul' (hS.mom z) le_rfl))).trans ?_
    have hp1' : 0 ≤ vecNormSq b.1 := vecNormSq_nonneg _
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul hW0, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hcA0]
    refine ENNReal.ofReal_le_ofReal ?_
    have hp' : vecNormSq b.1 ≤ cload * W * Gm :=
      (le_add_of_nonneg_right (vecNormSq_nonneg _)).trans hS.load
    have k1 : 4 * (W * (Gm / 2)) + 2 * (W * Gm) + W * (d ^ 3 * vecNormSq b.1) ≤
        (4 + d ^ 3 * cload) * (W ^ 2 * Gm) := by
      have k2 : W * (d ^ 3 * vecNormSq b.1) ≤ d ^ 3 * cload * (W ^ 2 * Gm) := by
        have := mul_le_mul_of_nonneg_left hp' (show 0 ≤ W * (d : ℝ) ^ 3 by positivity)
        linear_combination this
      have k3 : W * Gm ≤ W ^ 2 * Gm :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ hS.one_le_W two_ne_zero) h𝒢0
      linear_combination k2 + 4 * k3
    have k4 : U * (W ^ 2 * Gm) ≤ W ^ 3 * Gm := by
      have := mul_le_mul_of_nonneg_right hS.U_le (show 0 ≤ W ^ 2 * Gm by positivity)
      linear_combination this
    have k5 := mul_le_mul_of_nonneg_left k1 hcA0
    have k6 := mul_le_mul_of_nonneg_left k4
      (show 0 ≤ 2 * (cl * (2 + d * M1)) ^ 2 * (4 + d ^ 3 * cload) by positivity)
    rw [hcA] at k5 ⊢
    rw [constA]
    linear_combination k5 + k6
  · filter_upwards [hS.reg, hS.cur, hYae] with x hx hcx hyx
    have h1 := (hx z).1
    have hA := (hx z).2.isNetwork
    have hI := (hx z).2.isIrreducible
    have hw0 : 0 < E.weights x z ^ (2 * cl) := Real.rpow_pos_of_pos (zero_lt_one.trans_le h1) _
    have hcA1 : 0 < cA := by
      have h2 : 0 < cl * (2 + d * M1) :=
        mul_pos (zero_lt_one.trans_le hS.one_le_cl) (by positivity)
      rw [hcA]
      positivity
    by_cases htop : Y x = ⊤
    · have e : G x = ⊤ := by
        simp only [hG, htop]
        rw [ENNReal.mul_top two_ne_zero, add_top, top_add, ENNReal.mul_top
          (ENNReal.ofReal_pos.2 hw0).ne', ENNReal.mul_top (ENNReal.ofReal_pos.2 hcA1).ne']
      rw [e]
      exact le_top
    have hE10 : 0 ≤ cellE (E.field x) z (u₁ x) := hA.energy_nonneg _
    have hE20 : 0 ≤ cellE (E.field x) z (u₂ x) := hA.energy_nonneg _
    have hpair : unitPrice U (E.field x z) (cellVolt (u₁ x + u₂ x) z)
        (E.pairCurrent U u₁ u₂ x z) ≤
          4 * (cellE (E.field x) z (u₁ x) + cellE (E.field x) z (u₂ x)) := by
      have e : E.pairCurrent U u₁ u₂ x z = √U • (E.field x z *ᵥ cellVolt (u₁ x) z -
          (E.field x z)ᵀ *ᵥ cellVolt (u₂ x) z) := by
        rw [smul_sub]
        rfl
      rw [e]
      exact unitPrice_pair_le hA hI hU0 _ _
    have hpair0 : 0 ≤ unitPrice U (E.field x z) (cellVolt (u₁ x + u₂ x) z)
        (E.pairCurrent U u₁ u₂ x z) := unitPrice_nonneg' hA hI U _ (hcx.1 z)
    have hA' := centeredPrice_partA_le (ρ := ρ) (θ := θ) hρ hθ hM1
      (hS.loc _ _ h1 (hx z).2).2 hA hcl0 h1 hS.one_le_U b.1 (u₁ x + u₂ x)
      (E.pairCurrent U u₁ u₂ x) z (hcx.1 z) hpair0
    have harea := areaNormSq_le_of_cellSize (p := b.1) (v := u₁ x + u₂ x) htop hyx
    have hfin : G x = ENNReal.ofReal (cA * (E.weights x z ^ (2 * cl) *
        (4 * (cellE (E.field x) z (u₁ x) + cellE (E.field x) z (u₂ x)) +
          2 * (Y x).toReal + d ^ 3 * vecNormSq b.1))) := by
      have hp' : 0 ≤ vecNormSq b.1 := vecNormSq_nonneg _
      simp only [hG]
      rw [ENNReal.ofReal_mul hcA0, ENNReal.ofReal_mul hw0.le,
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_add hE10 hE20,
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_toReal htop,
        ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
    rw [hfin]
    refine ENNReal.ofReal_le_ofReal (hA'.trans ?_)
    have h3 := mul_le_mul_of_nonneg_left (add_le_add hpair harea)
      (show 0 ≤ 2 * (cl * (2 + d * M1)) ^ 2 * E.weights x z ^ (2 * cl) * U by positivity)
    refine h3.trans (le_of_eq ?_)
    rw [hcA]
    ring

/-- The constant of the second part. -/
@[expose] noncomputable def constB (d : ℕ) (cl M1 cload : ℝ) : ℝ :=
  cl * partBConst d M1 * (cload + 9 ^ d)

theorem partBConst_pos' (hd : 1 ≤ d) (hM1 : 0 ≤ M1) : 0 < partBConst d M1 := by
  have h1 : 1 ≤ currentConst d M1 := by
    have h2 : 0 ≤ 2 * (d : ℝ) ^ 2 * boxTwo d * M1 := by unfold boxTwo; positivity
    have h3 : 0 ≤ (d : ℝ) * boxTwo d ^ 2 * M1 := by unfold boxTwo; positivity
    have h4 : 0 ≤ boxTwo d := by unfold boxTwo; positivity
    unfold currentConst
    linarith
  have h5 : (0 : ℝ) < d := by exact_mod_cast hd
  have h6 : 0 < 2 * (d : ℝ) * currentConst d M1 ^ 2 :=
    mul_pos (by positivity) (pow_pos (zero_lt_one.trans_le h1) 2)
  unfold partBConst
  exact mul_pos three_pos (add_pos_of_nonneg_of_pos (by positivity) h6)

theorem cellBound_partB (hS : IsCubeSetting E s K U cl W Gm cload b u₁ u₂) (hd : 1 ≤ d)
    (hρ : IsBump ρ) (hθ : IsCutMultiplier θ M1) (hM1 : 0 ≤ M1) {z : Fin d → ℤ}
    {Y : (Fin d → ℤ) → Sample d S → ℝ≥0∞}
    (hYm : ∀ w ∈ latticeBox 4 z, Measurable (Y w))
    (hYae : ∀ᵐ x ∂E.law, ∀ w ∈ latticeBox 4 z,
      cellSize ρ b.1 b.2 (u₁ x + u₂ x) (E.pairCurrent U u₁ u₂ x w)
        (Fin.elim0 : Fin 0 → Fin d) w ≤ Y w x)
    (hYint : ∀ w ∈ latticeBox 4 z,
      ∫⁻ x, ENNReal.ofReal (E.weights x z ^ (2 * cl)) * Y w x ∂E.law ≤
        ENNReal.ofReal (W * Gm)) :
    CellBound E.law (fun x => ENNReal.ofReal (centeredPrice U (E.field x z)
        (partBVolt ρ θ b.1 (u₁ x + u₂ x) z)
        (partBCurrent ρ θ b.2 (E.pairCurrent U u₁ u₂ x) z)))
      (ENNReal.ofReal (constB d cl M1 cload * W ^ 3 * Gm)) := by
  have hcl0 : 0 ≤ cl := zero_le_one.trans hS.one_le_cl
  have hW0 : 0 ≤ W := zero_le_one.trans hS.one_le_W
  have hW1 := hS.one_le_W
  have hcload := hS.cload_nonneg
  have h𝒢0 := hS.Gm_nonneg
  have hwm := measurable_weight_rpow hS.env z (2 * cl)
  have hpB := partBConst_pos' (M1 := M1) hd hM1
  set cB : ℝ := cl * partBConst d M1 with hcB
  have hcB0 : 0 < cB := mul_pos (zero_lt_one.trans_le hS.one_le_cl) hpB
  set q : ℝ := vecNormSq b.1 + vecNormSq b.2 with hq
  have hq0 : 0 ≤ q := add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _)
  set Ys : Sample d S → ℝ≥0∞ := fun x => ∑ w ∈ latticeBox 4 z, Y w x with hYs
  set G : Sample d S → ℝ≥0∞ := fun x => ENNReal.ofReal cB *
    (ENNReal.ofReal (E.weights x z ^ (2 * cl)) * (ENNReal.ofReal q + Ys x)) with hG
  have hYsm : Measurable Ys := Finset.measurable_fun_sum _ hYm
  refine ⟨G, (hwm.mul (hYsm.const_add _)).const_mul _, ?_, ?_⟩
  · have e : G = fun x => ENNReal.ofReal cB *
        (ENNReal.ofReal (E.weights x z ^ (2 * cl)) * ENNReal.ofReal q +
          ∑ w ∈ latticeBox 4 z, ENNReal.ofReal (E.weights x z ^ (2 * cl)) * Y w x) := by
      funext x
      simp only [hG, hYs, mul_add, Finset.mul_sum]
    have m1 : Measurable fun x => ENNReal.ofReal (E.weights x z ^ (2 * cl)) *
        ENNReal.ofReal q := hwm.mul_const _
    rw [e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left m1,
      lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      lintegral_finsetSum _ fun w hw => by exact hwm.mul (hYm w hw)]
    refine (mul_le_mul' le_rfl (add_le_add (mul_le_mul' (hS.mom z) le_rfl)
      (Finset.sum_le_sum hYint))).trans ?_
    have hcard : (latticeBox 4 z).card = 9 ^ d := by
      rw [PotentialMoments.card_latticeBox]
    rw [Finset.sum_const, hcard, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul hW0, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hcB0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have k1 : W * q ≤ cload * (W ^ 3 * Gm) := by
      have h1 := mul_le_mul_of_nonneg_left hS.load hW0
      have h2 : W ^ 2 * (cload * Gm) ≤ W ^ 3 * (cload * Gm) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hW1 (by norm_num))
          (mul_nonneg hcload h𝒢0)
      rw [hq]
      linear_combination h1 + h2
    have k2 : W * Gm ≤ W ^ 3 * Gm :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ hW1 three_ne_zero) h𝒢0
    have k3 : ((9 ^ d : ℕ) : ℝ) * (W * Gm) ≤ 9 ^ d * (W ^ 3 * Gm) := by
      push_cast
      exact mul_le_mul_of_nonneg_left k2 (by positivity)
    refine (mul_le_mul_of_nonneg_left (add_le_add k1 k3) hcB0.le).trans (le_of_eq ?_)
    rw [constB, hcB]
    ring
  · filter_upwards [hS.reg, hYae] with x hx hyx
    have h1 := (hx z).1
    have hw0 : 0 < E.weights x z ^ (2 * cl) := Real.rpow_pos_of_pos (zero_lt_one.trans_le h1) _
    by_cases htop : Ys x = ⊤
    · have e : G x = ⊤ := by
        simp only [hG, htop]
        rw [add_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 hw0).ne',
          ENNReal.mul_top (ENNReal.ofReal_pos.2 hcB0).ne']
      rw [e]
      exact le_top
    have hnear : IsNearBound ρ b.1 b.2 (u₁ x + u₂ x) (E.pairCurrent U u₁ u₂ x) z
        (√(Ys x).toReal) :=
      isNearBound_of_cellSize htop fun w hw => (hyx w hw).trans
        (Finset.single_le_sum (f := fun w => Y w x) (fun _ _ => zero_le) hw)
    have hB' := centeredPrice_partB_le (ρ := ρ) (θ := θ) hρ hθ hM1
      (hS.loc _ _ h1 (hx z).2).1 hcl0 h1 hnear
    rw [Real.sq_sqrt ENNReal.toReal_nonneg] at hB'
    have hfin : G x = ENNReal.ofReal (cB * (E.weights x z ^ (2 * cl) * (q + (Ys x).toReal))) := by
      simp only [hG]
      rw [ENNReal.ofReal_mul hcB0.le, ENNReal.ofReal_mul hw0.le,
        ENNReal.ofReal_add hq0 ENNReal.toReal_nonneg, ENNReal.ofReal_toReal htop]
    rw [hfin]
    refine ENNReal.ofReal_le_ofReal (hB'.trans ?_)
    have h2 : E.weights x z ^ cl ≤ E.weights x z ^ (2 * cl) :=
      Real.rpow_le_rpow_of_exponent_le h1 (by linarith [hS.one_le_cl])
    have h3 : 0 ≤ q + (Ys x).toReal := add_nonneg hq0 ENNReal.toReal_nonneg
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h2 h3) hcB0.le)
    rw [hcB, hq]
    ring

/-- The constant of a returned band. -/
@[expose] noncomputable def constBand (d : ℕ) (cl M1 : ℝ) : ℝ :=
  cl * (3 * d ^ 2 * (1 + 4 * d * M1) ^ 2)

theorem cellBound_band (hS : IsCubeSetting E s K U cl W Gm cload b u₁ u₂) (hd : 2 ≤ d)
    (hρ : IsBump ρ) (hM1 : 0 ≤ M1) {r : Vec d → ℝ} (hr : ContDiff ℝ ∞ r)
    (hr0 : ∀ y, 0 ≤ r y) (hr1 : ∀ y, r y ≤ 1) (j : ℕ) {l : ℝ} (hlj : l = 2 ^ j)
    (hrd : ∀ y i, |vecGrad r y i| ≤ M1 / l) {Φ : ℝ≥0∞}
    (h1 : ∀ (z : Fin d → ℤ) (y : Vec d), ∫⁻ x, ENNReal.ofReal (E.weights x z ^ cl) *
      fieldSup ρ l (vecGrad (potential b.1 (u₁ x + u₂ x)))
        (fluxField ρ b.2 (E.pairCurrent U u₁ u₂ x)) y ^ 2 ∂E.law ≤ Φ)
    (h2 : ∀ (z : Fin d → ℤ) (y : Vec d), ∫⁻ x, ENNReal.ofReal (E.weights x z ^ cl) *
      fieldSup ρ (2 * l) (vecGrad (potential b.1 (u₁ x + u₂ x)))
        (fluxField ρ b.2 (E.pairCurrent U u₁ u₂ x)) y ^ 2 ∂E.law ≤ Φ)
    (z : Fin d → ℤ) :
    CellBound E.law (fun x => ENNReal.ofReal (centeredPrice U (E.field x z)
        (cellVolt (bandVolt (fun y => r y - 1) (bandPot ρ 1 l (potential b.1 (u₁ x + u₂ x)))) z)
        (bandCurrent (fun y => r y - 1) (bandTensor ρ 1 l 0 (potential b.1 (u₁ x + u₂ x))
          (fluxField ρ b.2 (E.pairCurrent U u₁ u₂ x))) z)))
      (ENNReal.ofReal (constBand d cl M1) * (16 * Φ)) := by
  have hprob := hS.env.isProbabilityMeasure
  have hcl0 : 0 < cl := zero_lt_one.trans_le hS.one_le_cl
  have hl : 1 ≤ l := hlj ▸ one_le_pow₀ one_le_two
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  have hFJ : IsFieldPair (fun x => vecGrad (potential b.1 (u₁ x + u₂ x)))
      (fun x => fluxField ρ b.2 (E.pairCurrent U u₁ u₂ x)) :=
    isFieldPair_of hρ hS.meas₁ hS.meas₂ hS.cur_meas
  have hwm := measurable_weight_rpow hS.env z cl
  have hc0 : 0 ≤ constBand d cl M1 := by
    unfold constBand
    positivity
  have hbm : Measurable fun x => bandSup ρ l (vecGrad (potential b.1 (u₁ x + u₂ x)))
      (fluxField ρ b.2 (E.pairCurrent U u₁ u₂ x)) (intVec z) ^ 2 :=
    (measurable_bandSup hρ hFJ hl0 _).pow_const 2
  refine ⟨fun x => ENNReal.ofReal (constBand d cl M1) * (ENNReal.ofReal (E.weights x z ^ cl) *
    bandSup ρ l (vecGrad (potential b.1 (u₁ x + u₂ x)))
      (fluxField ρ b.2 (E.pairCurrent U u₁ u₂ x)) (intVec z) ^ 2),
    (hwm.mul hbm).const_mul _, ?_, ?_⟩
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul' le_rfl (lintegral_weight_bandSup_sq hwm hρ hFJ hl (h1 z) (h2 z) _)
  · filter_upwards [hS.reg, hS.cur] with x hx hcx
    have h3 := (hx z).1
    have hΦ := FieldRegularity.locallyLipschitz_potential b.1 (u₁ x + u₂ x)
    have hsm := (returned_bands (n := n) hd hρ hcx b (u₁ x + u₂ x)).1 j
    rw [← hlj] at hsm
    have hb := band_price (n := n) (J := fluxField ρ b.2 (E.pairCurrent U u₁ u₂ x)) hρ hΦ
      (hS.loc _ _ h3 (hx z).2).1 hcl0 h3 (by omega) hM1 hl0 hr hr0 hr1 hrd hsm.1 hsm.2.1
      hsm.2.2 z
    refine hb.trans (le_of_eq ?_)
    have hw0 : 0 ≤ E.weights x z ^ cl := Real.rpow_nonneg (zero_le_one.trans h3) _
    have e : cl * E.weights x z ^ cl * (3 * d ^ 2 * (1 + 4 * d * M1) ^ 2) =
        constBand d cl M1 * E.weights x z ^ cl := by
      unfold constBand
      ring
    rw [e, ENNReal.ofReal_mul hc0, mul_assoc]

/-- The constant of the remainder. -/
@[expose] noncomputable def constRem (d : ℕ) (cl : ℝ) : ℝ := cl * (3 * d ^ 2)

theorem cellBound_rem (hS : IsCubeSetting E s K U cl W Gm cload b u₁ u₂) (hd : 1 ≤ d)
    (hρ : IsBump ρ) {N : ℝ} (hN : 0 < N) {Φ : ℝ≥0∞}
    (h1 : ∀ (z : Fin d → ℤ) (y : Vec d), ∫⁻ x, ENNReal.ofReal (E.weights x z ^ cl) *
      fieldSup ρ N (vecGrad (potential b.1 (u₁ x + u₂ x)))
        (fluxField ρ b.2 (E.pairCurrent U u₁ u₂ x)) y ^ 2 ∂E.law ≤ Φ)
    (z : Fin d → ℤ) :
    CellBound E.law (fun x => ENNReal.ofReal (centeredPrice U (E.field x z)
        (cellVolt (fun y => -kernelMean ρ (N • 1) (potential b.1 (u₁ x + u₂ x)) y.point) z)
        (fun a => -faceFlux (kernelMean ρ (N • 1)
          (fluxField ρ b.2 (E.pairCurrent U u₁ u₂ x))) z a)))
      (ENNReal.ofReal (constRem d cl) * Φ) := by
  have hcl0 : 0 < cl := zero_lt_one.trans_le hS.one_le_cl
  have hFJ : IsFieldPair (fun x => vecGrad (potential b.1 (u₁ x + u₂ x)))
      (fun x => fluxField ρ b.2 (E.pairCurrent U u₁ u₂ x)) :=
    isFieldPair_of hρ hS.meas₁ hS.meas₂ hS.cur_meas
  have hwm := measurable_weight_rpow hS.env z cl
  have hc0 : 0 ≤ constRem d cl := by
    unfold constRem
    positivity
  have hbm : Measurable fun x => fieldSup ρ N (vecGrad (potential b.1 (u₁ x + u₂ x)))
      (fluxField ρ b.2 (E.pairCurrent U u₁ u₂ x)) (intVec z) ^ 2 :=
    (measurable_fieldSup_comp hρ hFJ hN measurable_id measurable_const).pow_const 2
  refine ⟨fun x => ENNReal.ofReal (constRem d cl) * (ENNReal.ofReal (E.weights x z ^ cl) *
    fieldSup ρ N (vecGrad (potential b.1 (u₁ x + u₂ x)))
      (fluxField ρ b.2 (E.pairCurrent U u₁ u₂ x)) (intVec z) ^ 2),
    (hwm.mul hbm).const_mul _, ?_, ?_⟩
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul' le_rfl (h1 z _)
  · filter_upwards [hS.reg] with x hx
    have h3 := (hx z).1
    have hΦ := FieldRegularity.locallyLipschitz_potential b.1 (u₁ x + u₂ x)
    have hb := rem_price (n := n) (J := fluxField ρ b.2 (E.pairCurrent U u₁ u₂ x)) hρ hΦ
      (hS.loc _ _ h3 (hx z).2).1 hcl0 h3 hd hN z
    refine hb.trans (le_of_eq ?_)
    have hw0 : 0 ≤ E.weights x z ^ cl := Real.rpow_nonneg (zero_le_one.trans h3) _
    have e : cl * E.weights x z ^ cl * (3 * d ^ 2) = constRem d cl * E.weights x z ^ cl := by
      unfold constRem
      ring
    rw [e, ENNReal.ofReal_mul hc0, mul_assoc]

end HDHC.X4
