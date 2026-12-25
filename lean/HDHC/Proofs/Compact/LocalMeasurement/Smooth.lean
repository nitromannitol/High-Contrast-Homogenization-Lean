module

public import HDHC.Defs.Compact.Oscillation
public import HDHC.Proofs.Compact.LocalMeasurement.Load
public import HDHC.Proofs.Compact.MeanPotential.Means
public import HDHC.Proofs.Compact.LocalMeasurement.Multilinear
public import Mathlib.MeasureTheory.Function.Floor

/-!
# The smoothed cell means and their derivatives

Helper of `LocalMeasurement.Stmt` (node C17a). The step function `b` of the cell means, its
smoothing `b_j`, and the integrals of `|∂_L^α β|²` for the differences `β` of two smoothings, from
the bounds of C14 and C15.
-/

@[expose] public section

open Matrix MeasureTheory
open scoped ENNReal ContDiff

namespace HDHC.K11

variable {d n : ℕ}

/-! ## The step function -/

theorem sub_cellIndex_mem (y : Vec d) : y - intVec (cellIndex y) ∈ closedCell d := by
  intro i
  have h1 := Int.floor_le (y i + 1 / 2)
  have h2 := Int.lt_floor_add_one (y i + 1 / 2)
  rw [abs_le, Pi.sub_apply]
  simp only [intVec, cellIndex]
  constructor <;> linarith

theorem measurable_cellIndex : Measurable (cellIndex : Vec d → Fin d → ℤ) :=
  measurable_pi_iff.2 fun i =>
    Int.measurable_floor.comp ((measurable_pi_apply (X := fun _ : Fin d => ℝ) i).add_const _)

theorem measurable_cellStep (v : Contact d n → ℝ) : Measurable (cellStep v) :=
  (measurable_of_countable fun z => areaMean (cellVolt v z)).comp measurable_cellIndex

theorem locallyIntegrable_cellStep (v : Contact d n → ℝ) : LocallyIntegrable (cellStep v) := by
  intro x
  refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x one_pos, ?_⟩
  set R : ℝ := ‖x‖ + 2 with hR
  set J : Finset (Fin d → ℤ) := Finset.Icc (fun _ => -⌈R⌉) (fun _ => ⌈R⌉) with hJ
  refine IntegrableOn.of_bound (isCompact_closedBall x 1).measure_lt_top
    (measurable_cellStep v).aestronglyMeasurable (∑ z ∈ J, |areaMean (cellVolt v z)|) ?_
  refine (ae_restrict_iff' measurableSet_closedBall).2 (Filter.Eventually.of_forall fun y hy => ?_)
  have hyR : ∀ i, |y i| ≤ ‖x‖ + 1 := by
    intro i
    rw [← Real.norm_eq_abs]
    refine (norm_le_pi_norm y i).trans ?_
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have := norm_le_norm_add_norm_sub' y x
    linarith
  have hmem : cellIndex y ∈ J := by
    rw [hJ, Finset.mem_Icc]
    have h : ∀ i, |(cellIndex y i : ℝ)| ≤ R := by
      intro i
      have h1 := sub_cellIndex_mem y i
      rw [Pi.sub_apply] at h1
      simp only [intVec] at h1
      have h2 := abs_le.1 h1
      have h3 := abs_le.1 (hyR i)
      rw [abs_le]
      constructor <;> linarith
    have hc := Int.le_ceil R
    constructor
    · intro i
      have h1 := (abs_le.1 (h i)).1
      have h2 : ((-⌈R⌉ : ℤ) : ℝ) ≤ (cellIndex y i : ℝ) := by push_cast; linarith
      exact_mod_cast h2
    · intro i
      exact_mod_cast (abs_le.1 (h i)).2.trans hc
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun z => |areaMean (cellVolt v z)|) (fun _ _ => abs_nonneg _)
    hmem

/-- The integral of `b²` over a set is at most the sum over the cells that meet it. -/
theorem lintegral_sq_cellStep_le (v : Contact d n → ℝ) (𝒰 : Set (Vec d)) (N : Finset (Fin d → ℤ))
    (hN : ∀ y ∈ 𝒰, cellIndex y ∈ N) :
    ∫⁻ y in 𝒰, ENNReal.ofReal (cellStep v y ^ 2) ≤
      ENNReal.ofReal (∑ z ∈ N, areaMean (cellVolt v z) ^ 2) := by
  set cell : (Fin d → ℤ) → Set (Vec d) := fun z => cellIndex ⁻¹' {z} with hcell
  have hmeas : ∀ z, MeasurableSet (cell z) := fun z =>
    measurable_cellIndex (measurableSet_singleton z)
  have hvol : ∀ z, volume (cell z) ≤ 1 := by
    intro z
    have h : cell z ⊆ (fun y => y - intVec z) ⁻¹' closedCell d := by
      intro y hy
      have h1 := sub_cellIndex_mem y
      rwa [show cellIndex y = z from hy] at h1
    refine (measure_mono h).trans_eq ?_
    rw [show (fun y : Vec d => y - intVec z) = fun y => y + -intVec z from
      funext fun y => sub_eq_add_neg _ _, measure_preimage_add_right]
    rw [show closedCell d = Set.univ.pi fun _ : Fin d => Set.Icc (-(1 / 2) : ℝ) (1 / 2) from
      closedCell_eq_pi, volume_pi_pi]
    norm_num [Real.volume_Icc]
  have h1 : ∀ y ∈ 𝒰, ENNReal.ofReal (cellStep v y ^ 2) ≤
      ∑ z ∈ N, (cell z).indicator (fun _ => ENNReal.ofReal (areaMean (cellVolt v z) ^ 2)) y := by
    intro y hy
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun z =>
      (cell z).indicator (fun _ => ENNReal.ofReal (areaMean (cellVolt v z) ^ 2)) y)
      (fun _ _ => zero_le) (hN y hy))
    rw [Set.indicator_of_mem (show y ∈ cell (cellIndex y) from rfl)]
    rfl
  refine (setLIntegral_mono (Finset.measurable_fun_sum _ fun z _ =>
    measurable_const.indicator (hmeas z)) h1).trans ?_
  refine (setLIntegral_le_lintegral _ _).trans ?_
  rw [lintegral_finsetSum _ fun z _ => measurable_const.indicator (hmeas z),
    ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [lintegral_indicator_const (hmeas z)]
  exact mul_le_of_le_one_right' (hvol z)

/-! ## Integrals of the derivatives -/

theorem sq_sub_le_two (a b : ℝ) : (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a + b)]

theorem lintegral_le_two_add {𝒰 : Set (Vec d)} {f g h : Vec d → ℝ} (hg : Measurable g)
    {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hg0 : ∀ y, 0 ≤ g y)
    (hfg : ∀ y, f y ≤ 2 * g y + 2 * h y) (hh : ∀ y, 0 ≤ h y)
    (hgi : ∫⁻ y in 𝒰, ENNReal.ofReal (g y) ≤ ENNReal.ofReal X)
    (hhi : ∫⁻ y in 𝒰, ENNReal.ofReal (h y) ≤ ENNReal.ofReal Y) :
    ∫⁻ y in 𝒰, ENNReal.ofReal (f y) ≤ ENNReal.ofReal (2 * X + 2 * Y) := by
  have h1 : ∀ y, ENNReal.ofReal (f y) ≤
      ENNReal.ofReal 2 * ENNReal.ofReal (g y) + ENNReal.ofReal 2 * ENNReal.ofReal (h y) := by
    intro y
    refine (ENNReal.ofReal_le_ofReal (hfg y)).trans_eq ?_
    rw [ENNReal.ofReal_add (mul_nonneg zero_le_two (hg0 y)) (mul_nonneg zero_le_two (hh y)),
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two]
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_add_left (f := fun y => ENNReal.ofReal 2 * ENNReal.ofReal (g y))
      (measurable_const.mul hg.ennreal_ofReal),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ENNReal.ofReal_add (mul_nonneg zero_le_two hX) (mul_nonneg zero_le_two hY),
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two]
  exact add_le_add (mul_le_mul' le_rfl hgi) (mul_le_mul' le_rfl hhi)

/-- A derivative of order at least one of a smoothing in the coordinates of its own level, from
the bound of C14 for the gradient. -/
theorem lintegral_sq_coordDeriv_succ_le {A : Mat d} (hA : Aᵀ = A) {S : ℝ} {f : Vec d → ℝ}
    (hf : ContDiff ℝ ∞ f) {𝒰 : Set (Vec d)} {k : ℕ} (j : Fin (k + 1) → Fin d) {X : ℝ}
    (h : ∫⁻ y in 𝒰, ENNReal.ofReal (vecNormSq (coordDeriv (S • A) (Fin.init j)
      (fun y' => A *ᵥ vecGrad f y') y)) ≤ ENNReal.ofReal X) :
    ∫⁻ y in 𝒰, ENNReal.ofReal (coordDeriv (S • A) j f y ^ 2) ≤ ENNReal.ofReal (S ^ 2 * X) := by
  have h1 : ∀ y, ENNReal.ofReal (coordDeriv (S • A) j f y ^ 2) ≤
      ENNReal.ofReal (S ^ 2) * ENNReal.ofReal (vecNormSq (coordDeriv (S • A) (Fin.init j)
        (fun y' => A *ᵥ vecGrad f y') y)) := by
    intro y
    rw [← ENNReal.ofReal_mul (sq_nonneg S)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := abs_coordDeriv_succ_le hf hA S j y
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [mul_pow, sq_abs, sq_abs, sq_abs] at h3
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg S))
    rw [← elen_sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_elen _ _) 2
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (sq_nonneg S)]
  exact mul_le_mul' le_rfl h

/-- A derivative in the coordinates `L M` from all derivatives of the same order in the
coordinates `L`. -/
theorem sq_coordDeriv_change_le {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f) (L M : Mat d) {k : ℕ}
    (j : Fin k → Fin d) {R : ℝ} (hR : ‖mclm M‖ ≤ R) (x : Vec d) :
    coordDeriv (L * M) j f x ^ 2 ≤
      R ^ (2 * k) * (d ^ k * ∑ j' : Fin k → Fin d, coordDeriv L j' f x ^ 2) := by
  have h1 : |coordDeriv (L * M) j f x| ≤
      R ^ k * ∑ j' : Fin k → Fin d, |coordDeriv L j' f x| := by
    have h2 := norm_coordDeriv_le_jet (L * M) j f x
    rw [Real.norm_eq_abs] at h2
    refine h2.trans ((jet_mul_matrix_le hf L M k x).trans ?_)
    rw [mul_comm]
    refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hR k) ?_ (jet_nonneg _ _ _ _)
      (pow_nonneg ((norm_nonneg _).trans hR) _)
    refine (jet_le_sum_coordDeriv L k f x).trans_eq ?_
    simp only [Real.norm_eq_abs]
  have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs, mul_pow, ← pow_mul, mul_comm k] at h3
  refine h3.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg ((norm_nonneg _).trans hR) _))
  have h4 := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun j' : Fin k → Fin d => |coordDeriv L j' f x|)
  simp only [sq_abs, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at h4
  exact h4

theorem lintegral_derivSq_le {L : Mat d} {h : ℕ} {β : Vec d → ℝ} (hβ : ContDiff ℝ ∞ β)
    {𝒰 : Set (Vec d)} {X : ℝ}
    (hb : ∀ k ≤ h, ∀ j : Fin k → Fin d,
      ∫⁻ y in 𝒰, ENNReal.ofReal (coordDeriv L j β y ^ 2) ≤ ENNReal.ofReal X) :
    ∫⁻ y in 𝒰, ENNReal.ofReal (derivSq L h β y) ≤ ENNReal.ofReal (numIdx d h * X) := by
  have hm : ∀ k (j : Fin k → Fin d),
      Measurable fun y => ENNReal.ofReal (coordDeriv L j β y ^ 2) := fun k j =>
    ((continuous_coordDeriv hβ L j).pow 2).measurable.ennreal_ofReal
  have h1 : ∀ y, ENNReal.ofReal (derivSq L h β y) = ∑ k ∈ Finset.range (h + 1),
      ∑ j : Fin k → Fin d, ENNReal.ofReal (coordDeriv L j β y ^ 2) := by
    intro y
    unfold derivSq
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _]
    exact Finset.sum_congr rfl fun _ _ => ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _
  simp only [h1]
  rw [lintegral_finsetSum _ fun k _ => Finset.measurable_fun_sum _ fun j _ => hm k j]
  refine (Finset.sum_le_sum (g := fun k => ∑ _j : Fin k → Fin d, ENNReal.ofReal X)
    fun k hk => ?_).trans_eq ?_
  · rw [lintegral_finsetSum _ fun j _ => hm k j]
    exact Finset.sum_le_sum fun j _ => hb k (by rw [Finset.mem_range] at hk; omega) j
  · rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, numIdx, Nat.cast_sum, Finset.sum_mul]

/-- What C14 and C15 give for the smoothing `f` at the radius `S` of a level with root `A`. -/
structure IsSmoothing (A : Mat d) (S : ℝ) (v : Contact d n → ℝ) (f : Vec d → ℝ)
    (𝒰 : Set (Vec d)) (h : ℕ) (X Y : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  grad : ∀ k ≤ h, ∀ j : Fin k → Fin d,
    ∫⁻ y in 𝒰, ENNReal.ofReal (vecNormSq (coordDeriv (S • A) j
      (fun y' => A *ᵥ vecGrad f y') y)) ≤ ENNReal.ofReal X
  osc : ∫⁻ y in 𝒰, ENNReal.ofReal ((cellStep v y - f y) ^ 2) ≤ ENNReal.ofReal Y

/-- The difference of the smoothings at two levels, `β = b_j - b_{j-1}`. -/
theorem lintegral_derivSq_diff_le {A A' : Mat d} (hA : Aᵀ = A) (hA' : A'ᵀ = A') {S S' : ℝ}
    {v : Contact d n → ℝ} {f f' : Vec d → ℝ} {𝒰 : Set (Vec d)} {h : ℕ} {X X' Y Y' R : ℝ}
    (hX : 0 ≤ X) (hX' : 0 ≤ X') (hY : 0 ≤ Y) (hY' : 0 ≤ Y') (hf : IsSmoothing A S v f 𝒰 h X Y)
    (hf' : IsSmoothing A' S' v f' 𝒰 h X' Y') (hd : 1 ≤ d) {M : Mat d}
    (hM : S • A = (S' • A') * M) (hR1 : 1 ≤ R) (hR : ‖mclm M‖ ≤ R) :
    ∫⁻ y in 𝒰, ENNReal.ofReal (derivSq (S • A) h (fun y => f y - f' y) y) ≤
      ENNReal.ofReal (numIdx d h *
        (2 * (Y + S ^ 2 * X) + 2 * (Y' + R ^ (2 * h) * d ^ (2 * h) * (S' ^ 2 * X')))) := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  have hSX : 0 ≤ S ^ 2 * X := mul_nonneg (sq_nonneg _) hX
  have hRd : 0 ≤ R ^ (2 * h) * (d : ℝ) ^ (2 * h) * (S' ^ 2 * X') :=
    mul_nonneg (mul_nonneg (pow_nonneg hR0 _) (pow_nonneg (Nat.cast_nonneg _) _))
      (mul_nonneg (sq_nonneg _) hX')
  refine lintegral_derivSq_le (hf.smooth.sub hf'.smooth) fun k hk j => ?_
  cases k with
  | zero =>
    have h0 : ∀ y, coordDeriv (S • A) j (fun y => f y - f' y) y = f y - f' y := by
      intro y
      rw [coordDeriv, iteratedFDeriv_zero_apply, mulVec_zero, add_zero]
    have hm : Measurable fun y => (cellStep v y - f y) ^ 2 :=
      ((measurable_cellStep v).sub hf.smooth.continuous.measurable).pow_const 2
    refine (lintegral_le_two_add (g := fun y => (cellStep v y - f y) ^ 2)
      (h := fun y => (cellStep v y - f' y) ^ 2) hm hY hY' (fun _ => sq_nonneg _)
      (fun y => ?_) (fun _ => sq_nonneg _) hf.osc hf'.osc).trans
      (ENNReal.ofReal_le_ofReal (by linarith))
    rw [h0, show f y - f' y = (cellStep v y - f' y) - (cellStep v y - f y) by ring]
    exact (sq_sub_le_two _ _).trans_eq (add_comm _ _)
  | succ k =>
    have hsub : ∀ y, coordDeriv (S • A) j (fun y => f y - f' y) y =
        coordDeriv (S • A) j f y - coordDeriv (S • A) j f' y := by
      intro y
      simp only [coordDeriv_eq_iteratedFDeriv (hf.smooth.sub hf'.smooth),
        coordDeriv_eq_iteratedFDeriv hf.smooth, coordDeriv_eq_iteratedFDeriv hf'.smooth]
      have h1 := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := k + 1) (x := y)
        (hf.smooth.contDiffAt.of_le (by exact_mod_cast le_top))
        (hf'.smooth.contDiffAt.of_le (by exact_mod_cast le_top))
      rw [show (fun y => f y - f' y) = f - f' from rfl, h1]
      rfl
    have h1 : ∫⁻ y in 𝒰, ENNReal.ofReal (coordDeriv (S • A) j f y ^ 2) ≤
        ENNReal.ofReal (S ^ 2 * X) :=
      lintegral_sq_coordDeriv_succ_le hA hf.smooth j (hf.grad k (by omega) _)
    have h2 : ∫⁻ y in 𝒰, ENNReal.ofReal (coordDeriv (S • A) j f' y ^ 2) ≤
        ENNReal.ofReal (R ^ (2 * h) * d ^ (2 * h) * (S' ^ 2 * X')) := by
      set c : ℝ := R ^ (2 * (k + 1)) * d ^ (k + 1) with hc
      have hc0 : 0 ≤ c := mul_nonneg (pow_nonneg hR0 _) (pow_nonneg (Nat.cast_nonneg _) _)
      have h3 : ∀ y, ENNReal.ofReal (coordDeriv (S • A) j f' y ^ 2) ≤
          ENNReal.ofReal c * ∑ j' : Fin (k + 1) → Fin d,
            ENNReal.ofReal (coordDeriv (S' • A') j' f' y ^ 2) := by
        intro y
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, ← ENNReal.ofReal_mul hc0, hM,
          hc, mul_assoc]
        exact ENNReal.ofReal_le_ofReal (sq_coordDeriv_change_le hf'.smooth _ M j hR y)
      refine (lintegral_mono h3).trans ?_
      have hm : ∀ j' : Fin (k + 1) → Fin d,
          Measurable fun y => ENNReal.ofReal (coordDeriv (S' • A') j' f' y ^ 2) := fun j' =>
        ((continuous_coordDeriv hf'.smooth _ j').pow 2).measurable.ennreal_ofReal
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun j' _ => hm j']
      have h4 : ∑ j' : Fin (k + 1) → Fin d,
          ∫⁻ y in 𝒰, ENNReal.ofReal (coordDeriv (S' • A') j' f' y ^ 2) ≤
          ENNReal.ofReal (d ^ (k + 1) * (S' ^ 2 * X')) := by
        refine (Finset.sum_le_sum (g := fun _ => ENNReal.ofReal (S' ^ 2 * X')) fun j' _ =>
          lintegral_sq_coordDeriv_succ_le hA' hf'.smooth j' (hf'.grad k (by omega) _)).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg _) _), nsmul_eq_mul,
          Nat.cast_pow, ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      refine (mul_le_mul' le_rfl h4).trans ?_
      rw [← ENNReal.ofReal_mul hc0]
      refine ENNReal.ofReal_le_ofReal ?_
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have h5 : c * d ^ (k + 1) ≤ R ^ (2 * h) * d ^ (2 * h) := by
        rw [hc, mul_assoc, ← pow_add]
        exact mul_le_mul (pow_le_pow_right₀ hR1 (by omega)) (pow_le_pow_right₀ hd1 (by omega))
          (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hR0 _)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h5 (mul_nonneg (sq_nonneg _) hX')
    have hm : Measurable fun y => coordDeriv (S • A) j f y ^ 2 :=
      ((continuous_coordDeriv hf.smooth _ j).pow 2).measurable
    refine (lintegral_le_two_add (g := fun y => coordDeriv (S • A) j f y ^ 2)
      (h := fun y => coordDeriv (S • A) j f' y ^ 2) hm hSX hRd (fun _ => sq_nonneg _)
      (fun y => ?_) (fun _ => sq_nonneg _) h1 h2).trans (ENNReal.ofReal_le_ofReal (by linarith))
    rw [hsub]
    exact sq_sub_le_two _ _

/-- The smoothing at the top level, `β = b_0`. -/
theorem lintegral_derivSq_top_le {A : Mat d} (hA : Aᵀ = A) {S : ℝ} {v : Contact d n → ℝ}
    {f : Vec d → ℝ} {𝒰 : Set (Vec d)} {h : ℕ} {X Y B : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hB : 0 ≤ B)
    (hf : IsSmoothing A S v f 𝒰 h X Y)
    (hstep : ∫⁻ y in 𝒰, ENNReal.ofReal (cellStep v y ^ 2) ≤ ENNReal.ofReal B) :
    ∫⁻ y in 𝒰, ENNReal.ofReal (derivSq (S • A) h f y) ≤
      ENNReal.ofReal (numIdx d h * (2 * B + 2 * Y + S ^ 2 * X)) := by
  have hSX : 0 ≤ S ^ 2 * X := mul_nonneg (sq_nonneg _) hX
  refine lintegral_derivSq_le hf.smooth fun k hk j => ?_
  cases k with
  | zero =>
    have h0 : ∀ y, coordDeriv (S • A) j f y = f y := by
      intro y
      rw [coordDeriv, iteratedFDeriv_zero_apply, mulVec_zero, add_zero]
    have hm : Measurable fun y => cellStep v y ^ 2 := (measurable_cellStep v).pow_const 2
    refine (lintegral_le_two_add (g := fun y => cellStep v y ^ 2)
      (h := fun y => (cellStep v y - f y) ^ 2) hm hB hY (fun _ => sq_nonneg _)
      (fun y => ?_) (fun _ => sq_nonneg _) hstep hf.osc).trans
      (ENNReal.ofReal_le_ofReal (by linarith))
    rw [h0]
    have h1 := sq_sub_le_two (cellStep v y) (cellStep v y - f y)
    rwa [sub_sub_cancel] at h1
  | succ k =>
    exact (lintegral_sq_coordDeriv_succ_le hA hf.smooth j (hf.grad k (by omega) _)).trans
      (ENNReal.ofReal_le_ofReal (by linarith))

end HDHC.K11
