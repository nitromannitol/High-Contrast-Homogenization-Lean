module

public import HDHC.Statements.Walk.AffineEnvironment
public import HDHC.Proofs.Walk.WalkProjection.Samples
public import HDHC.Defs.Network.Facts
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Random quantities of an environment: stationarity, moments, square integrability

Used by the statements (6.4). The shift preserves the law; sums of the weights over boxes have all
moments; the local energies of the massive voltage commute with the shift; the observations are
square integrable. -/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.W8

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}

/-! ## The shift -/

theorem measurable_shiftSample' (a : Fin d → ℤ) :
    Measurable (shiftSample a : Sample d S → Sample d S) :=
  measurable_pi_iff.2 fun z => measurable_pi_apply (z + a)

theorem measurePreserving_shiftSample (hE : E.IsEnvironment s K U) (a : Fin d → ℤ) :
    MeasurePreserving (shiftSample a) E.law E.law :=
  ⟨measurable_shiftSample' a, hE.stationary a⟩

/-! ## Weights -/

theorem lintegral_weights_rpow (hE : E.IsEnvironment s K U) (z : Fin d → ℤ) {a : ℝ}
    (ha : 1 ≤ a) :
    ∫⁻ x, ENNReal.ofReal (E.weights x z) ^ a ∂E.law ≤ ENNReal.ofReal ((2 * K) ^ s.cH a) := by
  have h := hE.moment a ha
  have hm : Measurable fun x => ENNReal.ofReal (E.weights x 0) ^ a :=
    (((isMeasurableEnv hE).weights 0).ennreal_ofReal).pow_const a
  rw [← (measurePreserving_shiftSample hE z).lintegral_comp hm] at h
  simpa [WalkEnv.weights, shiftSample] using h

/-- The sum of the weights over the box of radius `k` around `z`. It bounds every weight there. -/
def wsum (E : WalkEnv d n S) (k : ℕ) (x : Sample d S) (z : Fin d → ℤ) : ℝ :=
  ∑ z' ∈ latticeBox k z, E.weights x z'

theorem measurable_wsum (hE : IsMeasurableEnv E) (k : ℕ) (z : Fin d → ℤ) :
    Measurable fun x => wsum E k x z :=
  Finset.measurable_sum _ fun z' _ => hE.weights z'

theorem weight_le_wsum {x : Sample d S} (hx : ∀ z, 1 ≤ E.weights x z) {k : ℕ}
    {z z' : Fin d → ℤ} (h : z' ∈ latticeBox k z) : E.weights x z' ≤ wsum E k x z :=
  Finset.single_le_sum (f := fun z' => E.weights x z')
    (fun i _ => zero_le_one.trans (hx i)) h

theorem one_le_wsum {x : Sample d S} (hx : ∀ z, 1 ≤ E.weights x z) (k : ℕ) (z : Fin d → ℤ) :
    1 ≤ wsum E k x z :=
  (hx z).trans (weight_le_wsum hx (self_mem_latticeBox k z))

theorem weightBound_wsum {x : Sample d S} (hx : ∀ z, 1 ≤ E.weights x z) (k : ℕ)
    (z : Fin d → ℤ) : WeightBound (E.weights x) k z (wsum E k x z) :=
  fun _ h => weight_le_wsum hx h

theorem ae_one_le_weights (hE : E.IsEnvironment s K U) :
    ∀ᵐ x ∂E.law, ∀ z, 1 ≤ E.weights x z :=
  hE.isNetworkField.mono fun _ h => h.one_le_H

/-- A constant times a power of `2K` is a power of `2K`, for constants of the form of a natural
number. -/
theorem natCast_le_two_mul_pow {K : ℝ} (hK : 1 ≤ K) (N : ℕ) : (N : ℝ) ≤ (2 * K) ^ (N : ℝ) := by
  rw [Real.rpow_natCast]
  calc (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self.le
    _ ≤ (2 * K) ^ N := by gcongr; linarith

/-- All moments of the sum of the weights over a box. -/
theorem lintegral_wsum_rpow (d k : ℕ) (s : WalkConst) {q : ℝ} (hq : 1 ≤ q) :
    ∃ c : ℝ, ∀ (n : ℕ) (S : Type) [MeasurableSpace S] (E : WalkEnv d n S) (K U : ℝ),
      1 ≤ K → E.IsEnvironment s K U → ∀ z : Fin d → ℤ,
      ∫⁻ x, ENNReal.ofReal (wsum E k x z) ^ q ∂E.law ≤ ENNReal.ofReal ((2 * K) ^ c) := by
  set N : ℕ := (2 * k + 1) ^ d with hN
  refine ⟨(N : ℝ) * (q - 1) + (N : ℝ) + s.cH q, fun n S _ E K U hK hE z => ?_⟩
  have hK0 : (0 : ℝ) < 2 * K := by linarith
  have h1 : ∀ᵐ x ∂E.law, ENNReal.ofReal (wsum E k x z) ^ q ≤
      (N : ℝ≥0∞) ^ (q - 1) * ∑ z' ∈ latticeBox k z, ENNReal.ofReal (E.weights x z') ^ q := by
    filter_upwards [ae_one_le_weights hE] with x hx
    rw [wsum, ENNReal.ofReal_sum_of_nonneg fun i _ => zero_le_one.trans (hx i)]
    have := ENNReal.rpow_sum_le_const_mul_sum_rpow (latticeBox k z)
      (fun z' => ENNReal.ofReal (E.weights x z')) hq
    rwa [card_latticeBox] at this
  have hNc : (N : ℝ≥0∞) ≤ ENNReal.ofReal ((2 * K) ^ (N : ℝ)) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (natCast_le_two_mul_pow hK N)
  have hNq : (N : ℝ≥0∞) ^ (q - 1) ≤ ENNReal.ofReal ((2 * K) ^ ((N : ℝ) * (q - 1))) := by
    refine (ENNReal.rpow_le_rpow hNc (by linarith)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hK0.le _) (by linarith),
      Real.rpow_mul hK0.le]
  refine (lintegral_mono_ae h1).trans ?_
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun z' _ =>
    (((isMeasurableEnv hE).weights z').ennreal_ofReal).pow_const q),
    lintegral_finsetSum _ fun z' _ =>
      (((isMeasurableEnv hE).weights z').ennreal_ofReal).pow_const q]
  refine (mul_le_mul' hNq (Finset.sum_le_card_nsmul _ _ _ fun z' _ =>
    lintegral_weights_rpow hE z' hq)).trans ?_
  rw [card_latticeBox, nsmul_eq_mul, ← hN]
  refine (mul_le_mul_right (mul_le_mul_left hNc _) _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hK0.le _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hK0.le _), ← Real.rpow_add hK0, ← Real.rpow_add hK0,
    add_assoc]

/-! ## Norms -/

/-- Minkowski's inequality for a finite sum, in the form with a uniform bound. -/
theorem lintegral_sum_rpow_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {q : ℝ}
    (hq : 1 ≤ q) (A : Finset ι) (f : ι → Ω → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x, (∑ i ∈ A, f i x) ^ q ∂μ) ^ (1 / q) ≤ ∑ i ∈ A, (∫⁻ x, f i x ^ q ∂μ) ^ (1 / q) := by
  classical
  have hq0 : (0 : ℝ) < q := by linarith
  induction A using Finset.induction with
  | empty => simp [ENNReal.zero_rpow_of_pos hq0, ENNReal.zero_rpow_of_pos (inv_pos.2 hq0)]
  | insert i A hi ih =>
    simp only [Finset.sum_insert hi]
    refine (ENNReal.lintegral_Lp_add_le (hf i).aemeasurable
      (Finset.measurable_sum A fun j _ => hf j).aemeasurable hq).trans ?_
    exact add_le_add_right ih _

/-! ## Translation of the local energies -/

theorem energy_add_const {X : Type*} [Fintype X] {Λ : Matrix X X ℝ} (h : IsNetwork Λ)
    (f : X → ℝ) (a : ℝ) : energy Λ (fun x => f x + a) = energy Λ f := by
  simp [h.energy_eq]

theorem glue_add (a z : Fin d → ℤ) (b : Terminal d n) :
    glue (z + a) b = shiftContact a (glue z b) := by
  unfold glue shiftContact
  split_ifs
  · rfl
  · exact Prod.ext (by simp only; abel) rfl

/-- The local energy of `C_z` is the local energy of `C_0` in the shifted sample. -/
theorem ae_localEnergy_shift (hE : E.IsEnvironment s K U) (p : Vec d) (t : ℝ)
    (hφ : IsStationaryFun E.law (E.corr p t)) (hu : HasStationaryDiff E.law (E.volt p t))
    (z : Fin d → ℤ) : ∀ᵐ x ∂E.law,
      cellE (E.field (shiftSample z x)) 0 (E.volt p t (shiftSample z x)) =
          cellE (E.field x) z (E.volt p t x) ∧
        faceSum 0 (fun y => E.mass (shiftSample z x) y * E.corr p t (shiftSample z x) y ^ 2) =
          faceSum z (fun y => E.mass x y * E.corr p t x y ^ 2) := by
  filter_upwards [hφ z, hu z, hE.isNetworkField] with x h1 h2 h3
  constructor
  · have hfield : E.field (shiftSample z x) 0 = E.field x z := by
      simp [WalkEnv.field, shiftSample]
    unfold cellE
    rw [hfield]
    set a0 : Terminal d n → Contact d n := fun b => glue 0 b
    by_cases hne : Nonempty (Terminal d n)
    · obtain ⟨b0⟩ := hne
      have hv : cellVolt (E.volt p t (shiftSample z x)) 0 = fun b =>
          cellVolt (E.volt p t x) z b + (cellVolt (E.volt p t (shiftSample z x)) 0 b0 -
            cellVolt (E.volt p t x) z b0) := by
        funext b
        have h := h2 (glue 0 b) (glue 0 b0)
        rw [← glue_add, ← glue_add, zero_add] at h
        simp only [cellVolt]
        linarith
      rw [hv]
      exact energy_add_const (h3.regular z).isNetwork _ _
    · have : IsEmpty (Terminal d n) := not_nonempty_iff.1 hne
      simp [energy, pairing]
  · refine Finset.sum_congr rfl fun f _ => ?_
    have h4 : shiftContact z ((0, f) : Contact d n) = (z, f) := by simp [shiftContact]
    dsimp only
    rw [h1, hE.mass_shift, h4]

/-! ## Currents -/

theorem isZeroTotal_flatCurrent (q : Vec d) : IsZeroTotal (flatCurrent (n := n) q) := by
  have hinv : Function.Involutive (Terminal.opposite : Terminal d n → Terminal d n) :=
    Terminal.opposite_opposite
  have h : ∀ x : Terminal d n, flatCurrent q x.opposite = -flatCurrent q x := fun x => by
    have hn : x.opposite.normal = -x.normal := by
      funext j
      cases hp : x.positive <;>
        by_cases hj : j = x.dir <;>
          simp [Terminal.normal, Terminal.opposite, Terminal.sign, hp, hj, Pi.single_apply]
    simp [flatCurrent, hn, vecDot, Finset.sum_neg_distrib]
  have h2 : ∑ x : Terminal d n, flatCurrent q x.opposite = ∑ x, flatCurrent q x :=
    Equiv.sum_comp (hinv.toPerm _) (flatCurrent q)
  simp only [h, Finset.sum_neg_distrib] at h2
  exact eq_zero_of_neg_eq h2

/-! ## Square integrability of the observations -/

/-- A network voltage differs from its area mean by at most the square root of the energy. -/
theorem abs_sub_areaMean_le {c M : ℝ} {A : CellMap d n} (h : HasCellBounds U c M A)
    (v : Terminal d n → ℝ) (b : Terminal d n) :
    |v b - areaMean v| ≤ √(M * U * energy A v / contactArea d n) := by
  have hω := contactArea_pos d n
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs, le_div_iff₀ hω]
  refine le_trans ?_ (h.mean v)
  have h1 : (v b - areaMean v) ^ 2 * contactArea d n =
      contactArea d n * ‖v b - areaMean v‖ ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs, mul_comm]
  rw [h1]
  exact Finset.single_le_sum (f := fun x => contactArea d n * ‖v x - areaMean v‖ ^ 2)
    (fun x _ => mul_nonneg hω.le (sq_nonneg _)) (Finset.mem_univ b)

theorem abs_dotProduct_le_of_zeroTotal {k v : Terminal d n → ℝ} (hk : IsZeroTotal k) {a D : ℝ}
    (hv : ∀ b, |v b - a| ≤ D) : |k ⬝ᵥ v| ≤ (∑ b, |k b|) * D := by
  have h : k ⬝ᵥ v = ∑ b, k b * (v b - a) := by
    simp only [dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [show ∑ b, k b = 0 from hk, zero_mul, sub_zero]
  rw [h, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hv b) (abs_nonneg _)

/-- The functional of one cell is controlled by the square root of the energy of the cell. The
constant depends only on the rate bound and the data. -/
theorem abs_fluxCell_le {c M κ : ℝ} {A : CellMap d n} (hA : IsNetwork A)
    (h : HasCellBounds U c M A) (hdiag : ∀ a, A a a ≤ κ) (v l k : Terminal d n → ℝ)
    (hk : IsZeroTotal k) (μ : ℝ) :
    |(A *ᵥ v) ⬝ᵥ l + μ * (k ⬝ᵥ v)| ≤
      ((∑ a, ∑ _b : Terminal d n, κ * |l a|) + |μ| * ∑ b, |k b|) *
        √(M * U * energy A v / contactArea d n) := by
  set D := √(M * U * energy A v / contactArea d n) with hD
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hab : ∀ a b, |A a b| ≤ κ := fun a b => by
    have hdia : ∀ a, 0 ≤ A a a := fun a => by
      have h1 := hA.row_sum a
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)] at h1
      have h2 : ∑ b ∈ Finset.univ.erase a, A a b ≤ 0 :=
        Finset.sum_nonpos fun b hb => hA.offDiag_nonpos a b (Finset.ne_of_mem_erase hb).symm
      linarith
    by_cases hab : a = b
    · subst hab
      rw [abs_of_nonneg (hdia a)]
      exact hdiag a
    · have h1 := hA.row_sum a
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)] at h1
      have h2 : -A a b ≤ ∑ c ∈ Finset.univ.erase a, -A a c :=
        Finset.single_le_sum (f := fun c => -A a c)
          (fun c hc => neg_nonneg.2 (hA.offDiag_nonpos a c (Finset.ne_of_mem_erase hc).symm))
          (Finset.mem_erase.2 ⟨Ne.symm hab, Finset.mem_univ b⟩)
      rw [Finset.sum_neg_distrib] at h2
      rw [abs_of_nonpos (hA.offDiag_nonpos a b hab)]
      linarith [hdiag a]
  have h1 : |(A *ᵥ v) ⬝ᵥ l| ≤ (∑ a, ∑ _b : Terminal d n, κ * |l a|) * D := by
    have hrow : ∀ a, (A *ᵥ v) a = ∑ b, A a b * (v b - areaMean v) := fun a => by
      simp only [mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        hA.row_sum a, zero_mul, sub_zero]
    simp only [dotProduct, hrow, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [abs_mul, abs_mul]
    have hκ : 0 ≤ κ := (abs_nonneg _).trans (hab a b)
    calc |A a b| * |v b - areaMean v| * |l a| ≤ κ * D * |l a| := by
          gcongr
          · exact hab a b
          · exact abs_sub_areaMean_le h v b
      _ = κ * |l a| * D := by ring
  have h2 : |μ * (k ⬝ᵥ v)| ≤ |μ| * ∑ b, |k b| * D := by
    rw [abs_mul, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_dotProduct_le_of_zeroTotal hk (abs_sub_areaMean_le h v)) (abs_nonneg _)
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  rw [← Finset.sum_mul (f := fun b => |k b|)]
  ring

/-- A function with values in `ℝ` whose square is dominated by an integrable function. -/
theorem memLp_two_of_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (hf : Measurable f) {g : Ω → ℝ≥0∞} (hg : ∫⁻ x, g x ∂μ ≠ ∞)
    (h : ∀ᵐ x ∂μ, ENNReal.ofReal (f x ^ 2) ≤ g x) : MemLp f 2 μ := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  refine ⟨(hf.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => sq_nonneg _)]
  exact ((lintegral_mono_ae h).trans_lt hg.lt_top)

/-- The square of the weight sum to a power times a variable with a second moment is integrable. -/
theorem lintegral_wsum_mul_ne_top (hE : E.IsEnvironment s K U) (hK : 1 ≤ K) (k : ℕ)
    (z : Fin d → ℤ) {a : ℝ} (ha : 1 ≤ a) {Z : Sample d S → ℝ≥0∞} (hZm : Measurable Z)
    (hZ : ∫⁻ x, Z x ^ (2 : ℝ) ∂E.law ≠ ∞) :
    ∫⁻ x, ENNReal.ofReal (wsum E k x z) ^ a * Z x ∂E.law ≠ ∞ := by
  have hw : Measurable fun x => ENNReal.ofReal (wsum E k x z) ^ a :=
    ((measurable_wsum (isMeasurableEnv hE) k z).ennreal_ofReal).pow_const a
  refine ne_top_of_le_ne_top ?_ (ENNReal.lintegral_mul_le_Lp_mul_Lq E.law
    Real.HolderConjugate.two_two hw.aemeasurable hZm.aemeasurable)
  refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ?_)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hZ)
  obtain ⟨c, hc⟩ := lintegral_wsum_rpow d k s (q := a * 2) (by linarith)
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans (le_of_eq ?_) (hc n S E K U hK hE z))
  exact lintegral_congr fun x => (ENNReal.rpow_mul _ _ _).symm

/-- The observations are square integrable. No bound is claimed. -/
theorem memLp_observe (haff : AffineEnvironment.Stmt) (hd : 1 ≤ d) (hE : E.IsEnvironment s K U)
    [StandardBorelSpace S] (hK : 1 ≤ K) (hU : 1 ≤ U) (p : Vec d) {t : ℝ} (ht : 1 ≤ t)
    {o : Observation d} {B : Finset (Fin d → ℤ)} (ho : o.SupportedIn B) :
    MemLp (E.observe U p t o) 2 E.law := by
  have hM := isMeasurableEnv hE
  have hFm : Measurable (E.observe U p t o) := hM.observe U p t ho
  obtain ⟨c0, cq, h0⟩ := haff d s hd
  obtain ⟨-, hφs, hus, ⟨bφ, hbφ⟩, -, -, -, -, hmom⟩ := h0 n S E K U hK hU hE p t ht
  set c1 : ℝ := max s.c 1 with hc1
  have hc11 : 1 ≤ c1 := le_max_right _ _
  have hreg : ∀ᵐ x ∂E.law, IsNetworkField U c1 E.rateBound (E.field x) (E.weights x) ∧
      IsSpeedMass c1 s.k (E.field x) (E.weights x) (E.mass x) := by
    filter_upwards [hE.isNetworkField, hE.isSpeedMass] with x h1 h2
    exact ⟨isNetworkField_mono h1 (le_max_left _ _) (by positivity),
      isSpeedMass_mono h2 (le_max_left _ _) (by positivity) h1.one_le_H⟩
  set W : (Fin d → ℤ) → Sample d S → ℝ≥0∞ :=
    fun z x => ENNReal.ofReal (wsum E s.k x z) ^ (c1 * 2) with hW
  cases o with
  | mass r =>
    set C : (Fin d → ℤ) → ℝ := fun z => |r z| * (c1 * |bφ|) with hC
    refine memLp_two_of_sq_le hFm (g := fun x => (B.card : ℝ≥0∞) *
      ∑ z ∈ B, ENNReal.ofReal (C z ^ 2) * W z x) ?_ ?_
    · have hWm : ∀ z, Measurable (W z) := fun z =>
        ((measurable_wsum hM s.k z).ennreal_ofReal).pow_const _
      rw [lintegral_const_mul _ (Finset.measurable_sum _ fun z _ => (hWm z).const_mul _),
        lintegral_finsetSum _ fun z _ => (hWm z).const_mul _]
      refine ENNReal.mul_ne_top (by simp) (ENNReal.sum_ne_top.2 fun z _ => ?_)
      rw [lintegral_const_mul _ (hWm z)]
      refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
      have := lintegral_wsum_mul_ne_top hE hK s.k z (a := c1 * 2) (by linarith)
        (Z := fun _ => 1) measurable_const (by
          have := hE.isProbabilityMeasure
          simp)
      simpa [hW] using this
    · filter_upwards [hreg, hbφ, ae_one_le_weights hE] with x hx hφx hH
      have hF : |E.observe U p t (.mass r) x| ≤ ∑ z ∈ B, C z * wsum E s.k x z ^ c1 := by
        rw [observe_eq_sum ho]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
        rw [abs_mul, hC, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hm0 : ∀ y, 0 ≤ E.mass x y := fun y =>
          (contactArea_pos d n).le.trans (hx.2.area_le y)
        have hmass : faceSum z (E.mass x) ≤ c1 * wsum E s.k x z ^ c1 :=
          hx.2.mass_le z _ (weightBound_wsum hH s.k z)
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum (g := fun f => E.mass x (z, f) * |bφ|) fun f _ => ?_).trans ?_
        · rw [abs_mul, abs_of_nonneg (hm0 _)]
          exact mul_le_mul_of_nonneg_left ((hφx _).trans (le_abs_self _)) (hm0 _)
        · rw [← Finset.sum_mul]
          refine (mul_le_mul_of_nonneg_right hmass (abs_nonneg _)).trans (le_of_eq (by ring))
      have hC0 : ∀ z, 0 ≤ C z := fun z => by
        have : 0 ≤ c1 := by linarith
        positivity
      have hw0 : ∀ z, 0 ≤ wsum E s.k x z := fun z => zero_le_one.trans (one_le_wsum hH _ _)
      have h2 : E.observe U p t (.mass r) x ^ 2 ≤
          (B.card : ℝ) * ∑ z ∈ B, C z ^ 2 * wsum E s.k x z ^ (c1 * 2) := by
        rw [← sq_abs]
        refine (pow_le_pow_left₀ (abs_nonneg _) hF 2).trans (sq_sum_le_card_mul_sum_sq.trans
          (le_of_eq (congrArg _ (Finset.sum_congr rfl fun z _ => ?_))))
        rw [mul_pow, Real.rpow_mul (hw0 z), Real.rpow_two]
      refine (ENNReal.ofReal_le_ofReal h2).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_sum_of_nonneg fun z _ =>
          mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hw0 z) _)]
      refine congrArg _ (Finset.sum_congr rfl fun z _ => ?_)
      change _ = _ * ENNReal.ofReal (wsum E s.k x z) ^ (c1 * 2)
      rw [ENNReal.ofReal_mul (sq_nonneg _),
        ENNReal.ofReal_rpow_of_nonneg (hw0 z) (by linarith)]
  | flux a b =>
    set ω := contactArea d n with hω
    set C : (Fin d → ℤ) → ℝ := fun z =>
      (∑ e, ∑ _e' : Terminal d n, E.rateBound * ω * |cellFlatVolt (a z) e|) +
        |(√U)⁻¹| * ∑ e, |flatCurrent (n := n) (b z) e| with hC
    set Z : (Fin d → ℤ) → Sample d S → ℝ≥0∞ :=
      fun z x => ENNReal.ofReal (cellE (E.field x) z (E.volt p t x)) with hZ
    have hZm : ∀ z, Measurable (Z z) := fun z =>
      (hM.cellE (v := fun x => E.volt p t x) (hM.volt p t) z).ennreal_ofReal
    have hWm : ∀ z, Measurable fun x => ENNReal.ofReal (wsum E s.k x z) ^ c1 := fun z =>
      ((measurable_wsum hM s.k z).ennreal_ofReal).pow_const _
    have hZ2 : ∀ z, ∫⁻ x, Z z x ^ (2 : ℝ) ∂E.law ≠ ∞ := by
      intro z
      have h1 := hmom 2 (by norm_num)
      have h2 : lqNorm 2 (Z 0) E.law ≠ ∞ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans h1)
      have h3 : ∫⁻ x, Z z x ^ (2 : ℝ) ∂E.law = ∫⁻ x, Z 0 x ^ (2 : ℝ) ∂E.law := by
        rw [← (measurePreserving_shiftSample hE z).lintegral_comp ((hZm 0).pow_const 2)]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_localEnergy_shift hE p t hφs hus z] with x hx
        rw [hZ]
        simp only [hx.1]
      rw [h3]
      intro htop
      apply h2
      unfold lqNorm
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num)]
    refine memLp_two_of_sq_le hFm (g := fun x => (B.card : ℝ≥0∞) *
      ∑ z ∈ B, ENNReal.ofReal (C z ^ 2 * (c1 * U / ω)) *
        (ENNReal.ofReal (wsum E s.k x z) ^ c1 * Z z x)) ?_ ?_
    · have hterm : ∀ z, Measurable fun x => ENNReal.ofReal (wsum E s.k x z) ^ c1 * Z z x :=
        fun z => (hWm z).mul (hZm z)
      rw [lintegral_const_mul _ (Finset.measurable_sum _ fun z _ => (hterm z).const_mul _),
        lintegral_finsetSum _ fun z _ => (hterm z).const_mul _]
      refine ENNReal.mul_ne_top (by simp) (ENNReal.sum_ne_top.2 fun z _ => ?_)
      rw [lintegral_const_mul _ (hterm z)]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (lintegral_wsum_mul_ne_top hE hK s.k z hc11 (hZm z) (hZ2 z))
    · filter_upwards [hreg, ae_one_le_weights hE] with x hx hH
      have hw0 : ∀ z, 0 ≤ wsum E s.k x z := fun z => zero_le_one.trans (one_le_wsum hH _ _)
      have hU0 : 0 < U := by linarith
      have hω0 : 0 < ω := contactArea_pos d n
      have hc0 : 0 ≤ c1 := by linarith
      have hen : ∀ z, 0 ≤ cellE (E.field x) z (E.volt p t x) := fun z =>
        (hx.1.regular z).isNetwork.energy_nonneg _
      set e : (Fin d → ℤ) → ℝ := fun z =>
        √(c1 * wsum E s.k x z ^ c1 * U * cellE (E.field x) z (E.volt p t x) / ω) with he
      have hF : |E.observe U p t (.flux a b) x| ≤ ∑ z ∈ B, C z * e z := by
        rw [observe_eq_sum ho]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
        have hreg := hx.1.regular z
        have hHz : E.weights x z ≤ wsum E s.k x z :=
          weight_le_wsum hH (self_mem_latticeBox _ _)
        have hbounds : HasCellBounds U c1 (c1 * wsum E s.k x z ^ c1) (E.field x z) :=
          hreg.bounds.mono hreg.isNetwork hU0.le le_rfl (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (zero_le_one.trans (hH z)) hHz hc0) hc0)
        exact abs_fluxCell_le hreg.isNetwork hbounds (fun e => hx.1.rate_le z e) _ _ _
          (isZeroTotal_flatCurrent (b z)) _
      have h2 : E.observe U p t (.flux a b) x ^ 2 ≤ (B.card : ℝ) * ∑ z ∈ B,
          C z ^ 2 * (c1 * U / ω) * (wsum E s.k x z ^ c1 *
            cellE (E.field x) z (E.volt p t x)) := by
        rw [← sq_abs]
        refine (pow_le_pow_left₀ (abs_nonneg _) hF 2).trans (sq_sum_le_card_mul_sum_sq.trans
          (le_of_eq (congrArg _ (Finset.sum_congr rfl fun z _ => ?_))))
        have h3 : 0 ≤ c1 * wsum E s.k x z ^ c1 * U * cellE (E.field x) z (E.volt p t x) / ω :=
          div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc0 (Real.rpow_nonneg (hw0 z) _))
            hU0.le) (hen z)) hω0.le
        rw [mul_pow, he]
        simp only
        rw [Real.sq_sqrt h3]
        ring
      have h4 : ∀ z, 0 ≤ C z ^ 2 * (c1 * U / ω) := fun z =>
        mul_nonneg (sq_nonneg _) (div_nonneg (mul_nonneg hc0 hU0.le) hω0.le)
      refine (ENNReal.ofReal_le_ofReal h2).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_sum_of_nonneg fun z _ =>
          mul_nonneg (h4 z) (mul_nonneg (Real.rpow_nonneg (hw0 z) _) (hen z))]
      refine congrArg _ (Finset.sum_congr rfl fun z _ => ?_)
      rw [ENNReal.ofReal_mul (h4 z), ENNReal.ofReal_mul (Real.rpow_nonneg (hw0 z) _),
        ← ENNReal.ofReal_rpow_of_nonneg (hw0 z) hc0]

end HDHC.W8
