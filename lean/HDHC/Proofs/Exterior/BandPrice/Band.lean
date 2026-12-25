module

public import HDHC.Proofs.Exterior.BandPrice.Sample
public import HDHC.Proofs.Exterior.BandPrice.Levels
public import HDHC.Proofs.Exterior.BandPrice.Calculus
public import HDHC.Proofs.Exterior.FaceLoads.Price

/-!
# The band with the multiplier `r - 1`

Helper of `BandPrice.Stmt`: the derivatives of the load of the band with a ramp as multiplier, its
vanishing away from the boundary of the cube, and the costs of the two pairs of the trial on one
cell.
-/

public section

open MeasureTheory Matrix Set
open scoped ENNReal ContDiff

namespace HDHC.X8

variable {d n : ℕ} {S : Type} {F : Level d n S} {χ : Vec d → ℝ} {B : Mat d} {l κ : ℝ}
  {Φ : Vec d → ℝ} {J : Vec d → Vec d}

/-! ## The vanishing of the load -/

theorem eventually_innerBox {z₀ : Fin d → ℤ} {L : ℕ} {a δ : ℝ} {y : Vec d} (hδ : 0 < δ)
    (hy : y ∈ innerBox z₀ L a) : ∀ᶠ x in nhds y, x ∈ innerBox z₀ L (a - δ) := by
  filter_upwards [Metric.ball_mem_nhds y hδ] with x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  intro i
  have h1 := abs_le.1 ((norm_le_pi_norm (x - y) i).trans hx.le)
  rw [Pi.sub_apply] at h1
  obtain ⟨h2, h3⟩ := hy i
  constructor <;> linarith [h1.1, h1.2]

/-- The load vanishes at distance more than `2a + 1` from the boundary. -/
theorem ramp_load_zero {z₀ : Fin d → ℤ} {L : ℕ} {a : ℝ} {M' : ℕ → ℝ} {r : Vec d → ℝ}
    (hr : IsRamp z₀ L a M' r) {x : Vec d} (hx : x ∈ innerBox z₀ L (2 * a + 1)) :
    bandLoad F χ B l Φ J (fun y => r y - 1) x = 0 := by
  refine bandLoad_eq_zero ?_
  filter_upwards [eventually_innerBox one_pos hx] with y hy
  rw [add_sub_cancel_right] at hy
  rw [hr.eq_one y hy, sub_self]

/-- Cells away from the boundary do not see the load. -/
theorem load_eventually_zero {z₀ z : Fin d → ℤ} {L : ℕ} {a : ℝ} {M' : ℕ → ℝ} {r : Vec d → ℝ}
    (hr : IsRamp z₀ L a M' r) (hz : z ∈ cubeCells z₀ L)
    (hz' : z ∉ X6.nearCells z₀ L (2 * a + 2)) {x : Vec d} (hx : x ∈ cellAt (intVec z)) :
    ∀ᶠ x' in nhds x, bandLoad F χ B l Φ J (fun y => r y - 1) x' = 0 := by
  have h1 : x ∈ innerBox z₀ L (2 * a + 3 / 2) :=
    X6.mem_innerBox_of_far (ρ := 1 / 2) hz hz' (fun i => mem_cellAt.1 hx i) (by linarith)
  filter_upwards [eventually_innerBox (show (0 : ℝ) < 1 / 2 by norm_num) h1] with x' hx'
  have e : 2 * a + 3 / 2 - 1 / 2 = 2 * a + 1 := by ring
  rw [e] at hx'
  exact ramp_load_zero hr hx'

/-! ## The derivatives of the load -/

/-- The constant of the derivatives of the load of a ramp. -/
@[expose] noncomputable def bandConst (d N : ℕ) (M' : ℕ → ℝ) : ℝ :=
  2 ^ N * (12 * d ^ 3 * (∑ k ∈ Finset.range (N + 1), (d : ℝ) ^ (2 * k + 1) * |M' (k + 1)|) +
    4 * (1 + ∑ k ∈ Finset.range (N + 1), (d : ℝ) ^ (2 * k) * |M' k|))

theorem bandConst_nonneg (d N : ℕ) (M' : ℕ → ℝ) : 0 ≤ bandConst d N M' := by
  have h1 : 0 ≤ ∑ k ∈ Finset.range (N + 1), (d : ℝ) ^ (2 * k + 1) * |M' (k + 1)| :=
    Finset.sum_nonneg fun k _ => by positivity
  have h2 : 0 ≤ ∑ k ∈ Finset.range (N + 1), (d : ℝ) ^ (2 * k) * |M' k| :=
    Finset.sum_nonneg fun k _ => by positivity
  unfold bandConst
  positivity

theorem bdd_ramp_load (h : BandData F χ B l κ Φ J) (hdiv : ∀ x, divergence J x = 0)
    (hκ : 1 ≤ κ) {z₀ : Fin d → ℤ} {L : ℕ} {ar : ℝ} {M' : ℕ → ℝ} {r : Vec d → ℝ}
    (hr : IsRamp z₀ L ar M' r) (har : 0 < ar)
    (hAr : ∀ v : Vec d, ‖(l • B) *ᵥ v‖ ≤ d * ar * ‖v‖)
    (hAe : ∀ i, ‖F.A *ᵥ Pi.single i 1‖ ≤ ar / l) {N : ℕ} {a y : Vec d} {Y : ℝ}
    (hY : CellBound χ (l • B) (bandMat B l) N (formField F Φ J) a Y) (hy : y ∈ cellAt a) :
    Bdd (l • B) y N (fun x => formMap F (bandLoad F χ B l Φ J (fun y => r y - 1) x))
      (bandConst d N M' * κ * Y) := by
  set S1 : ℝ := ∑ k ∈ Finset.range (N + 1), (d : ℝ) ^ (2 * k + 1) * |M' (k + 1)| with hS1
  set R : ℝ := 1 + ∑ k ∈ Finset.range (N + 1), (d : ℝ) ^ (2 * k) * |M' k| with hR
  have hS10 : 0 ≤ S1 := Finset.sum_nonneg fun k _ => by positivity
  have hR0 : 0 ≤ R := add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => by positivity)
  have hl := h.l_pos
  have hρs : ContDiff ℝ ∞ fun y => r y - 1 := hr.contDiff.sub contDiff_const
  have hρ : Bdd (l • B) y N (fun x => r x - 1) R := bdd_ramp hr har y hAr N
  have hb : ∀ b : Fin d, Bdd (l • B) y N
      (fun x => (F.A *ᵥ vecGrad (fun y => r y - 1) x) b) (S1 / l) := by
    intro b
    have e : (fun x => (F.A *ᵥ vecGrad (fun y => r y - 1) x) b) =
        fun x => fderiv ℝ r x (F.A *ᵥ Pi.single b 1) := by
      funext x
      have hg : vecGrad (fun y => r y - 1) x = vecGrad r x := by
        funext i
        change fderiv ℝ (fun y => r y - 1) x _ = fderiv ℝ r x _
        rw [fderiv_sub_const]
      have e3 : fderiv ℝ r x (F.A *ᵥ Pi.single b 1) =
          ∑ j, (F.A *ᵥ Pi.single b 1 : Vec d) j * fderiv ℝ r x (Pi.single j 1) := by
        conv_lhs => rw [pi_eq_sum_univ' (F.A *ᵥ Pi.single b 1 : Vec d)]
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
      rw [e3, hg]
      change ∑ j, F.A b j * vecGrad r x j = _
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mulVec_single_one]
      change F.A b j * fderiv ℝ r x (Pi.single j 1) = F.A j b * fderiv ℝ r x (Pi.single j 1)
      congr 1
      exact congrFun (congrFun h.transpose_A j) b
    rw [e, div_eq_inv_mul]
    refine bdd_fderiv_ramp hr har y hAr N _ (inv_nonneg.2 hl.le) ?_
    rw [inv_mul_eq_div]
    exact hAe b
  have hρa : Bdd (l • B) y N (fun x => F.A *ᵥ vecGrad (fun y => r y - 1) x) (d * (S1 / l)) :=
    Bdd.pi (div_nonneg hS10 hl.le) hb
  refine (h.bdd_load hdiv hY hy hρs hρ hρa).mono ?_
  have hY0 := hY.nonneg
  unfold bandConst
  rw [← hS1, ← hR]
  have e : 12 * (d : ℝ) ^ 2 * κ * l * (d * (S1 / l)) = 12 * d ^ 3 * S1 * κ := by
    field_simp
  rw [e]
  have h1 : 12 * (d : ℝ) ^ 3 * S1 * κ + 4 * R ≤ (12 * d ^ 3 * S1 + 4 * R) * κ := by
    have h2 : 4 * R ≤ 4 * R * κ := le_mul_of_one_le_right (by positivity) hκ
    linarith
  have h3 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h1 (pow_nonneg zero_le_two N)) hY0
  refine h3.trans_eq ?_
  ring

/-- The price form of a derivative of the load, in any coordinates below the chart. -/
theorem form_coordDeriv_le [MeasurableSpace S] {V : CellEnv d S} {c : ℝ} (hF : IsLevel V c F)
    {L M : Mat d} (hL : IsUnit L.det) (hM : ∀ i, ‖(L⁻¹ * M) *ᵥ Pi.single i 1‖ ≤ 1)
    {b : Vec d → BlockVec d} (h1 : ContDiff ℝ ∞ fun y => (b y).1)
    (h2 : ContDiff ℝ ∞ fun y => (b y).2) {N k : ℕ} (hk : k ≤ N) (j : Fin k → Fin d) {y : Vec d}
    {Bn : ℝ} (hB : Bdd L y N (fun x => formMap F (b x)) Bn) :
    F.form (coordDeriv M j b y) ≤ 2 * d * Bn ^ 2 := by
  have e1 : coordDeriv M j b y =
      (coordDeriv M j (fun y => (b y).1) y, coordDeriv M j (fun y => (b y).2) y) := by
    have h := coordDeriv_clm_pair (ContinuousLinearMap.id ℝ (Vec d × Vec d)) M j h1 h2 y
    exact h
  have e2 : formMap F (coordDeriv M j b y) = coordDeriv M j (fun x => formMap F (b x)) y := by
    rw [e1]
    exact (coordDeriv_clm_pair (formMap F) M j h1 h2 y).symm
  have h3 : ‖formMap F (coordDeriv M j b y)‖ ≤ Bn := by
    rw [e2]
    exact hB.norm_coordDeriv_le hL hM hk j
  have hv : ∀ v : Vec d, ‖v‖ ≤ Bn → vecNormSq v ≤ d * Bn ^ 2 := by
    intro v hv
    have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (X6.sqrt_vecNormSq_le_norm v) 2
    rw [Real.sq_sqrt (CompactK1.vecNormSq_nonneg' v), mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)] at h4
    exact h4.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2)
      (Nat.cast_nonneg _))
  rw [form_eq hF]
  have h5 := hv _ ((norm_fst_le (formMap F (coordDeriv M j b y))).trans h3)
  have h6 := hv _ ((norm_snd_le (formMap F (coordDeriv M j b y))).trans h3)
  refine (add_le_add h5 h6).trans_eq ?_
  ring

/-! ## The two costs on one cell -/

/-- The sampling error on a cell next to the boundary. -/
theorem cell_sample_le (h : BandData F χ B l κ Φ J) (hdiv : ∀ x, divergence J x = 0)
    (hκ : 1 ≤ κ) {z₀ : Fin d → ℤ} {L : ℕ} {ar : ℝ} {M' : ℕ → ℝ} {r : Vec d → ℝ}
    (hr : IsRamp z₀ L ar M' r) (har : 0 < ar)
    (hAr : ∀ v : Vec d, ‖(l • B) *ᵥ v‖ ≤ d * ar * ‖v‖)
    (hAe : ∀ i, ‖F.A *ᵥ Pi.single i 1‖ ≤ ar / l) {N : ℕ} (hN : 1 ≤ N) {z : Fin d → ℤ} {Y : ℝ}
    (hY : CellBound χ (l • B) (bandMat B l) N (formField F Φ J) (intVec z) Y)
    {Me βB : ℝ} (hMe : 0 ≤ Me)
    (hform : ∀ p q : Vec d, vecNormSq p + vecNormSq q ≤
      Me * (vecNormSq (formMap F (p, q)).1 + vecNormSq (formMap F (p, q)).2))
    (hBi : opNorm B⁻¹ ≤ βB) {k H U : ℝ} {A : CellMap d n}
    (hprice : ∀ (ℓ q : Terminal d n → ℝ) (b : ℝ), 0 ≤ b → HasLipBound ℓ b →
      centeredPrice U A ℓ q ≤ k * H ^ k * (b ^ 2 + currentNormSq q))
    (hk : 0 ≤ k * H ^ k) :
    centeredPrice U A
        (cellVolt (bandVolt (fun y => r y - 1) (bandPot χ B l Φ)) z -
          cellFlatVolt (bandLoad F χ B l Φ J (fun y => r y - 1) (intVec z)).1)
        (bandCurrent (fun y => r y - 1) (bandTensor χ B l F.Km Φ J) z -
          flatCurrent (bandLoad F χ B l Φ J (fun y => r y - 1) (intVec z)).2) ≤
      3 * d ^ 4 * (k * H ^ k) *
        (Me * (2 * d * (bandConst d N M' * κ * Y * βB / l) ^ 2)) := by
  have hβ : 0 ≤ βB := le_trans (norm_nonneg _) hBi
  have hρs : ContDiff ℝ ∞ fun y => r y - 1 := hr.contDiff.sub contDiff_const
  set D2 : ℝ := Me * (2 * d * (bandConst d N M' * κ * Y * βB / l) ^ 2) with hD2
  have hD20 : 0 ≤ D2 :=
    mul_nonneg hMe (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (sq_nonneg _))
  have hmain := sample_price (n := n) hprice hk
    (v := fun y => (r y - 1) * bandPot χ B l Φ y) (h.contDiff_load_volt hρs)
    (W := fun y => (bandLoad F χ B l Φ J (fun y => r y - 1) y).2) (h.contDiff_load_snd hρs)
    z (D := √D2) (Real.sqrt_nonneg _) fun x hx i => ?_
  · rw [Real.sq_sqrt hD20] at hmain
    exact hmain
  · rw [Real.sq_sqrt hD20]
    refine vecNormSq_fderiv_le
      ((contDiff_vecGrad (h.contDiff_load_volt hρs)).differentiable (by simp))
      ((h.contDiff_load_snd hρs).differentiable (by simp)) hMe hform h.posB hBi h.l_pos hN ?_ i
    exact bdd_ramp_load h hdiv hκ hr har hAr hAe hY hx

/-- The sampling error vanishes on a cell away from the boundary. -/
theorem cell_sample_zero (h : BandData F χ B l κ Φ J)
    {z₀ : Fin d → ℤ} {L : ℕ} {ar : ℝ} {M' : ℕ → ℝ} {r : Vec d → ℝ}
    (hr : IsRamp z₀ L ar M' r) {z : Fin d → ℤ} (hz : z ∈ cubeCells z₀ L)
    (hz' : z ∉ X6.nearCells z₀ L (2 * ar + 2)) {k H U : ℝ} {A : CellMap d n}
    (hprice : ∀ (ℓ q : Terminal d n → ℝ) (b : ℝ), 0 ≤ b → HasLipBound ℓ b →
      centeredPrice U A ℓ q ≤ k * H ^ k * (b ^ 2 + currentNormSq q))
    (hk : 0 ≤ k * H ^ k) :
    centeredPrice U A
        (cellVolt (bandVolt (fun y => r y - 1) (bandPot χ B l Φ)) z -
          cellFlatVolt (bandLoad F χ B l Φ J (fun y => r y - 1) (intVec z)).1)
        (bandCurrent (fun y => r y - 1) (bandTensor χ B l F.Km Φ J) z -
          flatCurrent (bandLoad F χ B l Φ J (fun y => r y - 1) (intVec z)).2) ≤ 0 := by
  have hρs : ContDiff ℝ ∞ fun y => r y - 1 := hr.contDiff.sub contDiff_const
  have hmain := sample_price (n := n) hprice hk
    (v := fun y => (r y - 1) * bandPot χ B l Φ y) (h.contDiff_load_volt hρs)
    (W := fun y => (bandLoad F χ B l Φ J (fun y => r y - 1) y).2) (h.contDiff_load_snd hρs)
    z (D := 0) le_rfl fun x hx i => ?_
  · rw [zero_pow two_ne_zero, mul_zero] at hmain
    exact hmain
  · have h0 := load_eventually_zero (F := F) (χ := χ) (B := B) (l := l) (Φ := Φ) (J := J)
      hr hz hz' hx
    have h1 : (vecGrad fun y => (r y - 1) * bandPot χ B l Φ y) =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [h0] with y hy
      exact congrArg Prod.fst hy
    have h2 : (fun y => (bandLoad F χ B l Φ J (fun y => r y - 1) y).2) =ᶠ[nhds x]
        fun _ => 0 := by
      filter_upwards [h0] with y hy
      rw [hy]
      rfl
    rw [h1.fderiv_eq, h2.fderiv_eq]
    simp [vecNormSq, vecDot]

theorem centerCurrent_eq_of_isZeroTotal {q : Terminal d n → ℝ} (h : IsZeroTotal q) :
    centerCurrent q = q := by
  have h' : ∑ a, q a = 0 := h
  funext a
  simp [centerCurrent, h']

/-- The pair of a random load and its correction, from the mean of the weighted prices. -/
theorem hasCost_of_loadPrice [MeasurableSpace S] {V : CellEnv d S} {c : ℝ} (hF : IsLevel V c F)
    {b : Sample d S → Vec d → BlockVec d} {y : Sample d S → Contact d n → ℝ}
    {h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ} (hb : ∀ p, Measurable fun x => b x p)
    (hy : ∀ a, Measurable fun x => y x a) (hh : ∀ z a, Measurable fun x => h x z a)
    (hz : ∀ᵐ x ∂V.law, ∀ z, IsZeroTotal (h x z))
    (hw : ∀ᵐ x ∂V.law, ∀ z, 1 ≤ V.weight (x z)) {z₀ : Fin d → ℤ} {L : ℕ} {Bd : ℝ≥0∞}
    (hB : ∫⁻ x, ∑ z ∈ cubeCells z₀ L,
      ENNReal.ofReal (V.weight (x z) ^ (1 : ℝ)) * loadPrice F x (b x) (y x) (h x) z ∂V.law ≤ Bd) :
    HasCost V F z₀ L (fun x z => cellFlatVolt (b x (intVec z)).1 + cellVolt (y x) z)
      (fun x z => flatCurrent (b x (intVec z)).2 + h x z) Bd := by
  have hm : AEMeasurable (fun x => ∑ z ∈ cubeCells z₀ L, loadPrice F x (b x) (y x) (h x) z)
      V.law :=
    Finset.aemeasurable_fun_sum _ fun z _ => X3.aemeasurable_loadPrice hF hb hy hh hz z
  refine ⟨hm.mk _, hm.measurable_mk, ?_, ?_⟩
  · rw [← lintegral_congr_ae hm.ae_eq_mk]
    refine le_trans (lintegral_mono_ae ?_) hB
    filter_upwards [hw] with x hx
    refine Finset.sum_le_sum fun z _ => le_mul_of_one_le_left zero_le ?_
    rw [Real.rpow_one]
    exact ENNReal.one_le_ofReal.2 (hx z)
  · filter_upwards [hz, hm.ae_eq_mk] with x hx hxm
    rw [← hxm]
    refine Finset.sum_le_sum fun z _ => ?_
    have h0 : IsZeroTotal (flatCurrent (b x (intVec z)).2 + h x z : Terminal d n → ℝ) := by
      have h1 := W8.isZeroTotal_flatCurrent (n := n) (b x (intVec z)).2
      have h2 := hx z
      unfold IsZeroTotal at h1 h2 ⊢
      simp only [Pi.add_apply, Finset.sum_add_distrib, h1, h2, add_zero]
    rw [centeredPrice, centerCurrent_eq_of_isZeroTotal h0]
    exact le_rfl

end HDHC.X8
