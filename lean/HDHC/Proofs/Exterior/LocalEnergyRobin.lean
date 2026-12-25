module

public import HDHC.Statements.Exterior.LocalEnergyRobin
public import HDHC.Proofs.Exterior.LocalEnergyRobin.Tame
import HDHC.Proofs.Exterior.ExitNorm
import HDHC.Proofs.Exterior.PlatePrice
import HDHC.Proofs.Exterior.RobinBox
import HDHC.Proofs.Exterior.SlabBoxes
import HDHC.Proofs.Exterior.ThinScales
import HDHC.Proofs.Network.PriceAttained.Algebra
import HDHC.Proofs.Walk.AdjointObservation.Glue
import HDHC.Proofs.Walk.AdjointSolution.Energy
import HDHC.Proofs.Walk.AffineEnvironment.Shift
import HDHC.Proofs.Walk.GlobalNetwork
import HDHC.Proofs.Walk.StationaryParts.Faces
import HDHC.Proofs.Walk.WalkResolvent

/-!
# The local bound of the energy for the original network

Node E39, `U = R`; Proposition E39, proof for `U = R`.

The density `J_y` is `ExtF.robinDensity`. It depends on the cells of `𝖡₇(y)` only, it is covariant
under integer shifts, its sum is tame by `ExtF.exists_profile_robinDensity`, and
`ExtF.cellE_le_boxEntropy` bounds the energy of the solution, divided by the bound of its datum.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal NNReal

namespace HDHC

namespace ExtF

variable {n : ℕ} {S : Type} [MeasurableSpace S] {q : ThinConst} {D : ThinData n S}

theorem measurable_robinDensity (h : IsThinSetting q D) (y : Vec 4) (z : Fin 4 → ℤ) :
    Measurable fun x => robinDensity D y x z := by
  unfold robinDensity pairEntropy
  have hA := measurable_field h
  have hm := measurable_mass h
  exact ((Finset.measurable_sum _ fun a _ => (measurable_boxEntropy hA hm _ _).add
    (measurable_boxEntropy hA hm _ _)).const_mul 4).ennreal_ofReal

/-- The density depends on the cells of `𝖡₇(y)` only. -/
theorem robinDensity_local (h : IsThinSetting q D)
    (hk : (q.s.k : ℝ) + 1 ≤ D.F.U ^ (9 / 20 : ℝ)) (y : Vec 4) {x x' : Sample 4 S}
    (hx : ∀ z ∈ D.box 7 y, x z = x' z) (z : Fin 4 → ℤ) :
    robinDensity D y x z = robinDensity D y x' z := by
  have hU := h.level.massLevel.level.one_le
  have he := h.orthonormal
  have hk0 : (0 : ℝ) ≤ q.s.k := Nat.cast_nonneg _
  have hA : ∀ w ∈ boxSix D y, D.env.field x w = D.env.field x' w := fun w hw =>
    congrArg D.env.map (hx w (ThinData.box_mono D (zero_le_one.trans hU) (j := 6) (j' := 7)
      (by norm_num) y (by rw [← coe_boxSix h y]; exact hw)))
  have hm : ∀ c ∈ boxContacts n (boxSix D y), D.m x c = D.m x' c := by
    intro c hc
    have hc6 : c ∈ contactsOf n (latticeNbhd 0 (D.box 6 y)) := by
      rw [← Finset.mem_coe, coe_boxContacts, coe_boxSix h y] at hc
      obtain ⟨w, hw, a, rfl⟩ := hc
      exact ⟨w, ⟨w, hw, fun i => by simp⟩, a, rfl⟩
    have hin := ThinData.contactsOf_subset_innerContacts D he hU (j' := 13 / 2)
      (by push_cast; linarith only [hk, hk0]) y hc6
    have hc1 : c.1 ∈ D.box (13 / 2) y := hin c.1 (W3.posTerm c) (W3.glue_posTerm c)
    have hloc := (env_facts h).1.mass_local x x' c fun w hw => hx w ?_
    · rwa [(env_facts h).2.2] at hloc
    · refine ThinData.latticeNbhd_box_subset D he hU (j := 13 / 2) (ρ := q.s.k)
        (by linarith only [hk]) y ⟨c.1, hc1, fun i => ?_⟩
      have h1 := Finset.mem_Icc.1 hw
      have h2 := h1.1 i
      have h3 := h1.2 i
      simp only at h2 h3
      exact abs_le.2 ⟨by linarith only [h2], by linarith only [h3]⟩
  unfold robinDensity pairEntropy
  rw [boxEntropy_congr hA hm fun _ _ => rfl, boxEntropy_congr hA hm fun _ _ => rfl]

theorem boxSix_add (h : IsThinSetting q D) (y : Vec 4) (k : Fin 4 → ℤ) :
    boxSix D (y + intVec k) = (boxSix D y).map (addRightEmbedding k) := by
  ext z
  rw [← Finset.mem_coe, coe_boxSix h, Finset.mem_map]
  constructor
  · intro hz
    refine ⟨z - k, ?_, sub_add_cancel z k⟩
    rw [← Finset.mem_coe, coe_boxSix h, ← ThinData.mem_box_add D 6 y (z - k) k, sub_add_cancel]
    exact hz
  · rintro ⟨w, hw, rfl⟩
    rw [← Finset.mem_coe, coe_boxSix h] at hw
    exact (ThinData.mem_box_add D 6 y w k).2 hw

/-- The density is covariant under integer shifts. -/
theorem robinDensity_shift (h : IsThinSetting q D) (y : Vec 4) (k : Fin 4 → ℤ) (x : Sample 4 S)
    (z : Fin 4 → ℤ) :
    robinDensity D (y + intVec k) x (z + k) = robinDensity D y (shiftSample k x) z := by
  have hm : (fun c => D.m x (shiftContact k c)) = D.m (shiftSample k x) := by
    funext c
    have := (env_facts h).1.mass_shift k x c
    rw [(env_facts h).2.2] at this
    exact this.symm
  have hκ : ∀ c, exitMean D (y + intVec k) (shiftContact k c) = exitMean D y c := fun c => by
    rw [exitMean, exitMean, WalkW7.point_shiftContact, add_sub_add_right_eq_sub]
  have hkill : (fun c => killMean (exitMean D (y + intVec k)) (shiftContact k c)) =
      killMean (exitMean D y) := by
    funext c b
    simp only [killMean, hκ]
  unfold robinDensity pairEntropy
  simp only [boxSix_add h, ← WalkW7.shiftContact_glue, boxEntropy_shift, hm, hkill]
  rfl

theorem clip_one_eq {r : ℝ} (h : |r| ≤ 1) : Exterior.clip 1 r = r := by
  rw [Exterior.clip, min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

/-- The energy of a solution with the datum about `x₀` in a cell of `𝖡₁(y)`. -/
theorem cellE_volt_le (h : IsThinSetting q D) (hR : (1 : ℝ) ≤ D.F.U ^ (9 / 20 : ℝ)) {x₀ : Vec 4}
    {D' : ThinData n S} (hD' : D' = { D with x₀ := x₀ }) {x : Sample 4 S}
    (hnet : IsNetworkField D.F.U q.s.c D.env.rateBound (D.env.field x) (D.env.weights x))
    (hmass : ∀ c, contactArea 4 n ≤ D.m x c) (hdatum : ∀ c, |D'.datum c| ≤ D.datumBound)
    (hvolt : ∀ c, |D'.volt x c| ≤ D.datumBound) {y : Vec 4}
    (hy : ∀ c ∈ contactsOf n (D.box 6 y), |vecDot D.p (c.point - y)| ≤ D.datumBound)
    (hx₀ : |vecDot D.p (y - x₀)| ≤ D.datumBound)
    (hf : ∀ c ∈ contactsOf n (D.box 6 y),
      D'.datum c = vecDot D.p (y - x₀) + vecDot D.p (c.point - y))
    {z : Fin 4 → ℤ} (hz : z ∈ D.box 1 y) :
    ENNReal.ofReal (cellE (D.env.field x) z (D'.volt x)) ≤
      ENNReal.ofReal (D.datumBound ^ 2) * robinDensity D y x z := by
  have hU := h.level.massLevel.level.one_le
  have hU0 : 0 < D.F.U := one_pos.trans_le hU
  have ht : 0 < D.t := (Real.rpow_pos_of_pos hU0 _).trans_le h.le_time
  have hB : 0 < D.datumBound := by
    unfold ThinData.datumBound
    exact mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos hU0 _)) (Real.sqrt_pos.2 ht)
  set b := D.datumBound with hb
  have hdiv : ∀ r : ℝ, |r| ≤ b → |r / b| ≤ 1 := fun r hr => by
    rw [abs_div, abs_of_pos hB]
    exact (div_le_one hB).2 hr
  have hm0 : ∀ c, 0 < D.m x c := fun c =>
    (AdjointObservation.contactArea_pos 4 n).trans_le (hmass c)
  have hadm := W3.isAdmissible_fieldWalk (by norm_num) hnet ht hmass
  have hop : ∀ c, (globalNet (D.env.field x)).op (D'.volt x) c +
      D.t⁻¹ * D.m x c * D'.volt x c = D.t⁻¹ * D.m x c * D'.datum c := by
    intro c
    have h1 := WalkW2.op_resolvent hadm D'.datum c
      ((WalkW2.lresolvent_abs_le hadm hdatum c).trans_lt ENNReal.ofReal_lt_top)
    have h2 : D'.volt x =
        (fieldWalk D.env.rateBound (D.env.field x) (D.m x) D.t).resolvent D'.datum := by
      have hwalk : fieldWalk D.env.rateBound (D.env.field x) (D.m x) D.t = D.env.walk D.t x := by
        rw [← (env_facts h).2.2]
        rfl
      subst hD'
      rw [hwalk]
      rfl
    rw [h2, ← one_div]
    exact h1
  have hκ : ∀ c, |exitMean D y c| ≤ 1 := fun c => abs_clip_one_le _
  have hcell := cellE_le_boxEntropy (A := D.env.field x) (m := D.m x) (B := boxSix D y)
    (fun w => (hnet.regular w).isNetwork) hm0 (inv_pos.2 ht) hκ (hdiv _ hx₀)
    (u := fun c => b⁻¹ * D'.volt x c) (f := fun c => b⁻¹ * D'.datum c)
    (fun c => by rw [mul_comm, ← div_eq_mul_inv]; exact hdiv _ (hvolt c))
    (fun c hc => by
      rw [← Finset.mem_coe, coe_boxContacts, coe_boxSix h y] at hc
      rw [hf c hc, exitMean, ← hb, clip_one_eq (hdiv _ (hy c hc))]
      ring)
    (fun c => by
      rw [AdjointSolution.op_const_mul]
      linear_combination b⁻¹ * hop c)
    (z := z) (fun a => by
      rw [coe_boxSix h y]
      exact ThinData.contactsOf_subset_innerContacts D h.orthonormal hU (j := 1) (ρ := 0)
        (by push_cast; linarith only [hR]) y ⟨z, ⟨z, hz, fun i => by simp⟩, a, rfl⟩)
  have hscale : cellE (D.env.field x) z (D'.volt x) =
      b ^ 2 * cellE (D.env.field x) z fun c => b⁻¹ * D'.volt x c := by
    have : cellVolt (D'.volt x) z = b • cellVolt (fun c => b⁻¹ * D'.volt x c) z := by
      funext a
      simp only [cellVolt, Pi.smul_apply, smul_eq_mul]
      rw [mul_inv_cancel_left₀ hB.ne']
    rw [cellE, cellE, this, PriceN2.energy_smul_vec]
  rw [hscale, ENNReal.ofReal_mul (sq_nonneg b)]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hcell) _

/-- The setting with another point `x₀`. -/
theorem isThinSetting_point (h : IsThinSetting q D) (x₀ : Vec 4) :
    IsThinSetting q { D with x₀ := x₀ } :=
  ⟨h.mesh, h.one_lt, h.level, h.lower, h.reduction, h.lower_eq, h.thin, h.norm_lt, h.kernel,
    h.radius_le, h.length_le, h.le_time, h.time_le, h.form_le, h.slope_le, h.orthonormal,
    h.eigenvector, h.eig_le⟩

end ExtF

open ExtF in
/-- E39 for the levels with Robin maps, from the price of a plate and the exit norm. -/
theorem LocalEnergyRobin.proof_of (hprice : PlatePrice.Stmt) (hexit : ExitNorm.Stmt) :
    LocalEnergyRobin.Stmt := by
  intro q hq
  obtain ⟨prof, C₁, hC₁, htame⟩ := exists_profile_robinDensity hprice hexit q hq
  obtain ⟨C₂, hC₂, hgeom⟩ := exists_geometry_of_box ThinScales.proof q hq
  obtain ⟨C₃, -, hsc⟩ := ThinScales.proof q hq
  have hk0 : (0 : ℝ) ≤ (q.s.k : ℝ) + 1 := by positivity
  set C₄ := 2 * ((q.s.k : ℝ) + 1) * (20 / 9) with hC₄
  have hC₄0 : 0 ≤ C₄ := by positivity
  refine ⟨prof, C₁ + C₂ + C₄, by positivity, fun n S _ _ D h hlarge hrobin => ?_⟩
  have h2K : 1 ≤ 2 * D.K := by linarith only [h.one_lt]
  have hpow : ∀ C, C ≤ C₁ + C₂ + C₄ → (2 * D.K) ^ C ≤ D.F.U := fun C hC =>
    (Real.rpow_le_rpow_of_exponent_le h2K hC).trans hlarge
  have hk := le_rpow_of_large hk0 h.one_lt (hpow C₄ (by linarith only [hC₁, hC₂]))
  have hR : (1 : ℝ) ≤ D.F.U ^ (9 / 20 : ℝ) :=
    (le_add_of_nonneg_left (Nat.cast_nonneg q.s.k)).trans hk
  refine ⟨robinDensity D, measurable_robinDensity h,
    fun y x x' hx z => robinDensity_local h hk y hx z, robinDensity_shift h,
    htame n S D h (hpow C₁ (by linarith only [hC₂, hC₄0])) hrobin, ?_⟩
  intro x₀ D'
  obtain ⟨hE, hlaw, hmass⟩ := env_facts h
  obtain ⟨-, -, -, -, -, -, -, -, -, hdatum, hvolt⟩ := hsc n S D' (isThinSetting_point h x₀)
  have hnet := hE.isNetworkField
  have hsm := hE.isSpeedMass
  rw [hlaw] at hnet hsm
  rw [hmass] at hsm
  filter_upwards [hnet, hsm, hvolt] with x h1 h2 h3 y hy z hz
  obtain ⟨g1, g2⟩ := hgeom n S D h (hpow C₂ (by linarith only [hC₁, hC₄0])) y
  obtain ⟨g3, g4⟩ := g2 x₀ hy
  exact cellE_volt_le h hR rfl h1 h2.area_le hdatum h3 g1 g3 g4 hz

/-- E39 for the levels with Robin maps. -/
theorem LocalEnergyRobin.proof : LocalEnergyRobin.Stmt :=
  LocalEnergyRobin.proof_of PlatePrice.proof ExitNorm.proof

end HDHC
