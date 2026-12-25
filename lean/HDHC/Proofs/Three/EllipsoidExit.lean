module

public import HDHC.Statements.Three.EllipsoidExit
public import HDHC.Statements.Compact.LocalMeasurement
public import HDHC.Proofs.Three.EllipsoidExit.Numbers
public import HDHC.Proofs.Three.EllipsoidExit.Sample
public import HDHC.Proofs.Three.EllipsoidExit.Shape
public import HDHC.Proofs.Walk.AffineEnvironment.Moments
public import HDHC.Proofs.Walk.EnvironmentTranspose
public import HDHC.Proofs.Walk.FluxVariance.Mass

/-!
# Exit of the walk from ellipsoids: proof

Target `HDHC.EllipsoidExit.Stmt`, from C17a (`LocalMeasurement.Stmt`). The probability to leave a
box inside the ellipsoid solves the massive equation there, so C17a can be iterated on `J ≈ 16 (w₀ +
C) / (3 δ)` concentric boxes; (5.8) bounds the largest energy by the mass. If `T` is too small for
`J` boxes, then `T ≤ (2K)^C` and there is nothing to prove.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.H4

/-- A bad event of small measure has a measurable hull with the same bound. -/
theorem exists_event {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : α → Prop} {b : ℝ≥0∞}
    (h : μ {x | ¬ p x} ≤ b) : ∃ B : Set α, MeasurableSet B ∧ μ B ≤ b ∧ ∀ x ∉ B, p x := by
  refine ⟨toMeasurable μ {x | ¬ p x}, measurableSet_toMeasurable _ _,
    (measure_toMeasurable _).trans_le h, fun x hx => ?_⟩
  by_contra h'
  exact hx (subset_toMeasurable _ _ h')

theorem sum_lintegral_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (s : Finset ι)
    (f : ι → α → ℝ≥0∞) : ∑ i ∈ s, ∫⁻ x, f i x ∂μ ≤ ∫⁻ x, ∑ i ∈ s, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (add_le_add_right ih _).trans (le_lintegral_add _ _)

/-- Cauchy-Schwarz for the integral over an event. -/
theorem setLIntegral_le_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ≥0∞}
    (hf : Measurable f) {B : Set α} (hB : MeasurableSet B) :
    ∫⁻ x in B, f x ∂μ ≤ (∫⁻ x, f x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) * μ B ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hf.aemeasurable (g := B.indicator 1) (measurable_one.indicator hB).aemeasurable
  have e1 : (fun x => f x) * B.indicator 1 = B.indicator f := by
    funext x
    by_cases hx : x ∈ B <;> simp [hx]
  have e2 : (fun x => (B.indicator (1 : α → ℝ≥0∞)) x ^ (2 : ℝ)) = B.indicator 1 := by
    funext x
    by_cases hx : x ∈ B <;> simp [hx]
  rw [e1, e2, lintegral_indicator hB, lintegral_indicator_one hB] at h
  exact h

theorem prob_mono {ι V : Type*} (W : KilledWalk ι V) (x : V) {A B : Set (List (WalkStep ι V))}
    (h : A ⊆ B) : W.prob x A ≤ W.prob x B := by
  classical
  refine ENNReal.tsum_le_tsum fun l => mul_le_mul_right ?_ _
  dsimp only
  by_cases hl : l ∈ A
  · rw [ite_eq_left hl, ite_eq_left (h hl)]
  · rw [ite_eq_right hl]
    exact zero_le

/-- The box lies in the ellipsoid about each terminal of the cell `0`. -/
theorem mem_ellipsoid_of_mem_exitSet {d n : ℕ} (hd : 1 ≤ d) {A O : Mat d} {a : Fin d → ℝ}
    (hO : IsEigenbasis A O a) {r τ τ₀ : ℝ} (hτ : τ₀ ≤ τ) (hτ1 : 1 ≤ τ)
    (hr : 0 < r) (ha : ∀ i, 10 * d ≤ r * a i) (s : FacePlace d n) {y : Contact d n}
    (hy : y ∈ exitSet O fun i => τ₀ * (r * a i) / (2 * d)) :
    y.point ∈ ellipsoid (Contact.point ((0, s) : Contact d n)) ((τ * r) • A) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hra : ∀ i, 0 < r * a i := fun i => lt_of_lt_of_le (by positivity) (ha i)
  have ha0 : ∀ i, 0 < a i := fun i => pos_of_mul_pos_right (hra i) hr.le
  have hτ0 : 0 < τ := by linarith
  refine eig_mem_ellipsoid hO (mul_pos hτ0 hr) ha0 (c₁ := 1 / (2 * d)) (c₂ := √d / (20 * d))
    ?_ (fun i => ?_) fun i => ?_
  · have h1 : (√(d : ℝ) / (20 * d)) ^ 2 = 1 / (400 * d) := by
      rw [div_pow, Real.sq_sqrt hd0.le]
      field_simp
      ring
    have h2 := add_sq_le (a := 1 / (2 * (d : ℝ))) (b := √(d : ℝ) / (20 * d))
    rw [h1] at h2
    have h3 : (d : ℝ) * (2 * ((1 / (2 * d)) ^ 2 + 1 / (400 * d))) =
        1 / (2 * d) + 1 / 200 := by
      field_simp
      ring
    have h4 : 1 / (2 * (d : ℝ)) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith)
    refine (mul_le_mul_of_nonneg_left h2 hd0.le).trans_lt ?_
    rw [h3]
    linarith
  · have hy' : ∀ i, |(Oᵀ *ᵥ y.point) i| ≤ τ₀ * (r * a i) / (2 * d) := hy
    refine (hy' i).trans ?_
    have h1 : τ₀ * (r * a i) ≤ τ * r * a i := by
      rw [mul_assoc τ]
      exact mul_le_mul_of_nonneg_right hτ (hra i).le
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  · have h1 : ∀ j, |(Contact.point ((0, s) : Contact d n)) j| ≤ 1 / 2 := by
      intro j
      have h := abs_point_sub_le (n := n) (0 : Fin d → ℤ) ⟨s.1, true, s.2⟩ j
      have e : glue (0 : Fin d → ℤ) (⟨s.1, true, s.2⟩ : Terminal d n) = (0, s) := by simp [glue]
      rw [e] at h
      simpa [intVec] using h
    have h2 := vecNormSq_le_of_abs_le h1
    have hO' : Oᵀᵀ * Oᵀ = 1 := by rw [transpose_transpose, eig_mul_transpose hO]
    rw [← vecNormSq_mulVec_of_orthogonal hO'] at h2
    have h3 : |(Oᵀ *ᵥ Contact.point ((0, s) : Contact d n)) i| ≤ √d / 2 := by
      refine abs_le_of_vecNormSq_le (by positivity) (h2.trans_eq ?_) i
      rw [div_pow, div_pow, Real.sq_sqrt hd0.le]
      ring
    refine h3.trans ?_
    have h4 : 10 * (d : ℝ) ≤ τ * r * a i := by
      rw [mul_assoc]
      exact (ha i).trans (le_mul_of_one_le_left (hra i).le hτ1)
    have h5 : √(d : ℝ) / 2 = √d / (20 * d) * (10 * d) := by
      field_simp
      ring
    rw [h5]
    exact mul_le_mul_of_nonneg_left h4 (by positivity)

/-- The number of cells near the box of side `T^p`. -/
theorem card_near_le {d : ℕ} (hd : 1 ≤ d) {X : ℝ} (hX : 1 ≤ X) :
    ((latticeBox (⌈d * X⌉₊ + 1) (0 : Fin d → ℤ)).card : ℝ) ≤ (7 * d) ^ d * X ^ d := by
  rw [W3.card_latticeBox, ← mul_pow]
  push_cast
  refine pow_le_pow_left₀ (by positivity) ?_ d
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 1 ≤ (d : ℝ) * X := one_le_mul_of_one_le_of_one_le hd' hX
  have h2 := Nat.ceil_lt_add_one (a := (d : ℝ) * X) (by linarith)
  linarith

end HDHC.H4

namespace HDHC

theorem EllipsoidExit.proof_of (h17 : LocalMeasurement.Stmt) : EllipsoidExit.Stmt := by
  intro d 𝔟 E₀ β e m₀ hd3 hcomp hth hsh hm₀ hCB s c E M δ w₀ hc hE hM hδ hw₀
  have hd : 1 ≤ d := by omega
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨δ₀, hδ₀⟩ : ∃ δ₀, δ₀ = min δ 1 := ⟨_, rfl⟩
  have hδ00 : 0 < δ₀ := hδ₀ ▸ lt_min hδ one_pos
  have hδ01 : δ₀ ≤ 1 := hδ₀ ▸ min_le_right _ _
  have hδ0δ : δ₀ ≤ δ := hδ₀ ▸ min_le_left _ _
  obtain ⟨q, hq0, hq⟩ := H4.exists_opNorm_L_le hth hsh hc hE
  obtain ⟨cm1, hcm10, hcm1⟩ := W8.lintegral_faceSum_mass_rpow d s (q := 1) le_rfl
  obtain ⟨cm2, hcm20, hcm2⟩ := W8.lintegral_faceSum_mass_rpow d s (q := 2) one_le_two
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = 2 * (7 * d) ^ d * ((2 * (101 * d) + 1) ^ d : ℕ) := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := by rw [hΛ]; positivity
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = ⌈16 * (w₀ + (q + 2) * d + 1) / (3 * δ₀)⌉₊ + 3 := ⟨_, rfl⟩
  have hJ3 : (3 : ℝ) ≤ J := by
    rw [hJ]
    exact_mod_cast Nat.le_add_left 3 _
  have hJw : w₀ + (q + 2) * d + 1 ≤ 3 * δ₀ * J / 16 := by
    have h1 : 16 * (w₀ + (q + 2) * d + 1) / (3 * δ₀) ≤ J := by
      refine (Nat.le_ceil _).trans ?_
      rw [hJ]
      exact_mod_cast Nat.le_add_right _ 3
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨G, hG0, hG⟩ := h17 d 𝔟 E₀ β e m₀ hd3 hcomp hth hsh hm₀ hCB c E hc hE s 0 (δ₀ / 8)
    le_rfl (by positivity)
  obtain ⟨C17, hC170, hC17⟩ := hG (M * (q + 2 + d)) (M * w₀) (by positivity) (by positivity)
  obtain ⟨κs, hκs⟩ : ∃ κs : ℝ, κs = 2 * w₀ * (4 * d * J + G) / δ₀ := ⟨_, rfl⟩
  have hκs0 : 0 ≤ κs := by rw [hκs]; positivity
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = C17 * J / 2 + cm1 + Λ := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, C₂ = cm2 / 2 + C17 / 2 + M * w₀ := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = max (cm1 + κs) (max C₁ C₂ + 1) := ⟨_, rfl⟩
  refine ⟨C, hC ▸ le_trans (add_nonneg hcm10 hκs0) (le_max_left _ _), ?_⟩
  intro n S _ _ V K hn hK F m κ₀ hlev T t ht₀ htT side
  have hK1 : 1 ≤ K := hK.le
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hU := hlev.level.one_le
  have hU0 : 0 < F.U := by linarith
  have hone := hth.one_level β e c E hsh hc hE n S V K hn hK hlev.cellEnv F hlev.level
  obtain ⟨hr1, hUr⟩ := H4.one_le_radius hsh hU hone.1
  obtain ⟨r, hr⟩ : ∃ r, r = F.radius β e E K := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; linarith
  have hUt : F.U ≤ t := hUr.trans ht₀
  have ht1 : 1 ≤ t := hU.trans hUt
  have ht0 : 0 < t := by linarith
  obtain ⟨h2U, hbT⟩ := H4.two_le_timeBound hK hU hM
  have hbT' : 2 * K * F.U ≤ T := hbT
  have hT2 : 2 ≤ T := h2U.trans hbT'
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hE' := hlev.environment
  have hEs : (F.sideEnv V m κ₀ side).IsEnvironment s K F.U := by
    cases side with
    | false => exact hE'
    | true => exact (EnvironmentTranspose.proof d n s S _ K F.U hE').1
  have hlaw : (F.sideEnv V m κ₀ side).law = V.law := by cases side <;> rfl
  have hmass : (F.sideEnv V m κ₀ side).mass = m := by cases side <;> rfl
  have hgood := WalkW7.ae_good hEs
  rw [hlaw, hmass] at hgood
  have hmm : ∀ y, Measurable fun x => m x y := fun y => by
    simpa only [hmass] using hEs.measurable_mass y
  have hm0 : ∀ z, Measurable fun x => ENNReal.ofReal (faceSum z (m x)) := fun z =>
    (Finset.measurable_sum _ fun _ _ => hmm _).ennreal_ofReal
  have hI1 : ∀ z, ∫⁻ x, ENNReal.ofReal (faceSum z (m x)) ∂V.law ≤
      ENNReal.ofReal ((2 * K) ^ cm1) := fun z => by
    have h := hcm1 n S _ K F.U hK1 hEs z
    simpa only [ENNReal.rpow_one, hlaw, hmass] using h
  have hI2 : ∫⁻ x, ENNReal.ofReal (faceSum 0 (m x)) ^ (2 : ℝ) ∂V.law ≤
      ENNReal.ofReal ((2 * K) ^ cm2) := by
    have h := hcm2 n S _ K F.U hK1 hEs 0
    simpa only [hlaw, hmass] using h
  refine (H4.sum_lintegral_le _ _).trans ?_
  have hwalk : ∀ x, (F.sideEnv V m κ₀ side).walk t x =
      fieldWalk (F.sideEnv V m κ₀ side).rateBound ((F.sideEnv V m κ₀ side).field x) (m x) t :=
    fun x => by rw [WalkEnv.walk, hmass]
  -- the exit probability is at most the mass
  have hany : ∀ᵐ x ∂V.law, ∑ a : FacePlace d n, ENNReal.ofReal (m x (0, a)) *
      ((F.sideEnv V m κ₀ side).walk t x).prob (0, a)
        {l | ∃ y ∈ WalkPath.positions (0, a) l, Contact.point y ∉
          ellipsoid (Contact.point (0, a)) ((T ^ δ * √(t / F.U)) • F.A)} ≤
      ENNReal.ofReal (faceSum 0 (m x)) := by
    filter_upwards [hgood] with x hx
    have hmx : ∀ y, 0 ≤ m x y := fun y => (contactArea_pos d n).le.trans (hx.2.area_le y)
    have hW : ((F.sideEnv V m κ₀ side).walk t x).IsAdmissible := by
      have h := W3.isAdmissible_fieldWalk (κ₀ := (F.sideEnv V m κ₀ side).rateBound) hd hx.1 ht0
        hx.2.area_le
      rw [hwalk]
      exact h
    rw [faceSum, ENNReal.ofReal_sum_of_nonneg fun a _ => hmx _]
    refine Finset.sum_le_sum fun a _ => mul_le_of_le_one_right zero_le ?_
    refine (H4.prob_mono _ _ (Set.subset_univ _)).trans ?_
    refine le_trans (le_of_eq ?_) (KilledWalk.tsum_pathWeight hW (0, a)).le
    exact tsum_congr fun l => by simp
  by_cases hbig : 4 * d * J * (2 * K) ^ G ≤ T ^ (δ₀ / 2)
  swap
  · refine (lintegral_mono_ae hany).trans ((hI1 0).trans (ENNReal.ofReal_le_ofReal ?_))
    have h1 : 4 * d * J * (2 * K) ^ G ≤ (2 * K) ^ (4 * d * J + G : ℝ) := by
      rw [Real.rpow_add h2K0]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact W8.le_two_mul_rpow_self (by positivity) hK1
    have h2 : T ^ w₀ ≤ (2 * K) ^ κs := by
      have h3 := Real.rpow_le_rpow (Real.rpow_nonneg hT0.le _) ((not_le.1 hbig).le.trans h1)
        (by positivity : 0 ≤ 2 * w₀ / δ₀)
      rw [← Real.rpow_mul hT0.le, ← Real.rpow_mul h2K0.le] at h3
      have e1 : δ₀ / 2 * (2 * w₀ / δ₀) = w₀ := by field_simp
      have e2 : (4 * d * J + G : ℝ) * (2 * w₀ / δ₀) = κs := by rw [hκs]; ring
      rwa [e1, e2] at h3
    have h4 : (2 * K) ^ cm1 * T ^ w₀ ≤ (2 * K) ^ C := by
      refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
      rw [← Real.rpow_add h2K0]
      exact Real.rpow_le_rpow_of_exponent_le h2K1 (hC ▸ le_max_left _ _)
    rw [Real.rpow_neg hT0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hT0 _)]
    exact h4
  · obtain ⟨B, hBm, hBμ, hB⟩ := H4.exists_event
      (hC17 n S V K hn hK F m κ₀ t hlev hUt (by rwa [neg_zero, Real.rpow_zero, one_mul]) 0)
    obtain ⟨O, a, hO, ha0⟩ := H4.exists_eigenbasis (psdSqrt_posSemidef F.M)
    have hOO := H4.eig_mul_transpose hO
    have hra : ∀ i, 10 * d ≤ r * a i := by
      intro i
      have h1 := H4.eig_le_mul_of_radius hO ha0 hr0.le (ρ := 10 * d * F.U ^ β)
        (by rw [hr]; exact hone.2.1) i
      have hβ : 0 ≤ β := by
        have := hsh.half_lt
        linarith
      exact (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hU hβ)).trans h1
    have haT : ∀ i, a i ≤ T ^ q := by
      intro i
      have h1 : r * a i ≤ T ^ q := by
        refine (H4.eig_mul_le_opNorm hO r i).trans ?_
        rw [hr]
        exact (hq n S V K hn hK hlev.cellEnv F hlev.level).trans
          (Real.rpow_le_rpow (by linarith) hbT' hq0)
      have h2 : 1 ≤ r := by rw [hr]; exact hr1
      exact (le_mul_of_one_le_left (ha0 i) h2).trans h1
    obtain ⟨rt, hrt⟩ : ∃ rt, rt = √(t / F.U) := ⟨_, rfl⟩
    have hrrt : r ≤ rt := by
      rw [hrt]
      refine Real.le_sqrt_of_sq_le ?_
      rw [le_div_iff₀ hU0, hr, mul_comm]
      exact ht₀
    have hrt0 : 0 < rt := lt_of_lt_of_le hr0 hrrt
    have hrtT : rt ≤ T := by
      rw [hrt, Real.sqrt_le_left hT0.le]
      refine (div_le_self ht0.le hU).trans (htT.trans ?_)
      exact le_self_pow₀ hT1 two_ne_zero
    have hrta : ∀ i, 10 * d ≤ rt * a i := fun i =>
      (hra i).trans (mul_le_mul_of_nonneg_right hrrt (ha0 i))
    have hτ0 : 1 ≤ T ^ δ₀ := Real.one_le_rpow hT1 hδ00.le
    obtain ⟨g, hg⟩ : ∃ g, g = (2 * K) ^ G * T ^ (δ₀ / 2) := ⟨_, rfl⟩
    have hg0 : 0 ≤ g := by rw [hg]; positivity
    obtain ⟨step, hstep⟩ : ∃ step : Fin d → ℝ, step = fun i => g * (rt * a i) := ⟨_, rfl⟩
    obtain ⟨R, hR⟩ : ∃ R : Fin d → ℝ, R = fun i => T ^ δ₀ * (rt * a i) / (2 * d) := ⟨_, rfl⟩
    have hstep0 : ∀ i, 0 ≤ step i := fun i => by
      rw [hstep]
      exact mul_nonneg hg0 (mul_nonneg hrt0.le (ha0 i))
    have hJR : ∀ i, J * step i + 200 * d ^ 2 ≤ R i := by
      intro i
      rw [hstep, hR]
      have hx := hrta i
      have hx0 : 0 ≤ rt * a i := (by positivity : (0 : ℝ) ≤ 10 * d).trans hx
      obtain ⟨y, hy⟩ : ∃ y, y = T ^ (δ₀ / 2) := ⟨_, rfl⟩
      have hyy : T ^ δ₀ = y * y := by
        rw [hy, ← Real.rpow_add hT0, add_halves]
      have hy0 : 0 ≤ y := by rw [hy]; positivity
      have h1 : 4 * d * J * (2 * K) ^ G ≤ y := hy ▸ hbig
      have h2 : 12 * (d : ℝ) ≤ y := by
        refine le_trans ?_ h1
        have h3 : (1 : ℝ) ≤ (2 * K) ^ G := Real.one_le_rpow h2K1 hG0
        have h4 : 12 * (d : ℝ) ≤ 4 * d * J := by
          have := mul_le_mul_of_nonneg_left hJ3 (by positivity : (0 : ℝ) ≤ 4 * d)
          linarith
        exact h4.trans (le_mul_of_one_le_right (by positivity) h3)
      dsimp only
      rw [hyy, le_div_iff₀ (by positivity), hg, ← hy]
      have h5 : J * ((2 * K) ^ G * y * (rt * a i)) * (2 * d) ≤ y * y * (rt * a i) / 2 := by
        have h6 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hy0 hx0)
        nlinarith only [h6]
      have h7 : 200 * (d : ℝ) ^ 2 * (2 * d) ≤ y * y * (rt * a i) / 2 := by
        have h8 : 144 * (d : ℝ) ^ 2 ≤ y * y := by
          have := mul_le_mul h2 h2 (by positivity) hy0
          linarith
        have h9 := mul_le_mul h8 hx (by positivity) (mul_nonneg hy0 hy0)
        have h10 : (0 : ℝ) ≤ d ^ 3 := by positivity
        nlinarith only [h9, h10]
      linarith
    have hRT : ∀ i, R i ≤ T ^ (q + 2) := by
      intro i
      rw [hR]
      dsimp only
      have h1 : T ^ δ₀ * (rt * a i) ≤ T ^ (q + 2) := by
        have e1 : T ^ (q + 2) = T * (T * T ^ q) := by
          rw [Real.rpow_add hT0, Real.rpow_two]
          ring
        rw [e1]
        refine mul_le_mul ?_ (mul_le_mul hrtT (haT i) (ha0 i) hT0.le)
          (mul_nonneg hrt0.le (ha0 i)) hT0.le
        exact (Real.rpow_le_rpow_of_exponent_le hT1 hδ01).trans_eq (Real.rpow_one _)
      exact (div_le_self (mul_nonneg (by positivity) (mul_nonneg hrt0.le (ha0 i)))
        (by linarith)).trans h1
    have hJR' : ∀ i, J * step i ≤ T ^ (q + 2) := fun i => by
      have h1 : (0 : ℝ) ≤ 200 * d ^ 2 := by positivity
      linarith [hJR i, hRT i]
    have hX1 : 1 ≤ T ^ (q + 2) := Real.one_le_rpow hT1 (by linarith)
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = latticeBox (⌈d * T ^ (q + 2)⌉₊ + 1) (0 : Fin d → ℤ) := ⟨_, rfl⟩
    have hZsub : cellsMeeting (frameBox O 0 fun i => J * step i) ⊆
        (Z : Set (Fin d → ℤ)) := by
      rw [hZ]
      refine H4.cellsMeeting_frameBox_subset hOO (by positivity) hJR' ?_
      push_cast
      exact add_le_add (Nat.le_ceil _) le_rfl
    obtain ⟨Fc, hFc⟩ : ∃ Fc, Fc = (2 * K) ^ C17 * T ^ (-(3 * δ₀ / 8)) := ⟨_, rfl⟩
    have hFc0 : 0 ≤ Fc := by rw [hFc]; positivity
    have hon : ∀ᵐ x ∂V.law, ∑ a : FacePlace d n, ENNReal.ofReal (m x (0, a)) *
        ((F.sideEnv V m κ₀ side).walk t x).prob (0, a)
          {l | ∃ y ∈ WalkPath.positions (0, a) l, Contact.point y ∉
            ellipsoid (Contact.point (0, a)) ((T ^ δ * √(t / F.U)) • F.A)} ≤
        ENNReal.ofReal (√(T * Fc ^ J)) *
          (ENNReal.ofReal (faceSum 0 (m x)) + ENNReal.ofReal (H4.massNear (m x) Z)) +
          B.indicator (fun x => ENNReal.ofReal (faceSum 0 (m x))) x := by
      filter_upwards [hgood, hany] with x hx hxany
      by_cases hxB : x ∈ B
      · rw [Set.indicator_of_mem hxB]
        exact hxany.trans le_add_self
      rw [Set.indicator_of_notMem hxB, add_zero]
      have hmx : ∀ y, 0 ≤ m x y := fun y => (contactArea_pos d n).le.trans (hx.2.area_le y)
      have hW : ((F.sideEnv V m κ₀ side).walk t x).IsAdmissible := by
        have h := W3.isAdmissible_fieldWalk (κ₀ := (F.sideEnv V m κ₀ side).rateBound) hd hx.1
          ht0 hx.2.area_le
        rw [hwalk]
        exact h
      obtain ⟨v, hv⟩ : ∃ v, v = H4.exitFun (fieldWalk (F.sideEnv V m κ₀ side).rateBound
          ((F.sideEnv V m κ₀ side).field x) (m x) t) (H4.exitSet (n := n) O R) := ⟨_, rfl⟩
      have hv0 : ∀ y, 0 ≤ v y := fun y => hv ▸ H4.exitFun_nonneg _ _ _
      have hmem : (fun x => (F.sideEnv V m κ₀ side).field x) ∈
          ({fun x => F.field x, fun x z => (F.field x z)ᵀ} :
            Set (Sample d S → (Fin d → ℤ) → CellMap d n)) := by
        cases side with
        | false => exact Set.mem_insert _ _
        | true => exact Set.mem_insert_of_mem _ rfl
      have h17x := hB x hxB _ hmem
      have hstepF : ∀ j < J,
          (∀ z ∈ cellsMeeting (frameBox O 0 fun i => ((j + 1 : ℕ) : ℝ) * step i),
            ∀ y : Terminal d n,
              (globalNet ((F.sideEnv V m κ₀ side).field x)).op v (glue z y) +
                t⁻¹ * m x (glue z y) * v (glue z y) = 0) →
          massiveEnergy t ((F.sideEnv V m κ₀ side).field x) (m x) v
              (frameBox O 0 fun i => (j : ℝ) * step i) ≤
            ENNReal.ofReal Fc * massiveEnergy t ((F.sideEnv V m κ₀ side).field x) (m x) v
              (frameBox O 0 fun i => ((j + 1 : ℕ) : ℝ) * step i) := by
        intro j hj heq
        have h1 := h17x O a (fun i => (j : ℝ) * step i) (fun i => ((j + 1 : ℕ) : ℝ) * step i)
          0 (T ^ (δ₀ / 2)) v hO (Real.one_le_rpow hT1 (by positivity))
          (fun i => mul_nonneg (Nat.cast_nonneg _) (hstep0 i))
          (fun i => by
            rw [hstep, hg, hrt]
            push_cast
            refine le_of_eq ?_
            ring)
          (by
            have hP : (0 : ℝ) < (2 * K * t) ^ (M * (q + 2 + d)) :=
              Real.rpow_pos_of_pos (mul_pos h2K0 ht0) _
            refine H4.frameBox_subset_ball hOO hP (R := T ^ (q + 2)) (fun i => ?_) ?_
            · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (hstep0 i)).trans (hJR' i)
            have h2 : T ^ (q + 2 + d) ≤ (2 * K * t) ^ (M * (q + 2 + d)) := by
              rw [show T = (2 * K * F.U) ^ M from rfl, ← Real.rpow_mul (by positivity)]
              exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hUt h2K0.le)
                (by positivity)
            refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by positivity) h2 2)
            rw [Real.rpow_add hT0 (q + 2), mul_pow, mul_comm ((T ^ (q + 2)) ^ 2)]
            refine mul_lt_mul_of_pos_right ?_ (pow_pos (by positivity) 2)
            rw [Real.rpow_natCast]
            have h3 : d < 2 ^ d := Nat.lt_two_pow_self
            have h4 : (d : ℝ) < T ^ d := lt_of_lt_of_le (by exact_mod_cast h3)
              (pow_le_pow_left₀ zero_le_two hT2 d)
            exact h4.trans_le (le_self_pow₀ (one_le_pow₀ hT1) two_ne_zero))
          heq
        refine h1.trans (mul_le_mul_left ?_ _)
        rw [lossFactor, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have e1 : T ^ (-(3 * δ₀ / 8)) = T ^ (δ₀ / 8) * (T ^ (δ₀ / 2))⁻¹ := by
          rw [← Real.rpow_neg hT0.le, ← Real.rpow_add hT0]
          ring_nf
        rw [hFc, e1, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow ht0.le htT (by positivity)) (by positivity)) (by positivity)
      have hsum := H4.sum_exit_le (n := n) hd hx.1 hx.2 ht1 hOO hstep0 hJR hZsub hFc0 hv hstepF
      have hprob : ∀ a' : FacePlace d n, ((F.sideEnv V m κ₀ side).walk t x).prob (0, a')
          {l | ∃ y ∈ WalkPath.positions (0, a') l, Contact.point y ∉
            ellipsoid (Contact.point (0, a')) ((T ^ δ * √(t / F.U)) • F.A)} ≤
          ENNReal.ofReal (v (0, a')) := by
        intro a'
        have e1 : ENNReal.ofReal (v (0, a')) =
            H4.exitProb ((F.sideEnv V m κ₀ side).walk t x) (H4.exitSet O R) (0, a') := by
          rw [← ENNReal.ofReal_toReal (H4.exitProb_ne_top hW (H4.exitSet O R) (0, a')), hv,
            hwalk]
          rfl
        rw [e1]
        refine H4.prob_mono _ _ fun l ⟨y, hy, hne⟩ => ⟨y, hy, fun hmemy => hne ?_⟩
        rw [← hrt]
        rw [hR] at hmemy
        exact H4.mem_ellipsoid_of_mem_exitSet hd hO
          (Real.rpow_le_rpow_of_exponent_le hT1 hδ0δ) (Real.one_le_rpow hT1 hδ.le) hrt0 hrta a'
          hmemy
      have hZ0 : 0 ≤ H4.massNear (m x) Z := Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hmx _
      have hM0 : 0 ≤ faceSum 0 (m x) := Finset.sum_nonneg fun _ _ => hmx _
      rw [← ENNReal.ofReal_add hM0 hZ0, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      refine le_trans ?_ (ENNReal.ofReal_le_ofReal (hsum.trans ?_))
      · rw [ENNReal.ofReal_sum_of_nonneg fun a' _ => mul_nonneg (hmx _) (hv0 _)]
        refine Finset.sum_le_sum fun a' _ => ?_
        rw [ENNReal.ofReal_mul (hmx _)]
        exact mul_le_mul_right (hprob a') _
      · refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (add_nonneg hM0 hZ0)
        exact mul_le_mul_of_nonneg_right htT (pow_nonneg hFc0 _)
    refine (lintegral_mono_ae hon).trans ?_
    have hnm : Measurable fun x => ENNReal.ofReal (H4.massNear (m x) Z) :=
      (Finset.measurable_sum _ fun _ _ => Finset.measurable_sum _ fun _ _ =>
        Finset.measurable_sum _ fun _ _ => hmm _).ennreal_ofReal
    have hsm : Measurable fun x => ENNReal.ofReal (faceSum 0 (m x)) +
        ENNReal.ofReal (H4.massNear (m x) Z) := (hm0 0).add hnm
    rw [lintegral_add_left (hsm.const_mul _), lintegral_const_mul _ hsm,
      lintegral_add_left (hm0 0), lintegral_indicator hBm]
    have hnear : ∫⁻ x, ENNReal.ofReal (H4.massNear (m x) Z) ∂V.law ≤
        ENNReal.ofReal (Z.card * ((2 * (101 * d) + 1) ^ d : ℕ) * (2 * K) ^ cm1) := by
      have h1 : ∀ᵐ x ∂V.law, ENNReal.ofReal (H4.massNear (m x) Z) =
          ∑ z ∈ Z, ∑ z' ∈ latticeBox (101 * d) z, ENNReal.ofReal (faceSum z' (m x)) := by
        filter_upwards [hgood] with x hx
        have hf : ∀ z, 0 ≤ faceSum z (m x) := fun z => Finset.sum_nonneg fun _ _ =>
          (contactArea_pos d n).le.trans (hx.2.area_le _)
        rw [H4.massNear, ENNReal.ofReal_sum_of_nonneg fun z _ =>
          Finset.sum_nonneg fun z' _ => hf _]
        exact Finset.sum_congr rfl fun z _ => ENNReal.ofReal_sum_of_nonneg fun z' _ => hf _
      rw [lintegral_congr_ae h1, lintegral_finsetSum _ fun z _ =>
        Finset.measurable_sum _ fun z' _ => hm0 z']
      have h2 : ∀ z ∈ Z, ∫⁻ x, ∑ z' ∈ latticeBox (101 * d) z, ENNReal.ofReal (faceSum z' (m x))
          ∂V.law ≤ ((2 * (101 * d) + 1) ^ d : ℕ) * ENNReal.ofReal ((2 * K) ^ cm1) := by
        intro z _
        rw [lintegral_finsetSum _ fun z' _ => hm0 z']
        refine (Finset.sum_le_card_nsmul _ _ _ fun z' _ => hI1 z').trans_eq ?_
        rw [W3.card_latticeBox, nsmul_eq_mul]
      refine (Finset.sum_le_card_nsmul _ _ _ h2).trans_eq ?_
      rw [nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, mul_assoc]
    have hmean : ∫⁻ x, ENNReal.ofReal (faceSum 0 (m x)) ∂V.law +
        ∫⁻ x, ENNReal.ofReal (H4.massNear (m x) Z) ∂V.law ≤
        ENNReal.ofReal ((2 * K) ^ (cm1 + Λ) * T ^ ((q + 2) * d)) := by
      refine (add_le_add (hI1 0) hnear).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hXd : (T ^ (q + 2)) ^ d = T ^ ((q + 2) * d) := by
        rw [Real.rpow_mul hT0.le _ (d : ℝ), Real.rpow_natCast]
      have hcard : (Z.card : ℝ) ≤ (7 * d) ^ d * T ^ ((q + 2) * d) := by
        rw [← hXd, hZ]
        exact H4.card_near_le hd hX1
      have hX : 1 ≤ T ^ ((q + 2) * d) := Real.one_le_rpow hT1 (by positivity)
      have h7 : (1 : ℝ) ≤ (7 * d) ^ d := one_le_pow₀ (by linarith)
      have hN : (1 : ℝ) ≤ ((2 * (101 * d) + 1) ^ d : ℕ) := by
        exact_mod_cast Nat.one_le_pow _ _ (by omega)
      have h1 : 1 + (Z.card : ℝ) * ((2 * (101 * d) + 1) ^ d : ℕ) ≤ Λ * T ^ ((q + 2) * d) := by
        have h2 := mul_le_mul_of_nonneg_right hcard
          (Nat.cast_nonneg (α := ℝ) ((2 * (101 * d) + 1) ^ d))
        have h3 : 1 ≤ (7 * d) ^ d * T ^ ((q + 2) * d) * ((2 * (101 * d) + 1) ^ d : ℕ) :=
          one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h7 hX) hN
        rw [hΛ]
        linarith
      have h4 : Λ ≤ (2 * K) ^ Λ := W8.le_two_mul_rpow_self hΛ0 hK1
      rw [Real.rpow_add h2K0]
      calc (2 * K) ^ cm1 + Z.card * ((2 * (101 * d) + 1) ^ d : ℕ) * (2 * K) ^ cm1
          = (2 * K) ^ cm1 * (1 + Z.card * ((2 * (101 * d) + 1) ^ d : ℕ)) := by ring
        _ ≤ (2 * K) ^ cm1 * ((2 * K) ^ Λ * T ^ ((q + 2) * d)) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = _ := by ring
    have hfirst : ENNReal.ofReal (√(T * Fc ^ J)) *
        ENNReal.ofReal ((2 * K) ^ (cm1 + Λ) * T ^ ((q + 2) * d)) ≤
        ENNReal.ofReal ((2 * K) ^ C₁ * T ^ (-w₀)) := by
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), hFc, hC₁, add_assoc]
      exact ENNReal.ofReal_le_ofReal (H4.first_term_le h2K0 hT1 hJw)
    have hsecond : ∫⁻ x in B, ENNReal.ofReal (faceSum 0 (m x)) ∂V.law ≤
        ENNReal.ofReal ((2 * K) ^ C₂ * T ^ (-w₀)) := by
      refine (H4.setLIntegral_le_sqrt (hm0 0) hBm).trans ?_
      have hUt2 : F.U ^ (2 : ℝ) ≤ t := by
        rw [Real.rpow_two, sq]
        refine le_trans ?_ ht₀
        refine mul_le_mul_of_nonneg_left ?_ hU0.le
        have h1 : F.U ^ (1 / 2 : ℝ) ≤ F.radius β e E K :=
          (Real.rpow_le_rpow_of_exponent_le hU hsh.half_lt.le).trans hone.1
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        rwa [← Real.rpow_mul_natCast hU0.le,
          show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one] at h2
      have h5 := ENNReal.rpow_le_rpow hI2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have h6 := ENNReal.rpow_le_rpow hBμ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [hC₂]
      exact (mul_le_mul' h5 h6).trans (H4.second_term_le h2K0 hU0 (by positivity) hw₀.le hUt2)
    refine (add_le_add ((mul_le_mul_right hmean _).trans hfirst) hsecond).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h1 : (2 * K) ^ C₁ ≤ (2 * K) ^ max C₁ C₂ :=
      Real.rpow_le_rpow_of_exponent_le h2K1 (le_max_left _ _)
    have h2 : (2 * K) ^ C₂ ≤ (2 * K) ^ max C₁ C₂ :=
      Real.rpow_le_rpow_of_exponent_le h2K1 (le_max_right _ _)
    have h3 : (2 * K) ^ (max C₁ C₂ + 1) ≤ (2 * K) ^ C :=
      Real.rpow_le_rpow_of_exponent_le h2K1 (hC ▸ le_max_right _ _)
    rw [Real.rpow_add h2K0, Real.rpow_one] at h3
    have h4 := mul_le_mul_of_nonneg_left h2K (Real.rpow_nonneg h2K0.le (max C₁ C₂))
    linarith

end HDHC
