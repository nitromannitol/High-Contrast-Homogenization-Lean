module

public import HDHC.Statements.Walk.Displacement
public import HDHC.Statements.Walk.WalkVariance
public import HDHC.Statements.Walk.WalkInvariance
public import HDHC.Proofs.Walk.AffineEnvironment
public import HDHC.Proofs.Walk.EnergyIdentity.Forms
public import HDHC.Proofs.Walk.Displacement.Transport

/-!
# The displacement identity: proof

Target `HDHC.Displacement.Stmt`. The conditional variance `v` of `f(X_N)` is stationary and bounded
and solves `(𝖠 + μ m) v = μ m φ_t² + 2 Γ(u_t)`; the mean of `𝖠v` is zero and that of `Γ(u_t)` is
`𝒟(u_t)` by mass transport. The reversed walk gives the same number by the reversibility `m_x r*(x,
y) = m_y r(y, x)` and mass transport.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

namespace WalkW7

variable {ι V : Type*} {W : KilledWalk ι V}

/-- The variance is nonnegative. -/
theorem sq_expect_le (hW : W.IsAdmissible) {x : V} {Φ : List (WalkStep ι V) → ℝ}
    (h1 : W.lexpect x (fun l => ENNReal.ofReal |Φ l|) ≠ ∞)
    (h2 : W.lexpect x (fun l => ENNReal.ofReal |Φ l ^ 2|) ≠ ∞) :
    W.expect x Φ ^ 2 ≤ W.expect x fun l => Φ l ^ 2 := by
  set c := W.expect x Φ with hc
  have s1 := summable_pathWeight_mul h1
  have s2 := summable_pathWeight_mul h2
  have s0 := summable_toReal_pathWeight hW x
  have h : 0 ≤ ∑' l, (W.pathWeight x l).toReal * (Φ l - c) ^ 2 :=
    tsum_nonneg fun l => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have h3 : ∑' l, (W.pathWeight x l).toReal * (Φ l - c) ^ 2 =
      (W.expect x fun l => Φ l ^ 2) - 2 * c * c + c ^ 2 := by
    have h4 : ∀ l, (W.pathWeight x l).toReal * (Φ l - c) ^ 2 =
        (W.pathWeight x l).toReal * Φ l ^ 2 - (2 * c) * ((W.pathWeight x l).toReal * Φ l) +
          c ^ 2 * (W.pathWeight x l).toReal := fun l => by ring
    have s3 : Summable fun l => (W.pathWeight x l).toReal * Φ l ^ 2 -
        (2 * c) * ((W.pathWeight x l).toReal * Φ l) := s2.sub (s1.mul_left _)
    rw [tsum_congr h4, s3.tsum_add (s0.mul_left _), s2.tsum_sub (s1.mul_left _), tsum_mul_left,
      tsum_mul_left, tsum_toReal_pathWeight hW, mul_one]
    rfl
  rw [h3] at h
  nlinarith

/-- `r(x, y)`, the law of the end point. -/
theorem lresolvent_eq_tsum (x : V) (g : V → ℝ≥0∞) [DecidableEq V] :
    W.lresolvent g x = ∑' y, W.lresolvent (fun z => if z = y then 1 else 0) x * g y := by
  simp only [KilledWalk.lresolvent, KilledWalk.lexpect, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun l => ?_
  rw [tsum_eq_single (WalkPath.endpoint x l) fun y hy => by simp [Ne.symm hy]]
  simp

/-- `m_x r(x, y) = m_y r*(y, x)`. -/
theorem reversible (hinv : WalkInvariance.Stmt) {ι V : Type} [Countable ι] [Countable V]
    [DecidableEq V] (W : KilledWalk ι V) (hW : W.IsAdmissible) (x y : V) :
    ENNReal.ofReal (W.mass x) * W.lresolvent (fun z => if z = y then 1 else 0) x =
      ENNReal.ofReal (W.mass y) * W.transpose.lresolvent (fun z => if z = x then 1 else 0) y := by
  have h := (hinv ι V W hW).2.2.2.2.1 (fun z => if z = y then 1 else 0)
    (fun z => if z = x then 1 else 0)
  rw [tsum_eq_single x (fun z hz => by simp [hz]), tsum_eq_single y (fun z hz => by simp [hz])]
    at h
  simpa using h

end WalkW7

open WalkW7 in
theorem Displacement.proof_of (hrange : WalkRange.Stmt) (hres : WalkResolvent.Stmt)
    (hce : CellEnergyBound.Stmt) (hgn : GlobalNetwork.Stmt) (hpv : PlateVoltage.Stmt)
    (hmeas : WalkMeasurable.Stmt) (hvar : WalkVariance.Stmt) (hinv : WalkInvariance.Stmt) :
    Displacement.Stmt := by
  classical
  intro d s hd n S _ _ E K U hK hU hE p t ht E' hE'
  have := hE.isProbabilityMeasure
  have ht0 : 0 < t := by linarith
  obtain ⟨c, cq, haff⟩ :=
    (AffineEnvironment.proof_of hrange hres hce hgn hpv hmeas) d s hd
  obtain ⟨hφm, hφs, hudiff, ⟨bφ, hφb⟩, -, -, hslope, -, -⟩ :=
    haff n S E K U hK hU hE p t ht
  set φ : Sample d S → Contact d n → ℝ := E.corr p t with hφ
  set u : Sample d S → Contact d n → ℝ := E.volt p t with hu
  set f : Contact d n → ℝ := fun y => vecDot p y.point with hf
  have hum : ∀ y, Measurable fun x => u x y := measurable_volt hmeas hE p t
  have hfshift : ∀ (a : Fin d → ℤ) (y z : Contact d n),
      f (shiftContact a y) - f (shiftContact a z) = f y - f z := by
    intro a y z
    have h : ∀ w : Contact d n, f (shiftContact a w) = f w + vecDot p (intVec a) := fun w => by
      simp only [hf, point_shiftContact, vecDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [h, h]
    ring
  set F : Contact d n → Contact d n → Sample d S → ℝ≥0∞ := fun y y' x =>
    ENNReal.ofReal (E.mass x y) *
      (E.walk t x).lresolvent (fun z => if z = y' then 1 else 0) y *
      ENNReal.ofReal ((f y' - f y) ^ 2) with hF
  have hFm : ∀ y y', Measurable (F y y') := by
    intro y y'
    refine (((hE.measurable_mass y).ennreal_ofReal).mul ?_).mul_const _
    exact (hmeas (Fin d → ℤ) (Contact d n) (Sample d S) (fun x => E.walk t x) (measurable_rate hE)
      hE.measurable_mass measurable_const measurable_const).2.2.1 y _ fun _ => measurable_const
  have hFs : ∀ (a : Fin d → ℤ) (y y' : Contact d n), ∀ᵐ x ∂E.law,
      F y y' (shiftSample a x) = F (shiftContact a y) (shiftContact a y') x := by
    intro a y y'
    refine ae_of_all _ fun x => ?_
    have h1 := lresolvent_shiftSample hE.mass_shift t a x y
      (fun z => if z = shiftContact a y' then (1 : ℝ≥0∞) else 0)
    simp only [(shiftContact_injective a).eq_iff] at h1
    simp only [hF, h1, hE.mass_shift, hfshift]
  have hLHS : ∀ y : Contact d n, ∀ (W : KilledWalk (Fin d → ℤ) (Contact d n)) (x : Sample d S),
      ENNReal.ofReal (E.mass x y) *
          W.lresolvent (fun z => ENNReal.ofReal ((f z - f y) ^ 2)) y =
        ∑' y', ENNReal.ofReal (E.mass x y) *
          W.lresolvent (fun z => if z = y' then 1 else 0) y *
          ENNReal.ofReal ((f y' - f y) ^ 2) := by
    intro y W x
    rw [lresolvent_eq_tsum, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun y' => (mul_assoc _ _ _).symm
  -- the forward walk
  have hforward : ∑ a : FacePlace d n, ∫⁻ x, ENNReal.ofReal (E.mass x (0, a)) *
        (E.walk t x).lresolvent (fun y => ENNReal.ofReal ((f y - f (0, a)) ^ 2)) (0, a) ∂E.law =
      ENNReal.ofReal (2 * t) * E.slopeEnergy p t := by
    set v : Sample d S → Contact d n → ℝ := fun x y =>
      (E.walk t x).resolvent (fun z => f z ^ 2) y - u x y ^ 2 with hv
    have hvm : ∀ y, Measurable fun x => v x y := fun y =>
      ((hmeas (Fin d → ℤ) (Contact d n) (Sample d S) (fun x => E.walk t x) (measurable_rate hE)
        hE.measurable_mass measurable_const measurable_const).2.2.2 y
          (fun _ l => f (WalkPath.endpoint y l) ^ 2) fun _ => measurable_const).sub
        ((hum y).pow_const 2)
    obtain ⟨c2, hc2, hrng⟩ := lresolvent_growth hrange hd 2
    obtain ⟨cr, hr⟩ := (hrange d 1 hd).1 2
    set B : ℝ := √(vecNormSq p) * √d with hB
    have hfabs : ∀ y : Contact d n, |f y| ≤ B * ‖y.point‖ := fun y => by
      rw [hB, mul_assoc]
      exact abs_vecDot_le p y.point
    have hfbound : ∀ y : Contact d n, |f y ^ 2| ≤ B ^ 2 * (1 + ‖y.point‖) ^ 2 := fun y => by
      rw [abs_pow, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((hfabs y).trans
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) 2
    have hgood : ∀ᵐ x ∂E.law, (E.walk t x).IsAdmissible ∧
        (∀ y, (globalNet (E.field x)).op (v x) y + 1 / t * E.mass x y * v x y =
          1 / t * E.mass x y * φ x y ^ 2 + 2 * (globalNet (E.field x)).gamma (u x) y) ∧
        (∀ y, (E.walk t x).lresolvent (fun z => ENNReal.ofReal ((f z - f y) ^ 2)) y =
          ENNReal.ofReal (v x y + φ x y ^ 2)) ∧
        ∀ y, 0 ≤ v x y ∧ v x y ≤ B ^ 2 * (max cr 0 * t ^ 2) := by
      filter_upwards [ae_good hE] with x hx
      have hW : (E.walk t x).IsAdmissible := fieldWalk_isAdmissible hgn hd hx.1 hx.2 ht0
      have h2 : ∀ y, (E.walk t x).lresolvent (fun z => ENNReal.ofReal |f z ^ 2|) y < ∞ := by
        intro y
        refine lt_of_le_of_lt (b := ENNReal.ofReal (B ^ 2) *
          (E.walk t x).lresolvent (fun z => ENNReal.ofReal ((1 + ‖z.point‖) ^ 2)) y) ?_
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            ((hrng n s.k U E.rateBound _ _ (E.field x) (E.weights x) (E.mass x) hx.1 hx.2 t ht
              y).trans_lt ENNReal.ofReal_lt_top))
        simp only [KilledWalk.lresolvent, KilledWalk.lexpect, ← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun l => ?_
        rw [mul_left_comm (ENNReal.ofReal (B ^ 2)), ← ENNReal.ofReal_mul (sq_nonneg _)]
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hfbound _)) _
      have h3 := hvar (Fin d → ℤ) (Contact d n) (E.walk t x) hW f fun y => by
        refine lt_of_eq_of_lt ?_ (h2 y)
        exact congrArg (fun g => (E.walk t x).lresolvent g y)
          (funext fun z => by rw [abs_of_nonneg (sq_nonneg (f z))])
      have h4 : ∀ y, (E.walk t x).lresolvent (fun z => ENNReal.ofReal ((f z - f y) ^ 2)) y =
          ENNReal.ofReal (v x y + φ x y ^ 2) := fun y => h3.2 y
      refine ⟨hW, h3.1, h4, fun y => ⟨?_, ?_⟩⟩
      · have h5 := sq_expect_le hW (x := y) (Φ := fun l => f (WalkPath.endpoint y l))
          (lresolvent_abs_vecDot_lt_top hrange hd hx.1 hx.2 ht p y).ne (h2 y).ne
        exact sub_nonneg.2 h5
      · have h5 : (E.walk t x).lresolvent (fun z => ENNReal.ofReal ((f z - f y) ^ 2)) y ≤
            ENNReal.ofReal (B ^ 2 * (max cr 0 * t ^ 2)) := by
          have h6 := hr n s.k U E.rateBound _ _ (E.field x) (E.weights x) (E.mass x) hx.1 hx.2 t
            ht y
          rw [lexpectLifetimes_one] at h6
          have h7 : ∀ l : List (WalkStep (Fin d → ℤ) (Contact d n)),
              ENNReal.ofReal ((f (WalkPath.endpoint y l) - f y) ^ 2) ≤
                ENNReal.ofReal (B ^ 2) * ENNReal.ofReal
                  ((1 + (WalkPath.visited Prod.fst y l).ncard +
                    Metric.diam (WalkPath.visited Prod.fst y l)) ^ 2) := by
            intro l
            rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
            refine ENNReal.ofReal_le_ofReal ?_
            have h8 : f (WalkPath.endpoint y l) - f y =
                vecDot p ((WalkPath.endpoint y l).point - y.point) := by
              simp only [hf, vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
            rw [h8, ← sq_abs]
            refine pow_le_pow_left₀ (abs_nonneg _) ((abs_vecDot_le _ _).trans ?_) 2
            rw [← mul_assoc, ← hB]
            refine mul_le_mul_of_nonneg_left ((norm_endpoint_sub_le y l).trans ?_) (by positivity)
            have h9 : (0 : ℝ) ≤ (WalkPath.visited Prod.fst y l).ncard := Nat.cast_nonneg _
            linarith
          refine (ENNReal.tsum_le_tsum fun l => mul_le_mul_right (h7 l) _).trans ?_
          simp only [mul_left_comm ((E.walk t x).pathWeight y _)]
          rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul (p := B ^ 2) (sq_nonneg _)]
          exact mul_le_mul_right (h6.trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))) _
        rw [h4] at h5
        have h10 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h5
        linarith [sq_nonneg (φ x y)]
    set Bv : ℝ := B ^ 2 * (max cr 0 * t ^ 2) with hBv
    have hvbdd : IsBdd E v := ⟨hvm, fun y => ⟨Bv, by
      filter_upwards [hgood] with x hx
      rw [abs_of_nonneg (hx.2.2.2 y).1]
      exact (hx.2.2.2 y).2⟩⟩
    have hφbdd : IsBdd E φ := ⟨hφm, fun y => ⟨bφ, hφb.mono fun x hx => hx y⟩⟩
    have hone : IsBdd E (fun _ _ => (1 : ℝ)) :=
      ⟨fun _ => measurable_const, fun _ => ⟨1, ae_of_all _ fun _ => by simp⟩⟩
    -- the variance is stationary
    have hvs : IsStationaryFun E.law v := by
      intro a
      have h1 := (measurePreserving_shift hE a).quasiMeasurePreserving.ae hgood
      filter_upwards [hgood, h1, hφs a] with x hx hx' hφx y
      have h2 := lresolvent_shiftSample hE.mass_shift t a x y
        (fun z => ENNReal.ofReal ((f z - f (shiftContact a y)) ^ 2))
      simp only [hfshift] at h2
      rw [hx'.2.2.1 y, hx.2.2.1 (shiftContact a y), hφx y] at h2
      have h3 := (ENNReal.ofReal_eq_ofReal_iff
        (add_nonneg (hx'.2.2.2 y).1 (by rw [← hφx y]; exact sq_nonneg _))
        (add_nonneg (hx.2.2.2 _).1 (sq_nonneg _))).1 h2
      linarith
    have hvdiff : HasStationaryDiff E.law v := by
      intro a
      filter_upwards [hvs a] with x hx y y'
      rw [hx y, hx y']
    have hvmem : ∀ y, MemLp (fun x => v x y) 2 E.law := fun y => by
      obtain ⟨b, hb⟩ := hvbdd.bound y
      exact MemLp.of_bound (hvm y).aestronglyMeasurable b hb
    have hparts := ((StationaryParts.proof_of hgn) d s hd n S E K U hK hU hE (fun _ _ => 1)
      (fun _ => memLp_const 1) (fun _ => ae_of_all _ fun _ _ => rfl)).2 v hvdiff
      (fun a b => (hvmem _).sub (hvmem _))
    set Av : Sample d S → ℝ := fun x =>
      faceSum 0 fun y => (1 : ℝ) * (globalNet (E.field x)).op (v x) y with hAv
    have hAvi : Integrable Av E.law := hparts.1
    have hAv0 : ∫ x, Av x ∂E.law = 0 := by
      refine hparts.2.trans (integral_eq_zero_of_ae ?_)
      filter_upwards [ae_isNetwork hE] with x hx
      have h2 : ∀ w : Terminal d n → ℝ, (E.map (x 0) *ᵥ w) ⬝ᵥ (fun _ => (1 : ℝ)) = 0 := by
        intro w
        simp only [dotProduct, mulVec, mul_one]
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun c _ => by rw [← Finset.sum_mul, (hx 0).col_sum, zero_mul]
      exact h2 _
    -- the mean of `Γ(u)` is `𝒟(u)`
    set G : (Fin d → ℤ) × Unit → Contact d n → Sample d S → ℝ≥0∞ := fun c y x =>
      ∑' y', ENNReal.ofReal (1 / 2 * ((globalNet (E.field x)).rate c.1 y y' : ℝ) *
        (u x y - u x y') ^ 2) with hG
    have hGm : ∀ c y, Measurable (G c y) := fun c y => Measurable.tsum fun y' =>
      ((((measurable_rate hE c.1 y y').coe_nnreal_real).const_mul _).mul
        (((hum y).sub (hum y')).pow_const 2)).ennreal_ofReal
    have hGs : ∀ (a : Fin d → ℤ) (c : (Fin d → ℤ) × Unit) (y : Contact d n), ∀ᵐ x ∂E.law,
        G c y (shiftSample a x) = G (c.1 + a, c.2) (shiftContact a y) x := by
      intro a c y
      filter_upwards [hudiff a] with x hx
      simp only [hG]
      rw [← (shiftContactEquiv a).tsum_eq (fun y' => ENNReal.ofReal (1 / 2 *
        ((globalNet (E.field x)).rate (c.1 + a) (shiftContact a y) y' : ℝ) *
          (u x (shiftContact a y) - u x y') ^ 2))]
      refine tsum_congr fun y' => ?_
      rw [shiftContactEquiv_apply, rate_shiftSample, hx y y']
    have hgam : ∫⁻ x, ENNReal.ofReal (faceSum 0 fun y => (globalNet (E.field x)).gamma (u x) y)
        ∂E.law = E.meanEnergy u := by
      have h1 : ∀ᵐ x ∂E.law,
          ENNReal.ofReal (faceSum 0 fun y => (globalNet (E.field x)).gamma (u x) y) =
            ∑ a : FacePlace d n, ∑' z, G (z, ()) (0, a) x := by
        filter_upwards [ae_isNetwork hE] with x hx
        have hreg := (hgn d n hd (E.field x) hx).1
        have h0 : ∀ y, 0 ≤ (globalNet (E.field x)).gamma (u x) y := fun y =>
          mul_nonneg (by norm_num)
            (tsum_nonneg fun e => mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _))
        rw [faceSum, ENNReal.ofReal_sum_of_nonneg fun a _ => h0 _]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hsum : Summable fun e : (Fin d → ℤ) × Contact d n => 1 / 2 *
            (((globalNet (E.field x)).rate e.1 (0, a) e.2 : ℝ) *
              (u x (0, a) - u x e.2) ^ 2) := by
          refine summable_of_hasFiniteSupport ((hreg.finite_out (0, a)).subset fun e he h0 =>
            he ?_)
          simp [h0]
        rw [RateNetwork.gamma, ← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
          (fun e => mul_nonneg (by norm_num)
            (mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _))) hsum, ENNReal.tsum_prod']
        refine tsum_congr fun z => tsum_congr fun y' => ?_
        rw [mul_assoc]
      have h2 : ∀ᵐ x ∂E.law, ∑' y : Contact d n, G (0, ()) y x =
          ENNReal.ofReal (cellE (E.field x) 0 (u x)) := by
        filter_upwards [ae_isNetwork hE] with x hx
        rw [← (hgn d n hd (E.field x) hx).2.2.2.1 (u x) 0, RateNetwork.cellEnergy]
        exact (ENNReal.tsum_prod' (f := fun q : Contact d n × Contact d n =>
          ENNReal.ofReal (1 / 2 * ((globalNet (E.field x)).rate 0 q.1 q.2 : ℝ) *
            (u x q.1 - u x q.2) ^ 2))).symm
      rw [lintegral_congr_ae h1, lintegral_finsetSum _ fun a _ =>
        Measurable.tsum fun z => hGm _ _]
      have h3 : ∀ a : FacePlace d n, ∫⁻ x, ∑' z, G (z, ()) (0, a) x ∂E.law =
          ∑' z, ∫⁻ x, G (0, ()) (z, a) x ∂E.law := fun a => by
        rw [lintegral_tsum fun z => (hGm _ _).aemeasurable]
        exact (tsum_lintegral_transport hE G hGm hGs () a).symm
      rw [Finset.sum_congr rfl fun a _ => h3 a, WalkEnv.meanEnergy, ← lintegral_congr_ae h2,
        lintegral_tsum fun y => (hGm _ _).aemeasurable, ENNReal.tsum_prod', ENNReal.tsum_comm,
        tsum_fintype]
    have hufin : E.meanEnergy u < ∞ := lt_of_le_of_lt le_self_add hslope
    set Γ : Sample d S → ℝ := fun x => faceSum 0 fun y => (globalNet (E.field x)).gamma (u x) y
      with hΓ
    have hΓm : Measurable Γ := by
      simp only [hΓ, faceSum, RateNetwork.gamma]
      refine Finset.measurable_sum _ fun a _ => (Measurable.tsum fun e => ?_).const_mul _
      exact ((measurable_rate hE e.1 _ e.2).coe_nnreal_real).mul
        (((hum _).sub (hum _)).pow_const 2)
    have hΓ0 : ∀ x, 0 ≤ Γ x := fun x => Finset.sum_nonneg fun a _ => mul_nonneg (by norm_num)
      (tsum_nonneg fun e => mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _))
    have hΓi : Integrable Γ E.law :=
      (lintegral_ofReal_ne_top_iff_integrable hΓm.aestronglyMeasurable (ae_of_all _ hΓ0)).1
        (hgam.trans_ne hufin.ne)
    set D : ℝ := ∫ x, Γ x ∂E.law with hD
    have hD0 : 0 ≤ D := integral_nonneg hΓ0
    have hDe : E.meanEnergy u = ENNReal.ofReal D := by
      rw [← hgam, hD, ofReal_integral_eq_lintegral_ofReal hΓi (ae_of_all _ hΓ0)]
    -- integration of the equation
    set Mv : Sample d S → ℝ := fun x => faceSum 0 fun y => E.mass x y * v x y * 1 with hMv
    set Mφ : Sample d S → ℝ := fun x => faceSum 0 fun y => E.mass x y * φ x y * φ x y with hMφ
    have hMvi : Integrable Mv E.law := integrable_bil hE hK hvbdd hone
    have hMφi : Integrable Mφ E.law := integrable_bil hE hK hφbdd hφbdd
    have heq : ∫ x, Av x ∂E.law + t⁻¹ * ∫ x, Mv x ∂E.law =
        t⁻¹ * ∫ x, Mφ x ∂E.law + 2 * D := by
      have h1 : (fun x => Av x + t⁻¹ * Mv x) =ᵐ[E.law] fun x => t⁻¹ * Mφ x + 2 * Γ x := by
        filter_upwards [hgood] with x hx
        simp only [hAv, hMv, hMφ, hΓ, faceSum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        have h2 := hx.2.1 (0, a)
        rw [one_div] at h2
        linear_combination h2
      have h3 := integral_congr_ae h1
      rwa [integral_add hAvi (hMvi.const_mul _), integral_add (hMφi.const_mul _)
        (hΓi.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul] at h3
    rw [hAv0, zero_add] at heq
    have hbv : 0 ≤ ∫ x, Mv x ∂E.law := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hgood, ae_good hE] with x hx hg
      refine Finset.sum_nonneg fun a _ => ?_
      dsimp only
      rw [mul_one]
      exact mul_nonneg (mass_nonneg_of_speedMass hg.2 _) (hx.2.2.2 _).1
    have hbφ : 0 ≤ ∫ x, Mφ x ∂E.law := bil_self_nonneg hE φ
    have hleft : ∑ a : FacePlace d n, ∫⁻ x, ENNReal.ofReal (E.mass x (0, a)) *
          (E.walk t x).lresolvent (fun y => ENNReal.ofReal ((f y - f (0, a)) ^ 2)) (0, a)
          ∂E.law = ENNReal.ofReal (∫ x, Mv x ∂E.law + ∫ x, Mφ x ∂E.law) := by
      have hsum : Integrable (fun x => Mv x + Mφ x) E.law := hMvi.add hMφi
      have h0 : ∀ᵐ x ∂E.law, 0 ≤ Mv x + Mφ x := by
        filter_upwards [hgood, ae_good hE] with x hx hg
        refine add_nonneg (Finset.sum_nonneg fun a _ => ?_) (Finset.sum_nonneg fun a _ => ?_)
        · dsimp only
          rw [mul_one]
          exact mul_nonneg (mass_nonneg_of_speedMass hg.2 _) (hx.2.2.2 _).1
        · dsimp only
          rw [mul_assoc]
          exact mul_nonneg (mass_nonneg_of_speedMass hg.2 _) (mul_self_nonneg _)
      rw [← integral_add hMvi hMφi, ofReal_integral_eq_lintegral_ofReal hsum h0,
        ← lintegral_finsetSum _ fun a _ => ?_]
      · refine lintegral_congr_ae ?_
        filter_upwards [hgood, ae_good hE] with x hx hg
        have h1 : ∀ a : FacePlace d n, ENNReal.ofReal (E.mass x (0, a)) *
              (E.walk t x).lresolvent (fun y => ENNReal.ofReal ((f y - f (0, a)) ^ 2)) (0, a) =
            ENNReal.ofReal (E.mass x (0, a) * v x (0, a) * 1 +
              E.mass x (0, a) * φ x (0, a) * φ x (0, a)) := by
          intro a
          rw [hx.2.2.1, ← ENNReal.ofReal_mul (mass_nonneg_of_speedMass hg.2 _)]
          exact congrArg _ (by ring)
        rw [Finset.sum_congr rfl fun a _ => h1 a, ← ENNReal.ofReal_sum_of_nonneg fun a _ => ?_]
        · exact congrArg _ Finset.sum_add_distrib
        · rw [mul_one, mul_assoc (E.mass x (0, a))]
          exact add_nonneg
            (mul_nonneg (mass_nonneg_of_speedMass hg.2 _) (hx.2.2.2 _).1)
            (mul_nonneg (mass_nonneg_of_speedMass hg.2 _) (mul_self_nonneg _))
      · simp only [hLHS]
        exact Measurable.tsum fun y' => hFm _ _
    have he : E.slopeEnergy p t = ENNReal.ofReal (D + t⁻¹ * ∫ x, Mφ x ∂E.law) := by
      rw [WalkEnv.slopeEnergy, ← hu, ← hφ, hDe, meanSq_eq hE hK hφbdd,
        ← ENNReal.ofReal_mul (inv_nonneg.2 ht0.le)]
      exact (ENNReal.ofReal_add hD0 (mul_nonneg (inv_nonneg.2 ht0.le) hbφ)).symm
    rw [hleft, he, ← ENNReal.ofReal_mul (by positivity)]
    refine congrArg _ ?_
    have h4 : ∫ x, Mv x ∂E.law = ∫ x, Mφ x ∂E.law + 2 * t * D := by
      have h5 := congrArg (fun r => t * r) heq
      simp only [mul_add, ← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul] at h5
      linear_combination h5
    have h6 : 2 * t * (t⁻¹ * ∫ x, Mφ x ∂E.law) = 2 * ∫ x, Mφ x ∂E.law := by
      rw [mul_assoc, ← mul_assoc t, mul_inv_cancel₀ ht0.ne', one_mul]
    rw [mul_add, h6, h4]
    ring
  -- the two orientations
  rcases hE' with rfl | hE'
  · exact hforward
  rw [Set.mem_singleton_iff] at hE'
  subst hE'
  refine Eq.trans ?_ hforward
  have hrev : ∀ᵐ x ∂E.law, ∀ y y' : Contact d n, ENNReal.ofReal (E.mass x y) *
        (E.transpose.walk t x).lresolvent (fun z => if z = y' then 1 else 0) y *
        ENNReal.ofReal ((f y' - f y) ^ 2) = F y' y x := by
    filter_upwards [ae_good hE] with x hx y y'
    have hW : (E.walk t x).IsAdmissible := fieldWalk_isAdmissible hgn hd hx.1 hx.2 ht0
    have htr : E.transpose.walk t x = (E.walk t x).transpose := by
      have h := (hgn d n hd (E.field x) fun z => (hx.1.regular z).isNetwork).2.1
      change (⟨globalNet (fun z => (E.field x z)ᵀ), E.mass x, 2 * E.rateBound, t⟩ :
        KilledWalk (Fin d → ℤ) (Contact d n)) =
          ⟨(globalNet (E.field x)).transpose, E.mass x, 2 * E.rateBound, t⟩
      rw [h]
    have h1 := reversible hinv (E.walk t x) hW y' y
    change ENNReal.ofReal (E.mass x y') *
        (E.walk t x).lresolvent (fun z => if z = y then 1 else 0) y' =
      ENNReal.ofReal (E.mass x y) *
        (E.walk t x).transpose.lresolvent (fun z => if z = y' then 1 else 0) y at h1
    rw [htr, ← h1]
    simp only [hF]
    exact congrArg _ (congrArg _ (by ring))
  have h1 : ∀ a : FacePlace d n, ∫⁻ x, ENNReal.ofReal (E.mass x (0, a)) *
        (E.transpose.walk t x).lresolvent
          (fun y => ENNReal.ofReal ((f y - f (0, a)) ^ 2)) (0, a) ∂E.law =
      ∑ b : FacePlace d n, ∑' z, ∫⁻ x, F (z, b) (0, a) x ∂E.law := by
    intro a
    have h2 : ∫⁻ x, ENNReal.ofReal (E.mass x (0, a)) * (E.transpose.walk t x).lresolvent
          (fun y => ENNReal.ofReal ((f y - f (0, a)) ^ 2)) (0, a) ∂E.law =
        ∫⁻ x, ∑' y, F y (0, a) x ∂E.law := by
      refine lintegral_congr_ae (hrev.mono fun x hx => ?_)
      dsimp only
      rw [hLHS]
      exact tsum_congr fun y' => hx _ _
    rw [h2, lintegral_tsum fun y => (hFm _ _).aemeasurable, ENNReal.tsum_prod',
      ENNReal.tsum_comm, tsum_fintype]
  have h2 : ∀ a : FacePlace d n, ∫⁻ x, ENNReal.ofReal (E.mass x (0, a)) *
        (E.walk t x).lresolvent (fun y => ENNReal.ofReal ((f y - f (0, a)) ^ 2)) (0, a) ∂E.law =
      ∑ b : FacePlace d n, ∑' z, ∫⁻ x, F (0, a) (z, b) x ∂E.law := by
    intro a
    simp only [hLHS]
    rw [lintegral_tsum fun y => (hFm _ _).aemeasurable, ENNReal.tsum_prod', ENNReal.tsum_comm,
      tsum_fintype]
  change ∑ a : FacePlace d n, ∫⁻ x, ENNReal.ofReal (E.mass x (0, a)) *
      (E.transpose.walk t x).lresolvent
        (fun y => ENNReal.ofReal ((f y - f (0, a)) ^ 2)) (0, a) ∂E.law = _
  rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_congr rfl fun a _ => h2 a,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  exact (tsum_lintegral_transport hE F hFm (fun c y y' => hFs c y y') a b).symm

end HDHC
