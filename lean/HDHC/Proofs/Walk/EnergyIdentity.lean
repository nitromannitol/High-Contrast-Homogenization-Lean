module

public import HDHC.Statements.Walk.EnergyIdentity
public import HDHC.Proofs.Walk.AffineEnvironment
public import HDHC.Proofs.Walk.EnergyIdentity.Forms

/-!
# The energy identity for the increments: proof

Target `HDHC.EnergyIdentity.Stmt`. The increment `v_j` satisfies `𝖠v_j = -T_j⁻¹ m (2 v_j - φ_j)`;
pairing with `v_j` by stationary integration by parts and completing the square gives the identity.
The other clauses are the triangle inequalities for `[·²]_m` and `𝒟`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

namespace WalkW7

variable {d n : ℕ} {A : (Fin d → ℤ) → CellMap d n}

theorem op_sub_of_isRegular {ι V : Type*} {L : RateNetwork ι V} (hL : L.IsRegular) (u v : V → ℝ)
    (x : V) : L.op (fun y => u y - v y) x = L.op u x - L.op v x := by
  have h : ∀ w : V → ℝ, Summable fun e : ι × V => (L.rate e.1 x e.2 : ℝ) * (w x - w e.2) := by
    intro w
    refine summable_of_hasFiniteSupport ((hL.finite_out x).subset fun e he h0 => he ?_)
    simp [h0]
  rw [RateNetwork.op, RateNetwork.op, RateNetwork.op, ← (h u).tsum_sub (h v)]
  exact tsum_congr fun e => by ring

end WalkW7

open WalkW7 in
theorem EnergyIdentity.proof_of (hrange : WalkRange.Stmt) (hres : WalkResolvent.Stmt)
    (hce : CellEnergyBound.Stmt) (hgn : GlobalNetwork.Stmt) (hpv : PlateVoltage.Stmt)
    (hmeas : WalkMeasurable.Stmt) : EnergyIdentity.Stmt := by
  intro d s hd n S _ _ E K U hK hU hE p T₀ hT
  have := hE.isProbabilityMeasure
  obtain ⟨c, cq, haff⟩ :=
    (AffineEnvironment.proof_of hrange hres hce hgn hpv hmeas) d s hd
  set T : ℕ → ℝ := dyadicTime T₀ with hTdef
  have hT1 : ∀ j, 1 ≤ T j := fun j => one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hT
  have hT0 : ∀ j, 0 < T j := fun j => lt_of_lt_of_le one_pos (hT1 j)
  have hT00 : T 0 = T₀ := by simp [hTdef, dyadicTime]
  have hTs : ∀ j, T (j + 1) = 2 * T j := fun j => by simp only [hTdef, dyadicTime, pow_succ]; ring
  have H := fun j => haff n S E K U hK hU hE p (T j) (hT1 j)
  set φ : ℕ → Sample d S → Contact d n → ℝ := fun j => E.corr p (T j) with hφ
  set u : ℕ → Sample d S → Contact d n → ℝ := fun j => E.volt p (T j) with hu
  set v : ℕ → Sample d S → Contact d n → ℝ := E.increment p T₀ with hv
  have hv0 : v 0 = φ 0 := by simp only [hv, WalkEnv.increment, hφ, hT00]
  have hvs : ∀ j, v (j + 1) = fun x y => φ (j + 1) x y - φ j x y := fun j => rfl
  have hφb : ∀ j, IsBdd E (φ j) := fun j =>
    ⟨(H j).1, fun y => by
      obtain ⟨b, hb⟩ := (H j).2.2.2.1
      exact ⟨b, hb.mono fun x hx => hx y⟩⟩
  have hvb : ∀ j, IsBdd E (v j) := by
    rintro (_ | j)
    · rw [hv0]; exact hφb 0
    · rw [hvs]; exact (hφb _).sub (hφb _)
  have hub : ∀ j, IsBdd E (u j) := by
    intro j
    have h : u j = fun x y => φ j x y + vecDot p y.point := by
      funext x y
      simp only [hu, hφ, WalkEnv.corr, sub_add_cancel]
    refine h ▸ ⟨fun y => ((hφb j).meas y).add_const _, fun y => ?_⟩
    obtain ⟨b, hb⟩ := (hφb j).bound y
    exact ⟨b + |vecDot p y.point|, hb.mono fun x hx =>
      (abs_add_le _ _).trans (add_le_add hx le_rfl)⟩
  -- the equation
  have hop : ∀ j, ∀ᵐ x ∂E.law, ∀ y, (globalNet (E.field x)).op (u j x) y =
      -((T j)⁻¹ * E.mass x y * φ j x y) := by
    intro j
    filter_upwards [ae_good hE] with x hx y
    exact op_affineVolt hrange hres hgn hd hx.1 hx.2 (hT1 j) p y
  have hopv : ∀ j, ∀ᵐ x ∂E.law, ∀ y, (globalNet (E.field x)).op (v (j + 1) x) y =
      -((T (j + 1))⁻¹ * E.mass x y * (φ (j + 1) x y - 2 * φ j x y)) := by
    intro j
    filter_upwards [hop j, hop (j + 1), ae_isNetwork hE] with x h1 h2 hx y
    have h3 : v (j + 1) x = fun y => u (j + 1) x y - u j x y := by
      funext y
      simp only [hvs, hu, hφ, WalkEnv.corr]
      ring
    have hreg := (hgn d n hd (E.field x) hx).1
    have h4 : (T j)⁻¹ = 2 * (T (j + 1))⁻¹ := by
      rw [hTs, mul_inv, ← mul_assoc, mul_inv_cancel₀ (two_ne_zero' ℝ), one_mul]
    rw [h3, op_sub_of_isRegular hreg, h1, h2, h4]
    ring
  -- the identity
  have hid : ∀ j, T j * den E (v (j + 1)) (v (j + 1)) +
      bil E (fun x y => v (j + 1) x y - φ (j + 1) x y / 4)
        (fun x y => v (j + 1) x y - φ (j + 1) x y / 4) =
      bil E (φ (j + 1)) (φ (j + 1)) / 16 := by
    intro j
    set w := v (j + 1) with hw
    set f := φ (j + 1) with hf
    have hwb : IsBdd E w := hvb _
    have hfb : IsBdd E f := hφb _
    have hwst : IsStationaryFun E.law w := by
      intro a
      filter_upwards [(H j).2.1 a, (H (j + 1)).2.1 a] with x h1 h2 y
      exact congrArg₂ (fun a b : ℝ => a - b) (h2 y) (h1 y)
    have hwdiff : HasStationaryDiff E.law w := by
      intro a
      filter_upwards [hwst a] with x hx y y'
      rw [hx y, hx y']
    have hwmem : ∀ y, MemLp (fun x => w x y) 2 E.law := by
      intro y
      obtain ⟨b, hb⟩ := hwb.bound y
      exact MemLp.of_bound (hwb.meas y).aestronglyMeasurable b hb
    have hcell : ∀ a b, MemLp (fun x => cellVolt (w x) 0 a - cellVolt (w x) 0 b) 2 E.law :=
      fun a b => (hwmem _).sub (hwmem _)
    have hparts := ((StationaryParts.proof_of hgn) d s hd n S E K U hK hU hE w hwmem hwst).2
      w hwdiff hcell
    have h1 : ∫ x, faceSum 0 (fun y => w x y * (globalNet (E.field x)).op (w x) y) ∂E.law =
        den E w w := by
      rw [hparts.2]
      exact integral_congr_ae (ae_of_all _ fun x => dotProduct_comm _ _)
    have h2 : ∫ x, faceSum 0 (fun y => w x y * (globalNet (E.field x)).op (w x) y) ∂E.law =
        -(T (j + 1))⁻¹ * (2 * bil E w w - bil E f w) := by
      have h3 : (fun x => faceSum 0 fun y => w x y * (globalNet (E.field x)).op (w x) y)
          =ᵐ[E.law] fun x => -(T (j + 1))⁻¹ *
            (2 * (faceSum 0 fun y => E.mass x y * w x y * w x y) -
              faceSum 0 fun y => E.mass x y * f x y * w x y) := by
        filter_upwards [hopv j] with x hx
        simp only [faceSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hw, hx]
        have h4 : φ j x (0, y) = f x (0, y) - w x (0, y) := by
          simp only [hf, hw, hvs, sub_sub_cancel]
        rw [h4, ← hw, ← hf]
        ring
      have i1 := (integrable_bil hE hK hwb hwb).const_mul 2
      have i2 := integrable_bil hE hK hfb hwb
      rw [integral_congr_ae h3, integral_const_mul, integral_sub i1 i2, integral_const_mul]
      rfl
    have h3 : bil E (fun x y => w x y - f x y / 4) (fun x y => w x y - f x y / 4) =
        bil E f f / 16 - bil E f w / 2 + bil E w w := by
      have h4 : (fun x y => w x y - f x y / 4) = fun x y => (-(1 / 4) : ℝ) * f x y + w x y := by
        funext x y; ring
      rw [h4, bil_quadratic hE hK hfb hwb]
      ring
    have h5 : T (j + 1) * den E w w = -(2 * bil E w w - bil E f w) := by
      rw [← h1, h2, ← mul_assoc, mul_neg, mul_inv_cancel₀ (hT0 (j + 1)).ne', neg_one_mul]
    rw [hTs] at h5
    rw [h3]
    linear_combination h5 / 2
  -- the triangle inequalities
  have hN : ∀ j, √(bil E (φ j) (φ j)) ≤ ∑ i ∈ Finset.range (j + 1), √(bil E (v i) (v i)) := by
    intro j
    induction j with
    | zero => simp [hv0]
    | succ j ih =>
      have h : φ (j + 1) = fun x y => φ j x y + v (j + 1) x y := by
        funext x y
        simp only [hvs]
        ring
      rw [Finset.sum_range_succ]
      refine le_trans ?_ (add_le_add_left ih _)
      conv_lhs => rw [h]
      exact sqrt_bil_add_le hE hK (hφb j) (hvb _)
  have hD : ∀ j, √(den E (u j) (u j)) ≤
      √(den E (u 0) (u 0)) + ∑ i ∈ Finset.Icc 1 j, √(den E (v i) (v i)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h : u (j + 1) = fun x y => u j x y + v (j + 1) x y := by
        funext x y
        simp only [hvs, hu, hφ, WalkEnv.corr]
        ring
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 j), ← add_assoc]
      refine le_trans ?_ (add_le_add_left ih _)
      conv_lhs => rw [h]
      exact sqrt_den_add_le hE (hub j) (hvb _)
  -- translation into `[0, ∞]`
  have hx : ∀ j, E.corrLevel p T₀ j = ENNReal.ofReal ((T j)⁻¹ * bil E (φ j) (φ j)) := by
    intro j
    rw [WalkEnv.corrLevel, meanSq_eq hE hK (hφb j), ← ENNReal.ofReal_mul (inv_nonneg.2 (hT0 j).le)]
  have hV : ∀ j, E.incrLevel p T₀ j = ENNReal.ofReal ((T j)⁻¹ * bil E (v j) (v j)) := by
    intro j
    rw [WalkEnv.incrLevel, meanSq_eq hE hK (hvb j), ← ENNReal.ofReal_mul (inv_nonneg.2 (hT0 j).le)]
  have hslope : ∀ j, E.slopeEnergy p (T j) =
      ENNReal.ofReal (den E (u j) (u j)) + E.corrLevel p T₀ j := fun j => by
    rw [WalkEnv.slopeEnergy, meanEnergy_eq hE (hub j)]
    rfl
  have hden0 : ∀ w, 0 ≤ den E w w := den_self_nonneg hE
  have hbil0 : ∀ w, 0 ≤ bil E w w := bil_self_nonneg hE
  have hsqrt : ∀ a : ℝ, 0 ≤ a → ENNReal.ofReal a ^ (1 / 2 : ℝ) = ENNReal.ofReal (√a) := by
    intro a ha
    rw [ENNReal.ofReal_rpow_of_nonneg ha (by norm_num), ← Real.sqrt_eq_rpow]
  refine ⟨fun j => ?_, fun j hj => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, ?_⟩
  · have hwb : IsBdd E (fun x y => v (j + 1) x y - φ (j + 1) x y / 4) := by
      have h : (fun x y => v (j + 1) x y - φ (j + 1) x y / 4) =
          fun x y => v (j + 1) x y - (1 / 4 : ℝ) * φ (j + 1) x y := by funext x y; ring
      exact h ▸ (hvb _).sub ((hφb _).const_mul _)
    change ENNReal.ofReal (T j) * E.meanEnergy (v (j + 1)) +
        E.meanSq (fun x y => v (j + 1) x y - φ (j + 1) x y / 4) = E.meanSq (φ (j + 1)) / 16
    rw [meanEnergy_eq hE (hvb _), meanSq_eq hE hK hwb, meanSq_eq hE hK (hφb _),
      ← ENNReal.ofReal_mul (hT0 j).le,
      ← ENNReal.ofReal_add (mul_nonneg (hT0 j).le (hden0 _)) (hbil0 _), hid j,
      ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    change E.meanEnergy (v (i + 1)) ≤ E.corrLevel p T₀ (i + 1) / 8
    rw [meanEnergy_eq hE (hvb _), hx, ← ENNReal.ofReal_ofNat 8,
      ← ENNReal.ofReal_div_of_pos (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : T i * den E (v (i + 1)) (v (i + 1)) ≤ bil E (φ (i + 1)) (φ (i + 1)) / 16 := by
      linarith [hid i, hbil0 (fun x y => v (i + 1) x y - φ (i + 1) x y / 4)]
    have h2 : (T (i + 1))⁻¹ * bil E (φ (i + 1)) (φ (i + 1)) / 8 =
        bil E (φ (i + 1)) (φ (i + 1)) / 16 / T i := by
      rw [hTs]; field_simp; ring
    rw [h2, le_div_iff₀ (hT0 i), mul_comm]
    exact h1
  · set f := φ (j + 1) with hf
    set g := φ j with hg
    have hfb : IsBdd E f := hφb _
    have hgb : IsBdd E g := hφb _
    set F : Sample d S → Contact d n → ℝ := fun x y => (-2 : ℝ) * g x y + f x y with hF
    have hFb : IsBdd E F := (hgb.const_mul _).add hfb
    have h1 : E.meanSq (fun x y =>
          (globalNet (E.field x)).op (v (j + 1) x) y / E.mass x y) =
        ENNReal.ofReal (((T (j + 1))⁻¹) ^ 2 * bil E F F) := by
      rw [ENNReal.ofReal_mul (sq_nonneg _), ← meanSq_eq hE hK hFb, WalkEnv.meanSq, WalkEnv.meanSq,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr_ae ?_
      filter_upwards [hopv j, ae_good hE] with x h2 h3
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      refine congrArg _ ?_
      simp only [faceSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hm : E.mass x (0, y) ≠ 0 :=
        ((contactArea_pos d n).trans_le (h3.2.area_le _)).ne'
      rw [h2]
      simp only [hF, hf, hg]
      field_simp
      ring
    have h2 : bil E F F ≤ 2 * bil E f f + 8 * bil E g g := by
      have e1 := bil_quadratic hE hK hgb hfb (-2)
      have e2 := bil_quadratic hE hK hgb hfb 2
      have e3 := hbil0 (fun x y => (2 : ℝ) * g x y + f x y)
      rw [e2] at e3
      change bil E F F = _ at e1
      linarith
    change ENNReal.ofReal (T (j + 1)) * E.meanSq (fun x y =>
          (globalNet (E.field x)).op (v (j + 1) x) y / E.mass x y) ≤
        2 * E.corrLevel p T₀ (j + 1) + 4 * E.corrLevel p T₀ j
    have h3 : 0 ≤ (T (j + 1))⁻¹ * bil E f f := mul_nonneg (inv_nonneg.2 (hT0 _).le) (hbil0 _)
    have h4 : 0 ≤ (T j)⁻¹ * bil E g g := mul_nonneg (inv_nonneg.2 (hT0 _).le) (hbil0 _)
    rw [h1, hx, hx, ← ENNReal.ofReal_mul (hT0 _).le, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← hf, ← hg,
      ← ENNReal.ofReal_add (mul_nonneg (by norm_num) h3) (mul_nonneg (by norm_num) h4)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 : T (j + 1) * (((T (j + 1))⁻¹) ^ 2 * bil E F F) = (T (j + 1))⁻¹ * bil E F F := by
      have := (hT0 (j + 1)).ne'
      field_simp
    have h6 : (T j)⁻¹ = 2 * (T (j + 1))⁻¹ := by
      rw [hTs, mul_inv, ← mul_assoc, mul_inv_cancel₀ (two_ne_zero' ℝ), one_mul]
    rw [h5, h6]
    have h7 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (hT0 (j + 1)).le)
    linear_combination h7
  · rw [hslope]
    exact le_add_self
  · rw [hx, hsqrt _ (mul_nonneg (inv_nonneg.2 (hT0 _).le) (hbil0 _))]
    have h1 : ∀ i ∈ Finset.range (j + 1),
        ENNReal.ofReal (2 ^ (-((j : ℝ) - i) / 2)) * E.incrLevel p T₀ i ^ (1 / 2 : ℝ) =
          ENNReal.ofReal (√((T j)⁻¹) * √(bil E (v i) (v i))) := by
      intro i _
      rw [hV, hsqrt _ (mul_nonneg (inv_nonneg.2 (hT0 _).le) (hbil0 _)),
        ← ENNReal.ofReal_mul (by positivity), Real.sqrt_mul (inv_nonneg.2 (hT0 _).le),
        ← mul_assoc]
      congr 2
      have h2 : (2 : ℝ) ^ (-((j : ℝ) - i) / 2) = √(2 ^ i / 2 ^ j) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_sub two_pos, ← Real.rpow_mul two_pos.le]
        ring_nf
      rw [h2, ← Real.sqrt_mul (by positivity)]
      congr 1
      have : (0 : ℝ) < T₀ := by linarith
      simp only [hTdef, dyadicTime]
      field_simp
    rw [Finset.sum_congr rfl h1, ← ENNReal.ofReal_sum_of_nonneg
      (fun i _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
      Real.sqrt_mul (inv_nonneg.2 (hT0 _).le), ← Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hN j) (Real.sqrt_nonneg _))
  · change E.slopeEnergy p (T j) ≤
      (E.meanEnergy (E.volt p T₀) ^ (1 / 2 : ℝ) +
        ∑ i ∈ Finset.Icc 1 j, E.meanEnergy (v i) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) + E.corrLevel p T₀ j
    have h0 : E.volt p T₀ = u 0 := by simp only [hu, hT00]
    have h1 : ∀ i ∈ Finset.Icc 1 j, E.meanEnergy (v i) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal (√(den E (v i) (v i))) := fun i _ => by
      rw [meanEnergy_eq hE (hvb i), hsqrt _ (hden0 _)]
    have h2 : 0 ≤ ∑ i ∈ Finset.Icc 1 j, √(den E (v i) (v i)) :=
      Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    rw [hslope, h0, meanEnergy_eq hE (hub 0), hsqrt _ (hden0 _), Finset.sum_congr rfl h1,
      ← ENNReal.ofReal_sum_of_nonneg fun _ _ => Real.sqrt_nonneg _,
      ← ENNReal.ofReal_add (Real.sqrt_nonneg _) h2,
      ENNReal.ofReal_rpow_of_nonneg (add_nonneg (Real.sqrt_nonneg _) h2) zero_le_two,
      Real.rpow_two]
    refine add_le_add_left (ENNReal.ofReal_le_ofReal ?_) _
    exact (Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) h2)).1 (hD j)
  · have h := hop 0
    rw [hT00] at h
    simp only [hu, hφ, hT00] at h
    exact h

end HDHC
