module

public import HDHC.Proofs.Exterior.BandPrice.Assembly
public import HDHC.Proofs.Exterior.Costs
public import HDHC.Proofs.Compact.LocalPrices

/-!
# The steps of the price of the band

Helper of `BandPrice.Stmt`: the size of `U`, the chart of the band against the ramp, the bounds of
the two pairs of the trial and their sum, and the case of a load without energy.
-/

public section

open MeasureTheory Matrix Set
open scoped ENNReal ContDiff

namespace HDHC.X8

variable {d n : ℕ} {S : Type}

/-! ## The size of `U`, the radius and the ramp -/

theorem large_U {K U Cr Cf : ℝ} (hK : 1 < K) (hU : 1 ≤ U) (hCr : 0 ≤ Cr)
    (hCf : 1 + 8 * Cr / Exterior.sig ≤ Cf) (hbig : (2 * K) ^ Cf ≤ U) :
    2 ≤ U ∧ (2 * K) ^ Cr ≤ U ^ (Exterior.sig / 8) ∧
      (2 * K) ^ (3 * Cr) * U ^ (Exterior.eta / 2) ≤ U ^ (Exterior.sig / 2) := by
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have hU0 : 0 < U := by linarith
  have hsig : 0 < Exterior.sig := by norm_num [Exterior.sig]
  have h2Kpow : ∀ x : ℝ, x ≤ Cf → (2 * K) ^ x ≤ U := fun x h =>
    (Real.rpow_le_rpow_of_exponent_le h2K h).trans hbig
  have hCrU : (2 * K) ^ Cr ≤ U ^ (Exterior.sig / 8) := by
    have h1 : (2 * K) ^ (8 * Cr / Exterior.sig) ≤ U :=
      h2Kpow _ (le_trans (le_add_of_nonneg_left zero_le_one) hCf)
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg h2K0.le _) h1
      (show 0 ≤ Exterior.sig / 8 by linarith)
    rw [← Real.rpow_mul h2K0.le] at h2
    have e1 : 8 * Cr / Exterior.sig * (Exterior.sig / 8) = Cr := by
      field_simp
    rwa [e1] at h2
  refine ⟨?_, hCrU, ?_⟩
  · have h1 := h2Kpow 1 (le_trans (le_add_of_nonneg_right
      (div_nonneg (by positivity) hsig.le)) hCf)
    rw [Real.rpow_one] at h1
    linarith
  · have h1 : (2 * K) ^ (3 * Cr) ≤ U ^ (3 * (Exterior.sig / 8)) := by
      rw [mul_comm 3 Cr, mul_comm 3 (Exterior.sig / 8), Real.rpow_mul h2K0.le,
        Real.rpow_mul hU0.le]
      exact Real.rpow_le_rpow (Real.rpow_nonneg h2K0.le _) hCrU (by norm_num)
    refine (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hU0.le _)).trans ?_
    rw [← Real.rpow_add hU0]
    exact Real.rpow_le_rpow_of_exponent_le hU (by norm_num [Exterior.sig, Exterior.eta])

theorem radius_band {W : Level d n S} {E K l : ℝ} (hd : 1 ≤ d) (hWU : 1 ≤ W.U)
    (hrad : HasRadiusGE (W.L Exterior.bet (1 / 4) E K) (10 * d * W.U ^ Exterior.bet))
    (hS : 0 < W.radius Exterior.bet (1 / 4) E K)
    (hl : W.radius Exterior.bet (1 / 4) E K ≤ l) : HasRadiusGE (l • W.A) 1 := by
  intro w
  have hbet0 : 0 ≤ Exterior.bet := by norm_num [Exterior.bet, Exterior.eps]
  set SW := W.radius Exterior.bet (1 / 4) E K with hSW
  have h1 := hrad w
  have e1 : (l • W.A) *ᵥ w = (l / SW) • (W.L Exterior.bet (1 / 4) E K *ᵥ w) := by
    rw [Level.L, ← hSW, smul_mulVec, smul_mulVec, smul_smul, div_mul_cancel₀ _ hS.ne']
  have h2 : 1 ≤ (l / SW) ^ 2 := one_le_pow₀ ((one_le_div hS).2 hl)
  have h3 : 1 ≤ (10 * d * W.U ^ Exterior.bet) ^ 2 := by
    refine one_le_pow₀ (one_le_mul_of_one_le_of_one_le ?_ (Real.one_le_rpow hWU hbet0))
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rw [e1, one_pow, one_mul]
  have e2 : vecNormSq ((l / SW) • (W.L Exterior.bet (1 / 4) E K *ᵥ w)) =
      (l / SW) ^ 2 * vecNormSq (W.L Exterior.bet (1 / 4) E K *ᵥ w) := by
    simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e2]
  have hw := CompactK1.vecNormSq_nonneg' w
  exact (le_mul_of_one_le_left hw h3).trans
    (h1.trans (le_mul_of_one_le_left (CompactK1.vecNormSq_nonneg' _) h2))

/-- The chart of the band against the width `a ≥ λ l √m` of the ramp. -/
theorem ramp_chart {F W : Level d n S} {l κ lam sM : ℝ} (hd : 1 ≤ d) (hl : 0 < l)
    (hF : F.A.PosDef) (hA : opNorm F.A ≤ sM) (hsM : 0 < sM)
    (hκ : opNorm (F.A⁻¹ * W.A) ≤ κ) (hlam : 1 ≤ lam) (hκlam : κ ≤ lam) :
    (∀ v : Vec d, ‖(l • W.A) *ᵥ v‖ ≤ d * (lam * l * sM) * ‖v‖) ∧
      ∀ i, ‖F.A *ᵥ Pi.single i 1‖ ≤ lam * l * sM / l := by
  have hlam0 : 0 < lam := by linarith
  set ar : ℝ := lam * l * sM with har
  have har0 : 0 < ar := mul_pos (mul_pos hlam0 hl) hsM
  constructor
  · intro v
    have h1 : opNorm W.A ≤ sM * κ := by
      have e1 : W.A = F.A * (F.A⁻¹ * W.A) := by
        rw [← Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hF.det_pos.ne'),
          Matrix.one_mul]
      have h2 : opNorm (F.A * (F.A⁻¹ * W.A)) ≤ opNorm F.A * opNorm (F.A⁻¹ * W.A) := by
        unfold opNorm
        rw [map_mul]
        exact norm_mul_le _ _
      rw [← e1] at h2
      exact h2.trans (mul_le_mul hA hκ (norm_nonneg _) hsM.le)
    have h3 : opNorm (l • W.A) ≤ ar := by
      rw [CompactK1.opNorm_smul_of_nonneg hl.le]
      refine (mul_le_mul_of_nonneg_left h1 hl.le).trans ?_
      rw [har]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hκlam hsM.le) hl.le).trans_eq ?_
      ring
    have h5 : √(d : ℝ) ≤ d := by
      refine Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg _, ?_⟩
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith
    refine (norm_le_sqrt_vecNormSq' _).trans ((sqrt_vecNormSq_le_opNorm _ _).trans ?_)
    refine (mul_le_mul h3 (X6.sqrt_vecNormSq_le_norm v) (Real.sqrt_nonneg _) har0.le).trans ?_
    have h6 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h5 (norm_nonneg v)) har0.le
    refine h6.trans_eq ?_
    ring
  · intro i
    have h1 : vecNormSq (Pi.single i (1 : ℝ) : Vec d) = 1 := by
      simp [vecNormSq, vecDot, Pi.single_apply]
    have h2 := sqrt_vecNormSq_le_opNorm F.A (Pi.single i 1)
    rw [h1, Real.sqrt_one, mul_one] at h2
    refine (norm_le_sqrt_vecNormSq' _).trans (h2.trans (hA.trans ?_))
    have e1 : ar / l = lam * sM := by
      rw [har]
      field_simp
    rw [e1]
    exact le_mul_of_one_le_left hsM.le hlam

/-! ## The derivatives of the load in the coordinates of the lower levels -/

theorem form_load_le [MeasurableSpace S] {V : CellEnv d S} {c : ℝ} {F : Level d n S}
    (hF : IsLevel V c F) {χ : Vec d → ℝ} {B M : Mat d} {l κ : ℝ} {Φ : Vec d → ℝ}
    {J : Vec d → Vec d} (h : BandData F χ B l κ Φ J) (hdiv : ∀ x, divergence J x = 0)
    (hκ : 1 ≤ κ) {z₀ : Fin d → ℤ} {L : ℕ} {ar : ℝ} {M' : ℕ → ℝ} {r ρ' : Vec d → ℝ}
    (hr : IsRamp z₀ L ar M' r) (hρ' : ρ' = fun y => r y - 1) (har : 0 < ar)
    (hAr : ∀ v : Vec d, ‖(l • B) *ᵥ v‖ ≤ d * ar * ‖v‖)
    (hAe : ∀ i, ‖F.A *ᵥ Pi.single i 1‖ ≤ ar / l) (hM : opNorm ((l • B)⁻¹ * M) ≤ 1)
    {N k : ℕ} (hk : k ≤ N) (j : Fin k → Fin d) {x : Vec d} {Y : ℝ≥0∞} (hY : Y ≠ ⊤)
    (hcb : CellBound χ (l • B) (bandMat B l) N (formField F Φ J) x Y.toReal) :
    ENNReal.ofReal (F.form (coordDeriv M j (fun y => bandLoad F χ B l Φ J ρ' y) x)) ≤
      ENNReal.ofReal (2 * d * bandConst d N M' ^ 2 * κ ^ 2) * Y ^ 2 := by
  have hρs : ContDiff ℝ ∞ ρ' := by
    rw [hρ']
    exact hr.contDiff.sub contDiff_const
  have hM1 : ∀ i, ‖((l • B)⁻¹ * M) *ᵥ Pi.single i 1‖ ≤ 1 := by
    intro i
    have h1 : vecNormSq (Pi.single i (1 : ℝ) : Vec d) = 1 := by
      simp [vecNormSq, vecDot, Pi.single_apply]
    have h2 := sqrt_vecNormSq_le_opNorm ((l • B)⁻¹ * M) (Pi.single i 1)
    rw [h1, Real.sqrt_one, mul_one] at h2
    exact (norm_le_sqrt_vecNormSq' _).trans (h2.trans hM)
  have hLd : IsUnit (l • B).det := isUnit_iff_ne_zero.2 (h.posB.smul h.l_pos).det_pos.ne'
  have hxx : x ∈ cellAt x := by
    rw [mem_cellAt, sub_self]
    intro i
    simp
  have h1 := bdd_ramp_load h hdiv hκ hr har hAr hAe hcb hxx
  rw [← hρ'] at h1
  have h2 := form_coordDeriv_le hF hLd hM1 (b := fun y => bandLoad F χ B l Φ J ρ' y)
    (h.contDiff_load_fst hρs) (h.contDiff_load_snd hρs) hk j h1
  refine (ENNReal.ofReal_le_ofReal h2).trans_eq ?_
  have e1 : 2 * (d : ℝ) * (bandConst d N M' * κ * Y.toReal) ^ 2 =
      2 * d * bandConst d N M' ^ 2 * κ ^ 2 * Y.toReal ^ 2 := by ring
  have h0 : (0 : ℝ) ≤ 2 * d * bandConst d N M' ^ 2 * κ ^ 2 := by positivity
  rw [e1, ENNReal.ofReal_mul h0, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hY]

/-! ## The bounds of the two pairs -/

/-- The bound of the flat pair. -/
theorem face_bound {K U δ Cbig CF Cx Cl Cr E l SF opA ar f Lp : ℝ} (hK : 1 < K) (hU : 1 ≤ U)
    (hf : 0 ≤ f) (hLp : 0 ≤ Lp) (hS : 1 ≤ SF) (hCl : 0 ≤ Cl) (hCr : 0 ≤ Cr)
    (htop : SF * opA ≤ (2 * K) ^ (Cr + E) * U ^ (Exterior.bet + 1 / 2))
    (har : ar ≤ (2 * K) ^ Cl * l * opA) (hl : SF * U ^ (Exterior.sig / 2) ≤ l)
    (hC : CF + Cx + Cl + Cr + |E| + 2 ≤ Cbig) :
    lossFactor K U CF (δ / 2) * ENNReal.ofReal
        ((U ^ (Exterior.bet + 1 / 2) + (2 * ar + 1) * U / U) *
          ((2 * K) ^ Cx * U ^ (δ / 2) *
            ((SF * U ^ (2 * Exterior.eta)) ^ 2 / l ^ 2 * f)) * Lp) ≤
      lossFactor K U Cbig δ * ENNReal.ofReal (U ^ (1 - Exterior.sig / 4) * f * Lp) := by
  have hU0 : 0 < U := by linarith
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  set Q : ℝ := (SF * U ^ (2 * Exterior.eta)) ^ 2 / l ^ 2 * f with hQ
  set P : ℝ := U ^ (1 - Exterior.sig / 4) * f * Lp with hP
  have h2Kn : ∀ x : ℝ, 0 ≤ (2 * K) ^ x := fun x => Real.rpow_nonneg h2K0.le _
  have hUn : ∀ x : ℝ, 0 ≤ U ^ x := fun x => Real.rpow_nonneg hU0.le _
  have h1 := face_exponent (K := K) (U := U) (l := l) (S0 := SF) (opA := opA) (ar := ar) (f := f)
    (E := E) hK hU hf hS hCl hCr htop har hl
  rw [← hQ] at h1
  have h4 : 4 * ((2 * K) ^ CF * (2 * K) ^ Cx * (2 * K) ^ (Cl + Cr + |E|)) ≤ (2 * K) ^ Cbig := by
    have h5 : 4 ≤ (2 * K) ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      nlinarith
    refine (mul_le_mul_of_nonneg_right h5 (mul_nonneg (mul_nonneg (h2Kn _) (h2Kn _))
      (h2Kn _))).trans ?_
    rw [← Real.rpow_add h2K0, ← Real.rpow_add h2K0, ← Real.rpow_add h2K0]
    exact Real.rpow_le_rpow_of_exponent_le h2K (by linarith)
  have hUδ : U ^ (δ / 2) * U ^ (δ / 2) = U ^ δ := by
    rw [← Real.rpow_add hU0, add_halves]
  have hP0 : 0 ≤ U ^ δ * P := mul_nonneg (hUn _) (mul_nonneg (mul_nonneg (hUn _) hf) hLp)
  rw [mul_div_assoc, div_self hU0.ne', mul_one]
  unfold lossFactor
  rw [← ENNReal.ofReal_mul (mul_nonneg (h2Kn _) (hUn _)),
    ← ENNReal.ofReal_mul (mul_nonneg (h2Kn _) (hUn _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 := mul_le_mul_of_nonneg_left h1
    (show 0 ≤ (2 * K) ^ CF * U ^ (δ / 2) * ((2 * K) ^ Cx * U ^ (δ / 2)) * Lp from
      mul_nonneg (mul_nonneg (mul_nonneg (h2Kn _) (hUn _)) (mul_nonneg (h2Kn _) (hUn _))) hLp)
  have h6 := mul_le_mul_of_nonneg_right h4 hP0
  have e1 : (2 * K) ^ CF * U ^ (δ / 2) *
      ((U ^ (Exterior.bet + 1 / 2) + (2 * ar + 1)) * ((2 * K) ^ Cx * U ^ (δ / 2) * Q) * Lp) =
      (2 * K) ^ CF * U ^ (δ / 2) * ((2 * K) ^ Cx * U ^ (δ / 2)) * Lp *
        ((U ^ (Exterior.bet + 1 / 2) + (2 * ar + 1)) * Q) := by ring
  have e2 : (2 * K) ^ CF * U ^ (δ / 2) * ((2 * K) ^ Cx * U ^ (δ / 2)) * Lp *
      (4 * (2 * K) ^ (Cl + Cr + |E|) * (U ^ (1 - Exterior.sig / 4) * f)) =
      4 * ((2 * K) ^ CF * (2 * K) ^ Cx * (2 * K) ^ (Cl + Cr + |E|)) * (U ^ δ * P) := by
    rw [← hUδ, hP]
    ring
  rw [e1]
  refine (h3.trans_eq e2).trans (h6.trans_eq ?_)
  ring

/-- The bound of the sampling error. -/
theorem sample_bound {K U δ Cbig Cs Cl Cm Cr e k Cb l SF opA ar f Lp : ℝ} {d T : ℕ}
    (hK : 1 < K) (hU : 1 ≤ U) (hδ : 0 ≤ δ) (hf : 0 ≤ f) (hLp : 0 ≤ Lp) (hk : 0 ≤ k)
    (hS : U ^ Exterior.bet ≤ SF) (hCl : 0 ≤ Cl) (hCm : 0 ≤ Cm)
    (hAm : opA ≤ (2 * K) ^ Cm * √U) (har : ar ≤ (2 * K) ^ Cl * l * opA)
    (hl : SF * U ^ (Exterior.sig / 2) ≤ l) (hT : (T : ℝ) ≤ 2 * d * (2 * ar + 3) * Lp)
    (hC : 60 * d ^ 6 * k * Cb ^ 2 + e + 2 * Cr + 3 * Cm + Cl + Cs ≤ Cbig) :
    (T : ℝ≥0∞) * (ENNReal.ofReal (6 * d ^ 5 * k * Cb ^ 2 * ((2 * K) ^ Cr) ^ 2 *
          ((2 * K) ^ Cm) ^ 2 * ((2 * K) ^ e * U) / l ^ 2) *
        (lossFactor K U Cs (δ / 2) *
          ENNReal.ofReal ((SF * U ^ (2 * Exterior.eta)) ^ 2 / l ^ 2 * f))) ≤
      lossFactor K U Cbig δ * ENNReal.ofReal (U ^ (1 - Exterior.sig / 4) * f * Lp) := by
  have hU0 : 0 < U := by linarith
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have h2Kn : ∀ x : ℝ, 0 ≤ (2 * K) ^ x := fun x => Real.rpow_nonneg h2K0.le _
  have hUn : ∀ x : ℝ, 0 ≤ U ^ x := fun x => Real.rpow_nonneg hU0.le _
  set Q : ℝ := (SF * U ^ (2 * Exterior.eta)) ^ 2 / l ^ 2 * f with hQ
  set P : ℝ := U ^ (1 - Exterior.sig / 4) * f * Lp with hP
  have hQ0 : 0 ≤ Q := mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) hf
  set c3 : ℝ := 6 * d ^ 5 * k * Cb ^ 2 * ((2 * K) ^ Cr) ^ 2 * ((2 * K) ^ Cm) ^ 2 * (2 * K) ^ e
    with hc3
  have hc30 : 0 ≤ c3 := by
    have := h2Kn Cr
    have := h2Kn Cm
    have := h2Kn e
    positivity
  have e3 : 6 * d ^ 5 * k * Cb ^ 2 * ((2 * K) ^ Cr) ^ 2 * ((2 * K) ^ Cm) ^ 2 *
      ((2 * K) ^ e * U) / l ^ 2 = c3 * U / l ^ 2 := by
    rw [hc3]
    ring
  have hcU : 0 ≤ c3 * U / l ^ 2 := div_nonneg (mul_nonneg hc30 hU0.le) (sq_nonneg _)
  have hCsU : 0 ≤ (2 * K) ^ Cs * U ^ (δ / 2) := mul_nonneg (h2Kn _) (hUn _)
  rw [e3]
  unfold lossFactor
  rw [← ENNReal.ofReal_natCast T, ← ENNReal.ofReal_mul hCsU,
    ← ENNReal.ofReal_mul hcU, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg (h2Kn _) (hUn _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := sample_exponent (K := K) (U := U) (l := l) (S0 := SF) (opA := opA)
    (ar := ar) (f := f) (Cl := Cl) (Cm := Cm) hK hU hf hS hCl hCm hAm har hl
  rw [← hQ] at h1
  have hrest : 0 ≤ c3 * U / l ^ 2 * ((2 * K) ^ Cs * U ^ (δ / 2) * Q) :=
    mul_nonneg hcU (mul_nonneg hCsU hQ0)
  refine (mul_le_mul_of_nonneg_right hT hrest).trans ?_
  have hcoef : 0 ≤ 2 * d * c3 * (2 * K) ^ Cs * U ^ (δ / 2) * Lp :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hc30) (h2Kn _)) (hUn _)) hLp
  have h4 := mul_le_mul_of_nonneg_left h1 hcoef
  set c4 : ℝ := 60 * d ^ 6 * k * Cb ^ 2 with hc4
  have hc40 : 0 ≤ c4 := by positivity
  have h5 : 10 * d * c3 * (2 * K) ^ (Cl + Cm) * (2 * K) ^ Cs ≤ (2 * K) ^ Cbig := by
    have e5 : 10 * d * c3 = c4 * (((2 * K) ^ Cr) ^ 2 * ((2 * K) ^ Cm) ^ 2 * (2 * K) ^ e) := by
      rw [hc3, hc4]
      ring
    have e6 : ((2 * K) ^ Cr) ^ 2 * ((2 * K) ^ Cm) ^ 2 * (2 * K) ^ e =
        (2 * K) ^ (2 * Cr + 2 * Cm + e) := by
      have e7 : ∀ t : ℝ, ((2 * K) ^ t) ^ 2 = (2 * K) ^ (2 * t) := fun t => by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h2K0.le, mul_comm t]
        norm_num
      rw [e7, e7, ← Real.rpow_add h2K0, ← Real.rpow_add h2K0]
    rw [e5, e6]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (X6.le_two_mul_rpow hK.le hc40) (h2Kn _)) (h2Kn _))
      (h2Kn _)).trans ?_
    rw [← Real.rpow_add h2K0, ← Real.rpow_add h2K0, ← Real.rpow_add h2K0]
    exact Real.rpow_le_rpow_of_exponent_le h2K (by linarith)
  have hP0 : 0 ≤ P := mul_nonneg (mul_nonneg (hUn _) hf) hLp
  have h6 : U ^ (δ / 2) * P ≤ U ^ δ * P :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hU (by linarith)) hP0
  have h7 := mul_le_mul h5 h6 (mul_nonneg (hUn _) hP0) (h2Kn _)
  have e8 : 2 * d * (2 * ar + 3) * Lp * (c3 * U / l ^ 2 * ((2 * K) ^ Cs * U ^ (δ / 2) * Q)) =
      2 * d * c3 * (2 * K) ^ Cs * U ^ (δ / 2) * Lp * ((2 * ar + 3) / l ^ 2 * (U * Q)) := by ring
  have e9 : 2 * d * c3 * (2 * K) ^ Cs * U ^ (δ / 2) * Lp *
      (5 * (2 * K) ^ (Cl + Cm) * (U ^ (1 - Exterior.sig / 4) * f)) =
      10 * d * c3 * (2 * K) ^ (Cl + Cm) * (2 * K) ^ Cs * (U ^ (δ / 2) * P) := by
    rw [hP]
    ring
  rw [e8]
  refine (h4.trans_eq e9).trans (h7.trans_eq ?_)
  ring

/-! ## The sum of the pairs -/

/-- Two pairs whose currents have total zero, each at the cost `B`, have together the cost `4 B`. -/
theorem two_pairs [MeasurableSpace S] {V : CellEnv d S} {F : Level d n S} (hd : 1 ≤ d) {c₁ : ℝ}
    (hc₁ : 1 ≤ c₁) (hU : 1 ≤ F.U)
    (hreg : ∀ᵐ o ∂V.law, ∀ z, 1 ≤ V.weight (o z) ∧
      IsRegularCellMap F.U c₁ (V.weight (o z)) (F.field o z))
    {z₀ : Fin d → ℤ} {L : ℕ}
    {f0 h0 f1 h1 f h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ} {B B0 B1 B' : ℝ≥0∞}
    (c0 : HasCost V F z₀ L f0 h0 B0) (c1 : HasCost V F z₀ L f1 h1 B1) (hB0 : B0 ≤ B)
    (hB1 : B1 ≤ B) (hB : 4 * B ≤ B')
    (hz0 : ∀ᵐ o ∂V.law, ∀ z, IsZeroTotal (h0 o z))
    (hz1 : ∀ᵐ o ∂V.law, ∀ z, IsZeroTotal (h1 o z))
    (hf : ∀ o z, f o z = f0 o z + f1 o z) (hh : ∀ o z, h o z = h0 o z + h1 o z) :
    HasCost V F z₀ L f h B' := by
  have mono : ∀ {f g : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ} {B₂ : ℝ≥0∞},
      HasCost V F z₀ L f g B₂ → B₂ ≤ B →
      HasCost V F z₀ L f g (ENNReal.ofReal ((1 : ℝ) ^ 2) * B) := by
    intro f g B₂ a1 a2
    obtain ⟨g', hg', hgi, hle⟩ := a1
    refine ⟨g', hg', ?_, hle⟩
    rw [one_pow, ENNReal.ofReal_one, one_mul]
    exact hgi.trans a2
  have hzt : ∀ᵐ o ∂V.law, ∀ z, IsZeroTotal (h0 o z + h1 o z : Terminal d n → ℝ) := by
    filter_upwards [hz0, hz1] with o a1 a2 z
    have b1 := a1 z
    have b2 := a2 z
    unfold IsZeroTotal at b1 b2 ⊢
    simp only [Pi.add_apply, Finset.sum_add_distrib, b1, b2, add_zero]
  have e1 : ∀ o z, ∑ i : Fin 2, (![h0, h1] i) o z = h0 o z + h1 o z := fun o z => by
    rw [Fin.sum_univ_two]
    rfl
  have e2 : ∀ o z, ∑ i : Fin 2, (![f0, f1] i) o z = f0 o z + f1 o z := fun o z => by
    rw [Fin.sum_univ_two]
    rfl
  have hsum := unitCost_sum (V := V) (F := F) LocalPrices.proof hd hc₁ hU
    (by
      filter_upwards [hreg] with o ho z
      exact ⟨_, ho z⟩)
    (ι := Fin 2) (t := fun _ => 1) (fun _ => one_pos) (B := B) (z₀ := z₀) (L := L)
    (f := ![f0, f1]) (h := ![h0, h1])
    (fun i => by
      fin_cases i
      · exact mono c0 hB0
      · exact mono c1 hB1)
    (by
      filter_upwards [hzt] with o ho z _
      rw [e1]
      exact ho z)
  obtain ⟨g, hg, hgi, hgs⟩ := hsum
  refine ⟨g, hg, ?_, ?_⟩
  · refine hgi.trans (le_trans (le_of_eq ?_) hB)
    congr 1
    rw [Fin.sum_univ_two]
    norm_num
  · filter_upwards [hgs, hzt] with o ho hz
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_)) ho
    rw [e1, e2, hf, hh, centeredPrice, centerCurrent_eq_of_isZeroTotal (hz z)]

/-! ## A load without energy -/

theorem zero_load_cost [MeasurableSpace S] {V : CellEnv d S} {F : Level d n S} {χ ρ' : Vec d → ℝ}
    {B : Mat d} {l κ : ℝ} {Φ : Sample d S → Vec d → ℝ} {J : Sample d S → Vec d → Vec d}
    (h : ∀ o, BandData F χ B l κ (Φ o) (J o)) (hρ' : ContDiff ℝ ∞ ρ') {k c₁ : ℝ} (hk : 0 ≤ k)
    (hcell : ∀ (H : ℝ), 1 ≤ H → ∀ A : CellMap d n, IsRegularCellMap F.U c₁ H A →
      ∀ (ℓ q : Terminal d n → ℝ) (b : ℝ), 0 ≤ b → HasLipBound ℓ b →
        centeredPrice F.U A ℓ q ≤ k * H ^ k * (b ^ 2 + currentNormSq q))
    (hreg : ∀ᵐ o ∂V.law, ∀ z, 1 ≤ V.weight (o z) ∧
      IsRegularCellMap F.U c₁ (V.weight (o z)) (F.field o z))
    (hb0 : ∀ᵐ o ∂V.law, ∀ x, bandLoad F χ B l (Φ o) (J o) ρ' x = 0) (z₀ : Fin d → ℤ) (L : ℕ) :
    HasCost V F z₀ L
      (fun o z => cellVolt (bandVolt ρ' (bandPot χ B l (Φ o))) z)
      (fun o z => bandCurrent ρ' (bandTensor χ B l F.Km (Φ o) (J o)) z) 0 := by
  refine ⟨fun _ => 0, measurable_const, by simp, ?_⟩
  filter_upwards [hb0, hreg] with o hbo hro
  refine (Finset.sum_eq_zero fun z _ => ?_).le
  refine ENNReal.ofReal_eq_zero.2 ?_
  have hH1 : 1 ≤ V.weight (o z) := (hro z).1
  have hprice := hcell (V.weight (o z)) hH1 (F.field o z) (hro z).2
  have hkH : 0 ≤ k * V.weight (o z) ^ k := mul_nonneg hk (Real.rpow_nonneg (by linarith) _)
  set v : Vec d → ℝ := fun y => ρ' y * bandPot χ B l (Φ o) y with hv
  set W : Vec d → Vec d := fun y => (bandLoad F χ B l (Φ o) (J o) ρ' y).2 with hW
  have e1 : vecGrad v = fun _ => 0 := funext fun y => congrArg Prod.fst (hbo y)
  have e2 : W = fun _ => 0 := funext fun y => congrArg Prod.snd (hbo y)
  have hmain := sample_price (n := n) hprice hkH (v := v) ((h o).contDiff_load_volt hρ')
    (W := W) ((h o).contDiff_load_snd hρ') z (D := 0) le_rfl fun x _ i => by
      rw [e1, e2]
      simp [vecNormSq, vecDot]
  rw [zero_pow two_ne_zero, mul_zero] at hmain
  have f1 : (fun a => v (glue z a).point - cellFlatVolt (vecGrad v (intVec z)) a) =
      cellVolt (bandVolt ρ' (bandPot χ B l (Φ o))) z (n := n) := by
    funext a
    rw [e1]
    have e3 : cellFlatVolt (0 : Vec d) a = 0 := by simp [cellFlatVolt, vecDot]
    rw [e3, sub_zero]
    rfl
  have f2 : (fun a : Terminal d n => faceFlux W z a - flatCurrent (W (intVec z)) a) =
      bandCurrent ρ' (bandTensor χ B l F.Km (Φ o) (J o)) z := by
    funext a
    have e4 : flatCurrent (W (intVec z)) a = 0 := by
      rw [e2]
      simp [flatCurrent, vecDot]
    rw [e4, sub_zero]
    rfl
  rw [f1, f2] at hmain
  exact hmain

end HDHC.X8
