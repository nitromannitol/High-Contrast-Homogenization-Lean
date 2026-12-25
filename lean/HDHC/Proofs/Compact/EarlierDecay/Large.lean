module

public import HDHC.Statements.Walk.MassVariance
public import HDHC.Defs.Compact.Decay
public import HDHC.Proofs.Walk.IterationChoice.Data
import HDHC.Proofs.Compact.EarlierDecay.Arith
import HDHC.Proofs.Compact.EarlierDecay.Convert
import HDHC.Proofs.Compact.EarlierDecay.Oscillation
import HDHC.Proofs.Compact.EarlierDecay.Weights
import HDHC.Proofs.Walk.IterationChoice.Facts
import HDHC.Proofs.Walk.IterationLimit

/-!
# The abstract iteration at the earlier first time

Helper of the target `EarlierDecay.Stmt`: for `U ≥ (2K)^{C₁}` the data of (6.14)-abs are verified at
the first time `T₀ = U S_U² U^{-δ/3}`, with weights uniform on the lattice points of the ellipsoid
`l_{ij} A`. The inputs from the matrices and from (8.3) are hypotheses. The exponents are `s_i = 1 -
(3/4)^i`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.K13

/-- The decay of the voltage for large `U`. -/
theorem large_case (hvar : MassVariance.Stmt) (d : ℕ) (hd : 4 ≤ d) (s : WalkConst)
    (a δ δ' β b κ cD CA Cosc ca cq : ℝ) (N : ℕ) (ha : 0 < a) (haN : a < 1 - (3 / 4) ^ N)
    (hN : 1 ≤ N) (hδ0 : 0 < δ) (hδ40 : δ ≤ 1 / 40) (hδβ : δ ≤ (2 * β - 1) / 20)
    (hβ : 1 / 2 < β) (hb : 1 ≤ b) (hκ0 : 0 ≤ κ) (hcD0 : 0 ≤ cD) (hCosc0 : 0 ≤ Cosc)
    (hδ' : 0 < δ') (hδ'b : b * δ' ≤ δ / 12) (hδ'q : δ' ≤ (3 / 4) ^ N / 12) :
    ∃ (C1 CB δB : ℝ) (cw : ℝ → ℝ → ℕ → ℝ → ℝ), 0 ≤ C1 ∧ CA ≤ C1 * δ / 4 ∧ 0 ≤ CB ∧ 0 < δB ∧
    δB ≤ 1 ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → E.HasAdmissibleMass s U → (2 * K) ^ C1 ≤ U →
      ∀ (p : Vec d) (T₀ Sr SZ m : ℝ) (A : Mat d),
      T₀ = U * Sr ^ 2 * U ^ (-(δ / 3)) → U ≤ T₀ → T₀ ≤ (2 * K * U) ^ b →
      1 ≤ Sr → 1 ≤ SZ → SZ ≤ (2 * K) ^ CA * U ^ (-(β * δ)) * Sr →
      U ^ (2 * β + 1 / 2) ≤ Sr ^ 2 * √m → A.PosDef → HasRadiusGE (SZ • A) (10 * d) →
      (∀ w, vecNormSq (A *ᵥ w) ≤ ((2 * K) ^ (κ / 2) * √U) ^ 2 * vecNormSq w) →
      (2 * K) ^ (-cD) * U ^ (-(δ / 2)) * √m ≤ A.det →
      W9.MassiveFacts E p K U ca cq →
      (∀ j, 1 ≤ j → E.meanEnergy (E.increment p T₀ j) ≤ E.corrLevel p T₀ j / 8) →
      (∀ (j : ℕ) (v f : Sample d S → Contact d n → ℝ) (p' : Vec d) (𝓔 : ℝ≥0∞),
        (∀ y, Measurable fun x => v x y) → (∀ y, Measurable fun x => f x y) →
        IsStationaryFun E.law (fun x y => v x y - vecDot p' y.point) → IsStationaryFun E.law f →
        (∀ᵐ x ∂E.law, ∀ y, (globalNet (E.field x)).op (v x) y = E.mass x y * f x y) →
        E.meanEnergy v + ENNReal.ofReal (dyadicTime T₀ j) * E.meanSq f ≤ 𝓔 →
        lqNorm 2 (fun x => ENNReal.ofReal (cellE (E.field x) 0 (v x))) E.law +
          ENNReal.ofReal (dyadicTime T₀ j) *
            lqNorm 2 (fun x => ENNReal.ofReal (faceSum 0 fun y => E.mass x y * f x y ^ 2)) E.law ≤
          ENNReal.ofReal ((2 * K * dyadicTime T₀ j) ^ max (cq + ca + 2) 5) * 𝓔 →
        ∀ r : ℝ, SZ ≤ r → r ≤ (2 * K * dyadicTime T₀ j) ^ max (cq + ca + 2) 5 →
        ∀ z : Fin d → ℤ, intVec z ∈ ellipsoid 0 (r • A) →
        ∫⁻ x, ENNReal.ofReal (faceSum z fun y => E.mass x y *
            (v x y - vecDot p' (intVec z) - areaMean (cellVolt (v x) 0)) ^ 2) ∂E.law ≤
          lossFactor K (dyadicTime T₀ j) Cosc δ' * ENNReal.ofReal (U * r ^ 2) * 𝓔) →
      ∃ u, IsDecayVoltage E K U T₀ a CB δB cw p u := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → ℝ, σ = fun i => 1 - (3 / 4) ^ i := ⟨_, rfl⟩
  have hq : ∀ i : ℕ, (0 : ℝ) < (3 / 4) ^ i := fun i => pow_pos (by norm_num) i
  have hσ0 : ∀ i, 0 ≤ σ i := fun i => by
    have : (3 / 4 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [hσ]; dsimp only; linarith
  have hσ1 : ∀ i, σ i < 1 := fun i => by
    rw [hσ]; dsimp only; linarith [hq i]
  have hboot : IsBootExponents N σ := by
    refine ⟨hN, by simp [hσ], fun i _ => ?_, hσ1 N⟩
    simp only [hσ, pow_succ]
    linarith [hq i]
  have haσ : a < σ N := by rw [hσ]; exact haN
  have hσN0 : 0 < σ N := ha.trans haσ
  have hgap : ∀ i < N, σ (i + 1) + δ' ≤ (1 + 2 * σ i) / 3 := fun i hi => by
    have : (3 / 4 : ℝ) ^ N ≤ (3 / 4) ^ i := pow_le_pow_of_le_one (by norm_num) (by norm_num) hi.le
    simp only [hσ, pow_succ]
    linarith
  -- the constants
  obtain ⟨cit, hit⟩ := IterationLimit.proof d s hd1
  obtain ⟨co, hco0, hinc⟩ := increment_osc d s ca cq hd1
  obtain ⟨cv, hcv0, hvarb⟩ := set_variance hvar d s (κ + 5) δ' hd1 hδ'
  obtain ⟨vB, hvB⟩ : ∃ vB : ℝ, vB = (volume (eucBall d)).toReal := ⟨_, rfl⟩
  have hvB0 : 0 < vB := hvB ▸ volume_eucBall_toReal_pos
  obtain ⟨Cvol, hCvol⟩ : ∃ Cvol : ℝ, Cvol = 2 ^ d / vB := ⟨_, rfl⟩
  have hCvol0 : 0 ≤ Cvol := by
    rw [hCvol]
    exact div_nonneg (by positivity) hvB0.le
  obtain ⟨cX, hcX⟩ : ∃ cX : ℝ, cX = cv + Cvol := ⟨_, rfl⟩
  have hcX0 : 0 ≤ cX := by rw [hcX]; linarith
  obtain ⟨cO, hcO⟩ : ∃ cO : ℝ, cO = Cosc + co := ⟨_, rfl⟩
  have hcO0 : 0 ≤ cO := by rw [hcO]; linarith
  obtain ⟨cη, hcη⟩ : ∃ cη : ℝ, cη = cO + (cX + cD) + 4 := ⟨_, rfl⟩
  obtain ⟨Kmax, hKmax⟩ : ∃ Kmax : ℝ, Kmax = ∑ i ∈ Finset.range N, bootFactor σ i := ⟨_, rfl⟩
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ : ℝ, ϑ = bootTarget (σ N) := ⟨_, rfl⟩
  have hκi0 : ∀ i, 0 ≤ bootFactor σ i := fun i => by
    unfold bootFactor
    exact Even.zpow_nonneg (by decide) _
  have hKmax0 : 0 ≤ Kmax := hKmax ▸ Finset.sum_nonneg fun i _ => hκi0 i
  have hr : (0 : ℝ) < 2 ^ (-(σ N) / 2) ∧ (2 : ℝ) ^ (-(σ N) / 2) < 1 :=
    ⟨by positivity, Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)⟩
  have hϑ0 : 0 < ϑ := by
    rw [hϑ, bootTarget]
    exact div_pos (pow_pos (by linarith [hr.2]) 2) (by norm_num)
  have hϑ1 : ϑ ≤ 1 := by
    rw [hϑ, bootTarget, div_le_one (by norm_num)]
    have := pow_le_one₀ (n := 2) (by linarith [hr.2] : (0 : ℝ) ≤ 1 - 2 ^ (-(σ N) / 2))
      (by linarith [hr.1])
    linarith
  obtain ⟨C1, hC1⟩ : ∃ C1 : ℝ, C1 = max (max (12 * (cη + Kmax / ϑ) / δ) (4 * CA / δ)) 0 :=
    ⟨_, rfl⟩
  have hC10 : 0 ≤ C1 := hC1 ▸ le_max_right _ _
  have hC1η : cη + Kmax / ϑ ≤ C1 * δ / 12 := by
    have h1 := (div_le_iff₀ hδ0).1 (show 12 * (cη + Kmax / ϑ) / δ ≤ C1 by
      rw [hC1]; exact (le_max_left _ _).trans (le_max_left _ _))
    linarith
  have hC1A : CA ≤ C1 * δ / 4 := by
    have h1 := (div_le_iff₀ hδ0).1 (show 4 * CA / δ ≤ C1 by
      rw [hC1]; exact (le_max_right _ _).trans (le_max_left _ _))
    linarith
  clear hC1
  obtain ⟨cw, c₄, hit⟩ := hit N σ hboot b hb
  have hδB0 : 0 < σ N / (16 - σ N) := div_pos hσN0 (by linarith [hσ1 N])
  have hδB1 : σ N / (16 - σ N) ≤ 1 := by
    rw [div_le_one (by linarith [hσ1 N])]
    linarith [hσ1 N]
  refine ⟨C1, max 2 (max cit c₄), σ N / (16 - σ N), cw, hC10, hC1A,
    le_trans zero_le_two (le_max_left _ _), hδB0, hδB1, ?_⟩
  intro n S _ _ E K U hK hU henv hadm hUbig p T₀ Sr SZ m A hT hUT hTb hSr1 hSZ1 hSZ hC1a hA
    hrad hAτ hdet hf hDinc hso
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have hU0 : 0 < U := by linarith
  have hSr0 : 0 < Sr := by linarith
  have hSZ0 : 0 < SZ := by linarith
  have hT1 : 1 ≤ T₀ := hU.trans hUT
  have htj : ∀ j, T₀ ≤ dyadicTime T₀ j := fun j =>
    le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))
  have htj1 : ∀ j, 1 ≤ dyadicTime T₀ j := fun j => hT1.trans (htj j)
  have htj0 : ∀ j, 0 < dyadicTime T₀ j := fun j => by linarith [htj1 j]
  have hUt : ∀ j, U ≤ dyadicTime T₀ j := fun j => hUT.trans (htj j)
  have hdet0 : 0 < A.det := hA.det_pos
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = (2 * K) ^ (κ / 2) * √U := ⟨_, rfl⟩
  have hτ0 : 0 ≤ τ := by rw [hτ]; positivity
  rw [← hτ] at hAτ
  -- the lengths
  obtain ⟨l, hl⟩ : ∃ l : ℕ → ℕ → ℝ, l = fun i j => len Sr U δ (σ i) j := ⟨_, rfl⟩
  have hlSZ : ∀ i j, SZ ≤ l i j := fun i j => by
    rw [hl]
    exact le_len hK hU hUbig hC1A hδ0.le hβ.le hSr0.le (hσ0 i) hSZ j
  have hl1 : ∀ i j, 1 ≤ l i j := fun i j => hSZ1.trans (hlSZ i j)
  have hl0 : ∀ i j, 0 < l i j := fun i j => by linarith [hl1 i j]
  -- the weights
  obtain ⟨R, hR⟩ : ∃ R : ℕ → ℕ → ℕ, R = fun i j => ⌈l i j * τ⌉₊ := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℕ → ℕ → Finset (Fin d → ℤ),
      Λ = fun i j => ellPoints (l i j • A) (R i j) := ⟨_, rfl⟩
  have hΛne : ∀ i j, (Λ i j).Nonempty := fun i j => by
    rw [hΛ]
    exact ellPoints_nonempty
  have hΛbox : ∀ i j, Λ i j ⊆ latticeBox (R i j) 0 := fun i j => by
    rw [hΛ]
    exact ellPoints_subset _ _
  have hcard : ∀ i j, ((Λ i j).card : ℝ)⁻¹ ≤ Cvol / (l i j ^ 4 * A.det) := by
    intro i j
    have h1 := le_card_ellPoints hd1 hA hSZ0 (hlSZ i j) hrad (R := R i j) (fun z hz k => by
      refine (abs_le_of_mem_ellipsoid (hl0 i j).le hτ0 hAτ hz k).trans ?_
      rw [hR]
      exact Nat.le_ceil _)
    rw [← hvB] at h1
    have h2 : (l i j / 2) ^ d * A.det * vB ≤ ((Λ i j).card : ℝ) := by
      rw [hΛ]
      exact h1
    have h3 : l i j ^ 4 * A.det / Cvol ≤ (l i j / 2) ^ d * A.det * vB := by
      have h4 : l i j ^ 4 ≤ l i j ^ d := pow_le_pow_right₀ (hl1 i j) hd
      have e1 : l i j ^ 4 * A.det / Cvol = l i j ^ 4 / 2 ^ d * A.det * vB := by
        rw [hCvol]
        field_simp
      rw [e1, div_pow]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right h4 (by positivity)) hdet0.le) hvB0.le
    have h5 : 0 < l i j ^ 4 * A.det := mul_pos (pow_pos (hl0 i j) 4) hdet0
    have hCv : 0 < Cvol := by
      rw [hCvol]
      exact div_pos (by positivity) hvB0
    refine (inv_anti₀ (div_pos h5 hCv) (h3.trans h2)).trans_eq ?_
    rw [inv_div]
  -- the data of the iteration
  obtain ⟨O, hO⟩ : ∃ O : ℕ → ℕ → ℝ, O = fun i j => (2 * K) ^ cO * dyadicTime T₀ j ^ δ' *
      (U * l i j ^ 2 * 2 ^ (-(σ i * j)) / dyadicTime T₀ j) := ⟨_, rfl⟩
  obtain ⟨Xi, hXi⟩ : ∃ Xi : ℕ → ℕ → ℝ, Xi = fun i j => (2 * K) ^ cX * dyadicTime T₀ j ^ δ' *
      (√U * dyadicTime T₀ j / (l i j ^ 4 * A.det)) := ⟨_, rfl⟩
  obtain ⟨η₀, hη⟩ : ∃ η₀ : ℝ, η₀ = (2 * K) ^ cη * U ^ (-(δ / 12)) := ⟨_, rfl⟩
  have hη0 : 0 ≤ η₀ := by rw [hη]; positivity
  have hO0 : ∀ i j, 0 ≤ O i j := fun i j => by
    have := htj0 j
    rw [hO]
    positivity
  have hXi0 : ∀ i j, 0 ≤ Xi i j := fun i j => by
    have := htj0 j
    have := hl0 i j
    rw [hXi]
    positivity
  -- (SMALL)
  have hsmall : Kmax * η₀ ≤ ϑ := by
    rw [hη]
    exact small_bound hK hKmax0 hϑ0 hUbig hδ0.le hC1η
  have hκη : ∀ i < N, bootFactor σ i * η₀ ≤ ϑ := fun i hi => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hη0) hsmall
    rw [hKmax]
    exact Finset.single_le_sum (fun i _ => hκi0 i) (Finset.mem_range.2 hi)
  have hbc : ∀ i ≤ N, bootConst σ (fun _ => η₀) i = 1 := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [bootConst, ih (by omega), mul_one]
      exact max_eq_left ((hκη i (by omega)).trans hϑ1)
  have hIsmall : IsBootSmall N σ (fun _ => η₀) := by
    rw [IsBootSmall, hbc (N - 1) (Nat.sub_le _ _), mul_one, ← hϑ]
    exact hκη (N - 1) (Nat.sub_lt (lt_of_lt_of_le one_pos hN) one_pos)
  -- (VAR)
  have hVAR : ∀ i j j' : ℕ, j ≤ j' → j' ≤ j + 1 →
      ENNReal.ofReal (dyadicTime T₀ j')⁻¹ *
          E.averageVar p (setWeight (Λ i j')) (dyadicTime T₀ j) ≤
        ENNReal.ofReal (Xi i j') * E.slopeEnergy p (dyadicTime T₀ j) := by
    intro i j j' hjj hj1
    have htt : dyadicTime T₀ j ≤ dyadicTime T₀ j' :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hjj) (by linarith)
    have hside : 2 * (R i j' : ℝ) + 1 ≤ (2 * K) ^ (κ + 5) * dyadicTime T₀ j := by
      rw [hR, hl, hτ]
      exact box_cond hK hU hSr1 (by linarith) hκ0 (hσ1 i).le hT hT1 hj1
    refine (hvarb n S E K U hK hU henv p (Λ i j') (R i j') (hΛne i j') (hΛbox i j') _ _
      (hUt j) htt hside).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    have ht0 := htj0 j'
    have hl40 : 0 < l i j' ^ 4 * A.det := mul_pos (pow_pos (hl0 i j') 4) hdet0
    have h1 : Cvol ≤ (2 * K) ^ Cvol := W9.le_rpow_self_of_two_le h2K hCvol0
    have h2 : √U * dyadicTime T₀ j' / ((Λ i j').card : ℝ) ≤
        (2 * K) ^ Cvol * (√U * dyadicTime T₀ j' / (l i j' ^ 4 * A.det)) := by
      rw [div_eq_mul_inv]
      refine (mul_le_mul_of_nonneg_left ((hcard i j').trans
        (div_le_div_of_nonneg_right h1 hl40.le)) (by positivity)).trans_eq ?_
      ring
    rw [hXi]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
    dsimp only
    rw [hcX, Real.rpow_add h2K0]
    ring
  -- (OSC)
  have hOSC : ∀ i J M, 1 ≤ M →
      (∀ j ≤ J, E.corrLevel p T₀ j ≤
        ENNReal.ofReal (M * 2 ^ (-(σ i * j))) * E.energyMax p T₀ J) →
      ∀ j ≤ J, ∃ bb : Sample d S → ℝ, Measurable bb ∧ MemLp bb 2 E.law ∧
        E.spread p T₀ (setWeight (Λ i j)) j bb ≤
          ENNReal.ofReal (M * O i j) * E.energyMax p T₀ J := by
    intro i J M hM hx j hj
    have hlT : l i j ≤ (2 * K * dyadicTime T₀ j) ^ max (cq + ca + 2) 5 := by
      have h1 : l i j ≤ dyadicTime T₀ j := by
        rw [hl]
        exact len_le_time hU hSr1 (by linarith) (hσ1 i).le hT j
      have h8 : 1 ≤ 2 * K * dyadicTime T₀ j := one_le_mul_of_one_le_of_one_le h2K1 (htj1 j)
      refine h1.trans ((le_mul_of_one_le_left (htj0 j).le h2K1).trans ?_)
      conv_lhs => rw [← Real.rpow_one (2 * K * dyadicTime T₀ j)]
      exact Real.rpow_le_rpow_of_exponent_le h8 (le_trans (by norm_num) (le_max_right _ _))
    obtain ⟨bb, hbm, hbmem, hbb⟩ := hinc n S E K U hK hU henv p hf T₀ hT1 hUT j J hj M (σ i)
      hM (hσ0 i) (hσ1 i).le hx hDinc (Λ i j : Set (Fin d → ℤ)) Cosc δ' (max (cq + ca + 2) 5)
      (l i j) hCosc0 hδ'.le le_rfl (hl1 i j) (by
        intro v f p' 𝓔 hv hf' hst hfs heq hen hmom z hz
        have hz' : intVec z ∈ ellipsoid 0 (l i j • A) := by
          rw [hΛ] at hz
          exact mem_of_mem_ellPoints hz
        exact hso j v f p' 𝓔 hv hf' hst hfs heq hen hmom (l i j) (hlSZ i j) hlT z hz')
    refine ⟨bb, hbm, hbmem, ?_⟩
    have hincm : ∀ y, Measurable fun x => E.increment p T₀ j x y := by
      intro y
      cases j with
      | zero => exact hf.meas T₀ hT1 y
      | succ j => exact (hf.meas _ (htj1 _) y).sub (hf.meas _ (htj1 _) y)
    have hfm : ∀ z, Measurable fun x => faceSum z fun y =>
        E.mass x y * (E.increment p T₀ j x y - bb x) ^ 2 := fun z =>
      Finset.measurable_sum _ fun _ _ => (henv.measurable_mass _).mul
        (((hincm _).sub hbm).pow_const 2)
    have hav := lintegral_tsum_setWeight_le (μ := E.law) (hΛne i j) _ hfm hbb
    rw [WalkEnv.spread]
    refine (mul_le_mul_right hav _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 (htj0 j).le)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) _
    rw [hO, hcO]
    dsimp only
    ring
  -- (EXP)
  have hEXP : ∀ i < N, ∀ j : ℕ, O i j + 4 * Xi i j ≤ η₀ * 2 ^ (-(σ (i + 1) * j)) := by
    intro i hi j
    have ht0 := htj0 j
    obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 2 ^ (-((1 + 2 * σ i) * j / 3)) := ⟨_, rfl⟩
    have hP0 : 0 < P := by rw [hP]; positivity
    obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = dyadicTime T₀ j ^ δ' * U ^ (-(δ / 6)) * P := ⟨_, rfl⟩
    have hZ0 : 0 ≤ Z := by rw [hZ]; positivity
    have hOle : O i j = (2 * K) ^ cO * Z := by
      have hOval : U * l i j ^ 2 * 2 ^ (-(σ i * j)) / dyadicTime T₀ j =
          U ^ (-(δ / 6)) * P := by
        rw [hP, hl]
        exact osc_value hU0 hSr0 hT j
      rw [hO, hZ]
      dsimp only
      rw [hOval]
      ring
    have hXle : Xi i j ≤ (2 * K) ^ (cX + cD) * Z := by
      have hXval : √U * dyadicTime T₀ j / (l i j ^ 4 * A.det) ≤
          (2 * K) ^ cD * (U ^ (-(δ / 6)) * P) := by
        rw [hP, hl]
        exact var_value hK hU hSr0 hT hdet0 hδβ hδ0.le hdet hC1a j
      rw [hXi, hZ]
      dsimp only
      refine (mul_le_mul_of_nonneg_left hXval (by positivity)).trans_eq ?_
      rw [Real.rpow_add h2K0]
      ring
    have hTpow : Z ≤ 2 * K * U ^ (-(δ / 12)) * 2 ^ (-(σ (i + 1) * j)) := by
      rw [hZ, hP]
      exact time_pow_le hK hU (by linarith) hTb hδ'.le hδ'b (by linarith) (hgap i hi) j
    have hconst : ((2 * K) ^ cO + 4 * (2 * K) ^ (cX + cD)) * (2 * K) ≤ (2 * K) ^ cη := by
      rw [hcη]
      exact const_le hK hcO0 (by linarith)
    have h1 : O i j + 4 * Xi i j ≤ ((2 * K) ^ cO + 4 * (2 * K) ^ (cX + cD)) * Z := by
      rw [hOle]
      linear_combination 4 * hXle
    refine h1.trans ((mul_le_mul_of_nonneg_left hTpow (by positivity)).trans ?_)
    refine le_trans (le_of_eq (show _ =
      (((2 * K) ^ cO + 4 * (2 * K) ^ (cX + cD)) * (2 * K)) * U ^ (-(δ / 12)) *
        2 ^ (-(σ (i + 1) * j)) by ring)) ?_
    rw [hη]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst (by positivity))
      (by positivity)
  have hI : IsIterationData E p T₀ N σ (fun i j => setWeight (Λ i j)) O Xi (fun _ => η₀) :=
    { weight := fun i _ j => isAverageWeight_setWeight (hΛne i j)
      nonneg := fun i _ j => ⟨hO0 i j, hXi0 i j, hη0⟩
      osc := fun i _ J M hM hx j hj => hOSC i J M hM hx j hj
      var := fun i _ j => hVAR i j j le_rfl (Nat.le_succ j)
      var_pred := fun i _ j => hVAR i j (j + 1) (Nat.le_succ j) le_rfl
      exp := fun i hi j => hEXP i hi j
      small := hIsmall }
  obtain ⟨u, hu, -⟩ := hit n S E K U hK hU henv hadm p T₀ hUT hTb _ _ _ _ hI
  exact ⟨u, isDecayVoltage_of_limit hK hU haσ hu⟩

end HDHC.K13
