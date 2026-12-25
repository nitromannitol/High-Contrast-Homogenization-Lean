module

public import HDHC.Statements.Compact.EarlierDecay
public import HDHC.Statements.Compact.StationaryOscillation
public import HDHC.Statements.Walk.MassVariance
import HDHC.Proofs.Compact.ChainExistence
import HDHC.Proofs.Compact.EarlierDecay.Arith
import HDHC.Proofs.Compact.EarlierDecay.Convert
import HDHC.Proofs.Compact.EarlierDecay.Large
import HDHC.Proofs.Compact.EarlierDecay.Matrices
import HDHC.Proofs.Compact.EarlierDecay.SmallU
import HDHC.Proofs.Compact.FirstDecay
import HDHC.Proofs.Compact.ShapeAxioms
import HDHC.Proofs.Walk.AssemblyLimit
import HDHC.Proofs.Walk.Closing
import HDHC.Proofs.Walk.EnvironmentTranspose
import HDHC.Proofs.Walk.IterationChoice
import HDHC.Proofs.Walk.IterationLimit

/-!
# An earlier first time for d ≥ 4

Target `EarlierDecay.Stmt`.

For `U ≥ (2K)^{C₁}` the abstract iteration (6.14)-abs is run at the first time
`T₀ = U S_U² U^{-δ/3}`, with weights uniform on the lattice points of the ellipsoid `l_{ij} A_Z`,
`Z = U^{1-δ}`; (OSC) is (8.3) at the level `Z`, (VAR) is (6.4). For `U ≤ (2K)^{C₁}` it follows from
`FirstDecay`. The exponents are `s_i = 1 - (3/4)^i`.

Hypotheses: `MassVariance` (6.4) and `StationaryOscillation` (8.3). `LimitVoltage` is derived
from (6.4).
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

open K13 in
theorem EarlierDecay.proof_of (hvar : MassVariance.Stmt)
    (hosc : StationaryOscillation.Stmt) : EarlierDecay.Stmt := by
  have hlim := limitVoltage_of IterationLimit.proof (IterationChoice.proof_of hvar)
  intro d 𝔟 E₀ β e m₀ hd h𝔟 hE₀ hsh hβ3 hm hC c E hc hEE δ s a ha ha1
  have hd1 : 1 ≤ d := by omega
  have hd3 : 3 ≤ d := by omega
  have hβ := hsh.half_lt
  have he0 : 0 ≤ e := le_trans (by norm_num) hsh.quarter_le
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ40 : δ ≤ 1 / 40 := min_le_left _ _
  have hδβ : δ ≤ (2 * β - 1) / 20 := min_le_right _ _
  clear_value δ
  obtain ⟨N₀, hN₀⟩ : ∃ N : ℕ, (3 / 4 : ℝ) ^ N < 1 - a :=
    exists_pow_lt_of_lt_one (by linarith) (by norm_num)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = max N₀ 1 := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := hN ▸ le_max_right _ _
  have haN : a < 1 - (3 / 4) ^ N := by
    have : (3 / 4 : ℝ) ^ N ≤ (3 / 4) ^ N₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (hN ▸ le_max_left _ _)
    linarith
  -- the classes and the constants of the shapes
  obtain ⟨cN, hcN⟩ := ChainExistence.proof_of hlim d 𝔟 hd3 h𝔟
  obtain ⟨c', hc'def⟩ : ∃ c' : ℝ, c' = cN c 1 := ⟨_, rfl⟩
  have hcc' : c ≤ c' := by
    have := hcN.mono c hc (Nat.zero_le 1)
    rwa [hcN.zero c hc, ← hc'def] at this
  have hc' : 1 ≤ c' := hc.trans hcc'
  obtain ⟨E', hE'def⟩ : ∃ E' : ℝ, E' = max E (E₀ e c') := ⟨_, rfl⟩
  have hEE' : E ≤ E' := hE'def ▸ le_max_left _ _
  have hE₀E' : E₀ e c' ≤ E' := hE'def ▸ le_max_right _ _
  have hE0 : 0 ≤ E := (hE₀.nonneg e c).trans hEE
  obtain ⟨κ, hκ0, hκ⟩ := exists_level_form_bounds hlim d 𝔟 c' hd3 hc'
  obtain ⟨C2, hC20, h2lev⟩ := hE₀.two_levels e c' 1 hsh.quarter_le hsh.le_half hc'
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 2 * (E + κ) + 8 := ⟨_, rfl⟩
  have hb8 : 8 ≤ b := by rw [hb]; linarith
  obtain ⟨CA, hCA⟩ : ∃ CA : ℝ, CA = C2 + (E' - E) := ⟨_, rfl⟩
  have hCA0 : 0 ≤ CA := by rw [hCA]; linarith
  obtain ⟨δ', hδ'def⟩ : ∃ δ' : ℝ, δ' = min (δ / (12 * b)) ((3 / 4) ^ N / 12) := ⟨_, rfl⟩
  have hδ' : 0 < δ' := hδ'def ▸
    lt_min (div_pos hδ0 (by linarith)) (div_pos (pow_pos (by norm_num) N) (by norm_num))
  have hδ'b : b * δ' ≤ δ / 12 := by
    have h1 := (le_div_iff₀ (by linarith : (0 : ℝ) < 12 * b)).1
      (show δ' ≤ δ / (12 * b) from hδ'def ▸ min_le_left _ _)
    linarith
  have hδ'q : δ' ≤ (3 / 4) ^ N / 12 := hδ'def ▸ min_le_right _ _
  clear hδ'def
  -- the constants of the walk
  obtain ⟨ca, cq, haff⟩ := AffineEnvironment.proof d s hd1
  have hMx1 : (1 : ℝ) ≤ max (cq 2 + ca + 2) 5 := le_trans (by norm_num) (le_max_right _ _)
  obtain ⟨Cosc, hCosc0, hso⟩ := hosc d 𝔟 E₀ β e m₀ hd3 h𝔟 hE₀ hsh hm hC c' E' hc' hE₀E' s 1
    (2 * CA) (max (cq 2 + ca + 2) 5) δ' (by linarith) (by linarith) hδ'
  obtain ⟨cD, hcD⟩ : ∃ cD : ℝ, cD = C2 + κ * ((d - 1 : ℕ) : ℝ) / 2 := ⟨_, rfl⟩
  have hcD0 : 0 ≤ cD := by
    rw [hcD]
    exact add_nonneg hC20 (div_nonneg (mul_nonneg hκ0 (Nat.cast_nonneg _)) zero_le_two)
  obtain ⟨C1, CB, δB, cw, hC10, -, hCB0, hδB0, hδB1, hbig⟩ := large_case hvar d hd s a δ δ' β b
    κ cD CA Cosc ca (cq 2) N ha haN hN1 hδ0 hδ40 hδβ hβ (by linarith) hκ0 hcD0 hCosc0 hδ' hδ'b
    hδ'q
  obtain ⟨CS, hCS⟩ : ∃ CS : ℝ, CS = max C1 (b * (1 + C1)) := ⟨_, rfl⟩
  have hCS0 : 0 ≤ CS := hC10.trans (hCS ▸ le_max_left _ _)
  obtain ⟨CS0, δS, cwS, hCS00, hδS, -, hsmallU⟩ := hasDecay_of_bounded
    (firstDecay_of hlim EnvironmentTranspose.proof) d hd s a CS ha ha1 hCS0
  refine ⟨max CB CS0 + 1, min δB δS, fun a' r k t => max (cw a' r k t) (cwS a' r k t),
    lt_min hδB0 hδS, (min_le_left _ _).trans hδB1, ?_⟩
  intro n S _ _ V K hn hK F m κ₀ hmass
  have hV := hmass.cellEnv
  have hF := hmass.level
  have hU : 1 ≤ F.U := hF.one_le
  have hFc' : IsLevel V c' F := CompactK1.isLevel_mono hV hF hc hcc'
  -- the lower level `Z = U^{1-δ}`
  have hZ1 : 1 ≤ F.U ^ (1 - δ) := Real.one_le_rpow hU (by linarith)
  have hZU : F.U ^ (1 - δ) ≤ F.U := by
    conv_rhs => rw [← Real.rpow_one F.U]
    exact Real.rpow_le_rpow_of_exponent_le hU (by linarith)
  obtain ⟨W, hWU, hWl, hred⟩ : ∃ W : Level d n S, W.U = F.U ^ (1 - δ) ∧ IsLevel V c' W ∧
      IsReduction V 𝔟.compare W F := by
    obtain ⟨G, hG0, hGl, hGr⟩ := hcN.chain c 1 hc n S V K hn hK hV F hF
      (fun j => if j = 0 then F.U else F.U ^ (1 - δ)) (ite_eq_left rfl)
      (antitone_nat_of_succ_le fun j => by
        cases j with
        | zero => simpa using hZU
        | succ j => simp)
      (fun j => by split <;> assumption)
    refine ⟨G 1, (hGl 1 le_rfl).1, hc'def ▸ (hGl 1 le_rfl).2, ?_⟩
    rw [← hG0]
    exact hGr 0 zero_lt_one
  have hchain : IsChainBelow V 𝔟.compare c' 1 F W := ⟨W, hWl, hred, rfl⟩
  have hmass' : IsMassLevel 𝔟 s K c' V F m κ₀ :=
    ⟨hV, hFc', hmass.environment, hmass.admissible⟩
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have hK1 : 1 ≤ K := hK.le
  have hmono : ∀ {x y : ℝ}, x ≤ y → (2 * K) ^ x ≤ (2 * K) ^ y := fun h =>
    Real.rpow_le_rpow_of_exponent_le h2K1 h
  -- the matrices
  have hFbnd := hκ n S V K hn hK hV F hFc'
  have hWbnd := hκ n S V K hn hK hV W hWl
  have hMF : F.M.PosDef := CompactK1.posDef_M hFc'
  have hMW : W.M.PosDef := CompactK1.posDef_M hWl
  have hMFlow : (2 * K) ^ (-κ) ≤ opNorm F.M := by
    obtain ⟨w, hw⟩ : ∃ w : Vec d, w = Pi.single ⟨0, hd1⟩ 1 := ⟨_, rfl⟩
    have hne : vecNormSq w = 1 := by
      rw [CompactK1.vecNormSq_eq_dotProduct', hw, single_one_dotProduct, Pi.single_eq_same]
    have h1 := (opNorm_le_iff hMF.posSemidef (opNorm_nonneg _)).1 le_rfl w
    rw [vecDot_eq_dotProduct, matVecMul_eq_mulVec, hne, mul_one] at h1
    have h2 := (hFbnd w).1
    rw [hne, mul_one] at h2
    exact h2.trans h1
  -- the length at the level `U` and the first time
  obtain ⟨hSrlow, -, hC1a⟩ := hE₀.one_level β e c E hsh hc hEE n S V K hn hK hV F hF
  have hSrdef : F.radius β e E K = (2 * K) ^ E * F.U ^ (β + e) * opNorm F.M ^ (-e) := rfl
  have hSrE' : F.radius β e E' K = (2 * K) ^ (E' - E) * F.radius β e E K := by
    change (2 * K) ^ E' * F.U ^ (β + e) * opNorm F.M ^ (-e) = _
    rw [hSrdef, show (2 * K) ^ E' = (2 * K) ^ (E' - E) * (2 * K) ^ E by
      rw [← Real.rpow_add h2K0, sub_add_cancel]]
    ring
  obtain ⟨Sr, hSr⟩ : ∃ Sr : ℝ, Sr = F.radius β e E K := ⟨_, rfl⟩
  rw [← hSr] at hSrlow hC1a hSrdef hSrE' ⊢
  have hU0 : 0 < F.U := by linarith
  have hSr1 : 1 ≤ Sr := (Real.one_le_rpow hU (by linarith)).trans hSrlow
  have hSr0 : 0 < Sr := by linarith
  have hSrup : Sr ≤ (2 * K) ^ (E + κ) * F.U ^ (β + e) := by
    have h1 : opNorm F.M ^ (-e) ≤ (2 * K) ^ κ := by
      refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos h2K0 _) hMFlow
        (neg_nonpos.2 he0)).trans ?_
      rw [← Real.rpow_mul h2K0.le, neg_mul_neg]
      exact hmono (mul_le_of_le_one_right hκ0 (hsh.le_half.trans (by norm_num)))
    rw [hSrdef, Real.rpow_add h2K0]
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    ring
  obtain ⟨T₀, hT₀⟩ : ∃ T₀, T₀ = F.U * Sr ^ 2 * F.U ^ (-(δ / 3)) := ⟨_, rfl⟩
  rw [← hT₀]
  have hUT : F.U ≤ T₀ := hT₀ ▸ le_firstTime hU hSr1 hSrlow (by linarith)
  have hT1 : 1 ≤ T₀ := hU.trans hUT
  have hTb : T₀ ≤ (2 * K * F.U) ^ b := hT₀ ▸ firstTime_le hK1 hU hδ0.le hSr0.le hSrup hb hE0
    hκ0 hβ3 hsh.le_half
  -- small `U`
  by_cases hUbig : (2 * K) ^ C1 ≤ F.U
  swap
  · have hUC : F.U ≤ (2 * K) ^ C1 := (not_le.1 hUbig).le
    have hTC : T₀ ≤ (2 * K) ^ CS := by
      have h1 : 2 * K * F.U ≤ (2 * K) ^ (1 + C1) := by
        rw [Real.rpow_add h2K0, Real.rpow_one]
        exact mul_le_mul_of_nonneg_left hUC h2K0.le
      refine hTb.trans ((Real.rpow_le_rpow (by positivity) h1 (by linarith)).trans ?_)
      rw [← Real.rpow_mul h2K0.le, mul_comm (1 + C1)]
      exact hmono (hCS ▸ le_max_right _ _)
    have h := hsmallU n S (F.walkEnv V m κ₀) K F.U hK1 hU hmass.environment hmass.admissible
      (hUC.trans (hmono (hCS ▸ le_max_left _ _))) T₀ hT1 hTC
    intro E1 hE1 p
    obtain ⟨u, hu⟩ := h E1 hE1 p
    have : IsProbabilityMeasure E1.law := by
      rcases hE1 with rfl | h1
      · exact hmass.environment.isProbabilityMeasure
      · rw [Set.mem_singleton_iff.1 h1]
        exact hmass.environment.isProbabilityMeasure
    exact ⟨u, isDecayVoltage_mono hu hK1 hU hCS00 (by linarith [le_max_right CB CS0])
      (lt_min hδB0 hδS) (min_le_right _ _) fun _ _ _ _ => le_max_right _ _⟩
  -- the length at the level `Z`
  obtain ⟨hZlow, hZrad, -⟩ := hE₀.one_level β e c' E' hsh hc' hE₀E' n S V K hn hK hV W hWl
  obtain ⟨-, hrat, -, -, hAA, -⟩ := h2lev β E' hsh hE₀E' n S V K hn hK hV F W hFc' hchain
  obtain ⟨SZ, hSZ⟩ : ∃ SZ : ℝ, SZ = W.radius β e E' K := ⟨_, rfl⟩
  have hZpow : 1 ≤ W.U ^ β := Real.one_le_rpow hWl.one_le (by linarith)
  have hSZ1 : 1 ≤ SZ := hSZ ▸ hZpow.trans hZlow
  have hSZup : SZ ≤ (2 * K) ^ CA * F.U ^ (-(β * δ)) * Sr := by
    have hWdiv : W.U / F.U = F.U ^ (-δ) := by
      rw [hWU, show (1 : ℝ) - δ = -δ + 1 by ring, Real.rpow_add hU0, Real.rpow_one,
        mul_div_cancel_right₀ _ hU0.ne']
    have hpos : 0 < F.radius β e E' K := by
      rw [hSrE']
      positivity
    have h1 := (div_le_iff₀ hpos).1 hrat
    rw [← hSZ, hWdiv, ← Real.rpow_mul hU0.le, hSrE'] at h1
    refine h1.trans_eq ?_
    rw [hCA, Real.rpow_add h2K0, show -δ * β = -(β * δ) by ring]
    ring
  have hrad : HasRadiusGE (SZ • W.A) (10 * d) := by
    intro w
    rw [hSZ]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (vecNormSq_nonneg w)) (hZrad w)
    exact pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_right (by positivity) hZpow) 2
  -- the matrix `A_Z`
  have hA : W.A.PosDef := (psdSqrt_posSemidef _).posDef_iff_isUnit.2
    ((isUnit_iff_isUnit_det _).2 (CompactK1.isUnit_det_psdSqrt hMW))
  have hAτ : ∀ w : Vec d,
      vecNormSq (W.A *ᵥ w) ≤ ((2 * K) ^ (κ / 2) * √F.U) ^ 2 * vecNormSq w := by
    intro w
    rw [Level.A, CompactK1.vecNormSq_psdSqrt hMW.posSemidef]
    refine (hWbnd w).2.trans (mul_le_mul_of_nonneg_right ?_ (vecNormSq_nonneg w))
    have e1 : ((2 * K) ^ (κ / 2) * √F.U) ^ 2 = (2 * K) ^ κ * F.U := by
      rw [mul_pow, Real.sq_sqrt hU0.le, ← Real.rpow_two, ← Real.rpow_mul h2K0.le,
        div_mul_cancel₀ κ two_ne_zero]
    rw [e1]
    exact mul_le_mul_of_nonneg_left (hWU ▸ hZU) (by positivity)
  have hdet : (2 * K) ^ (-cD) * F.U ^ (-(δ / 2)) * √(opNorm F.M) ≤ W.A.det := by
    rw [hcD, Level.A]
    exact det_psdSqrt_lower hd1 hMF hMW hK1 hU0 (fun w => (hWbnd w).1) (hWU ▸ hAA)
  -- large `U`
  intro E1 hE1 p
  obtain ⟨henv, hadm, hlaw, hmm⟩ : E1.IsEnvironment s K F.U ∧ E1.HasAdmissibleMass s F.U ∧
      E1.law = V.law ∧ E1.mass = m := by
    rcases hE1 with rfl | h1
    · exact ⟨hmass.environment, hmass.admissible, rfl, rfl⟩
    · rw [Set.mem_singleton_iff.1 h1]
      have h := EnvironmentTranspose.proof d n s S _ K F.U hmass.environment
      exact ⟨h.1, h.2 hmass.admissible, rfl, rfl⟩
  have haffT := fun t (ht : 1 ≤ t) => haff n S E1 K F.U hK1 hU henv p t ht
  have hidn := fun t (ht : 1 ≤ t) =>
    EnergyIdentity.proof d s hd1 n S E1 K F.U hK1 hU henv p t ht
  have hf : W9.MassiveFacts E1 p K F.U ca (cq 2) :=
    { meas := fun t ht => (haffT t ht).1
      stat := fun t ht => (haffT t ht).2.1
      diff := fun t ht => (haffT t ht).2.2.1
      bdd := fun t ht => (haffT t ht).2.2.2.1
      slope := fun t ht => (haffT t ht).2.2.2.2.2.2.2.1
      moment := fun t ht => (haffT t ht).2.2.2.2.2.2.2.2 2 one_le_two
      equation := fun t ht => (hidn t ht).2.2.2.2.2.2 }
  have htj : ∀ j, T₀ ≤ dyadicTime T₀ j := fun j =>
    le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))
  have hcond : ∀ j, (2 * K) ^ (-(2 * CA)) * (F.U * SZ ^ 2) ≤ dyadicTime T₀ j := fun j =>
    le_trans (hT₀ ▸ shape_cond hK1 hU hδ0.le hβ.le (by linarith) hSZup) (htj j)
  obtain ⟨u, hu⟩ := hbig n S E1 K F.U hK1 hU henv hadm hUbig p T₀ Sr SZ (opNorm F.M) W.A hT₀
    hUT hTb hSr1 hSZ1 hSZup hC1a hA hrad hAτ hdet hf (hidn T₀ hT1).2.1 (by
      intro j v f p' 𝓔 hv hf' hst hfs heq hen hmom r hr1 hr2 z hz
      rw [hlaw] at hst hfs heq hmom ⊢
      rw [hmm] at heq ⊢
      rw [hmm] at hmom
      exact (hso n S V K hn hK F W m κ₀ (dyadicTime T₀ j) hmass' hWl hchain
        (hUT.trans (htj j)) (hSZ ▸ hcond j) E1 hE1 v f p' 𝓔 hv hf' hst hfs heq hen hmom r
        (hSZ ▸ hr1) hr2 z hz).2)
  have hprob := henv.isProbabilityMeasure
  exact ⟨u, isDecayVoltage_mono hu hK1 hU hCB0 (by linarith [le_max_left CB CS0])
    (lt_min hδB0 hδS) (min_le_left _ _) fun _ _ _ _ => le_max_left _ _⟩

end HDHC
