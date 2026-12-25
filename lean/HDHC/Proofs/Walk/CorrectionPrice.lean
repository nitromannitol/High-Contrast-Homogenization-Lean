module

public import HDHC.Statements.Walk.CorrectionPrice
public import HDHC.Statements.Walk.WalkResolvent
public import HDHC.Statements.Walk.WalkInvariance
public import HDHC.Proofs.Network.PriceDuality
public import HDHC.Proofs.Network.PriceValues
public import HDHC.Proofs.Network.PriceAttained.Algebra
public import HDHC.Proofs.Walk.AdjointSolution
public import HDHC.Proofs.Walk.AdjointObservation.Glue

/-!
# The price of an observation after a correction

Target `CorrectionPrice.Stmt`. From other packets the statements `WalkResolvent`, `WalkInvariance`
and `GlobalNetwork` are used.
-/

public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

namespace CorrectionPrice

open PriceN2 (energy_add energy_smul_vec)

/-- The bounds on one cell: the pairing of the pair `(ℓ, h/√U)` with `(v, 𝖠v)` is at most
`E(v)/2 + Q`, and `E(ℓ) ≤ Q`, where `Q = Q_U(ℓ, h)`. -/
theorem cell_bounds {d n : ℕ} {U c M : ℝ} {A : CellMap d n} (hA : IsRegularCellMap U c M A)
    (ℓ h v : Terminal d n → ℝ) (hh : IsZeroTotal h) :
    0 ≤ unitPrice U A ℓ h ∧
      (Aᵀ *ᵥ ℓ + (√U)⁻¹ • h) ⬝ᵥ v ≤ energy A v / 2 + unitPrice U A ℓ h ∧
      energy A ℓ ≤ unitPrice U A ℓ h := by
  have hn := hA.isNetwork
  have hi := hA.isIrreducible
  have hh' : IsZeroTotal ((√U)⁻¹ • h) := by
    unfold IsZeroTotal at hh ⊢
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hh, mul_zero]
  have hAv : IsZeroTotal (A *ᵥ v) := by
    unfold IsZeroTotal
    simp only [mulVec, dotProduct]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hn.col_sum, zero_mul, Finset.sum_const_zero]
  have hQ := (PriceDuality.proof _ A hn hi ℓ _ hh').1
  have hsq := (PriceDuality.proof _ A hn hi ℓ _ hh').2.2.2 v _ hAv
  have hval := (PriceValues.proof _ A hn hi).1
  rw [(hval v).1] at hsq
  have hE := hn.energy_nonneg v
  have hmin : energy A ℓ ≤ unitPrice U A ℓ h := (hval ℓ).2.2.2 ⟨_, hh', rfl⟩
  refine ⟨hQ, ?_, hmin⟩
  have hpair : (Aᵀ *ᵥ ℓ + (√U)⁻¹ • h) ⬝ᵥ v = pairPairing ℓ ((√U)⁻¹ • h) v (A *ᵥ v) := by
    rw [pairPairing, add_dotProduct, mulVec_transpose, ← dotProduct_mulVec]
  rw [hpair]
  change _ ≤ _ + price A ℓ ((√U)⁻¹ • h)
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq (hsq.trans ?_) (by positivity))
  nlinarith only [sq_nonneg (energy A v / 2 - price A ℓ ((√U)⁻¹ • h))]

/-- **(6.3).** -/
theorem proof_of (hR : WalkResolvent.Stmt) (hI : WalkInvariance.Stmt) (hG : GlobalNetwork.Stmt) :
    CorrectionPrice.Stmt := by
  intro d n k U κ₀ c₁ c₂ t A H m hd ht hA hm l kc j hl hkc hj hkc0 hjc y hy g w
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hti : 0 ≤ t⁻¹ := inv_nonneg.2 ht0.le
  have hnet := AdjointObservation.isNetwork_field hA
  set AT : (Fin d → ℤ) → CellMap d n := fun z => (A z)ᵀ with hAT
  have hnetT : ∀ z, IsNetwork (AT z) := fun z => (hnet z).transpose
  set W := fieldWalk κ₀ AT m t with hWdef
  have hW : W.IsAdmissible :=
    AdjointObservation.isAdmissible_fieldWalk_transpose hG hd hA ht0 hm.area_le
  have hm0 : ∀ x, 0 ≤ m x := fun x => (hW.mass_pos x).le
  have hop := (hG d n hd AT hnetT).2.2.1
  have hcell := (hG d n hd AT hnetT).2.2.2.1
  -- the source and the adjoint solution
  set F₁ : (Fin d → ℤ) → Terminal d n → ℝ := fun z => AT z *ᵥ l z + (√U)⁻¹ • kc z with hF₁
  set F₂ : (Fin d → ℤ) → Terminal d n → ℝ := fun z => AT z *ᵥ cellVolt y z with hF₂
  set F₃ : (Fin d → ℤ) → Terminal d n → ℝ := fun z => (√U)⁻¹ • j z with hF₃
  obtain ⟨sy, hsy⟩ := AdjointObservation.exists_cellVolt_eq_zero hy
  classical
  set s := hl.toFinset ∪ hkc.toFinset ∪ hj.toFinset ∪ sy with hs
  have hz : ∀ z ∉ s, l z = 0 ∧ kc z = 0 ∧ j z = 0 ∧ cellVolt y z = 0 := by
    intro z hz
    simp only [hs, Finset.mem_union, Set.Finite.mem_toFinset, Function.mem_support, not_or,
      not_not] at hz
    exact ⟨hz.1.1.1, hz.1.1.2, hz.1.2, hsy z hz.2⟩
  have h1 : ∀ z ∉ s, F₁ z = 0 := fun z h => by simp [hF₁, (hz z h).1, (hz z h).2.1]
  have h2 : ∀ z ∉ s, F₂ z = 0 := fun z h => by simp [hF₂, (hz z h).2.2.2]
  have h3 : ∀ z ∉ s, F₃ z = 0 := fun z h => by simp [hF₃, (hz z h).2.2.1]
  have hg : g = glueSum F₁ := rfl
  have hgfin : g.support.Finite := hg ▸ AdjointObservation.finite_support_glueSum h1
  have hAS := AdjointSolution.proof_of hR hI _ _ W hW g hgfin
  have hweq : ∀ x, W.net.op w x + t⁻¹ * m x * w x = g x := fun x => by
    have h := hAS.1 x
    change W.net.op w x + 1 / t * m x * w x = g x at h
    rwa [one_div] at h
  have hw2 : massNormSq m w < ∞ := hAS.2.2.2.1
  -- the sum `v = w + y`
  set v : Contact d n → ℝ := fun x => w x + y x with hv
  have hy2 : Summable fun x => m x * y x ^ 2 :=
    summable_of_hasFiniteSupport (hy.subset fun x hx h => hx (by simp [h]))
  obtain ⟨hws, -⟩ := AdjointSolution.massNormSq_eq_ofReal hm0 hw2
  have hvs : Summable fun x => m x * v x ^ 2 := by
    refine Summable.of_nonneg_of_le (fun x => mul_nonneg (hm0 x) (sq_nonneg _)) (fun x => ?_)
      ((hws.mul_left 2).add (hy2.mul_left 2))
    have h : v x ^ 2 ≤ 2 * w x ^ 2 + 2 * y x ^ 2 := by
      simp only [hv]; nlinarith only [sq_nonneg (w x - y x)]
    exact (mul_le_mul_of_nonneg_left h (hm0 x)).trans_eq (by ring)
  have hv2 : massNormSq m v < ∞ := by
    rw [massNormSq, ← ENNReal.ofReal_tsum_of_nonneg
      (fun x => mul_nonneg (hm0 x) (sq_nonneg _)) hvs]
    exact ENNReal.ofReal_lt_top
  obtain ⟨hEfin, hEsum⟩ := AdjointSolution.energy_of_massNormSq hW (v := v) hv2
  set e := (W.net.energySum v).toReal with he
  set Ez : (Fin d → ℤ) → ℝ := fun z => energy (A z) (cellVolt v z) with hEz
  set Qz : (Fin d → ℤ) → ℝ := fun z =>
    unitPrice U (A z) (l z + cellVolt y z) (kc z + j z) with hQz
  have hEz0 : ∀ z, 0 ≤ Ez z := fun z => (hnet z).energy_nonneg _
  have hzero : ∀ z, IsZeroTotal (kc z + j z) := fun z => by
    have h1 := hkc0 z
    have h2 := hjc.1 z
    unfold IsZeroTotal at h1 h2 ⊢
    simp only [Pi.add_apply, Finset.sum_add_distrib, h1, h2, add_zero]
  have hcb := fun z => cell_bounds (hA.regular z) (l z + cellVolt y z) (kc z + j z)
    (cellVolt v z) (hzero z)
  have hQ0 : ∀ z, 0 ≤ Qz z := fun z => (hcb z).1
  have hEs : W.net.energySum v = ∑' z, ENNReal.ofReal (Ez z) := by
    refine tsum_congr fun z => ?_
    refine (hcell v z).trans (congrArg ENNReal.ofReal ?_)
    exact energy_transpose (A z) (cellVolt v z)
  have hEsumm : Summable Ez :=
    (ENNReal.summable_toReal (hEs ▸ hEfin).ne).congr fun z => ENNReal.toReal_ofReal (hEz0 z)
  have hEtsum : ∑' z, Ez z = e := by
    rw [he, hEs, ← ENNReal.ofReal_tsum_of_nonneg hEz0 hEsumm,
      ENNReal.toReal_ofReal (tsum_nonneg hEz0)]
  -- the right side
  by_cases hQtop : ∑' z, ENNReal.ofReal (Qz z) = ∞
  · rw [hQtop, top_add, ENNReal.mul_top (by norm_num)]
    exact le_top
  have hQs : Summable Qz :=
    (ENNReal.summable_toReal hQtop).congr fun z => ENNReal.toReal_ofReal (hQ0 z)
  set Q := ∑' z, Qz z with hQ
  set N := ∑' x, m x * v x ^ 2 with hN
  set Ny := ∑' x, m x * y x ^ 2 with hNy
  -- the identity for `v`
  have hcur : ∑ z ∈ s, F₃ z ⬝ᵥ cellVolt v z = 0 := by
    refine (AdjointObservation.hasSum_glueSum_mul h3 v).unique ?_
    have h : (fun x => glueSum F₃ x * v x) = fun _ => 0 := by
      funext x
      have h0 : glueSum F₃ x = (√U)⁻¹ * glueSum j x := by
        rw [glueSum, glueSum, ← tsum_mul_left]
        refine tsum_congr fun z => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by simp [hF₃, mul_ite]
      rw [h0, hjc.2 x, mul_zero, zero_mul]
    rw [h]
    exact hasSum_zero
  have hyterm : ∀ x, W.net.op v x = W.net.op w x + glueSum F₂ x := fun x => by
    have hsub : W.net.op y x = W.net.op v x - W.net.op w x := by
      rw [← AdjointSolution.op_sub hW.regular v w x]
      congr 1
      funext z
      simp [hv]
    have h : W.net.op y x = glueSum F₂ x := hop y x
    linear_combination -hsub + h
  have hmy : Summable fun x => m x * v x * y x :=
    summable_of_hasFiniteSupport (hy.subset fun x hx h => hx (by simp [h]))
  have hid : e + t⁻¹ * N =
      ∑ z ∈ s, (F₁ z + F₂ z + F₃ z) ⬝ᵥ cellVolt v z + t⁻¹ * ∑' x, m x * v x * y x := by
    have hsum := hEsum.add (hvs.hasSum.mul_left t⁻¹)
    have hsum' := ((AdjointObservation.hasSum_glueSum_mul h1 v).add
      (AdjointObservation.hasSum_glueSum_mul h2 v)).add (hmy.hasSum.mul_left t⁻¹)
    have h := hsum.unique (hsum'.congr_fun fun x => by
      rw [hyterm x, ← hg, ← hweq x]
      simp only [hv]
      ring)
    rw [h]
    simp only [add_dotProduct, Finset.sum_add_distrib, hcur, add_zero]
  have hterm : ∑ z ∈ s, (F₁ z + F₂ z + F₃ z) ⬝ᵥ cellVolt v z ≤ e / 2 + Q := by
    have h : ∀ z, (F₁ z + F₂ z + F₃ z) ⬝ᵥ cellVolt v z ≤ Ez z / 2 + Qz z := fun z => by
      refine le_of_eq_of_le (congrArg (· ⬝ᵥ cellVolt v z) ?_) (hcb z).2.1
      simp only [hF₁, hF₂, hF₃, hAT, mulVec_add, smul_add]
      abel
    refine (Finset.sum_le_sum fun z _ => h z).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← hEtsum]
    exact add_le_add (div_le_div_of_nonneg_right
      (hEsumm.sum_le_tsum s fun z _ => hEz0 z) zero_le_two) (hQs.sum_le_tsum s fun z _ => hQ0 z)
  have hcross : ∑' x, m x * v x * y x ≤ (N + Ny) / 2 := by
    have h := (hvs.hasSum.add hy2.hasSum).div_const 2
    refine hasSum_le (fun x => ?_) hmy.hasSum h
    have h' : v x * y x ≤ (v x ^ 2 + y x ^ 2) / 2 := by
      nlinarith only [sq_nonneg (v x - y x)]
    exact (mul_assoc _ _ _).trans_le ((mul_le_mul_of_nonneg_left h' (hm0 x)).trans_eq (by ring))
  have hmain : e + t⁻¹ * N ≤ 2 * Q + t⁻¹ * Ny := by
    have h := mul_le_mul_of_nonneg_left hcross hti
    linarith only [hid, hterm, h]
  -- back to `w`
  have hwz : ∀ z, energy (A z) (cellVolt w z - l z) ≤ 2 * Ez z + 2 * Qz z := fun z => by
    have hvec : cellVolt w z - l z = cellVolt v z - (l z + cellVolt y z) := by
      funext a
      simp only [hv, cellVolt, Pi.sub_apply, Pi.add_apply]
      ring
    have hpar : energy (A z) (cellVolt v z - (l z + cellVolt y z)) ≤
        2 * Ez z + 2 * energy (A z) (l z + cellVolt y z) := by
      have h0 := (hnet z).energy_nonneg (cellVolt v z + (l z + cellVolt y z))
      rw [energy_add] at h0
      rw [sub_eq_add_neg, energy_add, ← neg_one_smul ℝ (l z + cellVolt y z), energy_smul_vec,
        mulVec_smul, dotProduct_smul]
      simp only [hEz, smul_eq_mul]
      linarith only [h0]
    rw [hvec]
    exact hpar.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hcb z).2.2 zero_le_two))
  have hwsum : massNormSq m w ≤ ENNReal.ofReal (2 * N + 2 * Ny) := by
    have h := (hvs.hasSum.mul_left 2).add (hy2.hasSum.mul_left 2)
    have h' : ∀ x, m x * w x ^ 2 ≤ 2 * (m x * v x ^ 2) + 2 * (m x * y x ^ 2) := fun x => by
      have h : w x ^ 2 ≤ 2 * v x ^ 2 + 2 * y x ^ 2 := by
        simp only [hv]; nlinarith only [sq_nonneg (w x + 2 * y x)]
      exact (mul_le_mul_of_nonneg_left h (hm0 x)).trans_eq (by ring)
    have hsw : ∑' x, m x * w x ^ 2 ≤ 2 * N + 2 * Ny := hasSum_le h' hws.hasSum h
    rw [massNormSq, ← ENNReal.ofReal_tsum_of_nonneg
      (fun x => mul_nonneg (hm0 x) (sq_nonneg _)) hws]
    exact ENNReal.ofReal_le_ofReal hsw
  have hN0 : 0 ≤ N := tsum_nonneg fun x => mul_nonneg (hm0 x) (sq_nonneg _)
  have hNy0 : 0 ≤ Ny := tsum_nonneg fun x => mul_nonneg (hm0 x) (sq_nonneg _)
  have hQ00 : 0 ≤ Q := tsum_nonneg hQ0
  have hmy2 : massNormSq m y = ENNReal.ofReal Ny :=
    (ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg (hm0 x) (sq_nonneg _)) hy2).symm
  have hsumE : Summable fun z => 2 * Ez z + 2 * Qz z := (hEsumm.mul_left 2).add (hQs.mul_left 2)
  have hleft : ∑' z, ENNReal.ofReal (energy (A z) (cellVolt w z - l z)) ≤
      ENNReal.ofReal (2 * e + 2 * Q) := by
    refine (ENNReal.tsum_le_tsum fun z => ENNReal.ofReal_le_ofReal (hwz z)).trans_eq ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun z => add_nonneg (mul_nonneg zero_le_two (hEz0 z)) (mul_nonneg zero_le_two (hQ0 z)))
      hsumE, (hEsumm.mul_left 2).tsum_add (hQs.mul_left 2), tsum_mul_left, tsum_mul_left, hEtsum]
  have he0 : 0 ≤ e := ENNReal.toReal_nonneg
  refine (add_le_add hleft (mul_le_mul_right hwsum _)).trans ?_
  change _ ≤ 6 * (∑' z, ENNReal.ofReal (Qz z) + ENNReal.ofReal t⁻¹ * massNormSq m y)
  rw [hmy2, ← ENNReal.ofReal_tsum_of_nonneg hQ0 hQs, ← ENNReal.ofReal_mul hti,
    ← ENNReal.ofReal_mul hti, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add hQ00 (by positivity), ← ENNReal.ofReal_ofNat 6,
    ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : 0 ≤ t⁻¹ * Ny := mul_nonneg hti hNy0
  have h5 : t⁻¹ * (2 * N + 2 * Ny) = 2 * (t⁻¹ * N) + 2 * (t⁻¹ * Ny) := by ring
  linarith only [hmain, h4, h5, hQ00, he0]

end CorrectionPrice

end HDHC
