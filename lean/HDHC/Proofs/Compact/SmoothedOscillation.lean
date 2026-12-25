module

public import HDHC.Statements.Compact.SmoothedOscillation
public import HDHC.Statements.Compact.ChainExistence
public import HDHC.Proofs.Compact.SmoothedGradient
public import HDHC.Proofs.Compact.SmoothedOscillation.Sample
public import HDHC.Proofs.Walk.Closing
public import HDHC.Proofs.Walk.ConstantMono

/-!
# C15: oscillation in the directions of the ellipsoid

Proof of `HDHC.SmoothedOscillation.Stmt`, from `LowerLevelLoads`, `KernelDerivative` and
`ChainExistence` (hypotheses), with `SmoothedGradient` (C14), `GoodPatches` and `AreaOscillation`.

`b - P_{rA_W} b` is split into `b - P_{L_{N'}} b` at the level one of an auxiliary chain below `W`,
and into differences `P_L b - P_{L'} b = (I - P_{L'}) P_L b - (I - P_L) P_{L'} b`. Each
`(I - P_{L'}) P_L b` is bounded by C14 at the level of `L`, on the shifts of the region.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

open CompactK10 CompactK2 MeanPotential in
/-- C15, from `LowerLevelLoads`, `KernelDerivative` and `ChainExistence`. -/
theorem SmoothedOscillation.proof_of (hL : LowerLevelLoads.Stmt) (hKD : KernelDerivative.Stmt)
    (hCE : ChainExistence.Stmt) : SmoothedOscillation.Stmt := by
  intro d 𝔟 E₀ β e m₀ hd h2000 hth hsh hm₀ hcb c E hc hE χ₀ hχ s N A δ hA hδ
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  set N' : ℕ := ⌈2 / δ⌉₊ + 1 with hN'
  have hN'1 : 1 ≤ N' := by omega
  have hN'0 : (0 : ℝ) < N' := by exact_mod_cast hN'1
  have hN'δ : (N' : ℝ)⁻¹ ≤ δ / 2 := by
    have h1 : 2 / δ ≤ N' := by
      refine (Nat.le_ceil _).trans ?_
      exact_mod_cast Nat.le_succ _
    rw [inv_le_comm₀ hN'0 (by positivity), inv_div]
    exact h1
  obtain ⟨cN, hcN⟩ := hCE d 𝔟 hd h2000
  set c' := cN c N' with hc'def
  have hcc' : c ≤ c' := by
    have h1 := hcN.mono c hc (Nat.zero_le N')
    rwa [hcN.zero c hc] at h1
  have hc' : 1 ≤ c' := hc.trans hcc'
  set E' := max E (E₀ e c') with hE'def
  have hEE' : E ≤ E' := le_max_left _ _
  have hE0 : 0 ≤ E := (hth.nonneg e c).trans hE
  have hE'0 : 0 ≤ E' := hE0.trans hEE'
  choose C2 hC20 hC2 using fun k => hth.two_levels e c' k hsh.quarter_le hsh.le_half hc'
  obtain ⟨C0, hC00, hC0⟩ := hth.two_levels e c 0 hsh.quarter_le hsh.le_half hc
  set CT : ℝ := C0 + ∑ k ∈ Finset.range (N' + 2), C2 k with hCT
  have hsum0 : 0 ≤ ∑ k ∈ Finset.range (N' + 2), C2 k := Finset.sum_nonneg fun k _ => hC20 k
  have hC2T : ∀ k ≤ N' + 1, C2 k ≤ CT := by
    intro k hk
    have h1 := Finset.single_le_sum (s := Finset.range (N' + 2)) (f := C2) (fun i _ => hC20 i)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
    linarith
  have hC0T : C0 ≤ CT := by linarith
  have hCT0 : 0 ≤ CT := hC00.trans hC0T
  set Q : ℝ := CT + E' with hQ
  have hQ0 : 0 ≤ Q := add_nonneg hCT0 hE'0
  have hS := SmoothedGradient.proof_of hL hKD d 𝔟 E₀ β e m₀ hd h2000 hth hsh hm₀ hcb
  obtain ⟨Ga, hGa0, hCa⟩ := hS c E hc hE
  obtain ⟨Gb, hGb0, hCb⟩ := hS c' E' hc' (le_max_right _ _)
  have hsd : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  set G : ℝ := Ga + Gb + 2 * Q + 5 * √d + 2 with hG
  have hG0 : 0 ≤ G := by positivity
  refine ⟨G, hG0, fun M w hM hw => ?_⟩
  set M₁₄ : ℝ := M + 3 * Q + 2 with hM₁₄
  have hM₁₄0 : 0 ≤ M₁₄ := by positivity
  have hA₁ : 0 ≤ A + 2 * Q := by positivity
  obtain ⟨Ca, hCa0, hEva⟩ := hCa χ₀ hχ s N 0 A M₁₄ w (δ / 2) hA hM₁₄0 hw (half_pos hδ)
  choose Cb hCb0 hEvb using fun k : ℕ =>
    hCb χ₀ hχ s k 0 (A + 2 * Q) M₁₄ w (δ / 2) hA₁ hM₁₄0 hw (half_pos hδ)
  set c₁ : ℝ := max s.c 1 with hc₁
  obtain ⟨c_A, hc_A, hosc⟩ := AreaOscillation.proof d 1 c₁ hd1 (le_max_right _ _)
  have hc_A0 : 0 < c_A := lt_of_lt_of_le one_pos hc_A
  set GG : ℝ := Q + 5 * √d + 3 with hGG
  have hGG0 : 0 ≤ GG := by positivity
  obtain ⟨C_G, hCG0, hGP⟩ := GoodPatches.proof d 𝔟 E₀ β e hd hth hsh c E GG (fun _ _ => 0)
    (M + 1) (δ / 2) c_A w 0 hc hE hGG0 (by linarith) (half_pos hδ) hc_A0 hw
  set Q₀ : ℝ := 9 * d ^ 2 * c_A * (7 * √d) ^ d * ballVol d with hQ₀
  have hQ₀0 : 0 ≤ Q₀ := by
    have := ballVol_nonneg d
    positivity
  set Cbs : ℝ := ∑ j ∈ Finset.range (N' + 1), Cb (N + j) with hCbs
  have hCbs0 : 0 ≤ Cbs := Finset.sum_nonneg fun j _ => hCb0 _
  set Cm : ℝ := ((d : ℝ) + 2) * Q + C_G + Q₀ + 4 * Q + Ca + Cbs with hCm
  have hdQ : 0 ≤ ((d : ℝ) + 2) * Q := by positivity
  set cnt : ℝ := (2 * (N' + 1 : ℕ) + 2) * (2 * (N' + 1 : ℕ) + 1) with hcnt
  have hcnt0 : 0 ≤ cnt := by positivity
  set C : ℝ := Cm + cnt with hC
  have hCm0 : 0 ≤ Cm := by linarith only [hCm, hdQ, hCG0, hQ₀0, hQ0, hCa0, hCbs0]
  refine ⟨C, by linarith only [hC, hCm0, hcnt0], ?_⟩
  intro n S _ _ V K hn hK F W m κ₀ t hmass hW hchain hFt hAt y₀
  have hK1 : 1 ≤ K := hK.le
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have hV := hmass.cellEnv
  have ht1 : 1 ≤ t := hmass.level.one_le.trans hFt
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht1
  have hWF : W.U ≤ F.U := chain_U_le hchain
  have hWt : W.U ≤ t := hWF.trans hFt
  have hW1 := hW.one_le
  have hF0 : 0 < F.U := lt_of_lt_of_le one_pos hmass.level.one_le
  set Λ := (2 * K) ^ Q with hΛ
  have hΛ1 : 1 ≤ Λ := Real.one_le_rpow h2K hQ0
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ1
  -- the auxiliary chain
  have htwo : ∀ k ≤ N' + 1, ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S]
      (V : CellEnv d S) (K : ℝ), 1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F G : Level d n S,
      IsLevel V c' F → IsChainBelow V 𝔟.compare c' k F G →
      G.radius β e E' K / F.radius β e E' K ≤ (2 * K) ^ CT * (G.U / F.U) ^ β ∧
      opNorm (F.A⁻¹ * G.A) ≤ (2 * K) ^ CT ∧
      opNorm (G.A⁻¹ * F.A) ≤ (2 * K) ^ CT * √(F.U / G.U) ∧
      opNorm (F.L β e E' K) ≤ (2 * K) ^ (CT + E') * F.U ^ (β + 1 / 2) := by
    intro k hk n S _ _ V K hn hK hV F G hF hch
    obtain ⟨-, h1, h2, -, h3, h4⟩ :=
      hC2 k β E' hsh (le_max_right _ _) n S V K hn hK hV F G hF hch
    have h2K : 1 ≤ 2 * K := by linarith
    have hm : (2 * K) ^ C2 k ≤ (2 * K) ^ CT := Real.rpow_le_rpow_of_exponent_le h2K (hC2T k hk)
    have hF0 : 0 ≤ F.U := zero_le_one.trans hF.one_le
    have hGU : 0 ≤ G.U := by
      have h5 : ∀ {k : ℕ} {F G : Level d n S}, IsLevel V c' F →
          IsChainBelow V 𝔟.compare c' k F G → 0 ≤ G.U := by
        intro k
        induction k with
        | zero =>
          intro F G hF h
          have h' : G = F := h
          exact h' ▸ zero_le_one.trans hF.one_le
        | succ k ih =>
          rintro F G - ⟨F', hF', -, h⟩
          exact ih hF' h
      exact h5 hF hch
    refine ⟨h1.trans (mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg (div_nonneg hGU hF0) _)),
      h2.trans hm, h3.trans (mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg _)),
      h4.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hF0 _))⟩
    exact Real.rpow_le_rpow_of_exponent_le h2K (by linarith [hC2T k hk])
  obtain ⟨Gs, ρ, haux⟩ := exists_auxChain hth hcN (β := β) (e := e) (c := c) (E := E)
    (E' := E') (CT := CT) (K := K) (t := t) (δ := δ) hd hsh hc hN'1 hN'δ hδ hcc'
    (le_max_right _ _) hE hE0 hE'0 hCT0 htwo hn hK hV hW hWt ht1
  -- the lower level `W`
  set S₀ := W.radius β e E K with hS₀
  have hgeo := lowerGeom hth (C₂ := C0) (K := K) hd hsh hc hE hn hK hV hW
    (fun F' G' hF' hch => (hC0 β E hsh hE n S V K hn hK hV F' G' hF' hch).2.2.2.2.2)
  have hS₀0 := hgeo.radius_pos
  have hWA := hgeo.posDef
  have hS₀1 : 1 ≤ S₀ := by
    have h1 := (hth.one_level β e c E hsh hc hE n S V K hn hK hV W hW).1
    have hβ : 0 ≤ β := by linarith [hsh.half_lt]
    exact (Real.one_le_rpow hW1 hβ).trans h1
  have hpowQ : ∀ q : ℝ, q ≤ Q → (2 * K) ^ q ≤ Λ := fun q hq =>
    Real.rpow_le_rpow_of_exponent_le h2K hq
  have hreach : ∀ u : Vec d, eLen (W.A *ᵥ u) ≤ Λ * √t * eLen u := by
    intro u
    refine (hgeo.reach u).trans (mul_le_mul_of_nonneg_right (mul_le_mul (hpowQ _ (by linarith))
      (Real.sqrt_le_sqrt hWt) (Real.sqrt_nonneg _) hΛ0.le) (eLen_nonneg u))
  have hrad : ∀ r, S₀ ≤ r → HasRadiusGE (r • W.A) 1 := fun r hr =>
    hasRadiusGE_mono (hgeo.radius r hr) zero_le_one hgeo.one_le_rho
  have hWlast : W.U = 1 → ∀ u : Vec d, eLen ((S₀ • W.A) *ᵥ u) ≤ Λ * eLen u := by
    intro hWU u
    have h1 := (hC0 β E hsh hE n S V K hn hK hV W W hW rfl).2.2.2.2.2
    rw [hWU, Real.one_rpow, mul_one] at h1
    exact (eLen_mulVec_le _ u).trans (mul_le_mul_of_nonneg_right
      (h1.trans (hpowQ _ (by linarith))) (eLen_nonneg u))
  -- the good events
  have hbadW := hGP n S V K hn hK hV W hW (fun _ _ => 1) t y₀ hWt
    ⟨fun _ => measurable_const, fun _ _ => le_rfl, fun _ q δ' _ hδ' => by
      have := hV.isProbabilityMeasure
      have h1 : lqNorm q (fun _ : Sample d S => (1 : ℝ≥0∞)) V.law = 1 := by
        simp [lqNorm]
      rw [h1, mul_one, lossFactor, Real.rpow_zero, one_mul, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow ht1 hδ'.le)⟩
  have hbada := hEva n S V K hn hK F W m κ₀ t hmass hW hchain hFt hAt y₀
  have hbadb : ∀ j ∈ Finset.Icc 1 N', V.law {x | ¬ GradGood β e E' K Gb t M₁₄ (Cb (N + j))
      (δ / 2) χ₀ 0 F (Gs j) m y₀ x} ≤ ENNReal.ofReal ((2 * K) ^ Cb (N + j) * t ^ (-w)) := by
    intro j hj
    obtain ⟨hj1, hjN⟩ := Finset.mem_Icc.1 hj
    refine hEvb (N + j) n S V K hn hK F (Gs j) m κ₀ t ⟨hV, level_mono hV hc hcc' hmass.level,
      hmass.environment, hmass.admissible⟩ (haux.level j hjN)
      (chain_append (chain_mono hV hc hcc' hchain) (haux.chain j hjN)) hFt ?_ y₀
    have h1 : (Gs j).radius β e E' K = ρ j := (haux.rho_ne j (by omega)).symm
    have h2 := (haux.rho_pos j hjN).le
    have h3 := haux.rho_le j hjN
    rw [h1]
    refine le_trans ?_ hAt
    have h4 : ρ j ^ 2 ≤ (2 * K) ^ (2 * Q) * S₀ ^ 2 := by
      have h5 : (2 * K) ^ (2 * Q) = Λ ^ 2 := by
        rw [hΛ, mul_comm 2 Q, Real.rpow_mul h2K0.le, Real.rpow_two]
      rw [h5, ← mul_pow]
      exact pow_le_pow_left₀ h2 h3 2
    have h6 : (2 * K) ^ (-(A + 2 * Q)) * (2 * K) ^ (2 * Q) = (2 * K) ^ (-A) := by
      rw [← Real.rpow_add h2K0]
      congr 1
      ring
    calc (2 * K) ^ (-(A + 2 * Q)) * (F.U * ρ j ^ 2)
        ≤ (2 * K) ^ (-(A + 2 * Q)) * (F.U * ((2 * K) ^ (2 * Q) * S₀ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hF0.le)
            (Real.rpow_nonneg h2K0.le _)
      _ = (2 * K) ^ (-A) * (F.U * S₀ ^ 2) := by
          rw [← h6]
          ring
  have hCG : C_G ≤ Cm := by linarith
  have hCam : Ca ≤ Cm := by linarith
  have hCbm : ∀ j ∈ Finset.Icc 1 N', Cb (N + j) ≤ Cm := by
    intro j hj
    have h1 := Finset.single_le_sum (s := Finset.range (N' + 1)) (f := fun j => Cb (N + j))
      (fun i _ => hCb0 _) (Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_Icc.1 hj).2))
    linarith
  set bad_W := {x : Sample d S | ∃ k, (patch (W.L β e E K) k ∩
      ellipsoid y₀ ((2 * K * t) ^ (M + 1) • 1)).Nonempty ∧
    (lossFactor K t C_G (δ / 2) < (1 : ℝ≥0∞) ∨
        ∃ z' ∈ patchCells (W.L β e E K) ((2 * K) ^ (Q + 5 * √d + 3)) k,
      ∃ z ∈ latticeBox 0 z', lossFactor K t C_G (δ / 2) <
        ENNReal.ofReal (V.weight (x z)) ^ c_A)} with hbad_W
  set bad_a := {x : Sample d S | ¬ GradGood β e E K Ga t M₁₄ Ca (δ / 2) χ₀ 0 F W m y₀ x}
    with hbad_a
  set bad_b : ℕ → Set (Sample d S) := fun j =>
    {x | ¬ GradGood β e E' K Gb t M₁₄ (Cb (N + j)) (δ / 2) χ₀ 0 F (Gs j) m y₀ x} with hbad_b
  have hprob : V.law (bad_W ∪ bad_a ∪ ⋃ j ∈ Finset.Icc 1 N', bad_b j) ≤
      ENNReal.ofReal ((2 * K) ^ C * t ^ (-w)) :=
    union_prob_le hK1 ht0 hcnt0 (by
      rw [hcnt]
      have h5 : (0 : ℝ) ≤ N' := Nat.cast_nonneg _
      push_cast
      nlinarith only [h5, mul_nonneg h5 h5])
          (hbadW.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le h2K hCG) (Real.rpow_nonneg ht0.le _))))
      (hbada.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le h2K hCam) (Real.rpow_nonneg ht0.le _))))
      (fun j hj => (hbadb j hj).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le h2K (hCbm j hj)) (Real.rpow_nonneg ht0.le _))))
  refine le_trans (measure_mono_ae ?_) hprob
  have hnet : ∀ᵐ x ∂V.law, IsNetworkField F.U s.c (F.walkEnv V m κ₀).rateBound (F.field x)
      (fun z => V.weight (x z)) := hmass.environment.isNetworkField
  have hspeed : ∀ᵐ x ∂V.law, ∀ y, 0 ≤ m x y := by
    have h1 : ∀ᵐ x ∂V.law, IsSpeedMass s.c s.k (F.field x) (fun z => V.weight (x z)) (m x) :=
      hmass.environment.isSpeedMass
    filter_upwards [h1] with x hx y
    exact (contactArea_pos d n).le.trans (hx.area_le y)
  filter_upwards [hnet, hspeed] with x hnx hmx
  intro hx
  by_contra hgood
  have hgW : x ∉ bad_W := fun h => hgood (Or.inl (Or.inl h))
  have hga : GradGood β e E K Ga t M₁₄ Ca (δ / 2) χ₀ 0 F W m y₀ x := by
    by_contra h
    exact hgood (Or.inl (Or.inr h))
  have hgb : ∀ j ∈ Finset.Icc 1 N',
      GradGood β e E' K Gb t M₁₄ (Cb (N + j)) (δ / 2) χ₀ 0 F (Gs j) m y₀ x := by
    intro j hj
    by_contra h
    exact hgood (Or.inr (Set.mem_iUnion₂.2 ⟨j, hj, h⟩))
  refine hx (osc_of_good (c₁ := c₁) (c_A := c_A) hd1 hχ hc_A hosc (β := β) (e := e) (E := E)
    (E' := E') (M := M) (M₁₄ := M₁₄) (Q := Q) (G := G) (Ga := Ga) (Gb := Gb) (Ca := Ca)
    (Cm := Cm) (C := C) (C_G := C_G) (δ := δ) (N := N) (N' := N') (Cb := Cb) hK ht1 hQ0
    hδ.le le_rfl (by linarith) hGa0 (by linarith) hGb0 (by linarith) (by linarith) ?_
    (by linarith) le_rfl haux hF0 hS₀1 hWA hrad hreach hWlast
    (hnx.mono_const (le_max_left _ _)) hmx hga hgb hgW)
  intro j hj
  have h1 := Finset.single_le_sum (s := Finset.range (N' + 1)) (f := fun j => Cb (N + j))
    (fun i _ => hCb0 _) (Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_Icc.1 hj).2))
  linarith

end HDHC
