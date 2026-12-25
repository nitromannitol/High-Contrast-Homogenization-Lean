module

public import HDHC.Statements.Compact.LocalMeasurement
import HDHC.Proofs.Closing.Oscillation
import HDHC.Proofs.Closing.Walk
import HDHC.Proofs.Compact.ChainExistence
import HDHC.Proofs.Compact.GoodPatches
import HDHC.Proofs.Compact.LocalMeasurement.Events
import HDHC.Proofs.Compact.LocalMeasurement.Factor
import HDHC.Proofs.Compact.ShapeAxioms
import HDHC.Proofs.ThreeStart.CubeMeans
import HDHC.Proofs.Walk.Closing
import HDHC.Proofs.Walk.ConstantMono
import HDHC.Proofs.Walk.EnvironmentTranspose
import HDHC.Proofs.Walk.GlobalNetwork
import HDHC.Proofs.Walk.UnitPriceBounds

/-!
# Localization in boxes of the ellipsoid

The target `LocalMeasurement.Stmt`, node C17a. The chain of levels has `N ≥ 36 / δ` steps. At each
level the smoothed cell means are bounded by C14 and C15 and their loads are corrected by C3a; the
bad events are those of C14, C15 and of the good patches. The estimate for one good sample is
`K11.sample_estimate`.

The inputs C3a, C14 and C15 are `LowerLevelLoads`, `SmoothedGradient` and `SmoothedOscillation`;
`LimitVoltage` gives the class constants of chains.
-/

public section

open Matrix MeasureTheory
open scoped ENNReal ContDiff

namespace HDHC

open K11 in
/-- C17a: localization in boxes of the ellipsoid. -/
theorem LocalMeasurement.proof : LocalMeasurement.Stmt := by
  have hlim : LimitVoltage.Stmt := LimitVoltage.proof
  have hL : LowerLevelLoads.Stmt := LowerLevelLoads.proof
  have hG : SmoothedGradient.Stmt := SmoothedGradient.proof
  have hO : SmoothedOscillation.Stmt := SmoothedOscillation.proof
  intro d 𝔟 E₀ β e m₀ hd h2000 hth hshape hm₀ hCB c E hc hE s A δ hA hδ
  have hd1 : 1 ≤ d := by omega
  have hcmp1 : 1 ≤ 𝔟.compare := le_trans (by norm_num) h2000
  have hcmp0 : 0 ≤ 𝔟.compare := zero_le_one.trans hcmp1
  have hβ := hshape.half_lt
  have he4 := hshape.quarter_le
  have he2 := hshape.le_half
  have hβ4 := hshape.le_four
  -- the chain
  obtain ⟨cN, hcN⟩ := ChainExistence.proof_of hlim d 𝔟 hd h2000
  set N : ℕ := ⌈36 / δ⌉₊ + 1 with hN
  have hN1 : 1 ≤ N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNδ : 9 / (N : ℝ) ≤ δ / 4 := by
    have h1 : 36 / δ ≤ (N : ℝ) := by
      refine (Nat.le_ceil _).trans ?_
      rw [hN]
      push_cast
      linarith only
    rw [div_le_iff₀ hδ] at h1
    rw [div_le_iff₀ hNr]
    linear_combination h1 / 4
  set c' : ℝ := cN c N with hc'
  have hcc : c ≤ c' := by
    have h1 := hcN.mono c hc (Nat.zero_le N)
    rwa [hcN.zero c hc] at h1
  have hc'1 : 1 ≤ c' := hc.trans hcc
  set E' : ℝ := max E (E₀ e c') with hE'
  have hEE : E ≤ E' := le_max_left _ _
  have hE₀' : E₀ e c' ≤ E' := le_max_right _ _
  have htwo : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ β E : ℝ, IsShape β e → E₀ e c' ≤ E →
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
      1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F G : Level d n S, IsLevel V c' F →
        IsChainBelow V 𝔟.compare c' k F G →
        (2 * K) ^ (-C) * (G.U / F.U) ^ (β + e) ≤ G.radius β e E K / F.radius β e E K ∧
        G.radius β e E K / F.radius β e E K ≤ (2 * K) ^ C * (G.U / F.U) ^ β ∧
        opNorm (F.A⁻¹ * G.A) ≤ (2 * K) ^ C ∧
        opNorm ((F.L β e E K)⁻¹ * G.L β e E K) ≤
          (2 * K) ^ C * (G.radius β e E K / F.radius β e E K) ∧
        opNorm (G.A⁻¹ * F.A) ≤ (2 * K) ^ C * √(F.U / G.U) ∧
        opNorm (F.L β e E K) ≤ (2 * K) ^ (C + E) * F.U ^ (β + 1 / 2) :=
    fun k => hth.two_levels e c' k he4 he2 hc'1
  choose CT hCT0 hCT using htwo
  set CS : ℝ := ∑ k ∈ Finset.range (N + 1), CT k with hCS
  have hCS0 : 0 ≤ CS := Finset.sum_nonneg fun k _ => hCT0 k
  have hCTS : ∀ k ≤ N, CT k ≤ CS := fun k hk =>
    Finset.single_le_sum (fun i _ => hCT0 i) (Finset.mem_range.2 (by omega))
  set A' : ℝ := A + 2 * CS + 2 * (E' - E) with hA'
  have hA'0 : 0 ≤ A' := by linarith only [hA, hCS0, hEE, hA']
  set cS : ℝ := CS + (E' - E) + A / 2 with hcS
  have hcS0 : 0 ≤ cS := by linarith only [hA, hCS0, hEE, hcS]
  obtain ⟨κ, hκ0, hκ⟩ := exists_mean_bounds hlim d 𝔟 hd hcmp1 c' hc'1
  -- the other nodes
  obtain ⟨G3, prof, r₀, hG30, hL'⟩ :=
    hL d 𝔟 E₀ β e m₀ hd h2000 hth hshape hm₀ hCB c' E' hc'1 hE₀'
  obtain ⟨χ₀, hχ⟩ := exists_isBump d
  obtain ⟨G14, hG140, hG14⟩ := hG d 𝔟 E₀ β e m₀ hd h2000 hth hshape hm₀ hCB c' E' hc'1 hE₀'
  have h15 := fun j : ℕ => hO d 𝔟 E₀ β e m₀ hd h2000 hth hshape hm₀ hCB c' E' hc'1 hE₀' χ₀ hχ s j
    A' (δ / 8) hA'0 (by positivity)
  choose G15 hG150 hG15 using h15
  set G15S : ℝ := ∑ j ∈ Finset.range (N + 1), G15 j with hG15S
  have hG15S0 : 0 ≤ G15S := Finset.sum_nonneg fun j _ => hG150 j
  have hG15le : ∀ j ≤ N, G15 j ≤ G15S := fun j hj =>
    Finset.single_le_sum (fun i _ => hG150 i) (Finset.mem_range.2 (by omega))
  set Γx : ℝ := 100 * (d + 1) + CS + cS + κ + G3 + G14 + G15S with hΓx
  have hdr : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hΓx0 : 0 ≤ Γx := by
    linarith only [hdr, hCS0, hcS0, hκ0, hG30, hG140, hG15S0, hΓx]
  refine ⟨Γx, hΓx0, fun M w hM hw => ?_⟩
  set Ms : ℝ := max M (cS + 1) with hMs
  have hMM : M ≤ Ms := le_max_left _ _
  have hMS : cS + 1 ≤ Ms := le_max_right _ _
  have hMs0 : 0 < Ms := by linarith only [hMS, hcS0]
  have hδ8 : 0 < δ / 8 := by positivity
  have h14 := fun j : ℕ => hG14 χ₀ hχ s j (m₀ + d + 1) A' Ms w (δ / 8) hA'0 hMs0.le hw hδ8
  choose C14 hC140 hC14 using h14
  have h15' := fun j : ℕ => hG15 j Ms w hMs0.le hw
  choose C15 hC150 hC15 using h15'
  -- the constants of one cell
  set cs : ℝ := max s.c 1 with hcs
  have hcs1 : 1 ≤ cs := le_max_right _ _
  have hcs0 : 0 ≤ cs := zero_le_one.trans hcs1
  obtain ⟨-, -, -, -, hIB⟩ := InterpolationBounds.proof d hd1
  obtain ⟨cI, hcI1, hcI⟩ := hIB cs hcs1
  obtain ⟨cP, hcP1, hcP⟩ := UnitPriceBounds.proof d cs hd1
  obtain ⟨Cc, hCc1, hCc⟩ := exists_isCut d (m₀ + d + 1) hd1
  have hcI0 : 0 ≤ cI := zero_le_one.trans hcI1
  have hcP0 : 0 ≤ cP := zero_le_one.trans hcP1
  have hCc0 : 0 ≤ Cc := zero_le_one.trans hCc1
  set δ' : ℝ := δ / (8 * (1 + cP) + 4 * cs + 4 * cI) with hδ'
  have hden : 0 < 8 * (1 + cP) + 4 * cs + 4 * cI := by linarith only [hcP0, hcs0, hcI0]
  have hδ'0 : 0 < δ' := div_pos hδ hden
  have hδ'1 : δ' * (8 * (1 + cP) + 4 * cs + 4 * cI) = δ := div_mul_cancel₀ _ hden.ne'
  have hsmall : δ' * cP ≤ δ / 8 ∧ δ' * cs ≤ δ / 4 ∧ δ' * cI ≤ δ / 4 ∧ δ' ≤ δ / 8 := by
    have h1 := mul_nonneg hδ'0.le hcP0
    have h2 := mul_nonneg hδ'0.le hcs0
    have h3 := mul_nonneg hδ'0.le hcI0
    have h4 := hδ'0.le
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (h2 / 2 + h3 / 2 + h4 + hδ'1.le / 8)
    · linear_combination (2 * h1 + h3 + 2 * h4 + hδ'1.le / 4)
    · linear_combination (2 * h1 + h2 + 2 * h4 + hδ'1.le / 4)
    · linear_combination (h1 + h2 / 2 + h3 / 2 + hδ'1.le / 8)
  have hGP := fun j : ℕ => GoodPatches.proof d 𝔟 E₀ β e hd hth hshape c' E' G3 (prof s j A' 0)
    Ms δ' 1 w (r₀ s) hc'1 hE₀' hG30 hMs0 hδ'0 one_pos hw
  choose Cgp hCgp0 hCgp using hGP
  -- the exponents of the estimate
  set C14S : ℝ := ∑ j ∈ Finset.range (N + 1), C14 j with hC14S
  set C15S : ℝ := ∑ j ∈ Finset.range (N + 1), C15 j with hC15S
  set CgS : ℝ := ∑ j ∈ Finset.range (N + 1), Cgp j with hCgS
  have hC14S0 : 0 ≤ C14S := Finset.sum_nonneg fun j _ => hC140 j
  have hC15S0 : 0 ≤ C15S := Finset.sum_nonneg fun j _ => hC150 j
  have hCgS0 : 0 ≤ CgS := Finset.sum_nonneg fun j _ => hCgp0 j
  have h14le : ∀ j ≤ N, C14 j ≤ C14S := fun j hj =>
    Finset.single_le_sum (fun i _ => hC140 i) (Finset.mem_range.2 (by omega))
  have h15le : ∀ j ≤ N, C15 j ≤ C15S := fun j hj =>
    Finset.single_le_sum (fun i _ => hC150 i) (Finset.mem_range.2 (by omega))
  have hgple : ∀ j ≤ N, Cgp j ≤ CgS := fun j hj =>
    Finset.single_le_sum (fun i _ => hCgp0 i) (Finset.mem_range.2 (by omega))
  set Λz : ℝ → ℝ → ℝ := fun Λ t => Λ ^ CgS * t ^ δ' with hΛz
  set Mf : ℝ → ℝ → ℝ := fun Λ t => cs * Λz Λ t ^ cs with hMf
  set PIf : ℝ → ℝ → ℝ := fun Λ t => cI * Λz Λ t ^ cI with hPIf
  set cUf : ℝ → ℝ → ℝ := fun Λ t => cP * Λz Λ t ^ cP with hcUf
  set kf : ℝ → ℝ → ℝ := fun Λ _ => Λ ^ (κ / 2) with hkf
  set PXf : ℝ → ℝ → ℝ := fun Λ t => Λ ^ C14S * t ^ (δ / 8) with hPXf
  set PYf : ℝ → ℝ → ℝ := fun Λ t => Λ ^ C15S * t ^ (δ / 8) with hPYf
  set PSf : ℝ → ℝ → ℝ := fun Λ t => Λ ^ (2 * CS) * t ^ (δ / 4) with hPSf
  set PMf : ℝ → ℝ → ℝ := fun Λ _ => Λ ^ (2 * CS) with hPMf
  set c2f : ℝ → ℝ → ℝ := fun Λ _ => Λ ^ (2 * cS) with hc2f
  set PAf : ℝ → ℝ → ℝ := fun Λ _ => Λ ^ (A / 2) with hPAf
  set PQf : ℝ → ℝ → ℝ := fun Λ t => costFactor d (m₀ + d + 1) N Cc (kf Λ t) (cUf Λ t) (PXf Λ t)
    (PYf Λ t) (PSf Λ t) (PMf Λ t) (𝔟.compare ^ N) (c2f Λ t) (Λz Λ t) with hPQf
  set Φ : ℝ → ℝ → ℝ := fun Λ t => estimateFactor d (Mf Λ t) (kf Λ t) Cc (PAf Λ t)
    (PIf Λ t ^ 2 * 5 ^ d) (PQf Λ t) with hΦ
  have hPoly : IsPoly δ Φ := isPoly_estimate (d := d) (h := m₀ + d + 1) (N := N) (A := A)
    hCc0 hκ0 hCS0 hcS0 hA hδ hC14S0 hC15S0 hCgS0 hcs0 hcI0 hcP0 hcmp0 hsmall
  obtain ⟨CΦ, hCΦ0, hΦb⟩ := hPoly
  set Cf : ℝ := CΦ + (C14S + C15S + CgS + (3 * (N + 1) : ℕ)) with hCf
  have hCf0 : 0 ≤ Cf := by
    rw [hCf]
    positivity
  refine ⟨Cf, hCf0, fun n S _ _ V K hn hK F m κ₀ t hIM hUt htime y₀ => ?_⟩
  -- one environment
  set Λ : ℝ := 2 * K with hΛ
  have hΛ2 : 2 ≤ Λ := by linarith only [hK, hΛ]
  have hΛ0 : 0 < Λ := by linarith only [hΛ2]
  have hΛ1 : 1 ≤ Λ := by linarith only [hΛ2]
  have hU1 : 1 ≤ F.U := hIM.level.one_le
  have hU0 : 0 < F.U := zero_lt_one.trans_le hU1
  have ht1 : 1 ≤ t := hU1.trans hUt
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hcell := hIM.cellEnv
  have hF' : IsLevel V c' F := CompactK1.isLevel_mono hcell hIM.level hc hcc
  have hIM' : IsMassLevel 𝔟 s K c' V F m κ₀ :=
    ⟨hIM.cellEnv, hF', hIM.environment, hIM.admissible⟩
  have hLp : ∀ p q : ℝ, p ≤ q → Λ ^ p ≤ Λ ^ q := fun p q h =>
    Real.rpow_le_rpow_of_exponent_le hΛ1 h
  have hLpos : ∀ p : ℝ, 0 < Λ ^ p := fun p => Real.rpow_pos_of_pos hΛ0 p
  have hL1 : ∀ p : ℝ, 0 ≤ p → 1 ≤ Λ ^ p := fun p hp => Real.one_le_rpow hΛ1 hp
  have hLadd : ∀ p q : ℝ, Λ ^ p * Λ ^ q = Λ ^ (p + q) := fun p q => (Real.rpow_add hΛ0 p q).symm
  -- the levels of the chain
  set Zs : ℕ → ℝ := fun j => F.U ^ (((N - j : ℕ) : ℝ) / N) with hZs
  have hZ0 : Zs 0 = F.U := by
    rw [hZs]
    dsimp only
    rw [Nat.sub_zero, div_self hNr.ne', Real.rpow_one]
  have hZanti : Antitone Zs := fun i j hij => Real.rpow_le_rpow_of_exponent_le hU1
    (div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le_sub_left hij N) hNr.le)
  have hZ1 : ∀ j, 1 ≤ Zs j := fun j => Real.one_le_rpow hU1 (by positivity)
  obtain ⟨Gc, hGc0, hGc, hGred⟩ := hcN.chain c N hc n S V K hn hK hcell F hIM.level Zs hZ0 hZanti
    hZ1
  have hGlev : ∀ j ≤ N, IsLevel V c' (Gc j) := fun j hj => (hGc j hj).2
  have hGU : ∀ j ≤ N, (Gc j).U = Zs j := fun j hj => (hGc j hj).1
  have hchain : ∀ k i, i + k ≤ N → IsChainBelow V 𝔟.compare c' k (Gc i) (Gc (i + k)) := by
    intro k
    induction k with
    | zero => intro i _; exact rfl
    | succ k ih =>
      intro i hik
      refine ⟨Gc (i + 1), hGlev _ (by omega), hGred i (by omega), ?_⟩
      have h1 := ih (i + 1) (by omega)
      rwa [show i + 1 + k = i + (k + 1) by omega] at h1
  have hchain0 : ∀ j ≤ N, IsChainBelow V 𝔟.compare c' j F (Gc j) := by
    intro j hj
    have h1 := hchain j 0 (by omega)
    rwa [zero_add, hGc0] at h1
  have hGUle : ∀ j ≤ N, (Gc j).U ≤ F.U := fun j hj => by
    rw [hGU j hj, ← hZ0]
    exact hZanti (Nat.zero_le j)
  have hGU1 : ∀ j ≤ N, 1 ≤ (Gc j).U := fun j hj => (hGlev j hj).one_le
  set Sr : ℕ → ℝ := fun j => (Gc j).radius β e E' K with hSr
  have hSrpos : ∀ j ≤ N, 0 < Sr j := by
    intro j hj
    have h1 := (hth.one_level β e c' E' hshape hc'1 hE₀' n S V K hn hK hcell (Gc j)
      (hGlev j hj)).1
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos (zero_lt_one.trans_le (hGU1 j hj)) _) h1
  -- the radius of the upper level
  set SE : ℝ := F.radius β e E K with hSE
  have hSEU : F.U ^ β ≤ SE := (hth.one_level β e c E hshape hc hE n S V K hn hK hcell F
    hIM.level).1
  have hSE0 : 0 < SE := lt_of_lt_of_le (Real.rpow_pos_of_pos hU0 _) hSEU
  have htimeE : F.U * SE ^ 2 ≤ Λ ^ A * t := by
    have h1 := mul_le_mul_of_nonneg_left htime (hLpos A).le
    rwa [← mul_assoc, hLadd, add_neg_cancel, Real.rpow_zero, one_mul] at h1
  have hUA : F.U ≤ Λ ^ (A / 2) * √t := by
    have h1 : F.U ^ 2 ≤ F.U * SE ^ 2 := by
      have h2 : F.U ≤ SE ^ 2 := by
        have h3 : F.U ^ (1 : ℝ) ≤ F.U ^ (β * 2) :=
          Real.rpow_le_rpow_of_exponent_le hU1 (by linarith only [hβ])
        rw [Real.rpow_one, Real.rpow_mul hU0.le, Real.rpow_two] at h3
        exact h3.trans (pow_le_pow_left₀ (Real.rpow_nonneg hU0.le _) hSEU 2)
      rw [sq]
      exact mul_le_mul_of_nonneg_left h2 hU0.le
    have h4 := h1.trans htimeE
    have h5 : (Λ ^ (A / 2) * √t) ^ 2 = Λ ^ A * t := by
      rw [mul_pow, Real.sq_sqrt ht0.le, sq, hLadd, add_halves]
    rw [← h5] at h4
    exact (pow_le_pow_iff_left₀ hU0.le (mul_nonneg (hLpos _).le (Real.sqrt_nonneg _))
      two_ne_zero).1 h4
  have hSr0 : Sr 0 = Λ ^ (E' - E) * SE := by
    have h1 : Sr 0 = F.radius β e E' K := by
      rw [hSr]
      dsimp only
      rw [hGc0]
    rw [h1, hSE]
    unfold Level.radius
    rw [← hΛ, ← mul_assoc, ← mul_assoc, hLadd, sub_add_cancel]
  have htime0 : Sr 0 ^ 2 * F.U ≤ Λ ^ (A + 2 * (E' - E)) * t := by
    have h1 : Sr 0 ^ 2 * F.U = Λ ^ (2 * (E' - E)) * (F.U * SE ^ 2) := by
      rw [hSr0, mul_pow, sq (Λ ^ (E' - E)), hLadd, ← two_mul]
      ring
    rw [h1]
    refine (mul_le_mul_of_nonneg_left htimeE (hLpos _).le).trans_eq ?_
    rw [← mul_assoc, hLadd, add_comm]
  -- the radii along the chain
  have hrad : ∀ j ≤ N, Sr j ≤ Λ ^ CS * ((Gc j).U / F.U) ^ β * Sr 0 ∧
      opNorm (F.A⁻¹ * (Gc j).A) ≤ Λ ^ CS := by
    intro j hj
    have h1 := hCT j β E' hshape hE₀' n S V K hn hK hcell (Gc 0) (Gc j) (hGlev 0 (by omega))
      (by have := hchain j 0 (by omega); rwa [zero_add] at this)
    rw [← hΛ] at h1
    obtain ⟨-, h2, h3, -⟩ := h1
    rw [hGc0] at h2 h3
    have h4 : F.radius β e E' K = Sr 0 := by
      rw [hSr]
      dsimp only
      rw [hGc0]
    rw [h4, div_le_iff₀ (hSrpos 0 (by omega))] at h2
    refine ⟨h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hLp _ _ (hCTS j hj)) (Real.rpow_nonneg (div_nonneg
      (zero_le_one.trans (hGU1 j hj)) hU0.le) _)) (hSrpos 0 (by omega)).le),
      h3.trans (hLp _ _ (hCTS j hj))⟩
  have hratio : ∀ j ≤ N, (Gc j).U / F.U ≤ 1 ∧ 0 < (Gc j).U / F.U := fun j hj =>
    ⟨(div_le_one hU0).2 (hGUle j hj), div_pos (zero_lt_one.trans_le (hGU1 j hj)) hU0⟩
  have hrad1 : ∀ j ≤ N, Sr j ≤ Λ ^ CS * Sr 0 := by
    intro j hj
    refine (hrad j hj).1.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (hSrpos 0 (by omega)).le
    exact mul_le_of_le_one_right (hLpos _).le
      (Real.rpow_le_one (hratio j hj).2.le (hratio j hj).1 (by linarith only [hβ]))
  set a0 : ℝ := √(t / F.U) with ha0
  have ha01 : 1 ≤ a0 := by
    rw [ha0, Real.one_le_sqrt, one_le_div hU0]
    exact hUt
  have ha00 : 0 ≤ a0 := Real.sqrt_nonneg _
  have hSra : ∀ j ≤ N, Sr j ≤ Λ ^ cS * a0 := by
    intro j hj
    have h1 : Sr 0 ≤ Λ ^ (A / 2 + (E' - E)) * a0 := by
      refine (pow_le_pow_iff_left₀ (hSrpos 0 (by omega)).le
        (mul_nonneg (hLpos _).le ha00) two_ne_zero).1 ?_
      have h2 : (Λ ^ (A / 2 + (E' - E)) * a0) ^ 2 = Λ ^ (A + 2 * (E' - E)) * t / F.U := by
        rw [mul_pow, ha0, Real.sq_sqrt (div_nonneg ht0.le hU0.le), sq, hLadd, mul_div_assoc]
        congr 2
        ring
      rw [h2, le_div_iff₀ hU0]
      exact htime0
    refine (hrad1 j hj).trans ((mul_le_mul_of_nonneg_left h1 (hLpos _).le).trans_eq ?_)
    rw [← mul_assoc, hLadd, hcS]
    congr 2
    ring
  have hscale : ∀ j ≤ N, Sr j ^ 2 * F.U ^ 2 ≤ Λ ^ (2 * cS) * (Gc j).U * t := by
    intro j hj
    set q : ℝ := (Gc j).U / F.U with hq
    obtain ⟨hq1, hq0⟩ := hratio j hj
    have h1 := pow_le_pow_left₀ (hSrpos j hj).le (hrad j hj).1 2
    have h2 : (q ^ β) ^ 2 ≤ q := by
      rw [← Real.rpow_two, ← Real.rpow_mul hq0.le]
      conv_rhs => rw [← Real.rpow_one q]
      exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1 (by linarith only [hβ])
    have h3 : Sr j ^ 2 ≤ Λ ^ (2 * CS) * q * Sr 0 ^ 2 := by
      refine h1.trans ?_
      rw [mul_pow, mul_pow, sq (Λ ^ CS), hLadd, ← two_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (hLpos _).le) (sq_nonneg _)
    have h4 : q * F.U = (Gc j).U := by rw [hq, div_mul_cancel₀ _ hU0.ne']
    have h5 : Λ ^ (2 * CS) * Λ ^ (A + 2 * (E' - E)) = Λ ^ (2 * cS) := by
      rw [hLadd, hcS]
      congr 1
      ring
    calc Sr j ^ 2 * F.U ^ 2 ≤ Λ ^ (2 * CS) * q * Sr 0 ^ 2 * F.U ^ 2 :=
          mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
      _ = Λ ^ (2 * CS) * (q * F.U) * (Sr 0 ^ 2 * F.U) := by ring
      _ ≤ Λ ^ (2 * CS) * (q * F.U) * (Λ ^ (A + 2 * (E' - E)) * t) :=
          mul_le_mul_of_nonneg_left htime0 (mul_nonneg (hLpos _).le
            (mul_nonneg hq0.le hU0.le))
      _ = Λ ^ (2 * cS) * (Gc j).U * t := by
          rw [h4, ← h5]
          ring
  have htimej : ∀ j ≤ N, Λ ^ (-A') * (F.U * Sr j ^ 2) ≤ t := by
    intro j hj
    have h1 := pow_le_pow_left₀ (hSrpos j hj).le (hrad1 j hj) 2
    have h2 : F.U * Sr j ^ 2 ≤ Λ ^ A' * t := by
      calc F.U * Sr j ^ 2 ≤ F.U * (Λ ^ CS * Sr 0) ^ 2 := mul_le_mul_of_nonneg_left h1 hU0.le
        _ = Λ ^ (2 * CS) * (Sr 0 ^ 2 * F.U) := by
            rw [mul_pow, sq (Λ ^ CS), hLadd, ← two_mul]
            ring
        _ ≤ Λ ^ (2 * CS) * (Λ ^ (A + 2 * (E' - E)) * t) :=
            mul_le_mul_of_nonneg_left htime0 (hLpos _).le
        _ = Λ ^ A' * t := by
            rw [← mul_assoc, hLadd, hA']
            congr 2
            ring
    refine (mul_le_mul_of_nonneg_left h2 (hLpos _).le).trans_eq ?_
    rw [← mul_assoc, hLadd, neg_add_cancel, Real.rpow_zero, one_mul]
  have hstep : ∀ j < N, Sr j ^ 2 ≤ Λ ^ (2 * CS) * t ^ (δ / 4) * Sr (j + 1) ^ 2 ∧
      opNorm ((Sr j • (Gc j).A)⁻¹ * (Sr (j + 1) • (Gc (j + 1)).A)) ≤ Λ ^ (2 * CS) := by
    intro j hj
    have hj0 : j ≤ N := by omega
    have hj1 : j + 1 ≤ N := hj
    have h1 := hCT 1 β E' hshape hE₀' n S V K hn hK hcell (Gc j) (Gc (j + 1)) (hGlev j hj0)
      (hchain 1 j hj1)
    rw [← hΛ] at h1
    obtain ⟨h2, h3, -, h4, -⟩ := h1
    have hC1 := hCTS 1 hN1
    have hUj : 0 < (Gc j).U := zero_lt_one.trans_le (hGU1 j hj0)
    have hUj1 : 0 < (Gc (j + 1)).U := zero_lt_one.trans_le (hGU1 (j + 1) hj1)
    have hquot : (Gc (j + 1)).U / (Gc j).U = F.U ^ (-(1 / (N : ℝ))) := by
      rw [hGU j hj0, hGU (j + 1) hj1, hZs]
      dsimp only
      rw [← Real.rpow_sub hU0]
      congr 1
      rw [Nat.cast_sub hj0, Nat.cast_sub hj1]
      push_cast
      field_simp
      ring
    have hS0 := hSrpos j hj0
    have hS1 := hSrpos (j + 1) hj1
    change Λ ^ (-CT 1) * ((Gc (j + 1)).U / (Gc j).U) ^ (β + e) ≤ Sr (j + 1) / Sr j at h2
    change Sr (j + 1) / Sr j ≤ Λ ^ CT 1 * ((Gc (j + 1)).U / (Gc j).U) ^ β at h3
    change opNorm ((Sr j • (Gc j).A)⁻¹ * (Sr (j + 1) • (Gc (j + 1)).A)) ≤
      Λ ^ CT 1 * (Sr (j + 1) / Sr j) at h4
    constructor
    · rw [hquot, ← Real.rpow_mul hU0.le, le_div_iff₀ hS0] at h2
      set p : ℝ := 1 / (N : ℝ) * (β + e) with hp
      have h5 : -(1 / (N : ℝ)) * (β + e) = -p := by rw [hp]; ring
      rw [h5] at h2
      have h6 : Sr j ≤ Λ ^ CS * F.U ^ p * Sr (j + 1) := by
        have h7 := mul_le_mul_of_nonneg_left h2
          (mul_nonneg (hLpos (CT 1)).le (Real.rpow_nonneg hU0.le p))
        have h8 : Λ ^ CT 1 * F.U ^ p * (Λ ^ (-CT 1) * F.U ^ (-p) * Sr j) = Sr j := by
          have h9 : Λ ^ CT 1 * Λ ^ (-CT 1) = 1 := by
            rw [hLadd, add_neg_cancel, Real.rpow_zero]
          have h10 : F.U ^ p * F.U ^ (-p) = 1 := by
            rw [← Real.rpow_add hU0, add_neg_cancel, Real.rpow_zero]
          linear_combination (F.U ^ p * F.U ^ (-p) * Sr j) * h9 + Sr j * h10
        rw [h8] at h7
        exact h7.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hLp _ _ hC1)
          (Real.rpow_nonneg hU0.le _)) hS1.le)
      have h11 := pow_le_pow_left₀ hS0.le h6 2
      rw [mul_pow, mul_pow, sq (Λ ^ CS), hLadd, ← two_mul] at h11
      refine h11.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (hLpos _).le)
        (sq_nonneg _))
      rw [← Real.rpow_two, ← Real.rpow_mul hU0.le]
      have h12 : p * 2 ≤ δ / 4 := by
        refine le_trans ?_ hNδ
        have h13 : p * 2 = (β + e) * 2 / N := by rw [hp]; ring
        rw [h13]
        exact div_le_div_of_nonneg_right (by linarith only [hβ4, he2]) hNr.le
      exact (Real.rpow_le_rpow_of_exponent_le hU1 h12).trans
        (Real.rpow_le_rpow hU0.le hUt (by positivity))
    · refine h4.trans ?_
      have h5 : Sr (j + 1) / Sr j ≤ Λ ^ CT 1 := by
        refine h3.trans (mul_le_of_le_one_right (hLpos _).le ?_)
        refine Real.rpow_le_one (div_nonneg hUj1.le hUj.le) ?_ (by linarith only [hβ])
        rw [div_le_one hUj]
        exact (hGred j hj).le
      refine (mul_le_mul_of_nonneg_left h5 (hLpos _).le).trans ?_
      rw [hLadd]
      exact hLp _ _ (by linarith only [hC1])
  -- the mean matrices
  have hbounds := hκ n S V K hK hcell
  have hframe : IsFrameBound F (Λ ^ (κ / 2)) :=
    isFrameBound hF' hΛ1 hκ0 fun a => by
      have h1 := (hbounds F hF').1 a
      rwa [← hΛ] at h1
  have hform : ∀ j ≤ N, ∀ w : Vec d,
      (Gc j).form (w, F.Km *ᵥ w) ≤ 𝔟.compare ^ N / (Gc j).U * vecNormSq (F.A *ᵥ w) := by
    intro j hj v
    have h1 := (chain_form_le (V := V) (c := c') hcmp0
      (fun F G hF hG hr p q => (hbounds F hF).2 G hG hr p q) j F (Gc j) hF'
      (hchain0 j hj)).2.2 v (F.Km *ᵥ v)
    have h2 : meanForm F.T F.Km v (F.Km *ᵥ v) / √F.U = vecNormSq (F.A *ᵥ v) / F.U := by
      have h3 : meanForm F.T F.Km v (F.Km *ᵥ v) = v ⬝ᵥ (F.T *ᵥ v) := by
        rw [meanForm, sub_self, mulVec_zero, dotProduct_zero, add_zero]
      have h4 : vecNormSq (F.A *ᵥ v) = √F.U * v ⬝ᵥ (F.T *ᵥ v) := by
        rw [← elen_sq, elen_A_sq hF', Level.M, smul_mulVec, dotProduct_smul, smul_eq_mul]
      have h5 := Real.mul_self_sqrt hU0.le
      have h6 : 0 < √F.U := Real.sqrt_pos.2 hU0
      rw [h3, h4, div_eq_div_iff h6.ne' hU0.ne']
      linear_combination -(v ⬝ᵥ (F.T *ᵥ v)) * h5
    have hUj : 0 < (Gc j).U := zero_lt_one.trans_le (hGU1 j hj)
    change meanForm (Gc j).T (Gc j).Km v (F.Km *ᵥ v) / √(Gc j).U ≤ _
    refine h1.trans ?_
    rw [h2]
    have h7 : 𝔟.compare ^ j * (F.U / (Gc j).U) * (vecNormSq (F.A *ᵥ v) / F.U) =
        𝔟.compare ^ j / (Gc j).U * vecNormSq (F.A *ᵥ v) := by
      field_simp
    rw [h7]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ hcmp1 hj) hUj.le) (vecNormSq_nonneg _)
  -- the loads at the levels of the chain
  have hloads : ∀ j : ℕ, ∃ (Y : LoadFamily d n S) (Z : (Fin d → ℤ) → Sample d S → ℝ≥0∞), j ≤ N →
      IsLoadFamily V.law (Gc j).net ((Gc j).L β e E' K) (Λ ^ G3) (m₀ + d + 1) Y ∧
      IsTameFamily V.law (prof s j A' 0) K F.U Z ∧
      HasLoadBound V.law (Gc j).form ((Gc j).L β e E' K) (m₀ + d + 1) Y Z
        fun x => massCost V F (m x) t 0 x := by
    intro j
    by_cases hj : j ≤ N
    · obtain ⟨Y, hY, hrest⟩ := hL' n S V K hn hK hcell (Gc j) (hGlev j hj)
      obtain ⟨Z, hZt, -, hZb⟩ := hrest s j A' 0 F m κ₀ t hA'0 le_rfl hIM' (hchain0 j hj)
        (htimej j hj) ht0
      exact ⟨Y, Z, fun _ => ⟨hY, hZt, hZb⟩⟩
    · exact ⟨⟨fun _ _ _ _ => 0, fun _ _ _ _ _ => 0, fun _ _ => 0⟩, fun _ _ => 0,
        fun h => absurd h hj⟩
  choose Y Z hYZ using hloads
  -- the bad events
  have hP14 := fun j (hj : j ≤ N) => hC14 j n S V K hn hK F (Gc j) m κ₀ t hIM' (hGlev j hj)
    (hchain0 j hj) hUt (htimej j hj) y₀
  have hP15 := fun j (hj : j ≤ N) => hC15 j n S V K hn hK F (Gc j) m κ₀ t hIM' (hGlev j hj)
    (hchain0 j hj) hUt (htimej j hj) y₀
  have hPgp := fun j (hj : j ≤ N) => hCgp j n S V K hn hK hcell (Gc j) (hGlev j hj) (Z j) t y₀
    ((hGUle j hj).trans hUt) (isTameFamily_mono_time (n := n) (zero_lt_one.trans hK).le hU0.le
      hUt (hYZ j hj).2.1)
  refine le_trans (measure_bad_le N _ _ _ _ _ _ hP14 hP15 hPgp ?_)
    (sum_three_le hΛ2 ht0.le N (C1 := C14) (C2 := C15) (C3 := Cgp) (C := Cf)
      (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_))
  rotate_left
  · have := h14le j hj
    linarith only [this, hCf, hCΦ0, hC15S0, hCgS0]
  · have := h15le j hj
    linarith only [this, hCf, hCΦ0, hC14S0, hCgS0]
  · have := hgple j hj
    linarith only [this, hCf, hCΦ0, hC14S0, hC15S0]
  -- a good sample
  have hae1 : ∀ᵐ x ∂V.law, IsNetworkField F.U s.c (F.walkEnv V m κ₀).rateBound (F.field x)
      (fun z => V.weight (x z)) := hIM.environment.isNetworkField
  have hae2 : ∀ᵐ x ∂V.law, IsSpeedMass s.c s.k (F.field x) (fun z => V.weight (x z)) (m x) :=
    hIM.environment.isSpeedMass
  have hae3 : ∀ᵐ x ∂V.law, ∀ j, j ≤ N →
      (∀ k b, IsLoadField (m₀ + d + 1) b →
        IsCorrection (patchCells ((Gc j).L β e E' K) (Λ ^ G3) k) ((Y j).volt k b x)
          ((Y j).current k b x)) ∧
      (∀ k b, IsLoadField (m₀ + d + 1) b →
        Disjoint (patch ((Gc j).L β e E' K) k) (tsupport b) →
        (Y j).volt k b x = 0 ∧ (Y j).current k b x = 0) ∧
      (∀ b, IsLoadField (m₀ + d + 1) b →
        massCost V F (m x) t 0 x b ((Y j).sumVolt b x) ((Y j).sumCurrent b x) ≤
          ∑' k, Z j k x * patchIntegral (Gc j).form ((Gc j).L β e E' K) (m₀ + d + 1) b k) := by
    rw [ae_all_iff]
    intro j
    by_cases hj : j ≤ N
    · obtain ⟨hY, -, hZb⟩ := hYZ j hj
      filter_upwards [hY.isCorrection, hY.eq_zero, hZb] with x h1 h2 h3
      exact fun _ => ⟨h1, h2, fun b hb => (h3 b hb).1⟩
    · exact Filter.Eventually.of_forall fun x h => absurd h hj
  filter_upwards [hae1, hae2, hae3] with x hnet hmass hload hgood
  intro 𝓐 h𝓐 O a r r' y₁ D₀ v hE hD₀ hr hr' hbox heq
  set B : (Fin d → ℤ) → CellMap d n := 𝓐 x with hB
  set H0 : (Fin d → ℤ) → ℝ := fun z => V.weight (x z) with hH0
  have hsc : s.c ≤ cs := le_max_left _ _
  have hreg : ∀ z, IsRegularCellMap F.U cs (H0 z) (F.field x z) := fun z =>
    (hnet.regular z).mono_const hU0.le (hnet.one_le_H z) hsc
  have hcase : ∃ σ : ℝ, |σ| = 1 ∧ (∀ z, IsRegularCellMap F.U cs (H0 z) (B z)) ∧
      (∀ z b, B z b b = F.field x z b b) ∧ ∀ z (p q : Terminal d n → ℝ), IsZeroTotal q →
        unitPrice F.U (B z) p (σ • q) = unitPrice F.U (F.field x z) p q := by
    rcases h𝓐 with h | h
    · have hBz : ∀ z, B z = F.field x z := fun z => by rw [hB, h]
      refine ⟨1, abs_one, fun z => hBz z ▸ hreg z, fun z b => by rw [hBz], fun z p q _ => ?_⟩
      rw [hBz, one_smul]
    · rw [Set.mem_singleton_iff] at h
      have hBz : ∀ z, B z = (F.field x z)ᵀ := fun z => by rw [hB, h]
      refine ⟨-1, by simp, fun z => hBz z ▸ (hreg z).transpose, fun z b => by
        rw [hBz, transpose_apply], fun z p q _ => ?_⟩
      rw [hBz, unitPrice, unitPrice, PriceN2.price_transpose]
      congr 1
      rw [neg_one_smul, smul_neg, neg_neg]
  obtain ⟨σ, hσ1, hBreg, hBdiag, hσ⟩ := hcase
  have hBn : ∀ z, IsNetwork (B z) := fun z => (hBreg z).isNetwork
  have hBi : ∀ z, IsIrreducible (B z) := fun z => (hBreg z).isIrreducible
  have hm : ∀ y, contactArea d n ≤ m x y := hmass.area_le
  have hnetB : IsNetworkField F.U cs (F.walkEnv V m κ₀).rateBound B H0 :=
    ⟨hnet.one_le_U, hnet.one_le_H, hBreg, fun z b => by
      rw [hBdiag]; exact hnet.rate_le z b⟩
  -- the cells of the outer box
  have hfinW : (cellsMeeting (frameBox O y₁ r')).Finite :=
    finite_cellsMeeting fun y hy => norm_sub_le_of_frameBox hE.1 hy
  set W : Finset (Fin d → ℤ) := hfinW.toFinset with hWdef
  have hW : (W : Set (Fin d → ℤ)) = cellsMeeting (frameBox O y₁ r') := hfinW.coe_toFinset
  have hfinI : (cellsMeeting (frameBox O y₁ r)).Finite :=
    finite_cellsMeeting fun y hy => norm_sub_le_of_frameBox hE.1 hy
  set Zin : Finset (Fin d → ℤ) := hfinI.toFinset with hZindef
  set H : ℝ := ∑ z ∈ W, (cellE B z v + t⁻¹ * ∑ a, m x (glue z a) * v (glue z a) ^ 2) with hH
  have h2Kt : 1 ≤ Λ * t := one_le_mul_of_one_le_of_one_le hΛ1 ht1
  set ball : Set (Vec d) := ellipsoid y₀ ((Λ * t) ^ Ms • 1) with hball
  have hboxball : frameBox O y₁ r' ⊆ ball := fun y hy =>
    mem_ellipsoid_one_mono (Real.rpow_pos_of_pos (zero_lt_one.trans_le h2Kt) _)
      (Real.rpow_le_rpow_of_exponent_le h2Kt hMM) (hbox hy)
  -- the good patches
  have hgoodgp : ∀ j ≤ N, ∀ k, (patch ((Gc j).L β e E' K) k ∩ ball).Nonempty →
      Z j k x ≤ lossFactor K t (Cgp j) δ' ∧
        ∀ z' ∈ patchCells ((Gc j).L β e E' K) (Λ ^ G3) k, ∀ z ∈ latticeBox (r₀ s) z',
          ENNReal.ofReal (V.weight (x z)) ≤ lossFactor K t (Cgp j) δ' := by
    intro j hj k hk
    have h1 := (hgood j hj).2.2
    have h2 : ¬ (lossFactor K t (Cgp j) δ' < Z j k x ∨
        ∃ z' ∈ patchCells ((Gc j).L β e E' K) (Λ ^ G3) k, ∃ z ∈ latticeBox (r₀ s) z',
          lossFactor K t (Cgp j) δ' < ENNReal.ofReal (V.weight (x z)) ^ (1 : ℝ)) := fun h =>
      h1 ⟨k, hk, h⟩
    rw [not_or] at h2
    refine ⟨not_lt.1 h2.1, fun z' hz' z hz => not_lt.1 fun h => h2.2 ⟨z', hz', z, hz, ?_⟩⟩
    rwa [ENNReal.rpow_one]
  have hlf : ∀ j ≤ N, lossFactor K t (Cgp j) δ' ≤ ENNReal.ofReal (Λz Λ t) := fun j hj =>
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hLp _ _ (hgple j hj))
      (Real.rpow_nonneg ht0.le _))
  have hΛz1 : 1 ≤ Λz Λ t :=
    one_le_mul_of_one_le_of_one_le (hL1 _ hCgS0) (Real.one_le_rpow ht1 hδ'0.le)
  have hΛz0 : 0 ≤ Λz Λ t := zero_le_one.trans hΛz1
  have hweight : ∀ z ∈ W, H0 z ≤ Λz Λ t := by
    intro z hz
    rw [← Finset.mem_coe, hW] at hz
    obtain ⟨y, hy, hyb⟩ := hz
    have hY0 := (hYZ 0 (by omega)).1
    have h1 : ∃ k, (Y 0).bump k (intVec z + y) ≠ 0 := by
      by_contra h
      have h2 := hY0.sum_bump (intVec z + y)
      rw [tsum_congr (g := fun _ => (0 : ℝ)) fun k => by
        by_contra h3; exact h ⟨k, h3⟩, tsum_zero] at h2
      exact zero_ne_one h2
    obtain ⟨k, hk⟩ := h1
    have h4 : intVec z + y ∈ ellipsoid (patchCenter ((Gc 0).L β e E' K) k)
        ((Gc 0).L β e E' K) := hY0.support_bump k (subset_tsupport _ hk)
    have h5 : intVec z + y ∈ patch ((Gc 0).L β e E' K) k := mem_ellipsoid_smul one_le_two h4
    have h6 : z ∈ patchCells ((Gc 0).L β e E' K) (Λ ^ G3) k :=
      ⟨y, hy, mem_ellipsoid_smul (hL1 _ hG30) h4⟩
    have h7 := (hgoodgp 0 (by omega) k ⟨_, h5, hboxball hyb⟩).2 z h6 z
      (Interp.self_mem_latticeBox _ z)
    exact (ENNReal.ofReal_le_ofReal_iff hΛz0).1 (h7.trans (hlf 0 (by omega)))
  -- the bounds of the cells
  have hMf1 : 1 ≤ Mf Λ t :=
    one_le_mul_of_one_le_of_one_le hcs1 (Real.one_le_rpow hΛz1 hcs0)
  have hcsM : cs ≤ Mf Λ t :=
    le_mul_of_one_le_right hcs0 (Real.one_le_rpow hΛz1 hcs0)
  have hcellb : ∀ z ∈ W, HasCellBounds F.U (Mf Λ t) (Mf Λ t) (B z) := by
    intro z hz
    refine (hBreg z).bounds.mono (hBn z) hU0.le hcsM ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (zero_le_one.trans (hnet.one_le_H z)) (hweight z hz) hcs0) hcs0
  have hPI1 : 1 ≤ PIf Λ t :=
    one_le_mul_of_one_le_of_one_le hcI1 (Real.one_le_rpow hΛz1 hcI0)
  have hsol : SolvesOn W B (m x) v t := by
    intro z hz b
    rw [← Finset.mem_coe, hW] at hz
    have h1 := heq z hz b
    rw [(GlobalNetwork.proof d n hd1 B hBn).2.2.1] at h1
    rw [← mul_assoc]
    exact h1
  have hinterp : ∀ z : Fin d → ℤ, latticeBox 2 z ⊆ W →
      let bm := boxMean (latticeBox 2 z) v
      let e := PIf Λ t * √(F.U * ∑ z' ∈ latticeBox 2 z, cellE B z' v)
      (∀ y, y - intVec z ∈ closedCell d → |interp v y - bm| ≤ e ∧
        ∀ y', y' - intVec z ∈ closedCell d → |interp v y - interp v y'| ≤ e * eucDist y y') ∧
      √(areaNormSq fun a => cellVolt v z a - bm) ≤ e := by
    intro z hz
    exact hcI n F.U _ B H0 hnetB v z (Λz Λ t) fun z' hz' => hweight z' (hz hz')
  have hflat : ∀ z ∈ W, ∀ (ℓ q : Terminal d n → ℝ) (b : ℝ), 0 ≤ b → HasLipBound ℓ b →
      IsZeroTotal q → unitPrice F.U (F.field x z) ℓ q ≤ cUf Λ t * (b ^ 2 + currentNormSq q) := by
    intro z hz ℓ q b hb hℓ hq
    have h1 := (hcP n F.U (H0 z) hU1 (hnet.one_le_H z) (F.field x z) (hreg z)).2.2.2 ℓ q b hb
      hℓ hq
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (contactArea_pos d n).le)))
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (zero_le_one.trans (hnet.one_le_H z)) (hweight z hz) hcP0) hcP0
  -- the width
  set g : ℝ := Λ ^ Γx * D₀ * a0 with hg
  have hD0 : 0 < D₀ := zero_lt_one.trans_le hD₀
  have hg0 : 0 < g := mul_pos (mul_pos (hLpos _) hD0) (zero_lt_one.trans_le ha01)
  have hbig : ∀ p : ℝ, p ≤ Γx → Λ ^ p * a0 ≤ g := by
    intro p hp
    refine mul_le_mul_of_nonneg_right ((hLp _ _ hp).trans ?_) ha00
    exact le_mul_of_one_le_right (hLpos _).le hD₀
  have hA0 := fun i => one_le_mul_eigenvalue hF' hframe hE i
  have hwide : ∀ i, 60 * d ≤ g * a i := by
    intro i
    obtain ⟨hai, hka⟩ := hA0 i
    have h1 : Λ ^ (κ / 2 + (60 * d : ℕ)) ≤ g := by
      have h2 := hbig (κ / 2 + (60 * d : ℕ)) (by
        push_cast
        linarith only [hdr, hCS0, hcS0, hκ0, hG30, hG140, hG15S0, hΓx])
      exact (le_mul_of_one_le_right (hLpos _).le ha01).trans h2
    have h3 : (60 * d : ℝ) ≤ Λ ^ (60 * d : ℕ) := by
      have h4 : ((60 * d : ℕ) : ℝ) ≤ (2 : ℝ) ^ (60 * d : ℕ) := by
        exact_mod_cast Nat.lt_two_pow_self.le
      push_cast at h4
      exact h4.trans (pow_le_pow_left₀ zero_le_two hΛ2 _)
    rw [Real.rpow_add hΛ0, Real.rpow_natCast] at h1
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 hai.le)
    refine h3.trans ?_
    have h5 := mul_le_mul_of_nonneg_left hka (pow_nonneg hΛ0.le (60 * d))
    rw [mul_one] at h5
    exact h5.trans_eq (by ring)
  have hgeo : SampleGeometry F.A O a r r' y₁ g ball :=
    ⟨⟨hE, fun i => (hA0 i).1, isUnit_det_A hF', hr, hg0, hwide⟩, fun i => hr' i, hboxball⟩
  have hginv : g⁻¹ ≤ √(F.U / t) / D₀ := by
    have h1 : √(F.U / t) = a0⁻¹ := by
      rw [ha0, ← Real.sqrt_inv, inv_div]
    have h2 : g⁻¹ = (Λ ^ Γx)⁻¹ * (a0⁻¹ / D₀) := by
      rw [hg, mul_inv, mul_inv, div_eq_mul_inv, mul_assoc, mul_comm D₀⁻¹]
    rw [h1, h2]
    exact mul_le_of_le_one_left (div_nonneg (inv_nonneg.2 ha00) hD0.le)
      (inv_le_one_of_one_le₀ (hL1 _ hΓx0))
  have hsd : √d ≤ Λ ^ (d : ℝ) := by
    have h1 : √d ≤ d := by
      rw [Real.sqrt_le_left hdr]
      exact le_self_pow₀ (by exact_mod_cast hd1) two_ne_zero
    have h2 : (d : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast Nat.lt_two_pow_self.le
    rw [Real.rpow_natCast]
    exact h1.trans (h2.trans (pow_le_pow_left₀ zero_le_two hΛ2 _))
  have hnat : ∀ k : ℕ, (2 : ℝ) ^ k ≤ Λ ^ (k : ℝ) := fun k => by
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ zero_le_two hΛ2 _
  have hρ : ∀ j ≤ N, Sr j * Λ ^ CS * √d ≤ Λ ^ (cS + CS + d) * a0 := by
    intro j hj
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_right (hSra j hj) (hLpos CS).le) hsd
      (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg (hLpos _).le ha00) (hLpos _).le)
    refine h1.trans_eq ?_
    rw [← hLadd (cS + CS), ← hLadd cS]
    ring
  have hρ0 : ∀ j ≤ N, 0 ≤ Sr j * Λ ^ CS * √d := fun j hj =>
    mul_nonneg (mul_nonneg (hSrpos j hj).le (hLpos _).le) (Real.sqrt_nonneg _)
  have hρg : ∀ j ≤ N, Sr j * Λ ^ CS * √d + 1 ≤ g := by
    intro j hj
    have h1 : 1 ≤ Λ ^ (cS + CS + d) * a0 :=
      one_le_mul_of_one_le_of_one_le (hL1 _ (by linarith only [hcS0, hCS0, hdr])) ha01
    have h2 := hbig (cS + CS + d + 1) (by
      linarith only [hdr, hκ0, hG30, hG140, hG15S0, hΓx])
    have h3 : Λ ^ (cS + CS + d) * a0 * 2 ≤ Λ ^ (cS + CS + d + 1) * a0 := by
      rw [Real.rpow_add_one hΛ0.ne', mul_right_comm]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hΛ2 (hLpos _).le) ha00
    linarith only [hρ j hj, h1, h2, h3]
  have hρ3 : ∀ j ≤ N, Sr j * Λ ^ CS * √d * (Λ ^ G3 + 2) ≤ g / 8 := by
    intro j hj
    have h1 : Λ ^ G3 + 2 ≤ Λ ^ (G3 + 2) := by
      have h2 : (4 : ℝ) ≤ Λ ^ (2 : ℝ) := by
        refine le_trans ?_ (hnat 2)
        norm_num
      have h3 := hL1 G3 hG30
      have h4 := mul_le_mul_of_nonneg_left h2 (hLpos G3).le
      rw [hLadd] at h4
      linarith only [h3, h4]
    have h5 : (8 : ℝ) ≤ Λ ^ (3 : ℝ) := by
      refine le_trans ?_ (hnat 3)
      norm_num
    have h6 := mul_le_mul (mul_le_mul (hρ j hj) h1 (add_nonneg (hLpos _).le zero_le_two)
      (mul_nonneg (hLpos _).le ha00)) h5 (by norm_num)
      (mul_nonneg (mul_nonneg (hLpos _).le ha00) (hLpos _).le)
    have h7 : Λ ^ (cS + CS + d) * a0 * Λ ^ (G3 + 2) * Λ ^ (3 : ℝ) =
        Λ ^ (cS + CS + d + G3 + 5) * a0 := by
      rw [show cS + CS + d + G3 + 5 = (cS + CS + d) + (G3 + 2) + 3 by ring,
        ← hLadd (cS + CS + d + (G3 + 2)), ← hLadd (cS + CS + d)]
      ring
    have h8 := hbig (cS + CS + d + G3 + 5) (by
      linarith only [hdr, hκ0, hG140, hG15S0, hΓx])
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
    exact h6.trans (h7.le.trans h8)
  set Γj : ℕ → ℝ := fun j => Λ ^ G14 + Λ ^ G15 j with hΓj
  have hρ14 : ∀ j ≤ N, 0 ≤ Γj j ∧ Γj j * Sr j * Λ ^ CS ≤ g / 12 := by
    intro j hj
    have hΓ0 : 0 ≤ Γj j := add_nonneg (hLpos _).le (hLpos _).le
    refine ⟨hΓ0, ?_⟩
    have h1 : Γj j ≤ Λ ^ (G14 + G15S + 1) := by
      have h2 : Λ ^ G14 ≤ Λ ^ (G14 + G15S) := hLp _ _ (by linarith only [hG15S0])
      have h3 : Λ ^ G15 j ≤ Λ ^ (G14 + G15S) :=
        hLp _ _ (by linarith only [hG15le j hj, hG140])
      rw [Real.rpow_add_one hΛ0.ne']
      have h4 := mul_le_mul_of_nonneg_left hΛ2 (hLpos (G14 + G15S)).le
      rw [hΓj]
      dsimp only
      linarith only [h2, h3, h4]
    have h5 : (12 : ℝ) ≤ Λ ^ (4 : ℝ) := by
      refine le_trans ?_ (hnat 4)
      norm_num
    have h6 := mul_le_mul (mul_le_mul (mul_le_mul h1 (hSra j hj) (hSrpos j hj).le (hLpos _).le)
      le_rfl (hLpos CS).le (mul_nonneg (hLpos _).le (mul_nonneg (hLpos _).le ha00))) h5
      (by norm_num) (mul_nonneg (mul_nonneg (hLpos _).le (mul_nonneg (hLpos _).le ha00))
      (hLpos _).le)
    have h7 : Λ ^ (G14 + G15S + 1) * (Λ ^ cS * a0) * Λ ^ CS * Λ ^ (4 : ℝ) =
        Λ ^ (G14 + G15S + cS + CS + 5) * a0 := by
      rw [show G14 + G15S + cS + CS + 5 = (G14 + G15S + 1) + cS + CS + 4 by ring,
        ← hLadd (G14 + G15S + 1 + cS + CS), ← hLadd (G14 + G15S + 1 + cS),
        ← hLadd (G14 + G15S + 1)]
      ring
    have h8 := hbig (G14 + G15S + cS + CS + 5) (by
      linarith only [hdr, hκ0, hG30, hΓx])
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 12)]
    exact h6.trans (h7.le.trans h8)
  have hcut : IsCut F.A (boxCutoff O y₁ r fun i => g * a i) Cc g (m₀ + d + 1) :=
    hCc F.A O a r y₁ g hE (fun i => (hA0 i).1) (isUnit_det_A hF') hg0 hr
  -- the smoothed cell means
  set sm : ℕ → Vec d → ℝ := fun j => kernelMean χ₀ (Sr j • (Gc j).A) (cellStep v) with hsmd
  have hsm : ∀ j ≤ N, ContDiff ℝ ∞ (sm j) := fun j hj =>
    MeanPotential.contDiff_kernelMean hχ ((posDef_A (hGlev j hj)).smul (hSrpos j hj))
      (locallyIntegrable_cellStep v)
  have hosc : ∀ j ≤ N, ∀ 𝒰 : Set (Vec d), IsOpen 𝒰 → 𝒰 ⊆ ball →
      enlarge 𝒰 ((Γj j * Sr j) • (Gc j).A) ⊆ frameBox O y₁ r' →
      IsSmoothing (Gc j).A (Sr j) v (sm j) 𝒰 (m₀ + d + 1) (PXf Λ t * F.U * H)
        (PYf Λ t * Sr j ^ 2 * F.U * H) ∧
      ∑' z : {z : Fin d → ℤ | intVec z ∈ 𝒰},
        ENNReal.ofReal ((cellStep v (intVec z) - sm j (intVec z)) ^ 2) ≤
          ENNReal.ofReal (PYf Λ t * Sr j ^ 2 * F.U * H) := by
    intro j hj 𝒰 h𝒰 h𝒰ball henl
    have hSj := hSrpos j hj
    set f : Contact d n → ℝ := fun y => -(t⁻¹ * v y) with hf
    have hsub : ∀ γ : ℝ, 0 < γ → γ ≤ Γj j →
        enlarge 𝒰 ((γ * Sr j) • (Gc j).A) ⊆ frameBox O y₁ r' := fun γ hγ hle =>
      (enlarge_smul_mono (mul_pos hγ hSj) (mul_le_mul_of_nonneg_right hle hSj.le)).trans henl
    have hloaded : ∀ γ : ℝ, 0 < γ → γ ≤ Γj j →
        SolvesLoaded F.U B (m x) v f 0 0 (enlarge 𝒰 ((γ * Sr j) • (Gc j).A)) ∧
        loadedEnergy F.U t B (m x) v f 0 0 (enlarge 𝒰 ((γ * Sr j) • (Gc j).A)) ≤
          ENNReal.ofReal H := by
      intro γ hγ hle
      have hcells : cellsMeeting (enlarge 𝒰 ((γ * Sr j) • (Gc j).A)) ⊆ (W : Set (Fin d → ℤ)) := by
        rw [hW]
        rintro z ⟨y, hy, hyb⟩
        exact ⟨y, hy, hsub γ hγ hle hyb⟩
      refine ⟨⟨fun z => by simp [IsZeroTotal], fun z hz b => ?_⟩,
        loadedEnergy_le ht0 hBn hm hcells hH.ge⟩
      have h1 := hsol z (hcells hz) b
      rw [(GlobalNetwork.proof d n hd1 B hBn).2.2.1]
      have h2 : (fun z' => B z' *ᵥ (0 : (Fin d → ℤ) → Terminal d n → ℝ) z' +
          (√F.U)⁻¹ • (0 : (Fin d → ℤ) → Terminal d n → ℝ) z') =
          fun _ => (0 : Terminal d n → ℝ) := by
        funext z'
        rw [Pi.zero_apply, mulVec_zero, smul_zero, add_zero]
      have h3 : glueSum (fun _ : Fin d → ℤ => (0 : Terminal d n → ℝ)) (glue z b) = 0 := by
        simp [glueSum]
      rw [h2, h3, zero_add, hf]
      dsimp only
      linear_combination h1
    have hrad' : Sr j ≤ (Λ * t) ^ Ms := by
      have h1 : Sr j ≤ Λ ^ cS * t := by
        refine (hSra j hj).trans (mul_le_mul_of_nonneg_left ?_ (hLpos _).le)
        rw [ha0, Real.sqrt_le_left ht0.le]
        refine (div_le_self ht0.le hU1).trans ?_
        exact le_self_pow₀ ht1 two_ne_zero
      refine h1.trans ?_
      rw [Real.mul_rpow hΛ0.le ht0.le]
      refine mul_le_mul (hLp _ _ (by linarith only [hMS])) ?_ ht0.le (hLpos _).le
      conv_lhs => rw [← Real.rpow_one t]
      exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith only [hMS, hcS0])
    have hbd : ∀ (C CS' : ℝ), C ≤ CS' → ∀ (q : ℝ), 0 ≤ q →
        lossFactor K t C (δ / 8) * ENNReal.ofReal q *
          ENNReal.ofReal H ≤ ENNReal.ofReal (Λ ^ CS' * t ^ (δ / 8) * q * H) := by
      intro C CS' hC q hq
      rw [lossFactor, ← hΛ, ← ENNReal.ofReal_mul (mul_nonneg (hLpos _).le
        (Real.rpow_nonneg ht0.le _)), ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg
        (hLpos _).le (Real.rpow_nonneg ht0.le _)) hq)]
      have hH0' : 0 ≤ H := Finset.sum_nonneg fun z _ => add_nonneg ((hBn z).energy_nonneg _)
        (mul_nonneg (inv_nonneg.2 ht0.le) (Finset.sum_nonneg fun _ _ =>
          mul_nonneg ((contactArea_pos d n).le.trans (hm _)) (sq_nonneg _)))
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hLp _ _ hC) (Real.rpow_nonneg ht0.le _)) hq) hH0')
    have hg14 : Λ ^ G14 ≤ Γj j := le_add_of_nonneg_right (hLpos _).le
    have hg15 : Λ ^ G15 j ≤ Γj j := le_add_of_nonneg_left (hLpos _).le
    obtain ⟨hs14, hl14⟩ := hloaded _ (hLpos G14) hg14
    obtain ⟨hs15, hl15⟩ := hloaded _ (hLpos (G15 j)) hg15
    have h14x := not_not.1 (hgood j hj).1 𝓐 h𝓐 (Sr j) 𝒰 v f 0 0 le_rfl
    have h15x := not_not.1 (hgood j hj).2.1 𝓐 h𝓐 (Sr j) 𝒰 v f 0 0 le_rfl
    rw [← hΛ] at h14x h15x
    have h14y := h14x hrad' h𝒰 h𝒰ball hs14
    obtain ⟨h15y, -⟩ := h15x hrad' h𝒰 h𝒰ball
    obtain ⟨h15a, h15b⟩ := h15y hs15
    refine ⟨⟨hsm j hj, fun k hk jj => ?_, ?_⟩, ?_⟩
    · refine (h14y k hk jj).1.trans ?_
      refine le_trans (mul_le_mul' le_rfl hl14) ?_
      exact hbd _ _ (h14le j hj) F.U hU0.le
    · refine h15a.trans ?_
      refine le_trans (mul_le_mul' le_rfl hl15) ?_
      refine (hbd _ _ (h15le j hj) _ (mul_nonneg (sq_nonneg _) hU0.le)).trans_eq ?_
      congr 1
      rw [hPYf]
      ring
    · refine h15b.trans ?_
      refine le_trans (mul_le_mul' le_rfl hl15) ?_
      refine (hbd _ _ (h15le j hj) _ (mul_nonneg (sq_nonneg _) hU0.le)).trans_eq ?_
      congr 1
      rw [hPYf]
      ring
  -- the estimate
  have hGN : (Gc N).U = 1 := by
    rw [hGU N le_rfl, hZs]
    dsimp only
    rw [Nat.sub_self, Nat.cast_zero, zero_div, Real.rpow_zero]
  have hest := sample_estimate hd1 (V := V) (x := x) (F := F) N (m₀ + d + 1) Gc hGc0 Sr hGN
    hSrpos (fun j hj => ⟨hGU1 j hj, hGUle j hj, isUnit_det_A (hGlev j hj),
      posDef_A (hGlev j hj)⟩) hF'.isMeanMatrix.skew (isUnit_det_A hF') (t := t) (D₀ := D₀)
    (g := g) hU1 hUt hD₀ hginv hgeo (k := Λ ^ (κ / 2)) (C := Cc) (M := Mf Λ t)
    (PI := PIf Λ t) (cU := cUf Λ t) (PX := PXf Λ t) (PY := PYf Λ t) (PS := PSf Λ t)
    (PM := PMf Λ t) (cmpN := 𝔟.compare ^ N) (c2 := c2f Λ t) (Λz := Λz Λ t)
    (PA := Λ ^ (A / 2)) hframe hCc1 hMf1 hPI1
    (mul_nonneg hcP0 (Real.rpow_nonneg hΛz0 _))
    (mul_nonneg (hLpos _).le (Real.rpow_nonneg ht0.le _))
    (mul_nonneg (hLpos _).le (Real.rpow_nonneg ht0.le _))
    (mul_nonneg (hLpos _).le (Real.rpow_nonneg ht0.le _))
    (hL1 _ (by positivity)) (pow_nonneg hcmp0 _) (hLpos _).le hΛz0 hUA hcut
    (Γ3 := Λ ^ G3) (PT := Λ ^ CS) (Γj := Γj) (hLpos _).le (hLpos _).le
    (fun j hj => (hrad j hj).2) hρg hρ3 hρ14 hstep hscale hform (B := B) (m := m x) (v := v)
    (σ := σ) hσ1 hBn hBi (fun z => (hreg z).isNetwork) (fun z => (hreg z).isIrreducible) hσ hm
    hW hcellb hsol hinterp hflat (H := H) hH.ge Y Z
    (fun j hj => (hload j hj).1) (fun j hj => (hload j hj).2.1) (fun j hj => (hload j hj).2.2)
    (fun j hj k hk => (hgoodgp j hj k hk).1.trans (hlf j hj)) sm hsm hosc (Zin := Zin)
    (fun z hz => hfinI.mem_toFinset.1 hz)
  have hH0' : 0 ≤ H := Finset.sum_nonneg fun z _ => add_nonneg ((hBn z).energy_nonneg _)
    (mul_nonneg (inv_nonneg.2 ht0.le) (Finset.sum_nonneg fun _ _ =>
      mul_nonneg ((contactArea_pos d n).le.trans (hm _)) (sq_nonneg _)))
  rw [massiveEnergy_eq_sum hd1 ht0 hBn hm (W := Zin) hfinI.coe_toFinset,
    massiveEnergy_eq_sum hd1 ht0 hBn hm (W := W) hW, lossFactor, ← hΛ, ← hH,
    ← ENNReal.ofReal_mul (mul_nonneg (hLpos _).le (Real.rpow_nonneg ht0.le _)),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (hLpos _).le (Real.rpow_nonneg ht0.le _))
      (inv_nonneg.2 hD0.le))]
  refine ENNReal.ofReal_le_ofReal (hest.trans ?_)
  have hΦle : Φ Λ t ≤ Λ ^ Cf * t ^ δ := by
    refine (hΦb Λ t hΛ2 ht1).2.trans (mul_le_mul_of_nonneg_right (hLp _ _ ?_)
      (Real.rpow_nonneg ht0.le _))
    have h1 : (0 : ℝ) ≤ (3 * (N + 1) : ℕ) := Nat.cast_nonneg _
    linarith only [hCf, hC14S0, hC15S0, hCgS0, h1]
  change Φ Λ t * H / D₀ ≤ Λ ^ Cf * t ^ δ * D₀⁻¹ * H
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hΦle hH0') hD0.le).trans_eq ?_
  ring

end HDHC
