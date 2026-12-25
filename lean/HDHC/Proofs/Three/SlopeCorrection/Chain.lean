module

public import HDHC.Defs.Compact.Level
public import HDHC.Proofs.Compact.RadiusCovering.Geometry
public import HDHC.Proofs.Compact.LocalMeasurement.Level
import HDHC.Proofs.Compact.SmoothedOscillation.Chain
import HDHC.Proofs.Compact.ShapeAxioms.Forms
import HDHC.Proofs.Compact.ListGeometry
import HDHC.Proofs.Closing.Walk
import HDHC.Proofs.Compact.GoodPatches.Counting

/-!
# The auxiliary chain of the slopes

Helpers for `SlopeCorrection.Stmt`: the levels `Z_i = U^{(N - i)/N}`, `i = 0, …, N`, below `Λ_U`,
their lengths `ρ_i`, and the comparisons of these lengths, of the matrices and of the forms.
-/

public section

open Matrix MeasureTheory HDHC.CompactK2

namespace HDHC.H11

variable {d n : ℕ} {S : Type*} [MeasurableSpace S]

/-- The class constant of the level `i`: `c` at the top, `c'` below. -/
@[expose] def cc (c c' : ℝ) (i : ℕ) : ℝ := if i = 0 then c else c'

/-- The length `ρ_i` of the level `i` of the chain. -/
@[expose] noncomputable def rho (β e E E' K : ℝ) (Gs : ℕ → Level d n S) (i : ℕ) : ℝ :=
  (Gs i).radius β e (cc E E' i) K

/-- The matrix `L_i = ρ_i A_{Z_i}`. -/
@[expose] noncomputable def lin (β e E E' K : ℝ) (Gs : ℕ → Level d n S) (i : ℕ) : Mat d :=
  (Gs i).L β e (cc E E' i) K

omit [MeasurableSpace S] in
theorem lin_eq (β e E E' K : ℝ) (Gs : ℕ → Level d n S) (i : ℕ) :
    lin β e E E' K Gs i = rho β e E E' K Gs i • (Gs i).A := rfl

/-- The facts of the chain that the corrections use. The number `Λ` is a power of `2K`. -/
structure ChainFacts (V : CellEnv d S) (κ c c' β e E E' K Λ κf : ℝ) (N : ℕ) (F : Level d n S)
    (Gs : ℕ → Level d n S) : Prop where
  top : Gs 0 = F
  level : ∀ i ≤ N, IsLevel V (cc c c' i) (Gs i)
  chain : ∀ i ≤ N, IsChainBelow V κ (cc c c' i) i F (Gs i)
  U_le : ∀ i ≤ N, (Gs i).U ≤ F.U
  one_le_rho : ∀ i ≤ N, 1 ≤ rho β e E E' K Gs i
  radius : ∀ i ≤ N, HasRadiusGE (lin β e E E' K Gs i) 1
  posDef : ∀ i ≤ N, (Gs i).A.PosDef
  symm : ∀ i ≤ N, (Gs i).Aᵀ = (Gs i).A
  rho_le : ∀ i ≤ N, rho β e E E' K Gs i ≤ Λ * rho β e E E' K Gs 0
  rho_ratio : ∀ i ≤ N, rho β e E E' K Gs i ≤
    Λ * ((Gs i).U / F.U) ^ β * rho β e E E' K Gs 0
  step : ∀ i < N, rho β e E E' K Gs i ≤
    Λ * F.U ^ (5 / (N : ℝ)) * rho β e E E' K Gs (i + 1)
  lin_step : ∀ i < N, ∀ u : Vec d,
    eLen ((lin β e E E' K Gs i)⁻¹ *ᵥ (lin β e E E' K Gs (i + 1) *ᵥ u)) ≤ Λ * eLen u
  lin_top : ∀ i ≤ N, ∀ u : Vec d,
    eLen ((lin β e E E' K Gs 0)⁻¹ *ᵥ (lin β e E E' K Gs i *ᵥ u)) ≤ Λ * eLen u
  form : ∀ i ≤ N, ∀ p : Vec d,
    (Gs i).form (p, F.Km *ᵥ p) ≤ κf * vecNormSq (F.A *ᵥ p) / (Gs i).U
  inv : ∀ u : Vec d, eLen (F.A⁻¹ *ᵥ u) ≤ Λ * eLen u
  skew : ∀ a : Vec d, eLen (F.Km *ᵥ a) ≤ Λ * eLen (F.A *ᵥ a)
  bottom : (Gs N).U = 1
  top_rho : rho β e E E' K Gs 0 ≤ (Λ * F.U) ^ (10 : ℕ)
  top_reach : ∀ u : Vec d, eLen (lin β e E E' K Gs 0 *ᵥ u) ≤ (Λ * F.U) ^ (10 : ℕ) * eLen u

theorem exists_chain (d : ℕ) (hd : 3 ≤ d) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ)
    (h𝔟 : 2000 ≤ 𝔟.compare) (hth : IsThreshold d 𝔟 E₀) (hsh : IsShape β e)
    (hCE : ∃ cN, IsChainConst d 𝔟 cN) (c E : ℝ) (hc : 1 ≤ c) (hE : E₀ e c ≤ E) (N : ℕ)
    (hN : 1 ≤ N) : ∃ c' E' Q κf : ℝ, c ≤ c' ∧ E ≤ E' ∧ E₀ e c' ≤ E' ∧ 0 ≤ Q ∧ 1 ≤ κf ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
      ∃ Gs : ℕ → Level d n S,
        ChainFacts V 𝔟.compare c c' β e E E' K ((2 * K) ^ Q) κf N F Gs := by
  obtain ⟨cN, hcN⟩ := hCE
  set c' := cN c N with hc'def
  have hcc' : c ≤ c' := by
    have h1 := hcN.mono c hc (Nat.zero_le N)
    rwa [hcN.zero c hc] at h1
  have hc' : 1 ≤ c' := hc.trans hcc'
  set E' := max E (E₀ e c') with hE'def
  have hEE' : E ≤ E' := le_max_left _ _
  have hE' : E₀ e c' ≤ E' := le_max_right _ _
  have hE0 : 0 ≤ E := (hth.nonneg e c).trans hE
  have hE'0 : 0 ≤ E' := hE0.trans hEE'
  choose C hC0 hC using fun k => hth.two_levels e c' k hsh.quarter_le hsh.le_half hc'
  have h𝔟1 : 1 ≤ 𝔟.compare := le_trans (by norm_num) h𝔟
  obtain ⟨κ, hκ, hmean⟩ := K11.exists_mean_bounds LimitVoltage.proof d 𝔟 hd h𝔟1 c' hc'
  set Cs : ℝ := ∑ k ∈ Finset.range (N + 2), C k with hCs
  have hCs0 : 0 ≤ Cs := Finset.sum_nonneg fun k _ => hC0 k
  have hCle : ∀ k ≤ N + 1, C k ≤ Cs := fun k hk =>
    Finset.single_le_sum (f := C) (fun i _ => hC0 i) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  set Q : ℝ := 2 * Cs + E' + κ + β + 3 with hQ
  have hβ0 : 0 < β := by linarith [hsh.half_lt]
  have hQ0 : 0 ≤ Q := by positivity
  refine ⟨c', E', Q, 𝔟.compare ^ N, hcc', hEE', hE', hQ0, one_le_pow₀ h𝔟1, ?_⟩
  intro n S _ _ V K hn hK hV F hF
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have hKQ : ∀ q : ℝ, q ≤ Q → (2 * K) ^ q ≤ (2 * K) ^ Q := fun q hq =>
    Real.rpow_le_rpow_of_exponent_le h2K hq
  have hU1 := hF.one_le
  have hU0 : 0 < F.U := lt_of_lt_of_le one_pos hU1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set Zs : ℕ → ℝ := fun j => F.U ^ (((N - min j N : ℕ) : ℝ) / N) with hZs
  have hZ0 : Zs 0 = F.U := by
    simp only [hZs, Nat.zero_min, Nat.sub_zero, div_self hN0.ne', Real.rpow_one]
  have hZa : Antitone Zs := by
    intro i j hij
    refine Real.rpow_le_rpow_of_exponent_le hU1 (div_le_div_of_nonneg_right ?_ hN0.le)
    exact_mod_cast Nat.sub_le_sub_left (min_le_min_right N hij) N
  have hZ1 : ∀ j, 1 ≤ Zs j := fun j => Real.one_le_rpow hU1 (by positivity)
  obtain ⟨Gs, hGs0, hGsj, hGsr⟩ := hcN.chain c N hc n S V K hn hK hV F hF Zs hZ0 hZa hZ1
  have hF' : IsLevel V c' F := CompactK10.level_mono hV hc hcc' hF
  have hlev' : ∀ i ≤ N, IsLevel V c' (Gs i) := fun i hi => (hGsj i hi).2
  have hlev : ∀ i ≤ N, IsLevel V (cc c c' i) (Gs i) := by
    intro i hi
    unfold cc
    split_ifs with h
    · rw [h, hGs0]; exact hF
    · exact hlev' i hi
  have hUj : ∀ i ≤ N, (Gs i).U = Zs i := fun i hi => (hGsj i hi).1
  have hch' : ∀ i ≤ N, IsChainBelow V 𝔟.compare c' i F (Gs i) := by
    intro i hi
    have h1 := CompactK10.chain_of_steps (V := V) (κ := 𝔟.compare) (c := c') Gs i 0
      (fun j hj => hlev' j (by omega)) (fun j hj => hGsr j (by omega))
    rwa [hGs0, zero_add] at h1
  have hch : ∀ i ≤ N, IsChainBelow V 𝔟.compare (cc c c' i) i F (Gs i) := by
    intro i hi
    by_cases h : i = 0
    · subst h
      exact hGs0
    · rw [cc, ite_eq_right h]
      exact hch' i hi
  have hUle : ∀ i ≤ N, (Gs i).U ≤ F.U := fun i hi => by
    rw [hUj i hi, ← hZ0]
    exact hZa (Nat.zero_le i)
  have hccE : ∀ i, E₀ e (cc c c' i) ≤ cc E E' i ∧ 1 ≤ cc c c' i := by
    intro i
    unfold cc
    split_ifs
    · exact ⟨hE, hc⟩
    · exact ⟨hE', hc'⟩
  have hone := fun i (hi : i ≤ N) => hth.one_level β e (cc c c' i) (cc E E' i) hsh (hccE i).2
    (hccE i).1 n S V K hn hK hV (Gs i) (hlev i hi)
  set ρ : ℕ → ℝ := rho β e E E' K Gs with hρ
  have hρ1 : ∀ i ≤ N, 1 ≤ ρ i := fun i hi =>
    (Real.one_le_rpow (hlev i hi).one_le hβ0.le).trans (hone i hi).1
  have hrad : ∀ i ≤ N, HasRadiusGE (lin β e E E' K Gs i) 1 := by
    intro i hi
    have h2 : (1 : ℝ) ≤ 10 * d * (Gs i).U ^ β := by
      have h3 : 1 ≤ (Gs i).U ^ β := Real.one_le_rpow (hlev i hi).one_le hβ0.le
      have h4 : (3 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith
    exact CompactK5.hasRadiusGE_mono (hone i hi).2.1 zero_le_one h2
  have hA : ∀ i ≤ N, (Gs i).A.PosDef := fun i hi => by
    have h := hrad i hi
    rw [lin_eq] at h
    exact posDef_of_hasRadiusGE (Gs i) h
  have hAs : ∀ i ≤ N, (Gs i).Aᵀ = (Gs i).A := fun i _ => K11.transpose_A _
  -- the lengths with the exponent of the lower levels
  set R : ℕ → ℝ := fun i => (Gs i).radius β e E' K with hR
  have hRF : F.radius β e E' K = (2 * K) ^ (E' - E) * F.radius β e E K := by
    unfold Level.radius
    have h1 : (2 * K) ^ E' = (2 * K) ^ (E' - E) * (2 * K) ^ E := by
      rw [← Real.rpow_add h2K0, sub_add_cancel]
    rw [h1]
    ring
  have hρ0 : ρ 0 = F.radius β e E K := by
    change (Gs 0).radius β e (cc E E' 0) K = _
    rw [hGs0]
    rfl
  have hρne : ∀ i, i ≠ 0 → ρ i = R i := fun i hi => by
    change (Gs i).radius β e (cc E E' i) K = _
    rw [cc, ite_eq_right hi]
  have hR0 : R 0 = (2 * K) ^ (E' - E) * ρ 0 := by
    rw [hρ0, hR]
    change (Gs 0).radius β e E' K = _
    rw [hGs0]
    exact hRF
  have hKE : 1 ≤ (2 * K) ^ (E' - E) := Real.one_le_rpow h2K (by linarith)
  have hρ00 : 0 < ρ 0 := lt_of_lt_of_le one_pos (hρ1 0 (Nat.zero_le _))
  have hρR : ∀ i ≤ N, ρ i ≤ R i ∧ R i ≤ (2 * K) ^ (E' - E) * ρ i := by
    intro i hi
    by_cases h : i = 0
    · rw [h, hR0]
      exact ⟨le_mul_of_one_le_left hρ00.le hKE, le_rfl⟩
    · rw [hρne i h]
      refine ⟨le_rfl, le_mul_of_one_le_left ?_ hKE⟩
      rw [← hρne i h]
      linarith [hρ1 i hi]
  have hR00 : ∀ i ≤ N, 0 < R i := fun i hi =>
    lt_of_lt_of_le (lt_of_lt_of_le one_pos (hρ1 i hi)) (hρR i hi).1
  have htwo := fun k (i j : ℕ) (hi : i ≤ N) (hch : IsChainBelow V 𝔟.compare c' k (Gs i) (Gs j)) =>
    hC k β E' hsh hE' n S V K hn hK hV (Gs i) (Gs j) (hlev' i hi) hch
  have h0i : ∀ i ≤ N, IsChainBelow V 𝔟.compare c' i (Gs 0) (Gs i) := fun i hi => by
    rw [hGs0]
    exact hch' i hi
  have hii : ∀ i < N, IsChainBelow V 𝔟.compare c' 1 (Gs i) (Gs (i + 1)) := fun i hi =>
    ⟨Gs (i + 1), hlev' _ hi, hGsr i hi, rfl⟩
  have hratio : ∀ i ≤ N, ρ i ≤
      (2 * K) ^ (Cs + (E' - E)) * ((Gs i).U / F.U) ^ β * ρ 0 := by
    intro i hi
    have h1 := (htwo i 0 i (Nat.zero_le _) (h0i i hi)).2.1
    have hG0U : (Gs 0).U = F.U := by rw [hGs0]
    rw [hG0U] at h1
    have hU' : 0 ≤ ((Gs i).U / F.U) ^ β :=
      Real.rpow_nonneg (div_nonneg (zero_le_one.trans (hlev' i hi).one_le) hU0.le) _
    have h2 : R i ≤ (2 * K) ^ C i * ((Gs i).U / F.U) ^ β * R 0 :=
      (div_le_iff₀ (hR00 0 (Nat.zero_le _))).1 h1
    refine (hρR i hi).1.trans (h2.trans ?_)
    rw [hR0, Real.rpow_add h2K0]
    have h3 : (2 * K) ^ C i ≤ (2 * K) ^ Cs :=
      Real.rpow_le_rpow_of_exponent_le h2K (hCle i (by omega))
    calc (2 * K) ^ C i * ((Gs i).U / F.U) ^ β * ((2 * K) ^ (E' - E) * ρ 0)
        ≤ (2 * K) ^ Cs * ((Gs i).U / F.U) ^ β * ((2 * K) ^ (E' - E) * ρ 0) := by gcongr
      _ = _ := by ring
  have hratio1 : ∀ i ≤ N, ((Gs i).U / F.U) ^ β ≤ 1 := fun i hi =>
    Real.rpow_le_one (div_nonneg (zero_le_one.trans (hlev' i hi).one_le) hU0.le)
      ((div_le_one hU0).2 (hUle i hi)) hβ0.le
  have hC1 : C 1 ≤ Cs := hCle 1 (by omega)
  have hrhole : ∀ i ≤ N, ρ i ≤ (2 * K) ^ (Cs + (E' - E)) * ρ 0 := fun i hi => by
    refine (hratio i hi).trans (mul_le_mul_of_nonneg_right ?_ hρ00.le)
    exact mul_le_of_le_one_right (Real.rpow_nonneg h2K0.le _) (hratio1 i hi)
  -- one step of the chain
  have hstep : ∀ i < N, ρ i ≤ (2 * K) ^ Cs * F.U ^ (5 / (N : ℝ)) * ρ (i + 1) := by
    intro i hi
    have h1 := (htwo 1 i (i + 1) hi.le (hii i hi)).1
    have hUi := hUj i hi.le
    have hUs := hUj (i + 1) hi
    have hq : (Gs (i + 1)).U / (Gs i).U = F.U ^ (-(N : ℝ)⁻¹) := by
      rw [hUi, hUs]
      simp only [hZs, min_eq_left hi.le, min_eq_left (Nat.succ_le_of_lt hi)]
      rw [← Real.rpow_sub hU0]
      congr 1
      rw [Nat.cast_sub hi.le, Nat.cast_sub (Nat.succ_le_of_lt hi)]
      push_cast
      field_simp
      ring
    rw [hq, ← Real.rpow_mul hU0.le] at h1
    have h2 := (le_div_iff₀ (hR00 i hi.le)).1 h1
    have hRs : R (i + 1) = ρ (i + 1) := (hρne (i + 1) (by omega)).symm
    change _ ≤ R (i + 1) at h2
    rw [hRs, Real.rpow_neg h2K0.le] at h2
    have hKC : 0 < (2 * K) ^ C 1 := by positivity
    have hUp : 0 < F.U ^ (-(N : ℝ)⁻¹ * (β + e)) := by positivity
    have h3 : R i ≤ (2 * K) ^ C 1 * F.U ^ ((N : ℝ)⁻¹ * (β + e)) * ρ (i + 1) := by
      have h4 : F.U ^ ((N : ℝ)⁻¹ * (β + e)) = (F.U ^ (-(N : ℝ)⁻¹ * (β + e)))⁻¹ := by
        rw [← Real.rpow_neg hU0.le]
        congr 1
        ring
      rw [h4]
      have h5 := mul_le_mul_of_nonneg_left h2
        (mul_nonneg hKC.le (inv_nonneg.2 hUp.le))
      refine le_trans (le_of_eq ?_) h5
      field_simp
    have h6 : F.U ^ ((N : ℝ)⁻¹ * (β + e)) ≤ F.U ^ (5 / (N : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le hU1 ?_
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (by linarith [hsh.le_four, hsh.le_half])
        (inv_nonneg.2 hN0.le)
    refine (hρR i hi.le).1.trans (h3.trans ?_)
    have h7 : (2 * K) ^ C 1 ≤ (2 * K) ^ Cs := Real.rpow_le_rpow_of_exponent_le h2K hC1
    have h8 : 0 ≤ ρ (i + 1) := by linarith [hρ1 (i + 1) hi]
    gcongr
  have hAdet : ∀ i ≤ N, (Gs i).A.det ≠ 0 := fun i hi => (hA i hi).det_pos.ne'
  have hop : ∀ (i j : ℕ) (_ : i ≤ N) (_ : j ≤ N) (a b : ℝ), ρ j ≤ (2 * K) ^ a * ρ i →
      opNorm ((Gs i).A⁻¹ * (Gs j).A) ≤ (2 * K) ^ b → ∀ u : Vec d,
      eLen ((lin β e E E' K Gs i)⁻¹ *ᵥ (lin β e E E' K Gs j *ᵥ u)) ≤
        (2 * K) ^ (a + b) * eLen u := by
    intro i j hi hj a b hab hop u
    have hρi : 0 < ρ i := lt_of_lt_of_le one_pos (hρ1 i hi)
    have hρj : 0 < ρ j := lt_of_lt_of_le one_pos (hρ1 j hj)
    have e1 : (lin β e E E' K Gs i)⁻¹ *ᵥ (lin β e E E' K Gs j *ᵥ u) =
        (ρ j / ρ i) • (((Gs i).A⁻¹ * (Gs j).A) *ᵥ u) := by
      rw [lin_eq, lin_eq, TrialLoad.inv_smul_mat hρi.ne' (isUnit_iff_ne_zero.2 (hAdet i hi)),
        smul_mulVec, smul_mulVec, mulVec_smul, smul_smul, mulVec_mulVec, div_eq_inv_mul]
    rw [e1, eLen, WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.rpow_add h2K0, mul_assoc]
    refine mul_le_mul ((div_le_iff₀ hρi).2 hab) ?_ (norm_nonneg _) (Real.rpow_nonneg h2K0.le _)
    exact (TrialLoad.eLen_mulVec_le _ u).trans
      (mul_le_mul_of_nonneg_right hop (eLen_nonneg u))
  have hfr := (hmean n S V K hK hV F hF').1
  have hframe := K11.isFrameBound (κ := κ) hF' h2K hκ hfr
  have hκQ : (2 * K) ^ (κ / 2) ≤ (2 * K) ^ Q := hKQ _ (by linarith)
  have hΛ1 : 1 ≤ (2 * K) ^ Q := Real.one_le_rpow h2K hQ0
  have hEQ : Cs + (E' - E) ≤ Q := by linarith
  -- the forms
  have hform0 : ∀ p : Vec d, F.form (p, F.Km *ᵥ p) = vecNormSq (F.A *ᵥ p) / F.U := by
    intro p
    have h1 : meanForm F.T F.Km p (F.Km *ᵥ p) = p ⬝ᵥ F.T *ᵥ p := by
      unfold meanForm
      rw [sub_self, mulVec_zero, dotProduct_zero, add_zero]
    have h2 : vecNormSq (F.A *ᵥ p) = √F.U * (p ⬝ᵥ F.T *ᵥ p) := by
      rw [Level.A, CompactK1.vecNormSq_psdSqrt (K11.posDef_M hF).posSemidef, Level.M,
        smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [Level.form, h1, h2]
    have hs := Real.mul_self_sqrt hU0.le
    have hs0 : √F.U ≠ 0 := (Real.sqrt_pos.2 hU0).ne'
    change _ / √F.U = _
    rw [div_eq_div_iff hs0 hU0.ne']
    linear_combination (-(p ⬝ᵥ F.T *ᵥ p)) * hs
  have hform : ∀ i ≤ N, ∀ p : Vec d,
      (Gs i).form (p, F.Km *ᵥ p) ≤ 𝔟.compare ^ N * vecNormSq (F.A *ᵥ p) / (Gs i).U := by
    intro i hi p
    have h1 := (K11.chain_form_le (V := V) (c := c') (le_trans zero_le_one h𝔟1)
      (fun F G hF hG hred => (hmean n S V K hK hV F hF).2 G hG hred) i F (Gs i) hF'
      (hch' i hi)).2.2 p (F.Km *ᵥ p)
    change (Gs i).form (p, F.Km *ᵥ p) ≤
      𝔟.compare ^ i * (F.U / (Gs i).U) * F.form (p, F.Km *ᵥ p) at h1
    have hZ : 0 < (Gs i).U := lt_of_lt_of_le one_pos (hlev' i hi).one_le
    refine h1.trans ?_
    rw [hform0]
    have e1 : 𝔟.compare ^ i * (F.U / (Gs i).U) * (vecNormSq (F.A *ᵥ p) / F.U) =
        𝔟.compare ^ i * vecNormSq (F.A *ᵥ p) / (Gs i).U := by
      field_simp
    rw [e1]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (vecNormSq_nonneg _)) hZ.le
    exact pow_le_pow_right₀ h𝔟1 hi
  -- the top lengths
  have hreach0 : ∀ u : Vec d,
      eLen (lin β e E E' K Gs 0 *ᵥ u) ≤ (2 * K) ^ (Cs + E') * F.U ^ (β + 1 / 2) * eLen u := by
    intro u
    have h1 := (htwo 0 0 0 (Nat.zero_le _) rfl).2.2.2.2.2
    have hG0U : (Gs 0).U = F.U := by rw [hGs0]
    rw [hG0U] at h1
    have e1 : (Gs 0).L β e E' K *ᵥ u = (R 0 / ρ 0) • (lin β e E E' K Gs 0 *ᵥ u) := by
      rw [lin_eq]
      change (R 0 • (Gs 0).A) *ᵥ u = _
      rw [smul_mulVec, smul_mulVec, smul_smul]
      change _ = (R 0 / ρ 0 * ρ 0) • _
      rw [div_mul_cancel₀ _ hρ00.ne']
    have h2 : eLen (lin β e E E' K Gs 0 *ᵥ u) ≤ eLen ((Gs 0).L β e E' K *ᵥ u) := by
      have h3 : 1 ≤ R 0 / ρ 0 := (one_le_div hρ00).2 (hρR 0 (Nat.zero_le _)).1
      rw [e1, eLen, eLen, WithLp.toLp_smul, norm_smul,
        Real.norm_of_nonneg (le_trans zero_le_one h3)]
      exact le_mul_of_one_le_left (norm_nonneg _) h3
    refine h2.trans ((TrialLoad.eLen_mulVec_le _ u).trans
      (mul_le_mul_of_nonneg_right (h1.trans ?_) (eLen_nonneg u)))
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hU0.le _)
    exact Real.rpow_le_rpow_of_exponent_le h2K (by linarith [hCle 0 (by omega)])
  have htop : (2 * K) ^ (κ / 2) * ((2 * K) ^ (Cs + E') * F.U ^ (β + 1 / 2)) ≤
      ((2 * K) ^ Q * F.U) ^ (10 : ℕ) := by
    have h1 : (2 * K) ^ (κ / 2) * (2 * K) ^ (Cs + E') ≤ ((2 * K) ^ Q) ^ (10 : ℕ) := by
      rw [← Real.rpow_add h2K0, ← Real.rpow_natCast ((2 * K) ^ Q), ← Real.rpow_mul h2K0.le]
      refine Real.rpow_le_rpow_of_exponent_le h2K ?_
      push_cast
      linarith
    have h2 : F.U ^ (β + 1 / 2) ≤ F.U ^ (10 : ℕ) := by
      rw [← Real.rpow_natCast F.U]
      exact Real.rpow_le_rpow_of_exponent_le hU1 (by push_cast; linarith [hsh.le_four])
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul h1 h2 (Real.rpow_nonneg hU0.le _) (by positivity)
  have hreach : ∀ u : Vec d,
      eLen (lin β e E E' K Gs 0 *ᵥ u) ≤ ((2 * K) ^ Q * F.U) ^ (10 : ℕ) * eLen u := by
    intro u
    refine (hreach0 u).trans (mul_le_mul_of_nonneg_right (le_trans ?_ htop) (eLen_nonneg u))
    exact le_mul_of_one_le_left (by positivity) hframe.one_le
  have htoprho : ρ 0 ≤ ((2 * K) ^ Q * F.U) ^ (10 : ℕ) := by
    set u : Vec d := Pi.single ⟨0, by omega⟩ 1 with hu
    have hu0 : 0 < eLen u := by
      have h1 := abs_apply_le_eLen u ⟨0, by omega⟩
      rw [hu, Pi.single_eq_same, abs_one] at h1
      exact lt_of_lt_of_le one_pos h1
    have hF0A : (Gs 0).A = F.A := by rw [hGs0]
    have h1 : ρ 0 * eLen u ≤ (2 * K) ^ (κ / 2) * eLen (lin β e E E' K Gs 0 *ᵥ u) := by
      have h2 := hframe.inv (F.A *ᵥ u)
      rw [mulVec_mulVec, nonsing_inv_mul _ (K11.isUnit_det_A hF'), one_mulVec] at h2
      change eLen u ≤ (2 * K) ^ (κ / 2) * eLen (F.A *ᵥ u) at h2
      have h3 : eLen (lin β e E E' K Gs 0 *ᵥ u) = ρ 0 * eLen (F.A *ᵥ u) := by
        rw [lin_eq, hF0A, smul_mulVec, eLen, eLen, WithLp.toLp_smul, norm_smul,
          Real.norm_of_nonneg (show 0 ≤ rho β e E E' K Gs 0 from hρ00.le)]
      rw [h3]
      calc ρ 0 * eLen u ≤ ρ 0 * ((2 * K) ^ (κ / 2) * eLen (F.A *ᵥ u)) :=
            mul_le_mul_of_nonneg_left h2 hρ00.le
        _ = _ := by ring
    have h4 : ρ 0 * eLen u ≤ ((2 * K) ^ Q * F.U) ^ (10 : ℕ) * eLen u := by
      refine h1.trans ((mul_le_mul_of_nonneg_left (hreach0 u)
        (Real.rpow_nonneg h2K0.le _)).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right htop (eLen_nonneg u)
    exact le_of_mul_le_mul_right h4 hu0
  refine ⟨Gs, hGs0, hlev, hch, hUle, hρ1, hrad, hA, hAs, ?_, ?_, ?_, ?_, ?_, hform,
    fun u => (hframe.inv u).trans (mul_le_mul_of_nonneg_right hκQ (eLen_nonneg u)),
    fun a => (hframe.skew a).trans (mul_le_mul_of_nonneg_right hκQ (eLen_nonneg _)),
    ?_, htoprho, hreach⟩
  · exact fun i hi => (hrhole i hi).trans (mul_le_mul_of_nonneg_right (hKQ _ hEQ) hρ00.le)
  · intro i hi
    refine (hratio i hi).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hKQ _ hEQ) (Real.rpow_nonneg (div_nonneg ?_ hU0.le) _)) hρ00.le)
    exact zero_le_one.trans (hlev' i hi).one_le
  · intro i hi
    refine (hstep i hi).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hKQ _ (by linarith)) (Real.rpow_nonneg hU0.le _)) ?_)
    exact le_trans zero_le_one (hρ1 (i + 1) hi)
  · intro i hi u
    have h1 : ρ (i + 1) ≤ (2 * K) ^ (Cs + (E' - E)) * ρ i := by
      have h2 := (htwo 1 i (i + 1) hi.le (hii i hi)).2.1
      have h3 : ((Gs (i + 1)).U / (Gs i).U) ^ β ≤ 1 := by
        have hZi : 0 < (Gs i).U := lt_of_lt_of_le one_pos (hlev' i hi.le).one_le
        refine Real.rpow_le_one (div_nonneg (zero_le_one.trans (hlev' _ hi).one_le) hZi.le)
          ((div_le_one hZi).2 (hGsr i hi).le) hβ0.le
      have h4 : R (i + 1) ≤ (2 * K) ^ C 1 * R i := by
        refine (div_le_iff₀ (hR00 i hi.le)).1 (h2.trans ?_)
        exact mul_le_of_le_one_right (Real.rpow_nonneg h2K0.le _) h3
      refine (hρR (i + 1) hi).1.trans (h4.trans ?_)
      rw [Real.rpow_add h2K0, mul_assoc]
      exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le h2K hC1) (hρR i hi.le).2
        (hR00 i hi.le).le (Real.rpow_nonneg h2K0.le _)
    have h5 := (htwo 1 i (i + 1) hi.le (hii i hi)).2.2.1
    refine (hop i (i + 1) hi.le hi _ Cs h1
      (h5.trans (Real.rpow_le_rpow_of_exponent_le h2K hC1)) u).trans ?_
    exact mul_le_mul_of_nonneg_right (hKQ _ (by linarith)) (eLen_nonneg u)
  · intro i hi u
    have h5 := (htwo i 0 i (Nat.zero_le _) (h0i i hi)).2.2.1
    refine (hop 0 i (Nat.zero_le _) hi _ Cs (hrhole i hi)
      (h5.trans (Real.rpow_le_rpow_of_exponent_le h2K (hCle i (by omega)))) u).trans ?_
    exact mul_le_mul_of_nonneg_right (hKQ _ (by linarith)) (eLen_nonneg u)
  · rw [hUj N le_rfl]
    simp only [hZs, min_self, Nat.sub_self, Nat.cast_zero, zero_div, Real.rpow_zero]

end HDHC.H11
