module

public import HDHC.Proofs.Three.EllipsoidDecay.Choice
public import HDHC.Proofs.Three.EllipsoidDecay.Levels
public import HDHC.Defs.Three.FirstSize
public import HDHC.Proofs.Walk.Closing
public import HDHC.Proofs.Walk.EnvironmentTranspose
public import HDHC.Proofs.Three.EllipsoidDecay.Time

/-!
# The first time for bounded `U`

Helpers for `EllipsoidDecay.Stmt` (Proposition `th:first`, the case `U ≤ (2K)^C`): all times are
powers of `2K`, and DEC at the first time of `FirstDecay` gives DEC at `T_*`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace HDHC.EllDecay

open W9

/-- DEC for the levels with `U ≤ (2K)^{C_s}`. -/
theorem exists_small (hfd : FirstDecay.Stmt) (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ)
    (β e : ℝ) (m₀ : ℕ) (c E M : ℝ) (hstd : IsStandard d 𝔟 E₀ β e m₀ c E M) (s : WalkConst)
    (κ a : ℝ) (hκ0 : 0 < κ) (ha0 : 0 < a) (ha1 : a < min 1 (((d : ℝ) - 2) / 2)) (Cs : ℝ) :
    ∃ (C₀ δ₁ : ℝ) (cw : ℝ → ℝ → ℕ → ℝ → ℝ), 0 < δ₁ ∧ δ₁ ≤ 1 ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → ∀ (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ : ℝ),
      IsMassLevel 𝔟 s K c V F m κ₀ → F.U ≤ (2 * K) ^ Cs → ∀ T₀ : ℝ,
      F.U * F.radius β e E K ^ 2 * F.U ^ κ ≤ T₀ →
      T₀ ≤ 2 * (F.U * F.radius β e E K ^ 2 * F.U ^ κ) →
        HasDecay (F.walkEnv V m κ₀) K F.U T₀ a C₀ δ₁ cw := by
  have hd : 3 ≤ d := hstd.three_le
  have hd1 : 1 ≤ d := by omega
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hβ := hstd.shape.half_lt
  have he4 := hstd.shape.quarter_le
  have he2 := hstd.shape.le_half
  have he0 : 0 ≤ e := by linarith
  have hE0 : 0 ≤ E := (hstd.threshold.nonneg e c).trans hstd.radius
  have haa : a < 1 := ha1.trans_le (min_le_left _ _)
  obtain ⟨κg, hκg, hgap⟩ := exists_level_gap hfd d hd s
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 2 * (E + κg) + 2 * (β + e) + κ + 2 := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by linarith
  obtain ⟨X, hX0, hXs⟩ : ∃ X : ℝ, 0 ≤ X ∧ Cs ≤ X := ⟨max Cs 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨θ₀, hθ, hθ0⟩ : ∃ θ₀ : ℝ, ((d : ℝ) + 1) / (d - 2) < θ₀ ∧ 0 ≤ θ₀ := by
    refine ⟨((d : ℝ) + 1) / (d - 2) + 1, lt_add_one _, add_nonneg ?_ zero_le_one⟩
    exact div_nonneg (by linarith) (by linarith)
  obtain ⟨ks, hfd⟩ := hfd d a hd ha0 ha1 s θ₀ hθ
  obtain ⟨k, hks, hk⟩ : ∃ k : ℝ, ks ≤ k ∧ b * (1 + X) + 1 ≤ 20 * k := by
    refine ⟨max ks ((b * (1 + X) + 1) / 20), le_max_left _ _, ?_⟩
    have := le_max_right ks ((b * (1 + X) + 1) / 20)
    linarith
  obtain ⟨C₀, δ₁, cw, hδ0, hδ1, hfd⟩ := hfd k hks
  have hbX : 0 ≤ b * (1 + X) := mul_nonneg hb0 (by linarith)
  obtain ⟨C', hC0, hCX, hCQ⟩ : ∃ C' : ℝ, 0 ≤ C' ∧ X ≤ C' ∧ 20 * k + X * θ₀ + 1 ≤ C' := by
    have hXθ : 0 ≤ X * θ₀ := mul_nonneg hX0 hθ0
    exact ⟨20 * k + X * θ₀ + 1 + X, by linarith, by linarith, by linarith⟩
  have haff := AffineEnvironment.proof
  obtain ⟨ca, cq, haff⟩ := haff d s hd1
  have hmw : ∀ (r : ℝ) (j : ℕ), ∃ mw : ℝ, 1 ≤ r →
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] (E : WalkEnv d n S) (K U : ℝ), 1 ≤ K →
        E.IsEnvironment s K U →
          ∫⁻ x, E.nearWeight j x ^ (2 * r) ∂E.law ≤ ENNReal.ofReal ((2 * K) ^ mw) := by
    intro r j
    by_cases hr : 1 ≤ r
    · obtain ⟨mw, h⟩ := lintegral_nearWeight_le d s j (2 * r) (by linarith)
      exact ⟨mw, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hr⟩
  choose mw hmw using hmw
  refine ⟨max C₀ 0 + max (cq 1) 0 + 4 * C' + 3, δ₁,
    fun a' r j δ => max (cw a' r j δ) 0 + max (mw r j) 0 + max (cq 2) 0 + max C₀ 0 + 4 * C' + 6,
    hδ0, hδ1, ?_⟩
  intro n S _ _ V K hn hK F m κ₀ hm hUC T₀ hT hT'
  have hK1 : 1 ≤ K := hK.le
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have hF := hm.level
  have hU := hF.one_le
  have hU0 : 0 < F.U := by linarith
  obtain ⟨hRβ, -, -⟩ := hstd.threshold.one_level β e c E hstd.shape hstd.one_le_class
    hstd.radius n S V K hn hK hm.cellEnv F hF
  obtain ⟨R, hR⟩ : ∃ R, F.radius β e E K = R := ⟨_, rfl⟩
  rw [hR] at hRβ hT hT'
  have hR1 : 1 ≤ R := (Real.one_le_rpow hU (by linarith)).trans hRβ
  have hR0 : 0 < R := by linarith
  have hlow := fun v => (hgap 𝔟 c n S V K F m κ₀ hK hm v).1
  have hRup : R ≤ (2 * K) ^ (E + κg) * F.U ^ (β + e) :=
    hR ▸ radius_le_of_gap hF hd1 hK hκg hlow he0 (by linarith)
  have hTb : T₀ ≤ (2 * K) ^ b * F.U ^ b :=
    time_le hb hK hU hR0.le hRup hT' (by linarith) (by linarith) hκ0.le
  have hUX : F.U ≤ (2 * K) ^ X := hUC.trans (Real.rpow_le_rpow_of_exponent_le h2K1 hXs)
  have hT1 : 1 ≤ T₀ := by
    refine le_trans ?_ hT
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hU (one_le_pow₀ hR1))
      (Real.one_le_rpow hU hκ0.le)
  have hTX : T₀ ≤ (2 * K) ^ (b * (1 + X)) := by
    refine hTb.trans ?_
    have h1 : F.U ^ b ≤ (2 * K) ^ (X * b) := by
      rw [Real.rpow_mul h2K0.le]
      exact Real.rpow_le_rpow hU0.le hUX hb0
    refine (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg h2K0.le _)).trans_eq ?_
    rw [← Real.rpow_add h2K0]
    congr 1
    ring
  -- the time of `FirstDecay`
  set Q : ℝ := ((2 * K) ^ k) ^ (20 : ℝ) * F.U ^ θ₀ with hQ
  have hQ1 : ((2 * K) ^ k) ^ (20 : ℝ) = (2 * K) ^ (20 * k) := by
    rw [← Real.rpow_mul h2K0.le, mul_comm k]
  have hTQ : T₀ ≤ Q := by
    refine hTX.trans ?_
    rw [hQ, hQ1]
    exact (Real.rpow_le_rpow_of_exponent_le h2K1 (by linarith)).trans
      (le_mul_of_one_le_right (Real.rpow_nonneg h2K0.le _) (Real.one_le_rpow hU hθ0))
  have hQC : 2 * Q ≤ (2 * K) ^ C' := by
    have h1 : F.U ^ θ₀ ≤ (2 * K) ^ (X * θ₀) := by
      rw [Real.rpow_mul h2K0.le]
      exact Real.rpow_le_rpow hU0.le hUX hθ0
    have h2 : (2 : ℝ) ≤ (2 * K) ^ (1 : ℝ) := by rwa [Real.rpow_one]
    rw [hQ, hQ1]
    refine (mul_le_mul h2 (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg h2K0.le _))
      (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hU0.le _))
      (Real.rpow_nonneg h2K0.le _)).trans ?_
    rw [← Real.rpow_add h2K0, ← Real.rpow_add h2K0]
    exact Real.rpow_le_rpow_of_exponent_le h2K1 (by linarith)
  clear_value Q
  obtain ⟨i₀, hi1, hi2⟩ := exists_dyadic (by linarith : 0 < T₀) hTQ
  have htC : (2 : ℝ) ^ i₀ * T₀ ≤ (2 * K) ^ C' := hi2.trans hQC
  have h2i : (2 : ℝ) ^ i₀ ≤ (2 * K) ^ C' :=
    (le_mul_of_one_le_right (pow_nonneg zero_le_two _) hT1).trans htC
  have hUC' : F.U ≤ (2 * K) ^ C' := hUX.trans (Real.rpow_le_rpow_of_exponent_le h2K1 hCX)
  have hD := hfd n S (F.walkEnv V m κ₀) K F.U hK1 hU hm.environment hm.admissible
    (2 ^ i₀ * T₀) (hQ ▸ hi1) (hQ ▸ hi2)
  intro W hW p
  obtain ⟨u, hu⟩ := hD W hW p
  have hE : W.IsEnvironment s K F.U := by
    rcases hW with rfl | rfl
    · exact hm.environment
    · exact (EnvironmentTranspose.proof d n s S _ K F.U hm.environment).1
  have haffT := fun t (ht : 1 ≤ t) => haff n S W K F.U hK1 hU hE p t ht
  have hf : MassiveFacts W p K F.U ca (cq 2) :=
    { meas := fun t ht => (haffT t ht).1
      stat := fun t ht => (haffT t ht).2.1
      diff := fun t ht => (haffT t ht).2.2.1
      bdd := fun t ht => (haffT t ht).2.2.2.1
      slope := fun t ht => (haffT t ht).2.2.2.2.2.2.2.1
      moment := fun t ht => (haffT t ht).2.2.2.2.2.2.2.2 2 one_le_two
      equation := fun t ht =>
        (EnergyIdentity.proof d s hd1 n S W K F.U hK1 hU hE p t ht).2.2.2.2.2.2 }
  exact ⟨u, decayVoltage_move hE hK hU hT1 ha0 haa hC0 hUC' h2i htC hu hf
    (fun t ht => (haffT t ht).2.2.2.2.2.2.2.2 1 le_rfl)
    (fun r j hr => hmw r j hr n S W K F.U hK1 hE)⟩

end HDHC.EllDecay
