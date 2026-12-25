module

public import HDHC.Defs.Network.Facts
public import HDHC.Statements.Network.ContrastReductionMeasurable
public import HDHC.Statements.Network.ReductionPrices
public import HDHC.Statements.Network.LevelNetworks

/-!
# Assembly of the maps at all levels (P4.1-core without the coefficient)
-/

@[expose] public section

namespace HDHC

noncomputable section

/-- The exponent `i_ν` of the constant `2^{i_ν}` at the end of a path: `i_ν = 2 i_parent + a`. -/
def pathIndex (a i : ℕ) : List ℝ → ℕ
  | [] => i
  | _ :: p => 2 * pathIndex a i p + a

theorem pathIndex_le (a i : ℕ) (p : List ℝ) :
    pathIndex a i p + a ≤ 2 ^ p.length * (i + a) := by
  induction p with
  | nil => simp [pathIndex]
  | cons U p ih => simp only [pathIndex, List.length_cons, pow_succ]; linarith

/-- The map at the end of a path, by one change of contrast for each step. -/
def pathNet {d n : ℕ} (red : ℝ → ℝ → ℕ → CellMap d n → CellMap d n) (a : ℕ) (R : ℝ) :
    List ℝ → ℕ → CellMap d n → CellMap d n
  | [], _, Λ => Λ
  | U :: p, i, Λ => (√U)⁻¹ • red (√U) (√(pathLevel R p)) (pathIndex a i p)
      (√(pathLevel R p) • pathNet red a R p i Λ)

theorem IsLevelPath.one_le {R : ℝ} (hR : 1 ≤ R) : ∀ {p : List ℝ}, IsLevelPath R p →
    1 ≤ pathLevel R p
  | [], _ => hR
  | _ :: _, h => h.1

theorem LevelNetworks_of (hred : ContrastReductionMeasurable.Stmt)
    (hprice : ReductionPrices.Stmt) : LevelNetworks.Stmt := by
  intro d hd
  obtain ⟨C₁, hC₁, hred⟩ := hred d hd
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt C₁ (one_lt_two (α := ℝ))
  refine ⟨fun k => (2 : ℝ) ^ (2 ^ k * (a + 1)), fun k => one_le_pow₀ one_le_two,
    fun n R hR => ?_⟩
  have key : ∀ l ρ : ℝ, ∃ red : ℕ → CellMap d n → CellMap d n, (∀ i, Measurable (red i)) ∧
      (1 ≤ l → l < ρ → ∀ (i : ℕ) (P : CellMap d n), IsTestRegular ρ (2 ^ i) P →
        IsTestRegular l (C₁ * (2 ^ i) ^ 2) (red i P) ∧
        ∀ z f : Terminal d n → ℝ, 0 ≤ 32 * energy P z + energy (red i P) f +
          pairing (red i P) z f + l / ρ * pairing P f z) := by
    intro l ρ
    by_cases h : 1 ≤ l ∧ l < ρ
    · obtain ⟨red, h1, h2⟩ := hred n l ρ h.1 h.2
      exact ⟨red, h1, fun _ _ => h2⟩
    · exact ⟨fun _ _ => 0, fun _ => measurable_const, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose red hmeas hred using key
  -- one step
  have step : ∀ (p : List ℝ) (i : ℕ) (Λ : CellMap d n) (U : ℝ), 1 ≤ U → U < pathLevel R p →
      InClass (√(pathLevel R p)) (2 ^ pathIndex a i p) (pathNet red a R p i Λ) →
      InClass (√U) (2 ^ pathIndex a i (U :: p)) (pathNet red a R (U :: p) i Λ) ∧
      ∀ z f : Terminal d n → ℝ,
        0 ≤ 32 * energy (√(pathLevel R p) • pathNet red a R p i Λ) z +
          energy (√U • pathNet red a R (U :: p) i Λ) f +
          pairing (√U • pathNet red a R (U :: p) i Λ) z f +
          √U / √(pathLevel R p) * pairing (√(pathLevel R p) • pathNet red a R p i Λ) f z := by
    intro p i Λ U hU hUp h
    have hU0 : 0 < √U := Real.sqrt_pos.2 (by linarith)
    have hs : √U • pathNet red a R (U :: p) i Λ = red (√U) (√(pathLevel R p))
        (pathIndex a i p) (√(pathLevel R p) • pathNet red a R p i Λ) := by
      rw [pathNet, smul_smul, mul_inv_cancel₀ hU0.ne', one_smul]
    obtain ⟨h1, h2⟩ := hred _ _ (Real.one_le_sqrt.2 hU)
      (Real.sqrt_lt_sqrt (by linarith) hUp) _ _ h
    rw [InClass, hs]
    refine ⟨h1.mono hU0 (by positivity) ?_, h2⟩
    rw [pathIndex, pow_add, pow_mul', mul_comm]
    gcongr
  have hclass : ∀ (i : ℕ) (Λ : CellMap d n), InClass (√R) (2 ^ i) Λ → ∀ p, IsLevelPath R p →
      InClass (√(pathLevel R p)) (2 ^ pathIndex a i p) (pathNet red a R p i Λ) := by
    intro i Λ hΛ p
    induction p with
    | nil => exact fun _ => hΛ
    | cons U p ih => exact fun hp => (step p i Λ U hp.1 hp.2.1 (ih hp.2.2)).1
  refine ⟨pathNet red a R, fun p i => ?_, fun i Λ => rfl, fun i Λ hΛ p hp => ?_⟩
  · induction p with
    | nil => exact measurable_id
    | cons U p ih =>
      have h1 : Measurable fun M : CellMap d n => √(pathLevel R p) • M :=
        (continuous_const_smul _).measurable
      have h2 : Measurable fun M : CellMap d n => (√U)⁻¹ • M :=
        (continuous_const_smul _).measurable
      exact h2.comp ((hmeas _ _ _).comp (h1.comp ih))
  · have h1 := hclass i Λ hΛ p hp
    have hW := hp.one_le hR
    have hW0 : 0 < √(pathLevel R p) := Real.sqrt_pos.2 (by linarith)
    refine ⟨h1.mono hW0 (by positivity) ?_, h1.isIrreducible, fun U hU hUp => ?_⟩
    · have h2 : pathIndex a i p ≤ 2 ^ p.length * (a + 1) + i * 2 ^ p.length := by
        have := pathIndex_le a i p
        nlinarith [Nat.zero_le (2 ^ p.length)]
      have h3 : ((2 ^ p.length : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 ^ p.length * (a + 1)) := by
        have h4 : 2 ^ p.length ≤ 2 ^ (2 ^ p.length * (a + 1)) :=
          (Nat.lt_two_pow_self).le.trans
            (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right _ a.succ_pos))
        exact_mod_cast h4
      calc (2 : ℝ) ^ pathIndex a i p
          ≤ 2 ^ (2 ^ p.length * (a + 1) + i * 2 ^ p.length) :=
            pow_le_pow_right₀ one_le_two h2
        _ = 2 ^ (2 ^ p.length * (a + 1)) * ((2 : ℝ) ^ i) ^ ((2 ^ p.length : ℕ) : ℝ) := by
            rw [pow_add, Real.rpow_natCast, pow_mul (2 : ℝ) i]
        _ ≤ _ := by
            gcongr
            exact one_le_pow₀ one_le_two
    · obtain ⟨h2, h3⟩ := step p i Λ U hU hUp h1
      have hU0 : 0 < √U := Real.sqrt_pos.2 (by linarith)
      exact hprice _ U _ hU hUp _ _ (h2.isNetwork hU0) h2.isIrreducible (h1.isNetwork hW0)
        h1.isIrreducible h3

end

end HDHC
