module

public import HDHC.Statements.ThreeStart.StartSolutions
public import HDHC.Statements.ThreeStart.StartVoltage
public import HDHC.Statements.Walk.EnvironmentTranspose
public import HDHC.Statements.Walk.LimitVoltage

/-!
# Assembly: the stationary voltage in three dimensions, and solutions for every slope

Both are instances of Lemma 6.2.
-/

@[expose] public section

namespace HDHC

theorem startVoltage_of (h : LimitVoltage.Stmt) : StartVoltage.Stmt := by
  intro a ha ha1
  obtain ⟨σ, δ₁, h1, h2, h3, h4, h⟩ := h 3 a le_rfl ha
    (lt_min (by linarith) (by norm_num; linarith))
  refine ⟨σ, δ₁, h1, h2, h3, h4, fun s => ?_⟩
  obtain ⟨c, ks, h⟩ := h s 5 (by norm_num)
  refine ⟨c, ks, fun k hk => ?_⟩
  obtain ⟨cw, c₄, h⟩ := h k hk
  refine ⟨cw, c₄, fun n S _ _ E K U hK hU hE hm p => h n S E K U hK hU hE hm p _ le_rfl ?_⟩
  have : 0 ≤ ((2 * K) ^ k) ^ (20 : ℝ) * U ^ (5 : ℝ) := by positivity
  linarith

theorem startSolutions_of (h : LimitVoltage.Stmt) (ht : EnvironmentTranspose.Stmt) :
    StartSolutions.Stmt := by
  intro d s hd
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨σ, δ₁, -, -, -, -, h⟩ := h d (1 / 4) hd (by norm_num)
    (lt_min (by norm_num) (by linarith))
  obtain ⟨c, ks, h⟩ := h s (((d : ℝ) + 1) / (d - 2) + 1) (by linarith)
  obtain ⟨cw, c₄, h⟩ := h ks le_rfl
  refine ⟨c, fun n S _ _ E K U hK hU hE hm => ?_⟩
  have key : ∀ E' : WalkEnv d n S, E'.IsEnvironment s K U → E'.HasAdmissibleMass s U →
      ∀ p, ∃ u, E'.IsSolution U p u ∧
        ENNReal.ofReal (vecNormSq p) ≤ ENNReal.ofReal ((2 * K) ^ c * U) * E'.meanEnergy u := by
    intro E' hE' hm' p
    obtain ⟨u, hu⟩ := h n S E' K U hK hU hE' hm' p _ le_rfl (by
      have : 0 ≤ ((2 * K) ^ ks) ^ (20 : ℝ) * U ^ (((d : ℝ) + 1) / (d - 2) + 1) := by positivity
      linarith)
    exact ⟨u, hu.isSolution, hu.slope_le⟩
  rintro E' (rfl | rfl)
  · exact key _ hE hm
  · exact key _ (ht d n s S E K U hE).1 ((ht d n s S E K U hE).2 hm)

end HDHC
