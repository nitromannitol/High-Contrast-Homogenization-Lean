module

public import HDHC.Statements.Compact.LevelEnvironment
public import HDHC.Statements.ThreeStart.StartSolutions
public import HDHC.Statements.Walk.MeanPrice

/-!
# The mean matrices of a network

For `SurfaceLevels` and `ChainExistence`.
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- A network that satisfies the first four conditions of `IsLevel` is a level with suitable
matrices `T`, `Km`. -/
theorem exists_isLevel (hlev : LevelEnvironment.Stmt) (hsol : StartSolutions.Stmt)
    (hmean : MeanPrice.Stmt) {d : ℕ} {𝔟 : CompactBase} {c : ℝ} (hd : 3 ≤ d) (hc : 1 ≤ c) {n : ℕ}
    {S : Type} [MeasurableSpace S] [StandardBorelSpace S] {V : CellEnv d S} {K : ℝ} (hn : 1 ≤ n)
    (hK : 1 < K) (hV : IsCellEnv 𝔟 K V) (F : Level d n S) (h1 : 1 ≤ F.U)
    (h2 : ∀ a b, Measurable fun s => F.net s a b)
    (h3 : ∀ᵐ x ∂V.law, ∀ z, InClass (√F.U) (c * V.weight (x z) ^ c) (F.net (x z)))
    (h4 : ∃ κ : ℝ, ∀ᵐ x ∂V.law, ∀ z a, F.net (x z) a a ≤ κ) :
    ∃ T Km : Mat d, IsLevel V c { F with T := T, Km := Km } := by
  obtain ⟨s, hs⟩ := hlev d 𝔟 c (by omega) hc
  obtain ⟨m, κ₀, hE, hm⟩ := hs n S V K hn hK hV F h1 h2 h3 h4
  obtain ⟨c₀, hc₀⟩ := hsol d s hd
  obtain ⟨⟨T, Km, hT, -⟩, -⟩ := hmean d s c₀ (by omega) n S (F.walkEnv V m κ₀) K F.U hK.le h1 hE
    (hc₀ n S _ K F.U hK.le h1 hE hm)
  refine ⟨T, Km, h1, h2, h3, h4, ?_⟩
  exact ⟨hT.posDef, hT.skew, hT.current, hT.current_transpose, by
    rintro E' (rfl | rfl) p u hu
    · exact hT.energy _ (Or.inl rfl) p u hu
    · exact hT.energy _ (Or.inr rfl) p u hu⟩

end HDHC
