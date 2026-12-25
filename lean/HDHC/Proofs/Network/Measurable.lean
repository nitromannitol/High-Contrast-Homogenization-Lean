module

public import HDHC.Statements.Network.ContrastReduction
public import HDHC.Statements.Network.ContrastReductionMeasurable
public import HDHC.Statements.Network.MeasurableSelection
public import HDHC.Statements.Network.ReductionClosed

/-!
# Assembly of the measurable form of P4.1(iii)
-/

@[expose] public section

namespace HDHC

theorem ContrastReductionMeasurable_of (hred : ContrastReduction.Stmt)
    (hsel : MeasurableSelection.Stmt) (hclosed : ReductionClosed.Stmt) :
    ContrastReductionMeasurable.Stmt := by
  intro d hd
  obtain ⟨C₁, hC₁, hred⟩ := hred d hd
  refine ⟨C₁, hC₁, fun n l ρ hl hlρ => ?_⟩
  -- matrices as vectors
  let mat : (Terminal d n × Terminal d n → ℝ) → CellMap d n := fun w x y => w (x, y)
  have hmat : Continuous mat :=
    continuous_pi fun x => continuous_pi fun y => continuous_apply (x, y)
  have key : ∀ i : ℕ, ∃ red : CellMap d n → CellMap d n, Measurable red ∧
      ∀ P : CellMap d n, IsTestRegular ρ (2 ^ i) P →
        IsTestRegular l (C₁ * (2 ^ i) ^ 2) (red P) ∧
        ∀ z f : Terminal d n → ℝ, 0 ≤ 32 * energy P z + energy (red P) f +
          pairing (red P) z f + l / ρ * pairing P f z := by
    intro i
    obtain ⟨-, s, hs, h⟩ := hsel (CellMap d n) (Terminal d n × Terminal d n)
      {q | IsTestRegular l (C₁ * (2 ^ i) ^ 2) (mat q.2) ∧ ∀ z f : Terminal d n → ℝ,
        0 ≤ 32 * energy q.1 z + energy (mat q.2) f + pairing (mat q.2) z f +
          l / ρ * pairing q.1 f z}
      (((hclosed d n l _ (l / ρ)).1.preimage (hmat.comp continuous_snd)).inter
        ((hclosed d n l (C₁ * (2 ^ i) ^ 2) (l / ρ)).2.preimage
          (continuous_fst.prodMk (hmat.comp continuous_snd))))
    refine ⟨fun P => mat (s P), hmat.measurable.comp hs, fun P hP => ?_⟩
    obtain ⟨T, hT⟩ := hred n l ρ (2 ^ i) hl hlρ (one_le_pow₀ (by norm_num)) P hP
    exact h P ⟨fun q => T q.1 q.2, hT⟩
  choose red h1 h2 using key
  exact ⟨red, h1, h2⟩

end HDHC
