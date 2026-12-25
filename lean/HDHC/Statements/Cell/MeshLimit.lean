module

public import HDHC.Defs.Cell.Contacts
public import HDHC.Defs.Cube.Basic

/-!
# Lemma 2.2 for one sample: the limit of the mesh

The almost sure part.
-/

@[expose] public section


namespace HDHC

/-- **Lemma 2.2, one sample.** For every field and every odd `L`, `M_{ε,L}[b] → A(Q_L)[b]` as
`ε = 3^{-n} → 0`. No law is needed. -/
def MeshLimit.Stmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (a : CoeffSpace d) (L : ℕ), Odd L →
    ∀ (Λ : ∀ n : ℕ, (Fin d → ℤ) → CellMap d n),
    (∀ n z, IsCellRobinMap a.field z (Λ n z)) → ∀ b : BlockVec d,
      Filter.Tendsto (fun n => cubePrice (Λ n) (cubeCells (centeredBase d L) L) b)
        Filter.atTop (nhds (responseForm (centeredCube d L).toSet a.field b))

end HDHC
