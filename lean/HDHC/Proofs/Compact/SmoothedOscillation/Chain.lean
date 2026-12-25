module

public import HDHC.Defs.Compact.Level
public import HDHC.Defs.Network.Facts

/-!
# Monotonicity of the classes and joining of chains

Helpers for `SmoothedOscillation.Stmt`: the auxiliary levels are in the class `c_{N'}`, so `F` and
`W` are moved to that class and the chains are joined. Also of use for C17a.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.CompactK10

variable {d n : ℕ} {S : Type*} [MeasurableSpace S]

/-- The classes increase with `c`. -/
theorem level_mono {𝔟 : CompactBase} {K : ℝ} {V : CellEnv d S} (hV : IsCellEnv 𝔟 K V) {c c' : ℝ}
    (hc : 1 ≤ c) (hcc : c ≤ c') {F : Level d n S} (h : IsLevel V c F) : IsLevel V c' F := by
  refine ⟨h.one_le, h.measurable_net, ?_, h.rate_bounded, h.isMeanMatrix⟩
  filter_upwards [h.inClass, hV.one_le_weight] with x hx hw z
  have h1 : V.weight (x z) ^ c ≤ V.weight (x z) ^ c' :=
    Real.rpow_le_rpow_of_exponent_le (hw z) hcc
  have h2 : 0 < V.weight (x z) ^ c := Real.rpow_pos_of_pos (by linarith [hw z]) _
  exact IsTestRegular.mono (Real.sqrt_pos.2 (by linarith [h.one_le])) (by positivity)
    (mul_le_mul hcc h1 h2.le (by linarith)) (hx z)

theorem chain_mono {𝔟 : CompactBase} {K κ : ℝ} {V : CellEnv d S} (hV : IsCellEnv 𝔟 K V)
    {c c' : ℝ} (hc : 1 ≤ c) (hcc : c ≤ c') : ∀ {N : ℕ} {F G : Level d n S},
    IsChainBelow V κ c N F G → IsChainBelow V κ c' N F G
  | 0, _, _, h => h
  | _ + 1, _, _, ⟨F', h1, h2, h3⟩ =>
      ⟨F', level_mono hV hc hcc h1, h2, chain_mono hV hc hcc h3⟩

theorem chain_append {V : CellEnv d S} {κ c : ℝ} : ∀ {N N' : ℕ} {F W G : Level d n S},
    IsChainBelow V κ c N F W → IsChainBelow V κ c N' W G → IsChainBelow V κ c (N + N') F G
  | 0, N', F, W, G, h, h' => by
      obtain rfl : W = F := h
      simpa using h'
  | N + 1, N', _, _, _, ⟨F', h1, h2, h3⟩, h' => by
      rw [Nat.add_right_comm]
      exact ⟨F', h1, h2, chain_append h3 h'⟩

/-- A part of a sequence of successive reductions is a chain. -/
theorem chain_of_steps {V : CellEnv d S} {κ c : ℝ} (G : ℕ → Level d n S) : ∀ (N j₀ : ℕ),
    (∀ j ≤ j₀ + N, IsLevel V c (G j)) → (∀ j < j₀ + N, IsReduction V κ (G (j + 1)) (G j)) →
      IsChainBelow V κ c N (G j₀) (G (j₀ + N))
  | 0, _, _, _ => rfl
  | N + 1, j₀, h, h' => by
      refine ⟨G (j₀ + 1), h _ (by omega), h' _ (by omega), ?_⟩
      have := chain_of_steps G N (j₀ + 1) (fun j hj => h j (by omega))
        (fun j hj => h' j (by omega))
      rwa [show j₀ + 1 + N = j₀ + (N + 1) by omega] at this

end HDHC.CompactK10
