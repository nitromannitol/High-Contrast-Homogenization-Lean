module

public import HDHC.Defs.Cell.RefinedTests
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.PiL2
import HDHC.Proofs.CellFour.RecoveredChild

/-!
# The voltages of one child, as one vector

Helper for `RecoveredVoltages.Stmt`: the conclusion of `RecoveredChild.Stmt` for the vector
`(wc, wh)` with the Euclidean norm.
-/

@[expose] public section

namespace HDHC

namespace RecoveredVoltages

/-- The voltages `(c, h)` of one child. -/
abbrev Pair (mc mh : ℕ) := WithLp 2 (Volt mc × Volt mh)

variable {mc mh : ℕ}

theorem norm_pair (a : Pair mc mh) : ‖a‖ = √(‖a.fst‖ ^ 2 + ‖a.snd‖ ^ 2) :=
  WithLp.prod_norm_eq_of_L2 a

theorem norm_pair_fst_le (a : Pair mc mh) : ‖a.fst‖ ≤ ‖a‖ := by
  rw [norm_pair]
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

theorem norm_pair_snd_le (a : Pair mc mh) : ‖a.snd‖ ≤ ‖a‖ := by
  rw [norm_pair]
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))

/-- The properties of the minimizers `w_j` of a child with nodes of depth at most `k` in its
h-part. -/
structure IsChild {d n b N : ℕ} (B l : ℝ) (k : ℕ) (D : NodeTest d n b N mc mh)
    (y : RefinedVertex d n b N → Volt mc) (w : ℕ → Vec d → Volt mc → Pair mc mh) : Prop where
  lip : ∀ j, ∀ x ∈ closedCell d, ∀ q q', ‖w j x q - w j x q'‖ ≤ 2 * ‖q - q'‖
  grad : ∀ j, IsVoltageGradient fun x q => (w j x q).fst
  value : ∀ j, k ≤ j → ∀ v, w j v.point (y v) = WithLp.toLp 2 (D.fc v, D.fh v)
  node : ∀ j (p : InnerNode d b N), p.depth ≤ j + 1 →
    w j p.point (y (Sum.inr p)) = WithLp.toLp 2 (D.fc (Sum.inr p), D.fh (Sum.inr p))
  spatial : ∀ j, ∀ x ∈ closedCell d, ∀ x' ∈ closedCell d, ∀ q, ‖w j x q - w j x' q‖ ≤
    2 * eucDist x x' * B⁻¹ * (l⁻¹ + if k ≤ j then 1 else 0) * (D.δ + ‖w j x' q‖)
  same : ∀ i j, (k ≤ i ↔ k ≤ j) → ∀ x ∈ closedCell d, ∀ q, w i x q = w j x q
  diff : ∀ i j, i < k → k ≤ j → ∀ x ∈ closedCell d, ∀ q,
    ‖w i x q - w j x q‖ ≤ 2 * B⁻¹ * ‖(w j x q).snd‖

theorem exists_child {d n b N k : ℕ} {B l : ℝ} (hB : 4 ≤ B) (hl : 1 ≤ l) (hk : k ≤ N)
    {D : NodeTest d n b N mc mh} {y : RefinedVertex d n b N → Volt mc}
    (hD : D.IsAdmissible (B * l)⁻¹ k)
    (hload : ∀ σ : Equiv.Perm (RefinedVertex d n b N), D.load B y (permNetwork σ) ≤ 0) :
    ∃ w : ℕ → Vec d → Volt mc → Pair mc mh, IsChild B l k D y w := by
  obtain ⟨wc, wh, h1, h2, h3, h4, h5, h6, h7⟩ :=
    RecoveredChild.proof d n b N mc mh k B l hB hl hk D y hD hload
  refine ⟨fun j x q => WithLp.toLp 2 (wc j x q, wh j x q), ?_⟩
  refine ⟨fun j x hx q q' => ?_, h2, fun j hj v => ?_, fun j p hp => ?_,
    fun j x hx x' hx' q => ?_, fun i j hij x hx q => ?_, fun i j hi hj x hx q => ?_⟩
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [norm_pair, Real.sq_sqrt (by positivity)]
    exact h1 j x hx q q'
  · rw [(h3 j hj v).1, (h3 j hj v).2]
  · rw [(h4 j p hp).1, (h4 j p hp).2]
  · rw [norm_pair, norm_pair]
    exact h5 j x hx x' hx' q
  · rw [(h6 i j hij x hx q).1, (h6 i j hij x hx q).2]
  · rw [norm_pair]
    exact h7 i j hi hj x hx q

end RecoveredVoltages

end HDHC
