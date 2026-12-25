module

public import HDHC.Defs.Walk.Chain
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Duality of the operator for functions that are not square integrable

Helper for `AdjointObservation`: `⟨w, 𝖠u⟩ = ⟨u, 𝖠^T w⟩` under absolute convergence of the sums with
weight `|u| |w|`.
-/

public section

open scoped ENNReal NNReal

namespace HDHC

namespace AdjointObservation

variable {ι V : Type*}

/-- The sum of the rates out of `x` as a real sum. -/
theorem hasSum_rate {L : RateNetwork ι V} (hL : L.IsRegular) (x : V) :
    HasSum (fun e : ι × V => (L.rate e.1 x e.2 : ℝ)) (L.totalRate x).toReal := by
  have hs : Summable fun e : ι × V => (L.rate e.1 x e.2 : ℝ) := by
    refine summable_of_hasFiniteSupport ((hL.finite_out x).subset fun e he => ?_)
    simpa using he
  have h : (L.totalRate x).toReal = ∑' e : ι × V, (L.rate e.1 x e.2 : ℝ) := by
    rw [RateNetwork.totalRate, ENNReal.tsum_toReal_eq fun _ => ENNReal.coe_ne_top]
    rfl
  exact h ▸ hs.hasSum

theorem sum_mul_op {L : RateNetwork ι V} (hL : L.IsRegular) (u w : V → ℝ)
    (h1 : Summable fun q : V × (ι × V) => (L.rate q.2.1 q.1 q.2.2 : ℝ) * (u q.1 * w q.1))
    (h2 : Summable fun q : V × (ι × V) => (L.rate q.2.1 q.1 q.2.2 : ℝ) * (u q.2.2 * w q.1))
    (h3 : Summable fun q : V × (ι × V) => (L.rate q.2.1 q.2.2 q.1 : ℝ) * (u q.1 * w q.1)) :
    ∑' x, w x * L.op u x = ∑' x, u x * L.transpose.op w x := by
  set σ : V × (ι × V) ≃ V × (ι × V) :=
    { toFun := fun q => (q.2.2, q.2.1, q.1)
      invFun := fun q => (q.2.2, q.2.1, q.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } with hσ
  have h4 : Summable fun q : V × (ι × V) => (L.rate q.2.1 q.2.2 q.1 : ℝ) * (u q.1 * w q.2.2) :=
    (σ.summable_iff.2 h2).congr fun q => rfl
  have hLT : L.transpose.IsRegular :=
    { finite_out := hL.finite_in
      finite_in := hL.finite_out
      rate_self := fun c x => hL.rate_self c x
      balance := fun x => (hL.balance x).symm }
  -- the two sides as sums over the triples
  have hleft : ∑' x, w x * L.op u x =
      ∑' q : V × (ι × V), (L.rate q.2.1 q.1 q.2.2 : ℝ) * (u q.1 * w q.1) -
        ∑' q : V × (ι × V), (L.rate q.2.1 q.1 q.2.2 : ℝ) * (u q.2.2 * w q.1) := by
    rw [← h1.tsum_sub h2, (h1.sub h2).tsum_prod]
    refine tsum_congr fun x => ?_
    rw [RateNetwork.op, ← tsum_mul_left]
    exact tsum_congr fun e => by ring
  have hright : ∑' x, u x * L.transpose.op w x =
      ∑' q : V × (ι × V), (L.rate q.2.1 q.2.2 q.1 : ℝ) * (u q.1 * w q.1) -
        ∑' q : V × (ι × V), (L.rate q.2.1 q.2.2 q.1 : ℝ) * (u q.1 * w q.2.2) := by
    rw [← h3.tsum_sub h4, (h3.sub h4).tsum_prod]
    refine tsum_congr fun x => ?_
    rw [RateNetwork.op, ← tsum_mul_left]
    refine tsum_congr fun e => ?_
    change u x * ((L.rate e.1 e.2 x : ℝ) * (w x - w e.2)) = _
    ring
  have hcross : ∑' q : V × (ι × V), (L.rate q.2.1 q.2.2 q.1 : ℝ) * (u q.1 * w q.2.2) =
      ∑' q : V × (ι × V), (L.rate q.2.1 q.1 q.2.2 : ℝ) * (u q.2.2 * w q.1) :=
    σ.tsum_eq fun q => (L.rate q.2.1 q.1 q.2.2 : ℝ) * (u q.2.2 * w q.1)
  have hdiag : ∑' q : V × (ι × V), (L.rate q.2.1 q.1 q.2.2 : ℝ) * (u q.1 * w q.1) =
      ∑' q : V × (ι × V), (L.rate q.2.1 q.2.2 q.1 : ℝ) * (u q.1 * w q.1) := by
    rw [h1.tsum_prod, h3.tsum_prod]
    refine tsum_congr fun x => ?_
    change ∑' e : ι × V, (L.rate e.1 x e.2 : ℝ) * (u x * w x) =
      ∑' e : ι × V, (L.transpose.rate e.1 x e.2 : ℝ) * (u x * w x)
    rw [((hasSum_rate hL x).mul_right _).tsum_eq, ((hasSum_rate hLT x).mul_right _).tsum_eq,
      hL.balance x]
  rw [hleft, hright, hcross, hdiag]

end AdjointObservation

end HDHC
