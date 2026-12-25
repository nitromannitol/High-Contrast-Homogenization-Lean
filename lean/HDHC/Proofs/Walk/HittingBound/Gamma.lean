module

public import HDHC.Proofs.Walk.WalkResolvent.FirstStep

/-!
# The carré du champ of a regular network

Helpers for `HDHC.HittingBound.Stmt`: `Γ(h) ≥ 0` and `Σ_x Γ(h)(x) = E(h)`.
-/

public section

open scoped ENNReal NNReal

namespace HDHC.WalkW2

variable {ι V : Type*}

theorem gamma_nonneg (L : RateNetwork ι V) (h : V → ℝ) (x : V) : 0 ≤ L.gamma h x :=
  mul_nonneg (by norm_num)
    (tsum_nonneg fun _ => mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _))

/-- `Σ_x Γ(h)(x) = E(h)`. -/
theorem tsum_ofReal_gamma {W : KilledWalk ι V} (hW : W.IsAdmissible) (h : V → ℝ) :
    ∑' x, ENNReal.ofReal (W.net.gamma h x) = W.net.energySum h := by
  have h1 : ∀ x, ENNReal.ofReal (W.net.gamma h x) = ∑' (c : ι) (y : V),
      ENNReal.ofReal (1 / 2 * (W.net.rate c x y : ℝ) * (h x - h y) ^ 2) := fun x => by
    have e : W.net.gamma h x =
        ∑' e : ι × V, 1 / 2 * (W.net.rate e.1 x e.2 : ℝ) * (h x - h e.2) ^ 2 := by
      rw [RateNetwork.gamma, ← tsum_mul_left]
      exact tsum_congr fun e => by rw [mul_assoc]
    have hs : Summable fun e : ι × V =>
        1 / 2 * (W.net.rate e.1 x e.2 : ℝ) * (h x - h e.2) ^ 2 := by
      refine ((summable_rate_mul hW x fun e => (h x - h e.2) ^ 2).mul_left (1 / 2)).congr
        fun e => ?_
      rw [mul_assoc]
    rw [e, ENNReal.ofReal_tsum_of_nonneg
      (fun e => mul_nonneg (mul_nonneg (by norm_num) (NNReal.coe_nonneg _)) (sq_nonneg _)) hs]
    exact ENNReal.tsum_prod' (f := fun e : ι × V =>
      ENNReal.ofReal (1 / 2 * (W.net.rate e.1 x e.2 : ℝ) * (h x - h e.2) ^ 2))
  simp only [h1, RateNetwork.energySum, RateNetwork.cellEnergy, ENNReal.tsum_prod']
  exact ENNReal.tsum_comm

end HDHC.WalkW2
