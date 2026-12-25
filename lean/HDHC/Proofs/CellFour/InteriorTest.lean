module

public import HDHC.Defs.Network.Facts
public import HDHC.Statements.CellFour.InteriorTest
public import HDHC.Statements.CellFour.InteriorTestSmooth
public import HDHC.Statements.CellFour.TestMollification

/-!
# Proposition 3.2 from the case of smooth tests
-/

@[expose] public section

open Filter Topology

namespace HDHC

theorem InteriorTest_of (hsmooth : InteriorTestSmooth.Stmt) (hmoll : TestMollification.Stmt) :
    InteriorTest.Stmt := by
  intro d hd γ hγ hγ1 a₀ b hab
  obtain ⟨c, hc, h⟩ := hsmooth d hd γ hγ hγ1 a₀ b hab
  refine ⟨c, hc, ?_⟩
  intro ρ H hρ hH a ha n N hn hN Λ hΛ Mm hMm m v M L β hv hM hL hβ u hu
  have h := h ρ H hρ hH a ha n N hn hN Λ hΛ Mm hMm m v
  set P := ρ • Λ
  have hM0 : 0 ≤ M := (Real.sqrt_nonneg _).trans hM
  obtain ⟨r, hr⟩ : ∃ r, ∀ x, ‖v x‖ ≤ r := by
    obtain ⟨r, hr⟩ := (Set.finite_range fun x => ‖v x‖).bddAbove
    exact ⟨r, fun x => hr ⟨x, rfl⟩⟩
  set S := ∑ x, ∑ y, |P x y| * ‖v y‖ with hS
  have key : ∀ η : ℝ, 0 < η → |pairing P (fun x => u N x.point (v x)) v| ≤
      η * S + (c * L * energy P v +
        c * H ^ c * ρ * ((1 + η) * β) * (M + η) * √(energy P v)) := by
    intro η hη
    obtain ⟨u', hs, hl, hd'⟩ := hmoll d b N m β L M _ u hβ hL hM0 hu η r hη
    have h1 := h (M + η) L ((1 + η) * β) hv (hM.trans (by linarith)) hL
      (mul_nonneg (by linarith) hβ) u' hs hl
    have h2 : pairing P (fun x => u N x.point (v x)) v =
        pairing P (fun x => u N x.point (v x) - u' N x.point (v x)) v +
          pairing P (fun x => u' N x.point (v x)) v := by
      simp only [pairing, inner_sub_left, mul_sub, Finset.sum_sub_distrib]
      ring
    have h3 : |pairing P (fun x => u N x.point (v x) - u' N x.point (v x)) v| ≤ η * S := by
      rw [pairing, hS, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
      rw [abs_mul]
      have h4 := hd' N le_rfl x.point (Terminal.point_mem x) (v x) (hr x)
      rw [norm_sub_rev] at h4
      have h5 := (abs_real_inner_le_norm (u N x.point (v x) - u' N x.point (v x)) (v y)).trans
        (mul_le_mul_of_nonneg_right h4 (norm_nonneg _))
      calc _ ≤ |P x y| * (η * ‖v y‖) := mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
        _ = _ := by ring
    rw [h2]
    exact (abs_add_le _ _).trans (add_le_add h3 h1)
  have hlim : Tendsto (fun η : ℝ => η * S + (c * L * energy P v +
      c * H ^ c * ρ * ((1 + η) * β) * (M + η) * √(energy P v))) (𝓝[>] 0)
      (𝓝 (0 * S + (c * L * energy P v +
        c * H ^ c * ρ * ((1 + 0) * β) * (M + 0) * √(energy P v)))) := by
    refine (Continuous.tendsto ?_ 0).mono_left nhdsWithin_le_nhds
    fun_prop
  have := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall key)
  simpa using this

end HDHC
