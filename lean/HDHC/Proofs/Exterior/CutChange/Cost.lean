module

public import HDHC.Proofs.Exterior.CutChange.Energy

/-!
# The change of the costs and of the observation across the cut, one sample

Helper for `CutChange.Stmt`, first and third display of Lemma E45. The input is the bound of the
energy of `ψ = T w - w'`, the difference of the adjoints, in the form `AdjointBound`.
-/

@[expose] public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC.ExtG

variable {d n : ℕ} {C : ℝ} {ρ : ℕ}

namespace Frame

variable (F : Frame d n C ρ)

/-- The energy of `ψ` is a sum of terms, each bounded by the costs near the gaps and the energy of
`ψ` near the term. -/
def AdjointBound (K : ℝ) : Prop :=
  ∃ T : (Fin d → ℤ) → ℝ, Summable (F.beta F.psi) ∧ Summable T ∧
    ∑' z, F.beta F.psi z = ∑' z, T z ∧
    ∀ z, |T z| ≤ √(F.M.indicator (fun z => (K * F.h z ^ K) ^ 2 * F.gamD z) z *
      ∑ z' ∈ latticeBox ρ z, F.beta F.psi z')

theorem hC_pos (z : Fin d → ℤ) : 0 < F.h z := zero_lt_one.trans_le (F.one_le_h z)

/-- The constant of `sum_cellE_shift_le` for the constants of the frame. -/
def shift (d : ℕ) (C : ℝ) (ρ : ℕ) : ℝ := ((2 * ρ + 1) ^ d : ℕ) * (2 + 2 * (d : ℝ) ^ 3 * ρ ^ 2 * C)

theorem shift_nonneg (F : Frame d n C ρ) : 0 ≤ shift d C ρ := by
  have := zero_le_one.trans F.one_le_C
  unfold shift; positivity

theorem sum_dz_le_gamD (z : Fin d → ℤ) : ∑ z' ∈ latticeBox ρ z, F.dz z' ≤ F.gamD z :=
  le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => F.dz_nonneg _) F.one_le_sqrt_U

theorem dz_le_sum (z : Fin d → ℤ) : F.dz z ≤ ∑ z' ∈ latticeBox ρ z, F.dz z' :=
  Finset.single_le_sum (f := F.dz) (fun _ _ => F.dz_nonneg _) (Interp.self_mem_latticeBox ρ z)

/-- The energy of the transferred adjoint minus the datum on one cell. -/
theorem energy_transfer_sub_le (hd : 1 ≤ d) (z : Fin d → ℤ) :
    energy (F.A' z) (cellVolt (transfer F.O F.w) z - cellFlatVolt (F.a z)) ≤
      C * shift d C ρ * F.h z ^ (2 * C) * F.gamD z := by
  have hC0 : 0 ≤ C := zero_le_one.trans F.one_le_C
  set l : Contact d n → ℝ := fun x => vecDot (F.a z) (x.point - intVec z) with hl
  set v : Contact d n → ℝ := fun x => F.w x - l x with hv
  have hLv : cellVolt l z = (cellFlatVolt (F.a z) : Terminal d n → ℝ) := by
    funext b
    simp only [hl, cellVolt, cellFlatVolt, glue_point, add_sub_cancel_left]
  have hL : transfer F.O l = l := by
    have h := Interp.transfer_affine (n := n) hd F.O (F.a z) (-vecDot (F.a z) (intVec z))
    have e : l = fun x : Contact d n => vecDot (F.a z) x.point + -vecDot (F.a z) (intVec z) := by
      funext x
      simp only [hl, vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [e]
    exact h
  have hval : cellVolt (transfer F.O F.w) z - cellFlatVolt (F.a z) =
      cellVolt (transfer F.O v) z := by
    have e : transfer F.O v = fun x => transfer F.O F.w x - l x := by
      have h := Interp.transfer_sub F.O F.w l
      rw [hL] at h
      exact h
    rw [e, ← hLv]
    rfl
  rw [hval]
  obtain ⟨-, -, hT, -⟩ := F.cut v v z
  refine hT.trans ?_
  have hs := sum_cellE_shift_le F.net F.hc₁ (F.one_le_h z) (F.H_le z) F.w F.a F.dz F.dz_nonneg
    (fun y => (F.parts_le_dz y).1) (fun y i e => ((F.parts_le_dz y).2.2 i e).1)
  have h1 : ((2 * ρ + 1) ^ d : ℕ) * (2 + 2 * (d : ℝ) ^ 3 * ρ ^ 2 * F.c₁) * F.h z ^ F.c₁ ≤
      shift d C ρ * F.h z ^ C := by
    unfold shift
    have := F.hc₁C
    have := zero_le_one.trans F.hc₁
    refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      (Real.rpow_le_rpow_of_exponent_le (F.one_le_h z) F.hc₁C)
      (Real.rpow_nonneg (F.hC_pos z).le _) (by positivity)
    exact add_le_add_right (mul_le_mul_of_nonneg_left F.hc₁C (by positivity)) 2
  have h2 : ∑ z' ∈ latticeBox ρ z, cellE F.A z' v ≤
      shift d C ρ * F.h z ^ C * ∑ z' ∈ latticeBox ρ z, F.dz z' :=
    hs.trans (mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg fun _ _ => F.dz_nonneg _))
  have h3 : 0 ≤ C * F.h z ^ C := mul_nonneg hC0 (Real.rpow_nonneg (F.hC_pos z).le _)
  refine (mul_le_mul_of_nonneg_left h2 (mul_nonneg h3 (Real.sqrt_nonneg _))).trans_eq ?_
  rw [gamD, two_mul, Real.rpow_add (F.hC_pos z)]
  ring

/-- The costs after the cut against those before it, at one cell. -/
theorem excess_cost_le (hd : 1 ≤ d) (z : Fin d → ℤ) : F.dz' z - 2 * F.dz z ≤
    2 * F.beta F.psi z + F.M.indicator
      (fun z => (2 * C * shift d C ρ + 2 * C + 1) * F.h z ^ (2 * C) * F.gamD z) z := by
  have hC0 : 0 ≤ C := zero_le_one.trans F.one_le_C
  have hμ := F.inv_t_nonneg
  have ew : F.w' = fun x => transfer F.O F.w x - F.psi x := by
    funext x; simp only [psi]; ring
  have ev : cellVolt F.w' z = cellVolt (transfer F.O F.w) z - cellVolt F.psi z := by
    rw [ew]; rfl
  have hD : 0 ≤ (Observation.flux F.a F.c).dataCost F.U F.t z :=
    Change.dataCost_nonneg (zero_le_one.trans F.one_le_U) F.t_pos.le _ z
  have hDle : (Observation.flux F.a F.c).dataCost F.U F.t z ≤ F.dz z :=
    (Change.parts_le_cost (κ₀ := F.κ₁) F.isNet F.m_nonneg (zero_le_one.trans F.one_le_U)
      F.t_pos.le (Observation.flux F.a F.c) z).2.2
  have ed : F.dz' z = energy (F.A' z) (cellVolt F.w' z - cellFlatVolt (F.a z)) +
      F.t⁻¹ * faceSum z (fun x => F.m' x * F.w' x ^ 2) +
      (Observation.flux F.a F.c).dataCost F.U F.t z := rfl
  have h1 : F.t⁻¹ * faceSum z (fun x => F.m' x * F.psi x ^ 2) + cellE F.A' z F.psi =
      F.beta F.psi z := by rw [beta, add_comm]
  -- the energy of the difference of two increments
  have split : ∀ (M : CellMap d n), IsNetwork M → ∀ x y : Terminal d n → ℝ,
      energy M (x - y) ≤ 2 * energy M x + 2 * energy M y := fun M hM x y => by
    have h := Change.energy_add_le hM x (-y)
    have h2 : energy M (-y) = energy M y := by
      simp only [energy, pairing_eq_dotProduct, mulVec_neg, neg_dotProduct_neg]
    rwa [h2, ← sub_eq_add_neg] at h
  have b1 : energy (F.A' z) (cellVolt F.w' z - cellFlatVolt (F.a z)) ≤
      2 * energy (F.A' z) (cellVolt (transfer F.O F.w) z - cellFlatVolt (F.a z)) +
        2 * cellE F.A' z F.psi := by
    rw [ev, sub_right_comm]
    exact split _ (F.isNet' z) _ _
  have b2 : F.t⁻¹ * faceSum z (fun x => F.m' x * F.w' x ^ 2) ≤
      2 * (F.t⁻¹ * faceSum z fun x => F.m' x * transfer F.O F.w x ^ 2) +
        2 * (F.t⁻¹ * faceSum z fun x => F.m' x * F.psi x ^ 2) := by
    have h := mul_le_mul_of_nonneg_left
      (faceSum_sub_sq_le F.m'_nonneg (transfer F.O F.w) F.psi z) hμ
    rw [mul_add, mul_left_comm, mul_left_comm F.t⁻¹ 2] at h
    refine le_trans (le_of_eq ?_) h
    rw [ew]
  by_cases hz : z ∈ F.M
  · rw [Set.indicator_of_mem hz]
    obtain ⟨-, -, -, -, hTm, -⟩ := F.cut F.w F.psi z
    have hh : 0 ≤ F.h z ^ C := Real.rpow_nonneg (F.hC_pos z).le _
    have hK : 0 ≤ C * F.h z ^ C := mul_nonneg hC0 hh
    have a1 := F.energy_transfer_sub_le hd z
    have a2 : F.t⁻¹ * faceSum z (fun x => F.m' x * transfer F.O F.w x ^ 2) ≤
        C * F.h z ^ C * F.gamD z := by
      refine (mul_le_mul_of_nonneg_left hTm hμ).trans ?_
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (F.sum_dz_le_gamD z)) hK
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun z' _ => (F.parts_le_dz z').2.1
    have a3 : C * F.h z ^ C * F.gamD z ≤ C * F.h z ^ (2 * C) * F.gamD z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (F.one_le_h z) (by linarith)) hC0) (F.gamD_nonneg z)
    have a4 : F.gamD z ≤ F.h z ^ (2 * C) * F.gamD z :=
      le_mul_of_one_le_left (F.gamD_nonneg z) (Real.one_le_rpow (F.one_le_h z) (by linarith))
    have a5 : F.dz z ≤ F.gamD z := (F.dz_le_sum z).trans (F.sum_dz_le_gamD z)
    have e6 : (2 * C * shift d C ρ + 2 * C + 1) * F.h z ^ (2 * C) * F.gamD z =
        2 * (C * shift d C ρ * F.h z ^ (2 * C) * F.gamD z) +
          2 * (C * F.h z ^ (2 * C) * F.gamD z) + F.h z ^ (2 * C) * F.gamD z := by ring
    have d0 := F.dz_nonneg z
    rw [ed, e6]
    linarith
  · rw [Set.indicator_of_notMem hz, add_zero]
    obtain ⟨hO, hO1, hA⟩ := F.off_M z hz
    have eT : cellVolt (transfer F.O F.w) z = cellVolt F.w z := cellVolt_transfer_far hO1 F.w
    have eTm : faceSum z (fun x => F.m' x * transfer F.O F.w x ^ 2) =
        faceSum z fun x => F.m x * F.w x ^ 2 :=
      Finset.sum_congr rfl fun q _ => by
        dsimp only
        rw [F.m_eq z hO q, F.transfer_face hz]
    have p1 := (F.parts_le_dz z).1
    have eA : energy (F.A' z) (cellVolt F.w z - cellFlatVolt (F.a z)) =
        energy (F.A z) (cellVolt F.w z - cellFlatVolt (F.a z)) := by rw [hA]
    have e0 : F.dz z = energy (F.A z) (cellVolt F.w z - cellFlatVolt (F.a z)) +
        F.t⁻¹ * faceSum z (fun x => F.m x * F.w x ^ 2) +
        (Observation.flux F.a F.c).dataCost F.U F.t z := rfl
    rw [eT, eA] at b1
    rw [eTm] at b2
    rw [ed]
    linarith

/-- The energy of `ψ` is bounded by the costs near the gaps. -/
theorem ofReal_tsum_beta_psi_le {K : ℝ} (h3 : F.AdjointBound K) :
    ENNReal.ofReal (∑' z, F.beta F.psi z) ≤ ((2 * ρ + 1) ^ d : ℕ) *
      ∑' z, ENNReal.ofReal (F.M.indicator (fun z => (K * F.h z ^ K) ^ 2 * F.gamD z) z) := by
  obtain ⟨T, sb, sT, e, hT⟩ := h3
  exact le_of_overlap ρ sT e (fun z => F.beta_nonneg _ z) sb le_rfl
    (fun z => Set.indicator_nonneg (fun z _ => mul_nonneg (sq_nonneg _) (F.gamD_nonneg z)) z) hT

/-- The sum over `M` with the power `p` of the weights. -/
noncomputable def costSum (p : ℝ) : ℝ≥0∞ :=
  ∑' z, F.M.indicator (fun z => ENNReal.ofReal (F.h z ^ p * F.gamD z)) z

theorem tsum_indicator_le {K p : ℝ} (hK : 0 ≤ K) (G : (Fin d → ℤ) → ℝ)
    (hG : ∀ z, G z ≤ K * (F.h z ^ p * F.gamD z)) :
    ∑' z, ENNReal.ofReal (F.M.indicator G z) ≤ ENNReal.ofReal K * F.costSum p := by
  rw [costSum, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun z => ?_
  by_cases hz : z ∈ F.M
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, ← ENNReal.ofReal_mul hK]
    exact ENNReal.ofReal_le_ofReal (hG z)
  · rw [Set.indicator_of_notMem hz, ENNReal.ofReal_zero]
    exact zero_le

theorem ofReal_tsum_beta_psi_le' {K p : ℝ} (h3 : F.AdjointBound K) (hp : 2 * K ≤ p) :
    ENNReal.ofReal (∑' z, F.beta F.psi z) ≤
      ENNReal.ofReal (((2 * ρ + 1) ^ d : ℕ) * K ^ 2) * F.costSum p := by
  refine (F.ofReal_tsum_beta_psi_le h3).trans ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_assoc]
  refine mul_le_mul_right (F.tsum_indicator_le (sq_nonneg K) _ fun z => ?_) _
  have h1 : (F.h z ^ K) ^ 2 ≤ F.h z ^ p := by
    rw [← Real.rpow_mul_natCast (F.hC_pos z).le]
    exact Real.rpow_le_rpow_of_exponent_le (F.one_le_h z) (by push_cast; linarith)
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (F.gamD_nonneg z)) (sq_nonneg K)

/-- The sum of the excesses of the costs after the cut. -/
theorem tsum_excess_cost_le (hd : 1 ≤ d) {K p : ℝ} (h3 : F.AdjointBound K) (hp : 2 * K ≤ p)
    (hp' : 2 * C ≤ p) :
    ∑' z, ENNReal.ofReal (F.dz' z - 2 * F.dz z) ≤
      ENNReal.ofReal (2 * (((2 * ρ + 1) ^ d : ℕ) * K ^ 2) +
        (2 * C * shift d C ρ + 2 * C + 1)) * F.costSum p := by
  have hC0 : 0 ≤ C := zero_le_one.trans F.one_le_C
  have hK2 : 0 ≤ 2 * C * shift d C ρ + 2 * C + 1 := by
    have := F.shift_nonneg
    positivity
  have h1 : ∀ z, ENNReal.ofReal (F.dz' z - 2 * F.dz z) ≤
      2 * ENNReal.ofReal (F.beta F.psi z) + ENNReal.ofReal (F.M.indicator
        (fun z => (2 * C * shift d C ρ + 2 * C + 1) * F.h z ^ (2 * C) * F.gamD z) z) := fun z => by
    refine (ENNReal.ofReal_le_ofReal (F.excess_cost_le hd z)).trans
      (ENNReal.ofReal_add_le.trans_eq ?_)
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  have sb : Summable (F.beta F.psi) := by obtain ⟨_, sb, _⟩ := h3; exact sb
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left,
    ← ENNReal.ofReal_tsum_of_nonneg (fun z => F.beta_nonneg _ z) sb]
  refine (add_le_add (mul_le_mul_right (F.ofReal_tsum_beta_psi_le' h3 hp) _)
    (F.tsum_indicator_le (p := p) hK2 _ fun z => ?_)).trans_eq ?_
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (F.one_le_h z) hp') (F.gamD_nonneg z)) hK2
  · rw [ENNReal.ofReal_add (mul_nonneg zero_le_two (by positivity)) hK2,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    ring

end Frame

end HDHC.ExtG
