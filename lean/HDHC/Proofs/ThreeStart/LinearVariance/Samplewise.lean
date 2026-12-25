module

public import HDHC.Proofs.Walk.Contraction
public import HDHC.Proofs.Walk.UnitPriceBounds
public import HDHC.Statements.Walk.CorrectionPrice
public import HDHC.Defs.Cube.Sanity

/-!
# Variance of a linear observation: the estimates for one sample

Target `LinearVariance.Stmt`. The costs (6.2) of a flux observation are bounded by the weights and
the data, and the adjoint solution decays away from the data by the contraction (7.9).
-/

public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC.LinearVarianceT1

variable {d n : ℕ}

/-- `Σ_{z ∈ F} C H_z^C (|a_z|² + |c_z|²)`. -/
@[expose] noncomputable def weightSum (F : Finset (Fin d → ℤ)) (H : (Fin d → ℤ) → ℝ) (C D : ℝ)
    (a c : (Fin d → ℤ) → Vec d) : ℝ :=
  ∑ z ∈ F, C * H z ^ D * (vecNormSq (a z) + vecNormSq (c z))

theorem vecNormSq_nonneg' (v : Vec d) : 0 ≤ vecNormSq v := by
  simp only [vecNormSq, vecDot]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

theorem hasLipBound_cellFlatVolt (a : Vec d) :
    HasLipBound (cellFlatVolt a : Terminal d n → ℝ) (√(vecNormSq a)) := by
  intro x y
  have h : (cellFlatVolt a x - cellFlatVolt a y : ℝ) = ∑ i, a i * (x.point - y.point) i := by
    simp only [cellFlatVolt, vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [h, eucDist, vecNormSq, vecNormSq, vecDot, vecDot,
    ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)]
  refine Real.abs_le_sqrt ?_
  simp only [← sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem currentNormSq_flatCurrent_le (q : Vec d) :
    currentNormSq (flatCurrent q : Terminal d n → ℝ) ≤ 2 * d * vecNormSq q := by
  have hω := contactArea_pos d n
  have h : ∀ x : Terminal d n, ‖flatCurrent q x‖ ^ 2 / contactArea d n ≤
      contactArea d n * vecNormSq q := by
    intro x
    have h1 : vecDot q x.normal = q x.dir * x.sign := by
      simp [vecDot, Terminal.normal, Pi.single_apply]
    have h2 : x.sign ^ 2 = 1 := by
      unfold Terminal.sign; split_ifs <;> norm_num
    have h3 : q x.dir * q x.dir ≤ vecNormSq q :=
      Finset.single_le_sum (f := fun i => q i * q i) (fun _ _ => mul_self_nonneg _)
        (Finset.mem_univ x.dir)
    rw [Real.norm_eq_abs, sq_abs, flatCurrent, h1, div_le_iff₀ hω]
    calc (contactArea d n * (q x.dir * x.sign)) ^ 2
        = contactArea d n ^ 2 * (q x.dir * q x.dir) * x.sign ^ 2 := by ring
      _ = contactArea d n ^ 2 * (q x.dir * q x.dir) := by rw [h2, mul_one]
      _ ≤ contactArea d n ^ 2 * vecNormSq q := by gcongr
      _ = contactArea d n * vecNormSq q * contactArea d n := by ring
  refine (Finset.sum_le_sum fun x _ => h x).trans_eq ?_
  rw [← Finset.sum_mul, sum_contactArea]

theorem unitPrice_flat_le (hd : 1 ≤ d) (c₁ : ℝ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (n : ℕ) (U H : ℝ), 1 ≤ U → 1 ≤ H → ∀ A : CellMap d n, IsRegularCellMap U c₁ H A →
      ∀ a c : Vec d, unitPrice U A (cellFlatVolt a) (flatCurrent c) ≤
        C * H ^ C * (vecNormSq a + vecNormSq c) := by
  obtain ⟨c, hc, h⟩ := UnitPriceBounds.proof d c₁ hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdc : c ≤ 2 * d * c := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 * d by linarith) (zero_le_one.trans hc)
    linarith
  refine ⟨2 * d * c, hc.trans hdc, fun n U H hU hH A hA a c' => ?_⟩
  have hH0 : (0 : ℝ) ≤ H := zero_le_one.trans hH
  refine ((h n U H hU hH A hA).2.2.2 _ _ _ (Real.sqrt_nonneg _) (hasLipBound_cellFlatVolt a)
    (isZeroTotal_flatCurrent c')).trans ?_
  rw [Real.sq_sqrt (vecNormSq_nonneg' a)]
  have h1 : vecNormSq a + currentNormSq (flatCurrent c' : Terminal d n → ℝ) ≤
      2 * d * (vecNormSq a + vecNormSq c') := by
    have h2 := currentNormSq_flatCurrent_le (n := n) c'
    have h3 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 * d by linarith)
      (vecNormSq_nonneg' a)
    linarith
  have hpow : H ^ c ≤ H ^ (2 * d * c) := Real.rpow_le_rpow_of_exponent_le hH hdc
  have hc0 : (0 : ℝ) ≤ c := zero_le_one.trans hc
  refine (mul_le_mul_of_nonneg_left h1 (mul_nonneg hc0 (Real.rpow_nonneg hH0 _))).trans ?_
  have h4 : (0 : ℝ) ≤ vecNormSq a + vecNormSq c' :=
    add_nonneg (vecNormSq_nonneg' a) (vecNormSq_nonneg' c')
  calc c * H ^ c * (2 * d * (vecNormSq a + vecNormSq c'))
      = 2 * d * c * H ^ c * (vecNormSq a + vecNormSq c') := by ring
    _ ≤ 2 * d * c * H ^ (2 * d * c) * (vecNormSq a + vecNormSq c') := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow ?_) h4
        positivity

/-! ## The sum of the costs -/

/-- (6.3) with `y = 0`, `j = 0`: the energies of `w - l_C` and the norm of `w`. -/
theorem energy_cost_le (hCP : CorrectionPrice.Stmt) (hd : 1 ≤ d) (c₁ : ℝ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (n k : ℕ) (U κ₀ c₂ t : ℝ) (A : (Fin d → ℤ) → CellMap d n) (H : (Fin d → ℤ) → ℝ)
      (m : Contact d n → ℝ), 1 ≤ t → IsNetworkField U c₁ κ₀ A H → IsSpeedMass c₂ k A H m →
      ∀ (F : Finset (Fin d → ℤ)) (a c : (Fin d → ℤ) → Vec d), (∀ z ∉ F, a z = 0 ∧ c z = 0) →
        ∑' z, ENNReal.ofReal (energy (A z) (cellVolt
            ((Observation.flux a c).adjoint κ₀ U t A m) z - cellFlatVolt (a z))) +
          ENNReal.ofReal t⁻¹ * massNormSq m ((Observation.flux a c).adjoint κ₀ U t A m) ≤
        ENNReal.ofReal (weightSum F H C C a c) := by
  obtain ⟨C, hC, h⟩ := unitPrice_flat_le hd c₁
  refine ⟨6 * C, by linarith, ?_⟩
  intro n k U κ₀ c₂ t A H m ht hA hm F a c hsupp
  have hzero : ∀ z ∉ F, (cellFlatVolt (a z) : Terminal d n → ℝ) = 0 ∧
      (flatCurrent (c z) : Terminal d n → ℝ) = 0 := by
    intro z hz
    constructor <;> funext x <;> simp [cellFlatVolt, flatCurrent, vecDot, (hsupp z hz).1,
      (hsupp z hz).2]
  have hfin₁ : (fun z => (cellFlatVolt (a z) : Terminal d n → ℝ)).support.Finite :=
    F.finite_toSet.subset fun z hz => by_contra fun h' => hz (hzero z h').1
  have hfin₂ : (fun z => (flatCurrent (c z) : Terminal d n → ℝ)).support.Finite :=
    F.finite_toSet.subset fun z hz => by_contra fun h' => hz (hzero z h').2
  have h1 := hCP d n k U κ₀ c₁ c₂ t A H m hd ht hA hm (fun z => cellFlatVolt (a z))
    (fun z => flatCurrent (c z)) 0 hfin₁ hfin₂ (by simp) (fun z => isZeroTotal_flatCurrent _)
    ⟨fun z => by simp [IsZeroTotal], fun x => by simp [glueSum]⟩ 0 (by simp)
  have h2 : (Observation.flux a c).adjoint κ₀ U t A m = fun x => t *
      (fieldWalk κ₀ (fun z => (A z)ᵀ) m t).resolvent (fun y => glueSum
        (fun z => (A z)ᵀ *ᵥ cellFlatVolt (a z) + (√U)⁻¹ • flatCurrent (c z)) y / m y) x := rfl
  rw [h2]
  refine h1.trans ?_
  have h3 : massNormSq m (0 : Contact d n → ℝ) = 0 := by simp [massNormSq]
  have h4 : ∀ z, unitPrice U (A z) (cellFlatVolt (a z) + cellVolt (0 : Contact d n → ℝ) z)
      (flatCurrent (c z) + (0 : (Fin d → ℤ) → Terminal d n → ℝ) z) =
      unitPrice U (A z) (cellFlatVolt (a z)) (flatCurrent (c z)) := by
    intro z
    rw [Pi.zero_apply, add_zero]
    congr 1
    funext x
    simp [cellVolt]
  have h5 : ∀ z, unitPrice U (A z) (cellFlatVolt (a z)) (flatCurrent (c z)) ≤
      C * H z ^ C * (vecNormSq (a z) + vecNormSq (c z)) := fun z =>
    h n U (H z) hA.one_le_U (hA.one_le_H z) (A z) (hA.regular z) (a z) (c z)
  have h0 : ∀ z, 0 ≤ C * H z ^ C * (vecNormSq (a z) + vecNormSq (c z)) := fun z =>
    mul_nonneg (mul_nonneg (zero_le_one.trans hC)
      (Real.rpow_nonneg (zero_le_one.trans (hA.one_le_H z)) _))
      (add_nonneg (vecNormSq_nonneg' _) (vecNormSq_nonneg' _))
  rw [h3, mul_zero, add_zero, tsum_congr fun z => by rw [h4 z]]
  have h6 : ∑' z, ENNReal.ofReal (unitPrice U (A z) (cellFlatVolt (a z)) (flatCurrent (c z))) ≤
      ENNReal.ofReal (∑ z ∈ F, C * H z ^ C * (vecNormSq (a z) + vecNormSq (c z))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun z _ => h0 z, tsum_eq_sum (s := F) fun z hz => ?_]
    · exact Finset.sum_le_sum fun z _ => ENNReal.ofReal_le_ofReal (h5 z)
    · refine ENNReal.ofReal_eq_zero.2 ((h5 z).trans_eq ?_)
      simp [(hsupp z hz).1, (hsupp z hz).2, vecNormSq, vecDot]
  refine (mul_le_mul_right h6 _).trans ?_
  rw [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  have hH := hA.one_le_H z
  have hpow : H z ^ C ≤ H z ^ (6 * C) := Real.rpow_le_rpow_of_exponent_le hH (by linarith)
  have h7 : (0 : ℝ) ≤ vecNormSq (a z) + vecNormSq (c z) :=
    add_nonneg (vecNormSq_nonneg' _) (vecNormSq_nonneg' _)
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow (mul_nonneg (by norm_num) (zero_le_one.trans hC))) h7

/-- The sum of the data parts of the costs. -/
theorem tsum_dataCost_le {U : ℝ} (hU : 1 ≤ U) (t : ℝ) (F : Finset (Fin d → ℤ))
    (a c : (Fin d → ℤ) → Vec d) (hsupp : ∀ z ∉ F, a z = 0 ∧ c z = 0) :
    ∑' z, ENNReal.ofReal ((Observation.flux a c).dataCost U t z) ≤
      ENNReal.ofReal (8 * d * ∑ z ∈ F, (vecNormSq (a z) + vecNormSq (c z))) := by
  set β : (Fin d → ℤ) → ℝ := fun z => vecNormSq (a z) + vecNormSq (c z) with hβ
  have hβ0 : ∀ z, 0 ≤ β z := fun z => add_nonneg (vecNormSq_nonneg' _) (vecNormSq_nonneg' _)
  set B : ℝ := ∑ z ∈ F, β z with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun z _ => hβ0 z
  have htot : ∑' z, ENNReal.ofReal (β z) = ENNReal.ofReal B := by
    rw [hB, ENNReal.ofReal_sum_of_nonneg fun z _ => hβ0 z]
    refine tsum_eq_sum fun z hz => ?_
    simp [hβ, (hsupp z hz).1, (hsupp z hz).2, vecNormSq, vecDot]
  have hsub : ∀ u v : Vec d, vecNormSq (u - v) ≤ 2 * (vecNormSq u + vecNormSq v) := by
    intro u v
    simp only [vecNormSq, vecDot, Pi.sub_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (u i + v i)]
  have hUi : U⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hU
  have hterm : ∀ z z' : Fin d → ℤ, vecNormSq (a z - a z') + U⁻¹ * vecNormSq (c z - c z') ≤
      2 * β z + 2 * β z' := by
    intro z z'
    have h1 := mul_le_of_le_one_left (vecNormSq_nonneg' (c z - c z')) hUi
    have h2 := hsub (a z) (a z')
    have h3 := hsub (c z) (c z')
    simp only [hβ]
    linarith
  have hshift : ∀ v : Fin d → ℤ,
      ∑' z, ENNReal.ofReal (2 * β z + 2 * β (z + v)) ≤ ENNReal.ofReal (4 * B) := by
    intro v
    have h1 : ∑' z, ENNReal.ofReal (β (z + v)) = ENNReal.ofReal B := by
      rw [← htot]
      exact (Equiv.addRight v).tsum_eq fun z => ENNReal.ofReal (β z)
    have h2 : ∀ z, ENNReal.ofReal (2 * β z + 2 * β (z + v)) =
        2 * ENNReal.ofReal (β z) + 2 * ENNReal.ofReal (β (z + v)) := by
      intro z
      rw [ENNReal.ofReal_add (mul_nonneg zero_le_two (hβ0 _)) (mul_nonneg zero_le_two (hβ0 _)),
        ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    rw [tsum_congr h2, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, htot, h1,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ← add_mul]
    norm_num
  have h0 : ∀ z z' : Fin d → ℤ, 0 ≤ vecNormSq (a z - a z') + U⁻¹ * vecNormSq (c z - c z') :=
    fun z z' => add_nonneg (vecNormSq_nonneg' _)
      (mul_nonneg (inv_nonneg.2 (zero_le_one.trans hU)) (vecNormSq_nonneg' _))
  have h1 : ∀ z, ENNReal.ofReal ((Observation.flux a c).dataCost U t z) =
      ∑ i : Fin d, ∑ e : Bool, ENNReal.ofReal
        (vecNormSq (a z - a (z + Pi.single i (if e then 1 else -1))) +
          U⁻¹ * vecNormSq (c z - c (z + Pi.single i (if e then 1 else -1)))) := by
    intro z
    simp only [Observation.dataCost]
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun e _ => h0 _ _]
    exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_sum_of_nonneg fun e _ => h0 _ _
  rw [tsum_congr h1, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  have h2 : ∀ i : Fin d, ∑' z, ∑ e : Bool, ENNReal.ofReal
      (vecNormSq (a z - a (z + Pi.single i (if e then 1 else -1))) +
        U⁻¹ * vecNormSq (c z - c (z + Pi.single i (if e then 1 else -1)))) ≤
      ENNReal.ofReal (8 * B) := by
    intro i
    rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable, Fintype.sum_bool,
      show (8 : ℝ) * B = 4 * B + 4 * B by ring,
      ENNReal.ofReal_add (mul_nonneg (by norm_num) hB0) (mul_nonneg (by norm_num) hB0)]
    exact add_le_add
      ((ENNReal.tsum_le_tsum fun z => ENNReal.ofReal_le_ofReal (hterm _ _)).trans (hshift _))
      ((ENNReal.tsum_le_tsum fun z => ENNReal.ofReal_le_ofReal (hterm _ _)).trans (hshift _))
  refine (Finset.sum_le_sum fun i _ => h2 i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  ring

theorem tsum_faceSum_mass {m w : Contact d n → ℝ} (hm : ∀ x, 0 ≤ m x) :
    ∑' z, ENNReal.ofReal (faceSum z fun x => m x * w x ^ 2) = massNormSq m w := by
  rw [massNormSq, ENNReal.tsum_prod']
  refine tsum_congr fun z => ?_
  rw [tsum_fintype, faceSum,
    ENNReal.ofReal_sum_of_nonneg fun s _ => mul_nonneg (hm _) (sq_nonneg _)]

/-- The sum of the costs (6.2) of a flux observation. -/
theorem tsum_cost_le (hCP : CorrectionPrice.Stmt) (hd : 1 ≤ d) (c₁ : ℝ) : ∃ C D : ℝ, 1 ≤ C ∧
    1 ≤ D ∧ ∀ (n k : ℕ) (U κ₀ c₂ t : ℝ) (A : (Fin d → ℤ) → CellMap d n) (H : (Fin d → ℤ) → ℝ)
      (m : Contact d n → ℝ), 1 ≤ t → IsNetworkField U c₁ κ₀ A H → IsSpeedMass c₂ k A H m →
      ∀ (F : Finset (Fin d → ℤ)) (a c : (Fin d → ℤ) → Vec d), (∀ z ∉ F, a z = 0 ∧ c z = 0) →
        ∑' z, ENNReal.ofReal ((Observation.flux a c).cost κ₀ U t A m z) ≤
          ENNReal.ofReal (weightSum F H C D a c) := by
  obtain ⟨C, hC, h⟩ := energy_cost_le hCP hd c₁
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine ⟨C + 8 * d, C, by linarith, hC, ?_⟩
  intro n k U κ₀ c₂ t A H m ht hA hm F a c hsupp
  have h1 := h n k U κ₀ c₂ t A H m ht hA hm F a c hsupp
  have h2 := tsum_dataCost_le hA.one_le_U t F a c hsupp
  set w := (Observation.flux a c).adjoint κ₀ U t A m with hw
  have ht0 : (0 : ℝ) ≤ t⁻¹ := inv_nonneg.2 (zero_le_one.trans ht)
  have hm0 : ∀ x, 0 ≤ m x := fun x => (contactArea_pos d n).le.trans (hm.area_le x)
  have h3 : ∀ z, ENNReal.ofReal ((Observation.flux a c).cost κ₀ U t A m z) ≤
      ENNReal.ofReal (energy (A z) (cellVolt w z - cellFlatVolt (a z))) +
        ENNReal.ofReal t⁻¹ * ENNReal.ofReal (faceSum z fun x => m x * w x ^ 2) +
        ENNReal.ofReal ((Observation.flux a c).dataCost U t z) := by
    intro z
    rw [← ENNReal.ofReal_mul ht0]
    refine ENNReal.ofReal_add_le.trans (add_le_add ?_ le_rfl)
    exact ENNReal.ofReal_add_le
  refine (ENNReal.tsum_le_tsum h3).trans ?_
  rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_left, tsum_faceSum_mass hm0]
  refine (add_le_add h1 h2).trans ?_
  have hH0 : ∀ z, (0 : ℝ) ≤ H z := fun z => zero_le_one.trans (hA.one_le_H z)
  have hβ0 : ∀ z, (0 : ℝ) ≤ vecNormSq (a z) + vecNormSq (c z) := fun z =>
    add_nonneg (vecNormSq_nonneg' _) (vecNormSq_nonneg' _)
  unfold weightSum
  rw [← ENNReal.ofReal_add
    (Finset.sum_nonneg fun z _ => mul_nonneg (mul_nonneg (zero_le_one.trans hC)
      (Real.rpow_nonneg (hH0 z) _)) (hβ0 z))
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ => hβ0 z))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  have h4 : 1 ≤ H z ^ C := Real.one_le_rpow (hA.one_le_H z) (zero_le_one.trans hC)
  have h5 : 8 * (d : ℝ) ≤ 8 * d * H z ^ C := le_mul_of_one_le_right (by positivity) h4
  have h6 := mul_le_mul_of_nonneg_right h5 (hβ0 z)
  nlinarith

/-! ## Decay away from the data -/

theorem glueSum_eq_zero_of {f : (Fin d → ℤ) → Terminal d n → ℝ} {x : Contact d n}
    (h : ∀ z a, glue z a = x → f z a = 0) : glueSum f x = 0 := by
  refine (tsum_congr fun z => Finset.sum_eq_zero fun a _ => ?_).trans tsum_zero
  split_ifs with hx
  exacts [h z a hx, rfl]

/-- The source of a flux observation lives on the terminals of the cells of the data. -/
theorem source_support (U : ℝ) (A : (Fin d → ℤ) → CellMap d n) (m : Contact d n → ℝ)
    (F : Finset (Fin d → ℤ)) (a c : (Fin d → ℤ) → Vec d) (hsupp : ∀ z ∉ F, a z = 0 ∧ c z = 0) :
    ((Observation.flux a c).source U A m).support.Finite := by
  refine (boxContacts (n := n) F).finite_toSet.subset fun x hx => by_contra fun h => hx ?_
  refine glueSum_eq_zero_of fun z b hz => ?_
  have hzF : z ∉ F := fun hzF => h (hz ▸ glue_mem_boxContacts hzF b)
  have h1 : (cellFlatVolt (a z) : Terminal d n → ℝ) = 0 := by
    funext y; simp [cellFlatVolt, vecDot, (hsupp z hzF).1]
  have h2 : (flatCurrent (c z) : Terminal d n → ℝ) = 0 := by
    funext y; simp [flatCurrent, vecDot, (hsupp z hzF).2]
  simp [h1, h2]

/-- The source vanishes at the terminals of a box if the data vanish one cell further. -/
theorem source_eq_zero (U : ℝ) (A : (Fin d → ℤ) → CellMap d n) (m : Contact d n → ℝ)
    (a c : (Fin d → ℤ) → Vec d) (z₀ : Fin d → ℤ) (r : ℕ)
    (hsupp : ∀ z ∈ latticeBox (r + 1) z₀, a z = 0 ∧ c z = 0) :
    ∀ x ∈ boxContacts (n := n) (latticeBox r z₀), (Observation.flux a c).source U A m x = 0 := by
  intro x hx
  obtain ⟨z₁, hz₁, hx'⟩ := Finset.mem_biUnion.1 hx
  obtain ⟨a₁, -, rfl⟩ := Finset.mem_image.1 hx'
  refine glueSum_eq_zero_of fun z b hz => ?_
  have hmem : z ∈ latticeBox (r + 1) z₀ := by
    rw [W3.mem_latticeBox]
    intro i
    have h1 := (W3.mem_latticeBox.1 hz₁) i
    have h2 := (W3.mem_latticeBox.1 (W3.glue_fst_mem z b)) i
    have h3 := (W3.mem_latticeBox.1 (W3.glue_fst_mem z₁ a₁)) i
    rw [hz] at h2
    have h4 : -1 ≤ z i - z₁ i ∧ z i - z₁ i ≤ 1 := by
      have e1 := (W3.glue_eq_iff z b _).1 hz
      have e2 := (W3.glue_eq_iff z₁ a₁ _).1 rfl
      set y := glue z₁ a₁
      have hn : W3.nextCell y i = y.1 i + if i = y.2.1 then 1 else 0 := by
        simp only [W3.nextCell, Pi.add_apply, Pi.single_apply]
      rcases e1 with ⟨e1, -⟩ | ⟨e1, -⟩ <;> rcases e2 with ⟨e2, -⟩ | ⟨e2, -⟩ <;>
      · rw [e1, e2]
        try simp only [hn]
        (try split_ifs) <;> omega
    push_cast
    omega
  have h1 : (cellFlatVolt (a z) : Terminal d n → ℝ) = 0 := by
    funext y; simp [cellFlatVolt, vecDot, (hsupp z hmem).1]
  have h2 : (flatCurrent (c z) : Terminal d n → ℝ) = 0 := by
    funext y; simp [flatCurrent, vecDot, (hsupp z hmem).2]
  simp [h1, h2]

/-- The energy of a box without data is at most the sum of the costs. -/
theorem boxEnergy_le_of_cost {A : (Fin d → ℤ) → CellMap d n} {m w : Contact d n → ℝ} {t Φ : ℝ}
    (hA : ∀ z, IsNetwork (A z)) (hm : ∀ x, 0 ≤ m x) (ht : 0 ≤ t) (hΦ : 0 ≤ Φ)
    (a : (Fin d → ℤ) → Vec d)
    (hcost : ∑' z, ENNReal.ofReal (energy (A z) (cellVolt w z - cellFlatVolt (a z))) +
      ENNReal.ofReal t⁻¹ * massNormSq m w ≤ ENNReal.ofReal Φ)
    (B : Finset (Fin d → ℤ)) (ha : ∀ z ∈ B, a z = 0) : boxEnergy A m t w B ≤ Φ := by
  have ht0 : (0 : ℝ) ≤ t⁻¹ := inv_nonneg.2 ht
  have hmw : ∀ x : Contact d n, 0 ≤ m x * w x ^ 2 := fun x => mul_nonneg (hm x) (sq_nonneg _)
  have hE : ∀ z, 0 ≤ cellE A z w := fun z => (hA z).energy_nonneg _
  have h1 : ∑ z ∈ B, ENNReal.ofReal (cellE A z w) ≤
      ∑' z, ENNReal.ofReal (energy (A z) (cellVolt w z - cellFlatVolt (a z))) := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun z hz => ?_)) (ENNReal.sum_le_tsum B)
    have : (cellFlatVolt (a z) : Terminal d n → ℝ) = 0 := by
      funext y; simp [cellFlatVolt, vecDot, ha z hz]
    rw [this, sub_zero, cellE]
  have h2 : ENNReal.ofReal (∑ x ∈ boxContacts B, m x * w x ^ 2) ≤ massNormSq m w := by
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ => hmw x]
    exact ENNReal.sum_le_tsum _
  rw [← ENNReal.ofReal_le_ofReal_iff hΦ, boxEnergy,
    ENNReal.ofReal_add (Finset.sum_nonneg fun z _ => hE z)
      (mul_nonneg ht0 (Finset.sum_nonneg fun x _ => hmw x)),
    ENNReal.ofReal_mul ht0, ENNReal.ofReal_sum_of_nonneg fun z _ => hE z]
  exact (add_le_add h1 (mul_le_mul_right h2 _)).trans hcost

/-- The mass of `w²` on `P_z` is at most the energy of the box of radius zero. -/
theorem faceSum_le_boxEnergy {A : (Fin d → ℤ) → CellMap d n} {m w : Contact d n → ℝ} {t : ℝ}
    (hA : ∀ z, IsNetwork (A z)) (hm : ∀ x, 0 ≤ m x) (ht : 0 ≤ t) (z : Fin d → ℤ) :
    faceSum z (fun x => t⁻¹ * (m x * w x ^ 2)) ≤ boxEnergy A m t w (latticeBox 0 z) := by
  have ht0 : (0 : ℝ) ≤ t⁻¹ := inv_nonneg.2 ht
  have hmw : ∀ x : Contact d n, 0 ≤ m x * w x ^ 2 := fun x => mul_nonneg (hm x) (sq_nonneg _)
  have hz : z ∈ latticeBox 0 z := by rw [W3.mem_latticeBox]; intro i; omega
  have h1 : faceSum z (fun x => m x * w x ^ 2) ≤
      ∑ x ∈ boxContacts (latticeBox 0 z), m x * w x ^ 2 := by
    classical
    have h2 : Finset.univ.image (fun s : FacePlace d n => ((z, s) : Contact d n)) ⊆
        boxContacts (latticeBox 0 z) := by
      intro x hx
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hx
      have : glue z ⟨s.1, true, s.2⟩ = ((z, s) : Contact d n) := by simp [glue]
      exact this ▸ glue_mem_boxContacts hz _
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg h2 fun x _ _ => hmw x)
    rw [Finset.sum_image fun a _ b _ h => (Prod.mk.inj h).2, faceSum]
  have h3 : faceSum z (fun x => t⁻¹ * (m x * w x ^ 2)) =
      t⁻¹ * faceSum z (fun x => m x * w x ^ 2) := by
    rw [faceSum, faceSum, Finset.mul_sum]
  rw [h3, boxEnergy]
  have h4 : 0 ≤ ∑ z' ∈ latticeBox 0 z, cellE A z' w :=
    Finset.sum_nonneg fun z' _ => (hA z').energy_nonneg _
  have := mul_le_mul_of_nonneg_left h1 ht0
  linarith

/-- `i` steps of the contraction (7.9). -/
theorem boxEnergy_iterate {C : ℝ} {n : ℕ} {U t D₀ h : ℝ} {A : (Fin d → ℤ) → CellMap d n}
    {m w : Contact d n → ℝ} {z : Fin d → ℤ} {s i : ℕ} (hq : 0 ≤ C * h ^ C / D₀)
    (step : ∀ r₀ r₁ : ℕ, (r₀ : ℝ) + D₀ * √t + 2 ≤ r₁ →
      (∀ z' ∈ latticeBox r₁ z, z' ∈ latticeBox (i * s) z) →
      boxEnergy A m t w (latticeBox r₀ z) ≤
        C * h ^ C / D₀ * boxEnergy A m t w (latticeBox r₁ z))
    (hs : D₀ * √t + 2 ≤ s) (_hU : U ≤ t) :
    boxEnergy A m t w (latticeBox 0 z) ≤
      (C * h ^ C / D₀) ^ i * boxEnergy A m t w (latticeBox (i * s) z) := by
  have key : ∀ k ≤ i, boxEnergy A m t w (latticeBox 0 z) ≤
      (C * h ^ C / D₀) ^ k * boxEnergy A m t w (latticeBox (k * s) z) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      refine (ih (by omega)).trans ?_
      rw [pow_succ, mul_assoc]
      refine mul_le_mul_of_nonneg_left (step _ _ ?_ fun z' hz' => ?_) (pow_nonneg hq _)
      · push_cast
        linarith
      · rw [W3.mem_latticeBox] at hz' ⊢
        have h1 : (k + 1) * s ≤ i * s := Nat.mul_le_mul_right s hk
        intro j
        have := hz' j
        omega
  exact key i le_rfl

end HDHC.LinearVarianceT1
