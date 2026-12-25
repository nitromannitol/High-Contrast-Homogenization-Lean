module

public import HDHC.Defs.ThreeStart.Basic
public import HDHC.Defs.Cube.Sanity
public import HDHC.Defs.SanityLinear
public import HDHC.Proofs.Network.PriceValues
public import HDHC.Statements.Walk.UnitPriceBounds

/-!
# One cell: the physical map and the flat pair

Helpers of `FluxResponse.Stmt` and `GoodCubes.Stmt`: the price of the physical map `√U 𝖠`, the price
of the flat pair of a load, and the sums of the flat voltage and current over the terminals of a
cell.
-/

public section

open Matrix

namespace HDHC.ThreeT2

variable {d n : ℕ}

/-! ## The terminals as two faces per place -/

/-- The terminal at the place `s` on the positive face. -/
@[expose] def posT (s : FacePlace d n) : Terminal d n := ⟨s.1, true, s.2⟩

/-- The terminal at the place `s` on the negative face. -/
@[expose] def negT (s : FacePlace d n) : Terminal d n := ⟨s.1, false, s.2⟩

/-- Places and signs. -/
def terminalEquiv : FacePlace d n × Bool ≃ Terminal d n where
  toFun p := ⟨p.1.1, p.2, p.1.2⟩
  invFun a := (⟨a.dir, a.idx⟩, a.positive)
  left_inv _ := rfl
  right_inv _ := rfl

theorem sum_terminal_eq {M : Type*} [AddCommMonoid M] (g : Terminal d n → M) :
    ∑ a, g a = ∑ s : FacePlace d n, (g (posT s) + g (negT s)) := by
  rw [← (terminalEquiv (d := d) (n := n)).sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun s _ => by rw [Fintype.sum_bool]; rfl

theorem sum_area_face (i : Fin d) :
    ∑ _t : {j : Fin d // j ≠ i} → Fin (3 ^ n), contactArea d n = 1 := by
  have h : Fintype.card {j : Fin d // j ≠ i} = d - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, h, Fintype.card_fin, nsmul_eq_mul,
    contactArea, mesh, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow,
    mul_inv_cancel₀ (by positivity), one_pow]

theorem sum_area_faces (g : Fin d → ℝ) :
    ∑ s : FacePlace d n, contactArea d n * g s.1 = ∑ i, g i := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ∑ _t : {j : Fin d // j ≠ i} → Fin (3 ^ n), contactArea d n * g i = g i
  rw [← Finset.sum_mul, sum_area_face, one_mul]

/-! ## Flat voltages and currents -/

theorem flatCurrent_posT (q : Vec d) (s : FacePlace d n) :
    flatCurrent q (posT s) = contactArea d n * q s.1 := by
  simp [flatCurrent, vecDot, Terminal.normal, Terminal.sign, posT, Pi.single_apply]

theorem flatCurrent_negT (q : Vec d) (s : FacePlace d n) :
    flatCurrent q (negT s) = -(contactArea d n * q s.1) := by
  simp [flatCurrent, vecDot, Terminal.normal, Terminal.sign, negT, Pi.single_apply]

theorem point_posT_sub_negT (s : FacePlace d n) (j : Fin d) :
    (posT s).point j - (negT s).point j = if j = s.1 then 1 else 0 := by
  by_cases h : j = s.1
  · simp [Terminal.point, posT, negT, h, Terminal.sign]
    norm_num
  · simp [Terminal.point, posT, negT, h]

theorem sum_mul_flatCurrent (V : Terminal d n → ℝ) (q : Vec d) :
    ∑ a, V a * flatCurrent q a = vecDot q (cellSlope V) := by
  simp only [flatCurrent, vecDot, cellSlope, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring

theorem cellMoment_flatCurrent (q : Vec d) :
    cellMoment (flatCurrent (n := n) q) = q := by
  funext j
  have h : ∀ s : FacePlace d n,
      (posT s).point j * flatCurrent q (posT s) + (negT s).point j * flatCurrent q (negT s) =
        contactArea d n * (if j = s.1 then q s.1 else 0) := fun s => by
    rw [flatCurrent_posT, flatCurrent_negT]
    have := point_posT_sub_negT s j
    split_ifs at this ⊢ <;> linear_combination (contactArea d n * q s.1) * this
  rw [cellMoment, sum_terminal_eq, Finset.sum_congr rfl fun s _ => h s,
    sum_area_faces (fun i => if j = i then q i else 0)]
  simp

theorem currentNormSq_flatCurrent (q : Vec d) :
    currentNormSq (flatCurrent (n := n) q) = 2 * vecNormSq q := by
  have hω : contactArea d n ≠ 0 := (contactArea_pos d n).ne'
  have h : ∀ s : FacePlace d n,
      ‖flatCurrent q (posT s)‖ ^ 2 / contactArea d n +
        ‖flatCurrent q (negT s)‖ ^ 2 / contactArea d n =
        contactArea d n * (2 * (q s.1 * q s.1)) := fun s => by
    rw [flatCurrent_posT, flatCurrent_negT, norm_neg, Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  rw [currentNormSq, sum_terminal_eq, Finset.sum_congr rfl fun s _ => h s,
    sum_area_faces (fun i => 2 * (q i * q i)), vecNormSq, vecDot, Finset.mul_sum]

theorem hasLipBound_cellFlatVolt (p : Vec d) :
    HasLipBound (cellFlatVolt (n := n) p) (√(vecNormSq p)) := fun x y => by
  have h : cellFlatVolt p x - cellFlatVolt p y = ∑ i, p i * (x.point - y.point) i := by
    simp only [cellFlatVolt, vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have hp : 0 ≤ vecNormSq p := vecNormSq_nonneg p
  rw [h, eucDist, ← Real.sqrt_mul hp]
  refine Real.abs_le_sqrt ?_
  simpa only [vecNormSq, vecDot, pow_two] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p (x.point - y.point)

/-! ## The physical map -/

theorem isNetwork_physMap {U : ℝ} {A : CellMap d n} (h : IsNetwork A) :
    IsNetwork (physMap U A) :=
  h.smul (Real.sqrt_nonneg U)

theorem energy_physMap (U : ℝ) (A : CellMap d n) (v : Terminal d n → ℝ) :
    energy (physMap U A) v = √U * energy A v :=
  energy_smul (√U) A v

theorem isIrreducible_physMap {U : ℝ} (hU : 0 < U) {A : CellMap d n} (h : IsIrreducible A) :
    IsIrreducible (physMap U A) := fun f hf => by
  rw [energy_physMap] at hf
  exact h f ((mul_eq_zero.1 hf).resolve_left (Real.sqrt_pos.2 hU).ne')

theorem price_physMap {U : ℝ} (hU : 0 < U) (A : CellMap d n) (v h : Terminal d n → ℝ) :
    price (physMap U A) v h = √U * unitPrice U A v h := by
  have hs : √U ≠ 0 := (Real.sqrt_pos.2 hU).ne'
  have h' : h = √U • ((√U)⁻¹ • h) := (smul_inv_smul₀ hs h).symm
  conv_lhs => rw [h']
  exact PriceN2.price_smul A v ((√U)⁻¹ • h) (Real.sqrt_nonneg U)

/-- The unit price of the flat pair of the load `(p, q)` in the cell `C_z`. -/
theorem unitPrice_flat_le (hub : UnitPriceBounds.Stmt) (hd : 1 ≤ d) (c₁ : ℝ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ (n : ℕ) (U H : ℝ), 1 ≤ U → 1 ≤ H → ∀ A : CellMap d n,
      IsRegularCellMap U c₁ H A → ∀ (p q : Vec d) (z : Fin d → ℤ),
        unitPrice U A (flatVolt p z) (flatCurrent q) ≤
          c * H ^ c * (vecNormSq p + 2 * vecNormSq q) := by
  obtain ⟨c, hc, h⟩ := hub d c₁ hd
  refine ⟨c, hc, fun n U H hU hH A hA p q z => ?_⟩
  have h4 := (h n U H hU hH A hA).2.2.2 (cellFlatVolt p) (flatCurrent q) (√(vecNormSq p))
    (Real.sqrt_nonneg _) (hasLipBound_cellFlatVolt p) (isZeroTotal_flatCurrent q)
  rw [Real.sq_sqrt (vecNormSq_nonneg p), currentNormSq_flatCurrent] at h4
  have hv : flatVolt (n := n) p z = fun x => cellFlatVolt p x + vecDot p (intVec z) := by
    funext x
    rw [flatVolt_eq, add_comm]
  unfold unitPrice at h4 ⊢
  rw [hv, PriceN2.price_add_const hA.isNetwork]
  exact h4

end HDHC.ThreeT2
