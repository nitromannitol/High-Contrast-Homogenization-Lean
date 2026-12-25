module

public import HDHC.Statements.ThreeStart.SeparateMoments
public import HDHC.Statements.ThreeStart.StartSolutions
public import HDHC.Statements.ThreeStart.StrictGain
public import HDHC.Proofs.ThreeStart.SeparateMoments.Core
public import HDHC.Proofs.Walk.Closing
public import HDHC.Proofs.Walk.LossMoments
public import HDHC.Proofs.Walk.UnitPriceBounds

/-!
# Separating gradient and current, d = 3

Target `SeparateMoments.Stmt`.

The flux minus the effective response of the average is small by `StrictGain`. The part of the
averaged slope that is a lattice gradient is orthogonal to the corrected moments of the currents,
which have no divergence; the other parts are small because the weights are regular. So the
averaged slope and the averaged current are small. A power of the weights near `C_0` is inserted by
`LossMoments`, with the moment of order above one of the cell energy from `StartVoltage`.

It uses `StrictGain`, `StartVoltage` and `StartSolutions` as hypotheses.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

namespace T4

/-- A constant is at most a power of `B ≥ 2`. -/
private theorem le_rpow_ceil {B : ℝ} (hB : 2 ≤ B) (N : ℝ) : N ≤ B ^ (⌈N⌉₊ : ℝ) := by
  rw [Real.rpow_natCast]
  refine (Nat.le_ceil N).trans ?_
  have h : (⌈N⌉₊ : ℝ) ≤ 2 ^ ⌈N⌉₊ := by exact_mod_cast Nat.lt_two_pow_self.le
  exact h.trans (pow_le_pow_left₀ zero_le_two hB _)

/-- The bounds of the mean matrices that are used, from the comparison (6.22). -/
private theorem meanMatrix_bounds {d : ℕ} {T Km : Mat d} {K U a c : ℝ} (hK : 1 ≤ K)
    (hU : 1 ≤ U) (hT : T.PosDef) (ha : 0 ≤ a) (hca : c ≤ a)
    (h : ∀ v : Vec d, (2 * K) ^ (-c) * vecNormSq v ≤ √U * v ⬝ᵥ T *ᵥ v ∧
      √U * v ⬝ᵥ T *ᵥ v ≤ (2 * K) ^ c * U * vecNormSq v ∧
      vecNormSq (Km *ᵥ v) ≤ (2 * K) ^ c * (√U * v ⬝ᵥ T *ᵥ v)) :
    ∃ lam : ℝ, 0 < lam ∧ (∀ v, lam * vecNormSq v ≤ v ⬝ᵥ T *ᵥ v) ∧
      (∀ v, vecNormSq ((T + Km) *ᵥ v) ≤ (2 * K * U) ^ (2 * a + 3) * vecNormSq v) ∧
      1 ≤ (2 * K * U) ^ (2 * a + 3) * lam ^ 2 := by
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := zero_lt_one.trans_le h2K
  have hU0 : 0 < U := zero_lt_one.trans_le hU
  have hsU : 0 < √U := Real.sqrt_pos.2 hU0
  have hsU2 : √U * √U = U := Real.mul_self_sqrt hU0.le
  have hn : ∀ v : Vec d, 0 ≤ vecNormSq v := fun v => by
    unfold vecNormSq vecDot
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  set P : ℝ := (2 * K) ^ a with hP
  have hP0 : 0 < P := Real.rpow_pos_of_pos h2K0 _
  have hcP : (2 * K) ^ c ≤ P := Real.rpow_le_rpow_of_exponent_le h2K hca
  have hmP : P⁻¹ ≤ (2 * K) ^ (-c) := by
    rw [hP, ← Real.rpow_neg h2K0.le]
    exact Real.rpow_le_rpow_of_exponent_le h2K (neg_le_neg hca)
  set lam : ℝ := P⁻¹ / √U with hlam
  have hlam0 : 0 < lam := div_pos (inv_pos.2 hP0) hsU
  have hlow : ∀ v, lam * vecNormSq v ≤ v ⬝ᵥ T *ᵥ v := by
    intro v
    rw [hlam, div_mul_eq_mul_div, div_le_iff₀ hsU, mul_comm (v ⬝ᵥ T *ᵥ v)]
    exact (mul_le_mul_of_nonneg_right hmP (hn v)).trans (h v).1
  have hq0 : ∀ v, 0 ≤ v ⬝ᵥ T *ᵥ v := fun v =>
    le_trans (mul_nonneg hlam0.le (hn v)) (hlow v)
  have hup : ∀ v, v ⬝ᵥ T *ᵥ v ≤ P * √U * vecNormSq v := by
    intro v
    have h1 : √U * (v ⬝ᵥ T *ᵥ v) ≤ √U * (P * √U * vecNormSq v) := by
      refine (h v).2.1.trans ?_
      have h2 := mul_le_mul_of_nonneg_right hcP (mul_nonneg hU0.le (hn v))
      have h3 : √U * (P * √U * vecNormSq v) = P * (U * vecNormSq v) := by
        linear_combination (P * vecNormSq v) * hsU2
      rw [h3, mul_assoc]
      exact h2
    exact le_of_mul_le_mul_left h1 hsU
  have hTs : Tᵀ = T := by
    have := hT.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  set μ : ℝ := P * √U with hμ
  have hμ0 : 0 < μ := mul_pos hP0 hsU
  have hTv : ∀ v, vecNormSq (T *ᵥ v) ≤ μ ^ 2 * vecNormSq v := by
    intro v
    set w := T *ᵥ v with hw
    set t : ℝ := μ⁻¹ with ht
    have h1 := hq0 (v - t • w)
    have h2 : w ⬝ᵥ T *ᵥ v = vecNormSq w := by rw [← hw]; rfl
    have h3 : v ⬝ᵥ T *ᵥ w = vecNormSq w := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hTs, ← hw]
      rfl
    have h4 : (v - t • w) ⬝ᵥ T *ᵥ (v - t • w) =
        v ⬝ᵥ T *ᵥ v - 2 * t * vecNormSq w + t ^ 2 * (w ⬝ᵥ T *ᵥ w) := by
      rw [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, h2, h3]
      simp only [smul_eq_mul]
      ring
    have h5 := mul_le_mul_of_nonneg_left (hup w) (sq_nonneg t)
    have h6 := hup v
    have h7 : t * μ = 1 := inv_mul_cancel₀ hμ0.ne'
    have h8 : t ^ 2 * (μ * vecNormSq w) = t * vecNormSq w := by
      linear_combination (t * vecNormSq w) * h7
    have h9 : t * vecNormSq w ≤ μ * vecNormSq v := by
      rw [h4] at h1
      linarith
    have h10 := mul_le_mul_of_nonneg_left h9 hμ0.le
    have h11 : μ * (t * vecNormSq w) = vecNormSq w := by
      linear_combination vecNormSq w * h7
    rw [h11] at h10
    linarith [show μ * (μ * vecNormSq v) = μ ^ 2 * vecNormSq v by ring]
  have hμ2 : μ ^ 2 = P ^ 2 * U := by
    rw [hμ, mul_pow, Real.sq_sqrt hU0.le]
  have hKv : ∀ v, vecNormSq (Km *ᵥ v) ≤ μ ^ 2 * vecNormSq v := by
    intro v
    refine (h v).2.2.trans ?_
    have h1 : (2 * K) ^ c * (√U * v ⬝ᵥ T *ᵥ v) ≤ P * (√U * (μ * vecNormSq v)) :=
      mul_le_mul hcP (mul_le_mul_of_nonneg_left (hup v) hsU.le)
        (mul_nonneg hsU.le (hq0 v)) hP0.le
    refine h1.trans (le_of_eq ?_)
    rw [hμ]
    ring
  set B : ℝ := 2 * K * U with hB
  have hB2 : 2 ≤ B := by
    have : 1 ≤ K * U := one_le_mul_of_one_le_of_one_le hK hU
    rw [hB, mul_assoc]
    linarith
  have hB0 : 0 < B := by linarith
  have h2KB : 2 * K ≤ B := le_mul_of_one_le_right h2K0.le hU
  have hUB : U ≤ B := le_mul_of_one_le_left hU0.le h2K
  have hPB : P ^ 2 ≤ B ^ (2 * a) := by
    rw [two_mul, Real.rpow_add hB0, sq]
    have : P ≤ B ^ a := Real.rpow_le_rpow h2K0.le h2KB ha
    exact mul_le_mul this this hP0.le (Real.rpow_nonneg hB0.le _)
  have hL : B ^ (2 * a + 3) = B ^ (2 * a) * B * B ^ 2 := by
    rw [show (2 : ℝ) * a + 3 = 2 * a + 1 + 2 by ring, Real.rpow_add hB0, Real.rpow_add hB0,
      Real.rpow_one, Real.rpow_two]
  have hμL : 4 * μ ^ 2 ≤ B ^ (2 * a + 3) := by
    rw [hL, hμ2]
    have h1 : P ^ 2 * U ≤ B ^ (2 * a) * B :=
      mul_le_mul hPB hUB hU0.le (Real.rpow_nonneg hB0.le _)
    have h2 : (4 : ℝ) ≤ B ^ 2 := by nlinarith only [hB2]
    rw [mul_comm (4 : ℝ)]
    exact mul_le_mul h1 h2 (by norm_num) (mul_nonneg (Real.rpow_nonneg hB0.le _) hB0.le)
  refine ⟨lam, hlam0, hlow, fun v => ?_, ?_⟩
  · have h1 : vecNormSq ((T + Km) *ᵥ v) ≤
        2 * vecNormSq (T *ᵥ v) + 2 * vecNormSq (Km *ᵥ v) := by
      rw [add_mulVec]
      simp only [vecNormSq, vecDot, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply]
      refine Finset.sum_le_sum fun i _ => ?_
      nlinarith only [sq_nonneg ((T *ᵥ v) i - (Km *ᵥ v) i)]
    have h2 := mul_le_mul_of_nonneg_right hμL (hn v)
    have h3 := hTv v
    have h4 := hKv v
    linarith
  · have h1 : lam ^ 2 = (P ^ 2 * U)⁻¹ := by
      rw [hlam, div_pow, Real.sq_sqrt hU0.le, inv_pow, div_eq_mul_inv, mul_inv]
    rw [h1, le_mul_inv_iff₀ (by positivity), one_mul]
    have h2 : (0 : ℝ) ≤ μ ^ 2 := sq_nonneg _
    linarith [hμ2]

/-- The maximum of the weights near `C_0` to the power `b` is at most the maximum of the power
`a ≥ b`. -/
private theorem sup_rpow_le {ι : Type*} (A : Finset ι) (hA : A.Nonempty) (f : ι → ℝ≥0∞)
    (hf : ∀ z, 1 ≤ f z) {a b : ℝ} (hab : b ≤ a) :
    A.sup f ^ b ≤ A.sup fun z => f z ^ a := by
  obtain ⟨z, hz, h⟩ := A.exists_mem_eq_sup hA f
  rw [h]
  exact (ENNReal.rpow_le_rpow_of_exponent_le (hf z) hab).trans
    (Finset.le_sup (f := fun z => f z ^ a) hz)

/-- The support of a bounded weight, and the sum of its absolute values. -/
private theorem exists_support {C₀ r : ℝ} {θ : (Fin 3 → ℤ) → ℝ} (hC : 1 ≤ C₀) (hr : 1 ≤ r)
    (hθ : IsBoundedWeight C₀ r θ) :
    ∃ Θ : Finset (Fin 3 → ℤ), (∀ z ∉ Θ, θ z = 0) ∧ ∑ z ∈ Θ, |θ z| ≤ 8 * C₀ ^ 4 := by
  obtain ⟨lo, hlo⟩ := hθ.support
  have hC0 : 0 ≤ C₀ := zero_le_one.trans hC
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hCr : 1 ≤ C₀ * r := one_le_mul_of_one_le_of_one_le hC hr
  set m : ℕ := ⌊C₀ * r⌋₊ with hm
  have hmle : (m : ℝ) ≤ C₀ * r := Nat.floor_le (zero_le_one.trans hCr)
  set Θ : Finset (Fin 3 → ℤ) := Fintype.piFinset fun i => Finset.Icc (lo i) (lo i + m) with hΘ
  refine ⟨Θ, fun z hz => ?_, ?_⟩
  · by_contra h
    refine hz (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ⟨(hlo z h i).1, ?_⟩)
    have h1 := (hlo z h i).2
    have h2 : ((z i - lo i).toNat : ℝ) ≤ C₀ * r := by
      have h3 : (((z i - lo i).toNat : ℤ) : ℝ) = (z i : ℝ) - lo i := by
        rw [Int.toNat_of_nonneg (sub_nonneg.2 (hlo z h i).1)]
        push_cast
        ring
      rw [Int.cast_natCast] at h3
      rw [h3]
      linarith
    have h4 : (z i - lo i).toNat ≤ m := Nat.le_floor h2
    omega
  · have hcard : Θ.card = (m + 1) ^ 3 := by
      rw [hΘ, Fintype.card_piFinset]
      have h1 : ∀ i, (Finset.Icc (lo i) (lo i + m)).card = m + 1 := by
        intro i
        rw [Int.card_Icc]
        omega
      simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine (Finset.sum_le_card_nsmul Θ _ _ fun z _ => hθ.size z).trans ?_
    rw [nsmul_eq_mul, hcard]
    have h1 : ((m + 1 : ℕ) : ℝ) ≤ 2 * (C₀ * r) := by
      push_cast
      linarith
    have h2 : (((m + 1) ^ 3 : ℕ) : ℝ) ≤ (2 * (C₀ * r)) ^ 3 := by
      rw [Nat.cast_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 3
    have h3 : r ^ (-((3 : ℕ) : ℝ)) = (r ^ 3)⁻¹ := by
      rw [Real.rpow_neg hr0.le, Real.rpow_natCast]
    rw [h3]
    refine (mul_le_mul_of_nonneg_right h2
      (mul_nonneg hC0 (inv_nonneg.2 (pow_nonneg hr0.le 3)))).trans (le_of_eq ?_)
    field_simp
    ring

/-- The differences of a regular weight, summed over any finite set. -/
private theorem sum_abs_diff_le {C₀ r : ℝ} {θ : (Fin 3 → ℤ) → ℝ} (hθ : IsRegularWeight C₀ r θ)
    (Θ : Finset (Fin 3 → ℤ)) (hΘ : ∀ z ∉ Θ, θ z = 0) (i : Fin 3) (D : Finset (Fin 3 → ℤ)) :
    ∑ z ∈ D, |θ (z + unit i) - θ z| ≤ C₀ / r := by
  have hs : ∀ j : Fin 3, Summable fun z => |θ (z + Pi.single j 1) - θ z| := by
    intro j
    refine summable_of_ne_finset_zero
      (s := Θ ∪ Θ.image (fun z => z - Pi.single j 1)) fun z hz => ?_
    rw [Finset.mem_union, not_or, Finset.mem_image] at hz
    have h1 : θ (z + Pi.single j 1) = 0 :=
      hΘ _ fun h => hz.2 ⟨_, h, add_sub_cancel_right _ _⟩
    rw [h1, hΘ z hz.1, sub_zero, abs_zero]
  refine le_trans ((hs i).sum_le_tsum D fun _ _ => abs_nonneg _) (le_trans ?_ hθ.diff)
  exact Finset.single_le_sum (f := fun j => ∑' z, |θ (z + Pi.single j 1) - θ z|)
    (fun _ _ => tsum_nonneg fun _ => abs_nonneg _) (Finset.mem_univ i)

/-- The averaged error is at most an average of `cellSize`. -/
private theorem averages_le_sum {n : ℕ} {S : Type*} [MeasurableSpace S] {E : WalkEnv 3 n S}
    {s : WalkConst} {U κ L cU : ℝ} {p : Vec 3} {u : Sample 3 S → Contact 3 n → ℝ} {D₀ : Mat 3}
    (hU : 1 ≤ U) (hκ : 1 ≤ κ) (hc : s.c ≤ κ) (hcU1 : 1 ≤ cU) (hcU : cU ≤ κ) (hL : 0 ≤ L)
    (hup : ∀ v, vecNormSq (D₀ *ᵥ v) ≤ L * vecNormSq v)
    (hprice : ∀ (H : ℝ), 1 ≤ H → ∀ A : CellMap 3 n, IsRegularCellMap U s.c H A →
      (∀ v h v' h' : Terminal 3 n → ℝ, IsZeroTotal h → IsZeroTotal h' →
        |pairPairing v h v' h'| / √U ≤ √(unitPrice U A v h * unitPrice U A v' h')) ∧
      (∀ v, unitPrice U A v (√U • A *ᵥ v) = 2 * energy A v) ∧
      (∀ v h : Terminal 3 n → ℝ, IsZeroTotal h → energy A v ≤ unitPrice U A v h) ∧
      ∀ (ℓ h : Terminal 3 n → ℝ) (b : ℝ), 0 ≤ b → HasLipBound ℓ b → IsZeroTotal h →
        unitPrice U A ℓ h ≤ cU * H ^ cU * (b ^ 2 + currentNormSq h))
    (Θ : Finset (Fin 3 → ℤ)) (θ : (Fin 3 → ℤ) → ℝ) {x : Sample 3 S}
    (hN : IsNetworkField U s.c E.rateBound (E.field x) (E.weights x))
    (hcur : IsCurrentField (E.physCurrent U u x)) :
    vecNormSq (gradAvg u p Θ θ x) + vecNormSq (fluxAvg E U D₀ u p Θ θ x) ≤
      (∑ z ∈ Θ, |θ z|) *
        ∑ z ∈ Θ, |θ z| * ((130 * κ + 2 * L) * cellSize E U κ p u x z) := by
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  set g : Fin 3 → (Fin 3 → ℤ) → ℝ := fun i z => slopeErr u p i x z with hg
  set j : Fin 3 → (Fin 3 → ℤ) → ℝ := fun i z =>
    cellMoment (E.physCurrent U u x z) i - (D₀ *ᵥ p) i with hj
  have hcell : ∀ z, ∑ i, (g i z ^ 2 + j i z ^ 2) ≤
      (130 * κ + 2 * L) * cellSize E U κ p u x z := by
    intro z
    set Ψ := cellSize E U κ p u x z with hΨ
    have hΨ0 : 0 ≤ Ψ := cellSize_nonneg hU0 hN z
    have hg2 : ∑ i, g i z ^ 2 ≤ 2 * ((2 * κ + 9) * Ψ) := by
      have h1 := areaNormSq_cen_le (u := u) (p := p) hU0 hκ hc hN z
      have h2 := sum_faceMean_sq_le (cen u p x z)
      have h3 : ∀ i, g i z ^ 2 ≤ 2 * ∑ e : Bool, faceMean i e (cen u p x z) ^ 2 := by
        intro i
        simp only [hg, slopeErr_eq, Fintype.sum_bool]
        nlinarith only [sq_nonneg
          (faceMean i true (cen u p x z) + faceMean i false (cen u p x z))]
      refine (Finset.sum_le_sum fun i _ => h3 i).trans ?_
      rw [← Finset.mul_sum]
      linarith
    have hj2 : ∑ i, j i z ^ 2 ≤ 108 * κ * Ψ + 2 * L * Ψ := by
      have h1 : ∀ i, j i z ^ 2 ≤ 36 * κ * Ψ + 2 * (D₀ *ᵥ p) i ^ 2 := by
        intro i
        have h2 := sq_cornerMoment_le (u := u) (p := p) hκ hcU1 hcU hU hprice hN {i} z
        rw [show cornerMoment (E.physCurrent U u x) {i} z =
          cellMoment (E.physCurrent U u x z) i from
            (cellMoment_eq_dot_corner (hcur.1 z) i).symm, ← hΨ] at h2
        simp only [hj]
        nlinarith only [h2, sq_nonneg (cellMoment (E.physCurrent U u x z) i + (D₀ *ᵥ p) i)]
      refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Finset.mul_sum, ← vecNormSq_eq, nsmul_eq_mul]
      have h3 : vecNormSq (D₀ *ᵥ p) ≤ L * Ψ :=
        (hup p).trans (mul_le_mul_of_nonneg_left (vecNormSq_le_cellSize hU0 hN z) hL)
      push_cast
      linarith
    rw [Finset.sum_add_distrib]
    have h4 := mul_nonneg (show 0 ≤ κ - 1 by linarith) hΨ0
    linarith
  have hcs : ∀ f : (Fin 3 → ℤ) → ℝ, (∑ z ∈ Θ, θ z * f z) ^ 2 ≤
      (∑ z ∈ Θ, |θ z|) * ∑ z ∈ Θ, |θ z| * f z ^ 2 := fun f => sq_sum_mul_le Θ θ f
  have h1 : vecNormSq (gradAvg u p Θ θ x) + vecNormSq (fluxAvg E U D₀ u p Θ θ x) ≤
      (∑ z ∈ Θ, |θ z|) * ∑ z ∈ Θ, |θ z| * ∑ i, (g i z ^ 2 + j i z ^ 2) := by
    have h2 : ∑ z ∈ Θ, |θ z| * ∑ i, (g i z ^ 2 + j i z ^ 2) =
        ∑ i, (∑ z ∈ Θ, |θ z| * g i z ^ 2 + ∑ z ∈ Θ, |θ z| * j i z ^ 2) := by
      simp only [Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
      exact Finset.sum_comm
    rw [h2, Finset.mul_sum, vecNormSq_eq, vecNormSq_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_add]
    exact add_le_add (hcs (g i)) (hcs (j i))
  refine h1.trans (mul_le_mul_of_nonneg_left ?_
    (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hcell z) (abs_nonneg _)

/-- For one environment: the bound of the averaged error and its moment of order `p₁`. -/
private theorem momentError_bounds (hS : StrictGain.Stmt) (hV : StartVoltage.Stmt)
    (hSS : StartSolutions.Stmt) (s : WalkConst) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ p₁ c₁ c₂ : ℝ, 1 < p₁ ∧ 0 ≤ c₁ ∧ 0 ≤ c₂ ∧
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv 3 n S)
        (K U : ℝ), 1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → E.HasAdmissibleMass s U →
        ∀ T Km, E.IsMeanMatrix U T Km → ∀ p u, E.IsSolution U p u →
        ∀ (r : ℝ) (θ : (Fin 3 → ℤ) → ℝ), 1 ≤ r → IsRegularWeight C₀ r θ →
          Measurable (fun x => E.momentError U (T + Km) p u θ x) ∧
          ∫⁻ x, ENNReal.ofReal (E.momentError U (T + Km) p u θ x) ∂E.law ≤
              ENNReal.ofReal ((2 * K * U) ^ c₁ * r ^ (-(21 / 20) : ℝ)) * E.meanEnergy u ∧
          eLpNorm (fun x => E.momentError U (T + Km) p u θ x) (ENNReal.ofReal p₁) E.law ≤
              ENNReal.ofReal ((2 * K * U) ^ c₂) * E.meanEnergy u := by
  obtain ⟨p₁, hp1, hΨ⟩ := eLpNorm_cellSize_le hV StationaryCancellation.proof
  obtain ⟨cU, hcU1, hprice⟩ := UnitPriceBounds.proof 3 s.c (by norm_num)
  set κ : ℝ := max cU (max s.c 1) with hκdef
  have hκ1 : 1 ≤ κ := le_max_of_le_right (le_max_right _ _)
  have hsκ : s.c ≤ κ := le_max_of_le_right (le_max_left _ _)
  have hcUκ : cU ≤ κ := le_max_left _ _
  have hκ0 : 0 ≤ κ := zero_le_one.trans hκ1
  obtain ⟨cΨ, hcΨ, hΨ⟩ := hΨ s κ hκ1
  obtain ⟨c₀, hsol⟩ := hSS 3 s le_rfl
  obtain ⟨cM, hM⟩ := MeanComparison.proof 3 s c₀ (by norm_num)
  obtain ⟨cS, hS⟩ := hS s C₀ hC₀
  set a : ℝ := max cM 0 with ha
  have ha0 : 0 ≤ a := le_max_right _ _
  set N : ℝ := 1 + 3 * (C₀ ^ 2 * (2 * κ + 9)) + 400 * κ * C₀ ^ 2 with hN
  set N' : ℝ := 64 * C₀ ^ 8 * (132 * κ) with hN'
  set c₁ : ℝ := 3 * (2 * a + 3) + ⌈26 * N⌉₊ + max cS 0 + cΨ with hc₁
  set c₂ : ℝ := (2 * a + 3) + ⌈N'⌉₊ + cΨ with hc₂
  have hcS : 0 ≤ max cS 0 := le_max_right _ _
  refine ⟨p₁, c₁, c₂, hp1, by rw [hc₁]; positivity, by rw [hc₂]; positivity, ?_⟩
  intro n S _ _ E K U hK hU hE hAd T Km hT p u hu r θ hr hθ
  have hprob := hE.isProbabilityMeasure
  have hQ := shiftInvariant_law hE
  have hU0 : (0 : ℝ) < U := zero_lt_one.trans_le hU
  set B : ℝ := 2 * K * U with hB
  have hB2 : 2 ≤ B := by
    have : 1 ≤ K * U := one_le_mul_of_one_le_of_one_le hK hU
    rw [hB, mul_assoc]
    linarith
  have hB1 : 1 ≤ B := one_le_two.trans hB2
  have hB0 : 0 < B := zero_lt_one.trans_le hB1
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  obtain ⟨hΨp, hfin⟩ := hΨ n S E K U hK hU hE hAd p u hu
  set e := E.meanEnergy u with he
  set ε := e.toReal with hε
  have hε0 : 0 ≤ ε := ENNReal.toReal_nonneg
  have heε : e = ENNReal.ofReal ε := (ENNReal.ofReal_toReal hfin.ne).symm
  -- the size of a cell
  set Ψ : Sample 3 S → (Fin 3 → ℤ) → ℝ := fun x z => cellSize E U κ p u x z with hΨdef
  have hΨm : ∀ z, Measurable fun x => Ψ x z := fun z =>
    measurable_cellSize hE hu.measurable_volt z
  have hΨnn : ∀ z, ∀ᵐ x ∂E.law, 0 ≤ Ψ x z := fun z =>
    hE.isNetworkField.mono fun x hx => cellSize_nonneg hU0.le hx z
  have hp' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p₁ := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp1.le
  have hstat : ∀ z, eLpNorm (fun x => Ψ x z) (ENNReal.ofReal p₁) E.law =
      eLpNorm (fun x => Ψ x 0) (ENNReal.ofReal p₁) E.law := by
    intro z
    have h1 : (fun x => Ψ x z) =ᵐ[E.law] (fun x => Ψ x 0) ∘ shiftSample z := by
      filter_upwards [cellSize_shift (κ := κ) (p := p) hE hu.volt_diff z] with x hx
      simp only [Function.comp_apply, hΨdef, hx 0, zero_add]
    rw [eLpNorm_congr_ae h1]
    exact eLpNorm_comp_measurePreserving (hΨm 0).aestronglyMeasurable (hQ z)
  have hΨ1 : eLpNorm (fun x => Ψ x 0) 1 E.law ≤ ENNReal.ofReal (B ^ cΨ * ε) := by
    refine (eLpNorm_le_eLpNorm_of_exponent_le hp').trans (hΨp.trans_eq ?_)
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hB0.le _), ← heε]
  have hΨi : Integrable (fun x => Ψ x 0) E.law :=
    memLp_one_iff_integrable.1 (hΨ1.trans_lt ENNReal.ofReal_lt_top)
  set M : ℝ := B ^ cΨ * ε with hMdef
  have hM0 : 0 ≤ M := mul_nonneg (Real.rpow_nonneg hB0.le _) hε0
  have hΨM : ∫ x, Ψ x 0 ∂E.law ≤ M := by
    have h1 : ENNReal.ofReal (∫ x, Ψ x 0 ∂E.law) ≤ ENNReal.ofReal M := by
      rw [ofReal_integral_eq_lintegral_ofReal hΨi (hΨnn 0)]
      refine le_trans (le_of_eq ?_) hΨ1
      rw [eLpNorm_one_eq_lintegral_enorm (hΨm 0).aestronglyMeasurable]
      exact lintegral_congr_ae ((hΨnn 0).mono fun x hx => (Real.enorm_of_nonneg hx).symm)
    exact (ENNReal.ofReal_le_ofReal_iff hM0).1 h1
  -- the mean matrices
  have hsols : E.HasSolutions K U c₀ := hsol n S E K U hK hU hE hAd
  have hmm := (hM n S E K U hK hU hE hsols T Km hT).2.1
  obtain ⟨lam, hlam, hlow, hup, hlamL⟩ :=
    meanMatrix_bounds hK hU hT.posDef ha0 (le_max_left cM 0) hmm
  set L : ℝ := (2 * K * U) ^ (2 * a + 3) with hL
  have hL1 : 1 ≤ L := Real.one_le_rpow hB1 (by positivity)
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  -- the support
  obtain ⟨Θ, hΘ, hΘs⟩ := exists_support hC₀ hr hθ.toIsBoundedWeight
  have hme : ∀ x, E.momentError U (T + Km) p u θ x =
      vecNormSq (gradAvg u p Θ θ x) + vecNormSq (fluxAvg E U (T + Km) u p Θ θ x) := by
    intro x
    have h1 : ∀ f : (Fin 3 → ℤ) → Vec 3, ∑' z, θ z • f z = fun i => ∑ z ∈ Θ, θ z * f z i := by
      intro f
      rw [tsum_eq_sum (s := Θ) fun z hz => by rw [hΘ z hz, zero_smul]]
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    unfold WalkEnv.momentError
    rw [h1, h1]
    rfl
  have hmm' : Measurable fun x => E.momentError U (T + Km) p u θ x := by
    have hcur : ∀ z a, Measurable fun x => E.physCurrent U u x z a := hu.measurable_current
    have h1 : ∀ i z, Measurable fun x => slopeErr u p i x z := fun i z => by
      simp only [slopeErr_eq]
      exact (measurable_faceMean_cen hu.measurable_volt z i true).sub
        (measurable_faceMean_cen hu.measurable_volt z i false)
    simp only [hme, vecNormSq_eq, gradAvg, fluxAvg, cellMoment]
    refine Measurable.add (Finset.measurable_sum _ fun i _ => Measurable.pow_const ?_ 2)
      (Finset.measurable_sum _ fun i _ => Measurable.pow_const ?_ 2)
    · exact Finset.measurable_sum _ fun z _ => (h1 i z).const_mul _
    · exact Finset.measurable_sum _ fun z _ => ((Finset.measurable_sum _ fun a _ =>
        (hcur z a).const_mul _).sub_const _).const_mul _
  have hnn : ∀ x, 0 ≤ E.momentError U (T + Km) p u θ x := fun x => by
    rw [hme]
    exact add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _)
  refine ⟨hmm', ?_, ?_⟩
  -- the average
  · set δ : ℝ := C₀ / r with hδ
    obtain ⟨hFi, hsumi, hcore⟩ := integral_averages_le hE hU hu hT.skew hlam hlow hup le_rfl
      hlamL hL1 hκ1 hsκ hcU1 hcUκ (fun H hH A hA => hprice n U H hU hH A hA) Θ hΘ (δ := δ)
      (fun i D => sum_abs_diff_le hθ Θ hΘ i D) hΨi hΨM
    set P : ℝ := r ^ (-(21 / 20) : ℝ) with hP
    have hP0 : 0 ≤ P := Real.rpow_nonneg hr0.le _
    set V : ℝ := B ^ (max cS 0 + cΨ) with hV
    have hV0 : 0 ≤ V := Real.rpow_nonneg hB0.le _
    have hF : ∫ x, vecNormSq (fluxAvg E U (T + Km) u p Θ θ x -
        (T + Km) *ᵥ gradAvg u p Θ θ x) ∂E.law ≤ V * P * ε := by
      have h1 := hS n S E K U hK hU hE hAd T Km hT p u hu r θ hr hθ
      have h2 : ∀ x, ∑' z, θ z • fluxDefect U (T + Km) (E.field x z) (cellVolt (u x) z) =
          fluxAvg E U (T + Km) u p Θ θ x - (T + Km) *ᵥ gradAvg u p Θ θ x := by
        intro x
        rw [tsum_eq_sum (s := Θ) fun z hz => by rw [hΘ z hz, zero_smul]]
        have h3 : ∀ z, fluxDefect U (T + Km) (E.field x z) (cellVolt (u x) z) =
            (cellMoment (E.physCurrent U u x z) - (T + Km) *ᵥ p) -
              (T + Km) *ᵥ (cellSlope (cellVolt (u x) z) - p) := by
          intro z
          simp only [fluxDefect, physMap, WalkEnv.physCurrent, smul_mulVec, mulVec_sub]
          abel
        have h4 : fluxAvg E U (T + Km) u p Θ θ x =
            ∑ z ∈ Θ, θ z • (cellMoment (E.physCurrent U u x z) - (T + Km) *ᵥ p) := by
          funext i
          simp only [fluxAvg, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        have h5 : gradAvg u p Θ θ x =
            ∑ z ∈ Θ, θ z • (cellSlope (cellVolt (u x) z) - p) := by
          funext i
          simp only [gradAvg, slopeErr, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply,
            smul_eq_mul]
        rw [h4, h5, mulVec_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [h3, smul_sub, mulVec_smul]
      simp only [h2] at h1
      rw [← ofReal_integral_eq_lintegral_ofReal hFi
        (.of_forall fun x => vecNormSq_nonneg _), ← he, heε,
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hB0.le _) hP0)] at h1
      have h6 := (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg hB0.le _) hP0) hε0)).1 h1
      refine h6.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hP0) hε0)
      exact Real.rpow_le_rpow_of_exponent_le hB1
        ((le_max_left _ 0).trans (le_add_of_nonneg_right hcΨ))
    have hMV : M ≤ V * ε := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hB1 (le_add_of_nonneg_left hcS)) hε0
    have hδ2 : δ ^ 2 ≤ C₀ ^ 2 * P := by
      have h1 : (r ^ 2)⁻¹ ≤ P := by
        rw [← Real.rpow_two, ← Real.rpow_neg hr0.le, hP]
        exact Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
      rw [hδ, div_pow, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    have hδM : δ ^ 2 * M ≤ C₀ ^ 2 * (V * P * ε) := by
      refine (mul_le_mul hδ2 hMV hM0 (mul_nonneg (sq_nonneg _) hP0)).trans (le_of_eq ?_)
      ring
    have hsum : ∫ x, vecNormSq (fluxAvg E U (T + Km) u p Θ θ x -
          (T + Km) *ᵥ gradAvg u p Θ θ x) ∂E.law +
        3 * (δ ^ 2 * ((2 * κ + 9) * M)) + 400 * κ * (δ ^ 2 * M) ≤ N * (V * P * ε) := by
      have h1 := mul_le_mul_of_nonneg_left hδM
        (show 0 ≤ 3 * (2 * κ + 9) + 400 * κ by positivity)
      have h2 : 3 * (δ ^ 2 * ((2 * κ + 9) * M)) + 400 * κ * (δ ^ 2 * M) =
          (3 * (2 * κ + 9) + 400 * κ) * (δ ^ 2 * M) := by ring
      have h3 : N * (V * P * ε) = V * P * ε +
          (3 * (2 * κ + 9) + 400 * κ) * (C₀ ^ 2 * (V * P * ε)) := by
        rw [hN]
        ring
      linarith
    have hfinal : ∫ x, E.momentError U (T + Km) p u θ x ∂E.law ≤ B ^ c₁ * P * ε := by
      simp only [hme]
      refine hcore.trans ?_
      refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
      have h1 : 26 * N ≤ B ^ (⌈26 * N⌉₊ : ℝ) := le_rpow_ceil hB2 _
      have h2 : B ^ c₁ = L ^ 3 * B ^ (⌈26 * N⌉₊ : ℝ) * V := by
        rw [hc₁, hV, hL, ← hB, ← Real.rpow_natCast (B ^ (2 * a + 3)) 3,
          ← Real.rpow_mul hB0.le, ← Real.rpow_add hB0, ← Real.rpow_add hB0]
        congr 1
        push_cast
        ring
      have h3 : 0 ≤ L ^ 3 * (V * P * ε) :=
        mul_nonneg (pow_nonneg hL0 3) (mul_nonneg (mul_nonneg hV0 hP0) hε0)
      rw [h2]
      calc 26 * L ^ 3 * (N * (V * P * ε)) = (26 * N) * (L ^ 3 * (V * P * ε)) := by ring
        _ ≤ B ^ (⌈26 * N⌉₊ : ℝ) * (L ^ 3 * (V * P * ε)) := mul_le_mul_of_nonneg_right h1 h3
        _ = L ^ 3 * B ^ (⌈26 * N⌉₊ : ℝ) * V * P * ε := by ring
    have hi : Integrable (fun x => E.momentError U (T + Km) p u θ x) E.law := by
      simp only [hme]
      exact hsumi
    rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hnn), heε,
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hB0.le _) hP0)]
    exact ENNReal.ofReal_le_ofReal hfinal
  -- the higher moment
  · set A : ℝ := ∑ z ∈ Θ, |θ z| with hA
    have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
    set W : ℝ := 130 * κ + 2 * L with hW
    have hW0 : 0 ≤ W := by positivity
    set c : (Fin 3 → ℤ) → ℝ := fun z => A * (|θ z| * W) with hc
    have hc0 : ∀ z, 0 ≤ c z := fun z => mul_nonneg hA0 (mul_nonneg (abs_nonneg _) hW0)
    have hle : ∀ᵐ x ∂E.law, ‖E.momentError U (T + Km) p u θ x‖ ≤
        (∑ z ∈ Θ, c z • fun x => Ψ x z) x := by
      filter_upwards [hE.isNetworkField, hu.isCurrentField] with x hx hcur
      rw [Real.norm_of_nonneg (hnn x), hme, Finset.sum_apply]
      refine (averages_le_sum (D₀ := T + Km) (L := L) hU hκ1 hsκ hcU1 hcUκ hL0 hup
        (fun H hH A hA => hprice n U H hU hH A hA) Θ θ hx hcur).trans (le_of_eq ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, hc, hΨdef, ← hA, ← hW]
      ring
    have h1 : eLpNorm (fun x => E.momentError U (T + Km) p u θ x) (ENNReal.ofReal p₁) E.law ≤
        ∑ z ∈ Θ, ENNReal.ofReal (c z) *
          eLpNorm (fun x => Ψ x 0) (ENNReal.ofReal p₁) E.law := by
      refine (eLpNorm_mono_ae_real hmm'.aestronglyMeasurable hle).trans
        ((eLpNorm_sum_le hp').trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_)))
      rw [eLpNorm_const_smul, Real.enorm_of_nonneg (hc0 z), hstat]
    refine h1.trans ?_
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun z _ => hc0 z]
    have h2 : ∑ z ∈ Θ, c z = A * A * W := by
      simp only [hc, ← Finset.mul_sum, ← Finset.sum_mul, ← hA, mul_assoc]
    rw [h2]
    refine (mul_le_mul_right hΨp _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hA0 hA0) hW0)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) e
    have h3 : A * A ≤ 64 * C₀ ^ 8 := by
      refine (mul_le_mul hΘs hΘs hA0 (by positivity)).trans (le_of_eq ?_)
      ring
    have h4 : W ≤ 132 * κ * L := by
      have h5 := le_mul_of_one_le_right hκ0 hL1
      have h6 := le_mul_of_one_le_left hL0 hκ1
      rw [hW]
      linarith
    have h7 : A * A * W ≤ N' * L := by
      refine (mul_le_mul h3 h4 hW0 (by positivity)).trans (le_of_eq ?_)
      rw [hN']
      ring
    have h8 : N' ≤ B ^ (⌈N'⌉₊ : ℝ) := le_rpow_ceil hB2 _
    have h9 : B ^ c₂ = B ^ (⌈N'⌉₊ : ℝ) * L * B ^ cΨ := by
      rw [hc₂, hL, ← hB, ← Real.rpow_add hB0, ← Real.rpow_add hB0]
      congr 1
      ring
    rw [h9]
    exact mul_le_mul_of_nonneg_right (h7.trans (mul_le_mul_of_nonneg_right h8 hL0))
      (Real.rpow_nonneg hB0.le _)

end T4

open T4 in
theorem SeparateMoments.proof_of (hS : StrictGain.Stmt) (hV : StartVoltage.Stmt)
    (hSS : StartSolutions.Stmt) : SeparateMoments.Stmt := by
  intro s C₀ hC₀
  obtain ⟨p₁, c₁, c₂, hp1, hc₁, hc₂, h⟩ := momentError_bounds hS hV hSS s C₀ hC₀
  refine ⟨⟨c₁, ?_⟩, ?_⟩
  · intro n S _ _ E K U hK hU hE hAd T Km hT p u hu r θ hr hθ
    exact (h n S E K U hK hU hE hAd T Km hT p u hu r θ hr hθ).2.1
  intro b k _
  set a : ℝ := max b 1 with ha
  set N : ℕ := (2 * k + 1) ^ 3 with hN
  set bL : ℝ := max (N : ℝ) 1 with hbL
  obtain ⟨cL, q', hL⟩ := LossMoments.proof 3 s a bL p₁ 2 (1 / 100) (by norm_num)
    (le_max_right _ _) (le_max_right _ _) hp1 one_le_two (by norm_num)
  set m : ℝ := max c₁ c₂ + 1 with hm
  refine ⟨max cL 0 + m, ?_⟩
  intro n S _ _ E K U hK hU hE hAd T Km hT p u hu r θ hr hθ
  obtain ⟨hmeas, hint, hmom⟩ := h n S E K U hK hU hE hAd T Km hT p u hu r θ hr hθ
  have hprob := hE.isProbabilityMeasure
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  set B : ℝ := 2 * K * U with hB
  have h2K : 2 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have hB2 : 2 ≤ B := h2K.trans (le_mul_of_one_le_right h2K0.le hU)
  have hB1 : 1 ≤ B := one_le_two.trans hB2
  have hB0 : 0 < B := zero_lt_one.trans_le hB1
  have h2KB : 2 * K ≤ B := le_mul_of_one_le_right h2K0.le hU
  have h2Kr : 2 ≤ 2 * K * r := h2K.trans (le_mul_of_one_le_right h2K0.le hr)
  set Z : Sample 3 S → ℝ≥0∞ :=
    fun x => ENNReal.ofReal (E.momentError U (T + Km) p u θ x) with hZ
  have hZm : Measurable Z := hmeas.ennreal_ofReal
  set M : ℝ≥0∞ := ENNReal.ofReal (B ^ c₂) * E.meanEnergy u with hM
  have hcard : ((latticeBox k (0 : Fin 3 → ℤ)).card : ℝ) ≤ (2 * K * r) ^ bL := by
    have h1 : (latticeBox k (0 : Fin 3 → ℤ)).card = N := by
      rw [latticeBox, Pi.card_Icc, hN]
      simp only [Pi.zero_apply, zero_sub, zero_add, Int.card_Icc, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      congr 1
      omega
    rw [h1]
    have h2 : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast Nat.lt_two_pow_self.le
    refine h2.trans ?_
    rw [← Real.rpow_natCast]
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two (le_max_left _ 1)).trans ?_
    exact Real.rpow_le_rpow zero_le_two h2Kr (zero_le_one.trans (le_max_right _ _))
  have hlq : lqNorm p₁ Z E.law ≤ ENNReal.ofReal ((2 * K * r) ^ bL) * M := by
    have h1 : lqNorm p₁ Z E.law = eLpNorm (fun x => E.momentError U (T + Km) p u θ x)
        (ENNReal.ofReal p₁) E.law := by
      have hp0 : 0 < p₁ := zero_lt_one.trans hp1
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
        ENNReal.ofReal_ne_top hmeas.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
      unfold lqNorm
      congr 1
      refine lintegral_congr fun x => ?_
      have h2 : 0 ≤ E.momentError U (T + Km) p u θ x :=
        add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _)
      rw [hZ, Real.enorm_of_nonneg h2]
    rw [h1]
    refine hmom.trans (le_mul_of_one_le_left zero_le ?_)
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      (Real.one_le_rpow (one_le_two.trans h2Kr) (zero_le_one.trans (le_max_right _ _)))
  have hloss := ((hL n S E K U hK hU hE r (latticeBox k 0) hr hcard).2.2 Z M hZm hlq).1
  have hnear : ∀ᵐ x ∂E.law, E.nearWeight k x ^ b * Z x ≤
      (latticeBox k (0 : Fin 3 → ℤ)).sup (fun z => ENNReal.ofReal (E.weights x z) ^ a) *
        Z x := by
    filter_upwards [hE.isNetworkField] with x hx
    refine mul_le_mul_left ?_ (Z x)
    refine sup_rpow_le _ ⟨0, ?_⟩ _ (fun z => ?_) (le_max_left _ _)
    · rw [latticeBox, Finset.mem_Icc]
      exact ⟨fun i => by simp, fun i => by simp⟩
    · rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (hx.one_le_H z)
  refine (lintegral_mono_ae hnear).trans (hloss.trans ?_)
  set e := E.meanEnergy u with he
  set P : ℝ := r ^ (-(21 / 20) : ℝ) with hP
  have hP0 : 0 ≤ P := Real.rpow_nonneg hr0.le _
  have h1 : ∫⁻ x, Z x ∂E.law + ENNReal.ofReal (r ^ (-(2 : ℝ))) * M ≤
      ENNReal.ofReal (B ^ m * P) * e := by
    have h2 : r ^ (-(2 : ℝ)) ≤ P := Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
    have h3 : ENNReal.ofReal (r ^ (-(2 : ℝ))) * M ≤ ENNReal.ofReal (P * B ^ c₂) * e := by
      rw [hM, ← mul_assoc, ENNReal.ofReal_mul hP0]
      exact mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal h2) _) e
    refine (add_le_add hint h3).trans ?_
    rw [← add_mul, ← ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg hB0.le _) hP0)
      (mul_nonneg hP0 (Real.rpow_nonneg hB0.le _))]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) e
    have h4 : B ^ c₁ ≤ B ^ max c₁ c₂ :=
      Real.rpow_le_rpow_of_exponent_le hB1 (le_max_left _ _)
    have h5 : B ^ c₂ ≤ B ^ max c₁ c₂ :=
      Real.rpow_le_rpow_of_exponent_le hB1 (le_max_right _ _)
    have h6 : B ^ m = B ^ max c₁ c₂ * B := by rw [hm, Real.rpow_add hB0, Real.rpow_one]
    have h7 := mul_le_mul_of_nonneg_left hB2 (Real.rpow_nonneg hB0.le (max c₁ c₂))
    rw [h6, mul_comm P, ← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) hP0
  refine (mul_le_mul_right h1 _).trans ?_
  unfold lossFactor
  rw [← mul_assoc, ← ENNReal.ofReal_mul
    (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hr0.le _))]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) e
  have h2 : (2 * K) ^ cL ≤ B ^ max cL 0 :=
    (Real.rpow_le_rpow_of_exponent_le (one_le_two.trans h2K) (le_max_left _ 0)).trans
      (Real.rpow_le_rpow h2K0.le h2KB (le_max_right _ _))
  have h3 : r ^ (1 / 100 : ℝ) * P = r ^ (-(26 / 25) : ℝ) := by
    rw [hP, ← Real.rpow_add hr0]
    norm_num
  rw [Real.rpow_add hB0 (max cL 0) m, ← h3]
  have h4 : 0 ≤ r ^ (1 / 100 : ℝ) * (B ^ m * P) :=
    mul_nonneg (Real.rpow_nonneg hr0.le _) (mul_nonneg (Real.rpow_nonneg hB0.le _) hP0)
  calc (2 * K) ^ cL * r ^ (1 / 100 : ℝ) * (B ^ m * P)
      = (2 * K) ^ cL * (r ^ (1 / 100 : ℝ) * (B ^ m * P)) := by ring
    _ ≤ B ^ max cL 0 * (r ^ (1 / 100 : ℝ) * (B ^ m * P)) := mul_le_mul_of_nonneg_right h2 h4
    _ = B ^ max cL 0 * B ^ m * (r ^ (1 / 100 : ℝ) * P) := by ring

end HDHC
