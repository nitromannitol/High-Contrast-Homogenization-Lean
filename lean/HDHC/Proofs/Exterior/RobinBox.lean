module

public import HDHC.Statements.Exterior.ThinScales
public import HDHC.Proofs.Exterior.SlabBoxes
import HDHC.Proofs.Closing.Walk
import HDHC.Proofs.Compact.EarlierDecay.Matrices
import HDHC.Proofs.Compact.ShapeAxioms.Forms
import HDHC.Proofs.Three.DeterminantRatio.LevelComparison

/-!
# The geometry of one box

For `U` at least a power of `2K`, the datum `p · (x - x₀)` on the terminals of the box `𝖡₆(y)` is
its value `p · (y - x₀)` at the center plus `p · (x - y)`, and both are at most `D_f` in absolute
value. The frame of eigenvectors of `M_U` bounds `p · (x - y)`: the box is long only along the first
eigenvector, where `p` is small.
-/

@[expose] public section

open MeasureTheory Matrix

namespace HDHC.ExtF

/-- The scalar product in an orthonormal frame of `ℝ⁴`. -/
private theorem vecDot_eq_sum_frame {e : Fin 4 → Vec 4}
    (he : ∀ i j, vecDot (e i) (e j) = if i = j then 1 else 0) (a b : Vec 4) :
    vecDot a b = ∑ i, vecDot (e i) a * vecDot (e i) b := by
  have h1 : Matrix.of e * (Matrix.of e)ᵀ = 1 := by
    ext i j
    rw [Matrix.one_apply, ← he i j]
    rfl
  have h2 : (Matrix.of e)ᵀ * Matrix.of e = 1 := mul_eq_one_comm.1 h1
  have h3 : (Matrix.of e *ᵥ a) ⬝ᵥ (Matrix.of e *ᵥ b) = a ⬝ᵥ b := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h2, one_mulVec]
  exact h3.symm

/-- Across the first eigenvector the slope is small: its coordinate is at most `κ n` if the radius
`n √λ_i` of the ellipsoid is at least `√U / κ` and `|A p|² ≤ U`. -/
private theorem abs_frame_slope_le {M : Mat 4} (hM : M.PosSemidef) {e : Fin 4 → Vec 4}
    {eig : Fin 4 → ℝ} (ho : ∀ i j, vecDot (e i) (e j) = if i = j then 1 else 0)
    (he : ∀ i, M *ᵥ e i = eig i • e i) {p : Vec 4} {U κ m : ℝ} (hU : 0 < U) (hκ : 0 < κ)
    (hm : 0 ≤ m) (hp : vecNormSq (psdSqrt M *ᵥ p) ≤ U) (i : Fin 4)
    (hbig : κ⁻¹ * √U ≤ m * √(eig i)) : |vecDot (e i) p| ≤ κ * m := by
  have hT : Mᵀ = M := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hM.1.eq
  have heig : ∀ j, 0 ≤ eig j := by
    intro j
    have h1 : e j ⬝ᵥ (M *ᵥ e j) = eig j := by
      rw [he j, dotProduct_smul, ← vecDot_eq_dotProduct, ho j j, ite_eq_left rfl, smul_eq_mul,
        mul_one]
    rw [← h1, ← CompactK1.vecNormSq_psdSqrt hM]
    exact CompactK1.vecNormSq_nonneg' _
  have hMp : ∀ j, vecDot (e j) (M *ᵥ p) = eig j * vecDot (e j) p := by
    intro j
    rw [vecDot_eq_dotProduct, vecDot_eq_dotProduct, dotProduct_mulVec, ← mulVec_transpose, hT,
      he j, smul_dotProduct, smul_eq_mul]
  have hsum : vecNormSq (psdSqrt M *ᵥ p) = ∑ j, eig j * vecDot (e j) p ^ 2 := by
    rw [CompactK1.vecNormSq_psdSqrt hM, ← vecDot_eq_dotProduct, vecDot_eq_sum_frame ho]
    exact Finset.sum_congr rfl fun j _ => by rw [hMp]; ring
  have h1 : eig i * vecDot (e i) p ^ 2 ≤ U := by
    refine le_trans ?_ (hsum ▸ hp)
    exact Finset.single_le_sum (f := fun j => eig j * vecDot (e j) p ^ 2)
      (fun j _ => mul_nonneg (heig j) (sq_nonneg _)) (Finset.mem_univ i)
  have h2 : U ≤ (κ * m) ^ 2 * eig i := by
    have h3 : √U ≤ κ * (m * √(eig i)) := by
      have := mul_le_mul_of_nonneg_left hbig hκ.le
      rwa [← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul] at this
    have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
    rw [Real.sq_sqrt hU.le] at h4
    refine h4.trans_eq ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (heig i), mul_pow]
    ring
  have h5 : U * vecDot (e i) p ^ 2 ≤ U * (κ * m) ^ 2 :=
    calc U * vecDot (e i) p ^ 2 ≤ (κ * m) ^ 2 * eig i * vecDot (e i) p ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ = (κ * m) ^ 2 * (eig i * vecDot (e i) p ^ 2) := by ring
      _ ≤ (κ * m) ^ 2 * U := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = U * (κ * m) ^ 2 := by ring
  exact abs_le_of_sq_le_sq (le_of_mul_le_mul_left h5 hU) (mul_nonneg hκ.le hm)

/-- The box `𝖡₆(y)` has a terminal on either side of the plane `p · (x - y) = 0`. -/
private theorem exists_contact_side {n : ℕ} {S : Type} [MeasurableSpace S] (D : ThinData n S)
    (ho : ∀ i j, vecDot (D.e i) (D.e j) = if i = j then 1 else 0) (hU : 1 ≤ D.F.U) (y : Vec 4)
    {s : ℝ} (hs : |s| = 1) :
    ∃ c ∈ contactsOf n (D.box 6 y), 0 ≤ s * vecDot D.p (c.point - y) := by
  set m : ℝ := √(vecNormSq D.p) with hm
  have hm0 : 0 ≤ m := Real.sqrt_nonneg _
  have hmm : m * m = vecNormSq D.p :=
    Real.mul_self_sqrt (CompactK1.vecNormSq_nonneg' _)
  set w : Vec 4 := y + (s * 3 / m) • D.p with hw
  set z : Fin 4 → ℤ := fun i => round (w i) with hz
  let a : Terminal 4 n := ⟨0, true, fun _ => ⟨0, by positivity⟩⟩
  have hzw : ∀ i, |intVec z i - w i| ≤ 1 / 2 := by
    intro i
    rw [abs_sub_comm]
    exact abs_sub_round (w i)
  have hwy : ∀ i, |w i - y i| ≤ 3 := by
    intro i
    have h1 : |D.p i| ≤ m := by
      refine Real.abs_le_sqrt ?_
      rw [sq]
      exact Finset.single_le_sum (f := fun j => D.p j * D.p j) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ i)
    have h2 : w i - y i = s * 3 / m * D.p i := by
      simp only [hw, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have h3 : |D.p i| / m ≤ 1 := div_le_one_of_le₀ h1 hm0
    rw [h2, abs_mul, abs_div, abs_mul, hs, abs_of_nonneg hm0, one_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 3), div_mul_eq_mul_div, mul_div_assoc]
    linarith only [h3]
  have hzbox : z ∈ D.box 6 y := by
    have hf : ∀ i, |vecDot (D.e i) (intVec z - y)| ≤ 2 * (7 / 2) := by
      intro i
      refine abs_frame_le_two_mul ho i (by norm_num) fun k => ?_
      rw [Pi.sub_apply]
      refine (abs_sub_le _ (w k) _).trans ?_
      linarith only [hzw k, hwy k]
    have h9 : 1 ≤ D.F.U ^ (9 / 10 : ℝ) := Real.one_le_rpow hU (by norm_num)
    have h4 : 1 ≤ D.F.U ^ (9 / 20 : ℝ) := Real.one_le_rpow hU (by norm_num)
    exact ⟨(hf 0).trans (by linarith only [h9]), fun i _ => (hf i).trans (by linarith only [h4])⟩
  refine ⟨glue z a, ⟨z, hzbox, a, rfl⟩, ?_⟩
  set v : Vec 4 := (glue z a).point - w with hv
  have hsplit : vecDot D.p ((glue z a).point - y) = s * 3 / m * vecNormSq D.p + vecDot D.p v := by
    simp only [hv, hw, vecNormSq, vecDot, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hmain : s * 3 / m * vecNormSq D.p = s * (3 * m) := by
    rw [← hmm, div_mul_eq_mul_div, mul_div_assoc, mul_self_div_self, mul_assoc]
  have hv1 : ∀ k, |v k| ≤ 1 := by
    intro k
    have h1 := Terminal.point_mem a k
    have h2 : v k = a.point k + (intVec z k - w k) := by
      simp only [hv, glue_point, Pi.sub_apply, Pi.add_apply]; ring
    rw [h2]
    refine (abs_add_le _ _).trans ?_
    linarith only [h1, hzw k]
  have hvv : vecNormSq v ≤ 4 := by
    have h1 : ∀ k, v k * v k ≤ 1 := fun k => by
      have := abs_le.1 (hv1 k)
      nlinarith only [this.1, this.2]
    simp only [vecNormSq, vecDot, Fin.sum_univ_four]
    linarith only [h1 0, h1 1, h1 2, h1 3]
  have herr : |vecDot D.p v| ≤ 2 * m := by
    refine abs_le_of_sq_le_sq ((vecDot_sq_le _ _).trans ?_) (by positivity)
    rw [← hmm]
    calc m * m * vecNormSq v ≤ m * m * 4 := mul_le_mul_of_nonneg_left hvv (mul_self_nonneg _)
      _ = (2 * m) ^ 2 := by ring
  have hs2 : s * s = 1 := by rw [← abs_mul_abs_self, hs, one_mul]
  have h1 : |s * vecDot D.p v| ≤ 2 * m := by rwa [abs_mul, hs, one_mul]
  rw [hsplit, hmain, mul_add, ← mul_assoc s, hs2, one_mul]
  linarith only [(abs_le.1 h1).1, hm0]

/-- **The geometry of one box.** For `U` at least a power of `2K`: `p · (x - y)` is at most `D_f` on
the terminals of `𝖡₆(y)`; and if these terminals lie in `x₀ + 2 U^{2τ} 𝓑`, then `p · (y - x₀)` is at
most `D_f` and the datum about `x₀` is `p · (y - x₀) + p · (x - y)` on them. -/
theorem exists_geometry_of_box (hsc : ThinScales.Stmt) (q : ThinConst) (hq : q.IsValid) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S]
      (D : ThinData n S), IsThinSetting q D → (2 * D.K) ^ C ≤ D.F.U → ∀ y : Vec 4,
        (∀ c ∈ contactsOf n (D.box 6 y), |vecDot D.p (c.point - y)| ≤ D.datumBound) ∧
        ∀ x₀ : Vec 4, let D' : ThinData n S := { D with x₀ := x₀ }
          (∀ c ∈ contactsOf n (D.box 6 y), c.point ∈ D'.region (2 * D.F.U ^ (2 * Exterior.tau))) →
          |vecDot D.p (y - x₀)| ≤ D.datumBound ∧
          ∀ c ∈ contactsOf n (D.box 6 y),
            D'.datum c = vecDot D.p (y - x₀) + vecDot D.p (c.point - y) := by
  obtain ⟨C₀, hC₀, hsc⟩ := hsc q hq
  refine ⟨20 * C₀ + 140, by positivity, fun n S _ _ D h hbigU y => ?_⟩
  obtain ⟨-, -, -, -, -, -, heig, hp0, -⟩ := hsc n S D h
  have hF := h.level.massLevel.level
  have hU : 1 ≤ D.F.U := hF.one_le
  have hU0 : 0 < D.F.U := zero_lt_one.trans_le hU
  have hM : D.F.M.PosSemidef := (ThreeRatio.posDef_M hF).posSemidef
  have h2K : (2 : ℝ) ≤ 2 * D.K := by linarith only [h.one_lt]
  have h2K0 : (0 : ℝ) < 2 * D.K := by linarith only [h2K]
  set κ : ℝ := (2 * D.K) ^ C₀ with hκ
  have hκ1 : 1 ≤ κ := Real.one_le_rpow (by linarith only [h2K]) hC₀
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ1
  -- `U^{1/20}` is large
  have hroot : 128 * κ ≤ D.F.U ^ (1 / 20 : ℝ) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg h2K0.le _) hbigU
      (by norm_num : (0 : ℝ) ≤ 1 / 20)
    rw [← Real.rpow_mul h2K0.le,
      show (20 * C₀ + 140) * (1 / 20 : ℝ) = C₀ + (7 : ℕ) by push_cast; ring,
      Real.rpow_add h2K0, Real.rpow_natCast] at h1
    refine le_trans ?_ h1
    have h2 : (128 : ℝ) ≤ (2 * D.K) ^ 7 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h2K 7)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left h2 hκ0.le
  have ht0 : 0 < D.t := lt_of_lt_of_le (Real.rpow_pos_of_pos hU0 _) h.le_time
  have htroot : D.F.U ^ (1 + Exterior.alp / 2) ≤ √D.t := by
    have h1 : √(D.F.U ^ (2 + Exterior.alp)) = D.F.U ^ (1 + Exterior.alp / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hU0.le]; congr 1; ring
    exact h1 ▸ Real.sqrt_le_sqrt h.le_time
  have hsqrtU : √D.F.U = D.F.U ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have htl : D.timeLength = √D.t / D.F.U ^ (1 / 2 : ℝ) := by
    rw [ThinData.timeLength, Real.sqrt_div ht0.le, hsqrtU]
  have htl0 : 0 ≤ D.timeLength := Real.sqrt_nonneg _
  have key : ∀ c ∈ contactsOf n (D.box 6 y), |vecDot D.p (c.point - y)| ≤ D.datumBound := by
    rintro c ⟨z, hz, a, rfl⟩
    have h4 : 1 ≤ D.F.U ^ (9 / 20 : ℝ) := Real.one_le_rpow hU (by norm_num)
    obtain ⟨h70, h7⟩ := ThinData.point_mem_realBox D h.orthonormal hU (j := 6) (j' := 7) (a := a)
      (by linarith only [h4]) hz
    set v : Vec 4 := (glue z a).point - y with hv
    have hterm : ∀ i : Fin 4, |vecDot (D.e i) D.p * vecDot (D.e i) v| ≤
        if i = 0 then √D.t else √D.t / 3 := by
      intro i
      rw [abs_mul]
      split_ifs with hi
      · subst hi
        have hp0' : |vecDot (D.e 0) D.p| ≤ D.F.U ^ (Exterior.the / 2) := by
          have hc : vecDot (D.e 0) D.p = vecDot D.p (D.e 0) := by
            simp only [vecDot, mul_comm]
          rw [hc]; exact hp0
        refine (mul_le_mul hp0' h70 (abs_nonneg _) (Real.rpow_nonneg hU0.le _)).trans ?_
        have h28 : (4 : ℝ) * 7 ≤ D.F.U ^ (1 / 20 : ℝ) := by linarith only [hroot, hκ1]
        have hexp : Exterior.the / 2 + (1 / 20 + 9 / 10) ≤ 1 + Exterior.alp / 2 := by
          norm_num [Exterior.the, Exterior.alp]
        refine le_trans ?_ htroot
        refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hU hexp)
        rw [Real.rpow_add hU0 (Exterior.the / 2), Real.rpow_add hU0 (1 / 20)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h28 (Real.rpow_nonneg hU0.le _)) (Real.rpow_nonneg hU0.le _)
      · have hpi := abs_frame_slope_le hM h.orthonormal h.eigenvector hU0 hκ0 htl0 h.slope_le i
          (heig i hi).1
        refine (mul_le_mul hpi (h7 i hi) (abs_nonneg _) (mul_nonneg hκ0.le htl0)).trans ?_
        have hsplit : D.F.U ^ (1 / 2 : ℝ) = D.F.U ^ (9 / 20 : ℝ) * D.F.U ^ (1 / 20 : ℝ) := by
          rw [← Real.rpow_add hU0]; norm_num
        have hpos : 0 < D.F.U ^ (9 / 20 : ℝ) := Real.rpow_pos_of_pos hU0 _
        have hpos' : 0 < D.F.U ^ (1 / 20 : ℝ) := Real.rpow_pos_of_pos hU0 _
        have h84 : κ * 84 / D.F.U ^ (1 / 20 : ℝ) ≤ 1 :=
          (div_le_one hpos').2 (by linarith only [hroot, hκ0])
        have heq : κ * D.timeLength * (4 * 7 * D.F.U ^ (9 / 20 : ℝ)) =
            κ * 84 / D.F.U ^ (1 / 20 : ℝ) * (√D.t / 3) := by
          rw [htl, hsplit]
          field_simp
          ring
        rw [heq]
        exact mul_le_of_le_one_left (by positivity) h84
    rw [vecDot_eq_sum_frame h.orthonormal]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hterm i).trans ?_)
    have htau : 1 ≤ D.F.U ^ (2 * Exterior.tau) :=
      Real.one_le_rpow hU (by norm_num [Exterior.tau, Exterior.alp])
    have h2 : (∑ i : Fin 4, if i = 0 then √D.t else √D.t / 3) = 2 * √D.t := by
      rw [Fin.sum_univ_four, ite_eq_left rfl, ite_eq_right (by decide),
        ite_eq_right (by decide), ite_eq_right (by decide)]
      ring
    rw [h2, ThinData.datumBound]
    exact mul_le_mul_of_nonneg_right (by linarith only [htau]) (Real.sqrt_nonneg _)
  refine ⟨key, fun x₀ => ?_⟩
  intro D' hreg
  have h' : IsThinSetting q D' := { h with }
  obtain ⟨-, -, -, -, -, -, -, -, -, hdatum, -⟩ := hsc n S D' h'
  have hon : ∀ c ∈ contactsOf n (D.box 6 y), D'.datum c = vecDot D.p (c.point - x₀) :=
    fun c hc => ite_eq_left (hreg c hc)
  have hsplit : ∀ x : Vec 4, vecDot D.p (x - x₀) = vecDot D.p (y - x₀) + vecDot D.p (x - y) := by
    intro x
    simp only [vecDot, ← Finset.sum_add_distrib, Pi.sub_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hle : ∀ c ∈ contactsOf n (D.box 6 y), |vecDot D.p (c.point - x₀)| ≤ D.datumBound :=
    fun c hc => hon c hc ▸ hdatum c
  refine ⟨?_, fun c hc => (hon c hc).trans (hsplit _)⟩
  obtain ⟨c, hc, hcs⟩ := exists_contact_side D h.orthonormal hU y (s := 1) abs_one
  obtain ⟨c', hc', hcs'⟩ := exists_contact_side D h.orthonormal hU y (s := -1) (by simp)
  have h1 := (abs_le.1 (hle c hc)).2
  have h2 := (abs_le.1 (hle c' hc')).1
  rw [hsplit] at h1 h2
  rw [abs_le]
  exact ⟨by linarith only [h2, hcs'], by linarith only [h1, hcs]⟩

end HDHC.ExtF
