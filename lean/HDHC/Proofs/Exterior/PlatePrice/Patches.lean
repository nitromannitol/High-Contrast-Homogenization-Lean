module

public import HDHC.Proofs.Compact.PreliminaryMoments.Patches
public import HDHC.Proofs.Compact.RadiusCovering.Cost
public import HDHC.Proofs.Exterior.PlatePrice.LoadBound
public import HDHC.Proofs.Exterior.PlatePrice.Rough

/-!
# The patches that carry the correction of the cutoff

The correction of the load of the box is supported in patch cells that meet the load, so it vanishes
near the inner plate and outside the outer box.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.ExtE

variable {n : ℕ} {S : Type} [MeasurableSpace S] {D : ThinData n S} {q : ThinConst}

/-- The coordinates of `(r • A) w` in a direction `f`, for symmetric `A`. -/
theorem abs_vecDot_smul_mulVec_le {A : Mat 4} (hA : Aᵀ = A) (f w : Vec 4) {r : ℝ} (hr : 0 ≤ r) :
    |vecDot f ((r • A) *ᵥ w)| ≤ r * √(vecNormSq (A *ᵥ f)) * √(vecNormSq w) := by
  have e : vecDot f ((r • A) *ᵥ w) = r * ∑ k, (A *ᵥ f) k * w k := by
    have : f ⬝ᵥ (A *ᵥ w) = (A *ᵥ f) ⬝ᵥ w := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hA]
    change f ⬝ᵥ ((r • A) *ᵥ w) = r * ((A *ᵥ f) ⬝ᵥ w)
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, this]
  have hn : ∀ v : Vec 4, vecNormSq v = ∑ k, v k ^ 2 := fun v => by
    unfold vecNormSq vecDot
    exact Finset.sum_congr rfl fun k _ => (sq _).symm
  have hcs : |∑ k, (A *ᵥ f) k * w k| ≤ √(vecNormSq (A *ᵥ f)) * √(vecNormSq w) := by
    rw [← Real.sqrt_mul (by rw [hn]; positivity), hn, hn]
    exact Real.abs_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  rw [e, abs_mul, abs_of_nonneg hr, mul_assoc]
  exact mul_le_mul_of_nonneg_left hcs hr

/-- Finitely many patches meet a field that is supported in a box of the frame. -/
theorem finite_patches_load {e : Fin 4 → Vec 4}
    (he : ∀ i j, vecDot (e i) (e j) = if i = j then 1 else 0) {R : Fin 4 → ℝ} {y : Vec 4}
    {L : Mat 4} (hL : L.PosDef) {b : Vec 4 → BlockVec 4}
    (hb : ∀ p ∈ tsupport b, ∀ i, |vecDot (e i) (p - y)| ≤ 7 * R i) :
    {k | (patch L k ∩ tsupport b).Nonempty}.Finite := by
  set t : ℝ := 1 + 4 * ∑ i, (7 * R i) ^ 2 with ht
  have ht1 : 1 ≤ t := le_add_of_nonneg_right (by positivity)
  refine CompactK12.finite_patches_meeting (by norm_num) hL y (L := t • (1 : Mat 4))
    fun p hp => ?_
  have h3 : vecNormSq (p - y) ≤ t - 1 := by
    have h4 := vecNormSq_mulVec_le he 1 (p - y)
    rw [one_mulVec] at h4
    refine h4.trans ?_
    have h6 : ∑ i, vecDot (e i) (p - y) ^ 2 * vecNormSq ((1 : Mat 4) *ᵥ e i) ≤
        ∑ i, (7 * R i) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h5 : vecNormSq (e i) = 1 := by simpa [vecNormSq] using he i i
      rw [one_mulVec, h5, mul_one, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb p hp i) 2
    rw [ht]
    linarith
  refine ⟨t⁻¹ • (p - y), ?_, ?_⟩
  · have e' : vecNormSq (t⁻¹ • (p - y)) = vecNormSq (p - y) / t ^ 2 := by
      unfold vecNormSq vecDot
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by
        rw [Pi.smul_apply, smul_eq_mul]
        ring
    rw [e', div_lt_one (by positivity)]
    exact h3.trans_lt (lt_of_lt_of_le (by linarith) (le_self_pow₀ ht1 two_ne_zero))
  · rw [smul_mulVec, one_mulVec, smul_inv_smul₀ (by positivity : t ≠ 0), add_sub_cancel]

/-- A patch cell of a patch is close to every point of the patch. -/
theorem abs_vecDot_cell_sub_le {e : Fin 4 → Vec 4}
    (he : ∀ i j, vecDot (e i) (e j) = if i = j then 1 else 0) {L : Mat 4} {ρ : Fin 4 → ℝ}
    (hρ0 : ∀ i, 0 ≤ ρ i) (hρ : ∀ i w, |vecDot (e i) (L *ᵥ w)| ≤ ρ i * √(vecNormSq w)) {Γ : ℝ}
    (hΓ : 0 ≤ Γ) {k z : Fin 4 → ℤ} {p : Vec 4} (hp : p ∈ patch L k) (hz : z ∈ patchCells L Γ k)
    (i : Fin 4) : |vecDot (e i) (intVec z - p)| ≤ (Γ + 2) * ρ i + 1 := by
  obtain ⟨w1, hw1, hp1⟩ := hp
  obtain ⟨q0, hq0, w2, hw2, hq2⟩ := hz
  have e' : vecDot (e i) (intVec z - p) = Γ * vecDot (e i) (L *ᵥ w2) -
      2 * vecDot (e i) (L *ᵥ w1) - vecDot (e i) q0 := by
    have e1 : intVec z - p = Γ • (L *ᵥ w2) - (2 : ℝ) • (L *ᵥ w1) - q0 := by
      rw [eq_sub_of_add_eq hq2, hp1, smul_mulVec, smul_mulVec]
      abel
    change e i ⬝ᵥ (intVec z - p) =
      Γ * (e i ⬝ᵥ (L *ᵥ w2)) - 2 * (e i ⬝ᵥ (L *ᵥ w1)) - e i ⬝ᵥ q0
    rw [e1, dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
  have hle : ∀ w : Vec 4, vecNormSq w < 1 → |vecDot (e i) (L *ᵥ w)| ≤ ρ i := fun w hw =>
    (hρ i w).trans (mul_le_of_le_one_right (hρ0 i) (Real.sqrt_le_one.2 hw.le))
  have hq1 : |vecDot (e i) q0| ≤ 1 :=
    (ExtF.abs_frame_le_two_mul he i (r := 1 / 2) (by norm_num) hq0).trans_eq (by norm_num)
  have h3 := hle w2 hw2
  have h4 := hle w1 hw1
  have h6 : |Γ * vecDot (e i) (L *ᵥ w2)| ≤ Γ * ρ i := by
    rw [abs_mul, abs_of_nonneg hΓ]
    exact mul_le_mul_of_nonneg_left h3 hΓ
  rw [e']
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) hq1).trans ?_)
  rw [abs_mul (2 : ℝ), abs_two]
  linarith

/-- The correction vanishes near the inner plate and outside the outer box, and the cutoff is one
near the first and zero in the second. -/
theorem plates_of_load (he : ∀ i j, vecDot (D.e i) (D.e j) = if i = j then 1 else 0) {y : Vec 4}
    (hR8 : ∀ i, 8 ≤ rad D i) {b : Vec 4 → BlockVec 4}
    (hsupp : tsupport b ⊆ {p | (∀ i, |vecDot (D.e i) (p - y)| ≤ 7 * rad D i) ∧
      ∃ i, 5 * rad D i ≤ |vecDot (D.e i) (p - y)|})
    {volt : (Fin 4 → ℤ) → Contact 4 n → ℝ} {L : Mat 4} {Γ : ℝ}
    (hfar : ∀ k, Disjoint (patch L k) (tsupport b) → volt k = 0)
    (hloc : ∀ k z, z ∉ patchCells L Γ k → cellVolt (volt k) z = 0)
    (hclose : ∀ k p z, p ∈ patch L k → z ∈ patchCells L Γ k →
      ∀ i, |vecDot (D.e i) (intVec z - p)| ≤ rad D i / 2 + 1)
    {y0 : Contact 4 n → ℝ} (hy0 : ∀ w, y0 w = ∑' k, volt k w) :
    (∀ z ∈ latticeNbhd 1 (D.box 1 y), cellVolt y0 z = 0 ∧ ∀ a : Terminal 4 n,
      boxCut D.e (rad D) y (intVec z + a.point) = 1) ∧
      ∀ z ∉ D.box 2 y, cellVolt y0 z = 0 ∧ ∀ a : Terminal 4 n,
        boxCut D.e (rad D) y (intVec z + a.point) = 0 := by
  have hR0 : ∀ i, 0 < rad D i := fun i => by linarith [hR8 i]
  have hvan : ∀ z : Fin 4 → ℤ, ((∀ i, |vecDot (D.e i) (intVec z - y)| ≤ 4 * rad D i + 2) ∨
      ∃ i, 8 * rad D i < |vecDot (D.e i) (intVec z - y)|) → cellVolt y0 z = 0 := by
    intro z hzfar
    funext a
    refine (hy0 (glue z a)).trans ((tsum_congr fun k => ?_).trans tsum_zero)
    by_cases hk : Disjoint (patch L k) (tsupport b)
    · rw [hfar k hk]
      rfl
    refine congrFun (hloc k z fun hzk => ?_) a
    obtain ⟨p, hp, hps⟩ := Set.not_disjoint_iff.1 hk
    have hc := hclose k p z hp hzk
    have hsp := hsupp hps
    rcases hzfar with hnear | ⟨i, hi⟩
    · obtain ⟨i, hi⟩ := hsp.2
      have h3 := abs_vecDot_tri (D.e i) p (intVec z) y
      have h4 : |vecDot (D.e i) (p - intVec z)| = |vecDot (D.e i) (intVec z - p)| := by
        change |D.e i ⬝ᵥ (p - intVec z)| = |D.e i ⬝ᵥ (intVec z - p)|
        rw [← neg_sub, dotProduct_neg, abs_neg]
      linarith [hc i, hnear i, hR8 i]
    · have h3 := abs_vecDot_tri (D.e i) (intVec z) p y
      linarith [hc i, hsp.1 i, hR8 i]
  have hpt : ∀ (z : Fin 4 → ℤ) (a : Terminal 4 n) (i : Fin 4),
      |vecDot (D.e i) (intVec z + a.point - y)| ≤ |vecDot (D.e i) (intVec z - y)| + 1 ∧
      |vecDot (D.e i) (intVec z - y)| ≤ |vecDot (D.e i) (intVec z + a.point - y)| + 1 := by
    intro z a i
    have h3 := abs_vecDot_point_le he a i
    have h4 := abs_vecDot_tri (D.e i) (intVec z + a.point) (intVec z) y
    have h5 := abs_vecDot_tri (D.e i) (intVec z) (intVec z + a.point) y
    rw [add_sub_cancel_left] at h4
    have h6 : |vecDot (D.e i) (intVec z - (intVec z + a.point))| = |vecDot (D.e i) a.point| := by
      change |D.e i ⬝ᵥ (intVec z - (intVec z + a.point))| = |D.e i ⬝ᵥ a.point|
      rw [sub_add_cancel_left, dotProduct_neg, abs_neg]
    exact ⟨by linarith, by linarith⟩
  constructor
  · rintro z ⟨z1, hz1, h01⟩
    rw [mem_box_rad] at hz1
    have hzy : ∀ i, |vecDot (D.e i) (intVec z - y)| ≤ 4 * rad D i + 2 := by
      intro i
      have h3 : |vecDot (D.e i) (intVec z - intVec z1)| ≤ 2 := by
        refine (ExtF.abs_frame_le_two_mul he i (r := 1) zero_le_one fun k => ?_).trans_eq
          (by norm_num)
        have : |z k - z1 k| ≤ 1 := by simpa using h01 k
        simpa [intVec] using (mod_cast this : |(z k : ℝ) - z1 k| ≤ 1)
      have h4 := abs_vecDot_tri (D.e i) (intVec z) (intVec z1) y
      have h5 : |vecDot (D.e i) (intVec z1 - y)| ≤ 4 * rad D i := by simpa using hz1 i
      linarith
    refine ⟨hvan z (Or.inl hzy), fun a => boxCut_eq_one hR0 fun i => ?_⟩
    linarith [(hpt z a i).1, hzy i, hR8 i]
  · intro z hzB
    rw [mem_box_rad, not_forall] at hzB
    obtain ⟨i, hi⟩ := hzB
    have hi' : 8 * rad D i < |vecDot (D.e i) (intVec z - y)| :=
      lt_of_le_of_lt (le_of_eq (by ring)) (not_le.1 hi)
    refine ⟨hvan z (Or.inr ⟨i, hi'⟩), fun a => boxCut_eq_zero hR0 ⟨i, ?_⟩⟩
    linarith [(hpt z a i).2, hR8 i]

/-- The sum of the corrections of the patches is a current field that vanishes near the inner plate
and outside the outer box. -/
theorem trial_of_correction (he : ∀ i j, vecDot (D.e i) (D.e j) = if i = j then 1 else 0)
    {y : Vec 4} (hR8 : ∀ i, 8 ≤ rad D i) {b : Vec 4 → BlockVec 4}
    (hsupp : tsupport b ⊆ {p | (∀ i, |vecDot (D.e i) (p - y)| ≤ 7 * rad D i) ∧
      ∃ i, 5 * rad D i ≤ |vecDot (D.e i) (p - y)|})
    {volt : (Fin 4 → ℤ) → Contact 4 n → ℝ}
    {cur : (Fin 4 → ℤ) → (Fin 4 → ℤ) → Terminal 4 n → ℝ} {L : Mat 4} {Γ : ℝ}
    (Kp : Finset (Fin 4 → ℤ)) (hKp : ∀ k ∉ Kp, Disjoint (patch L k) (tsupport b))
    (hfar : ∀ k, Disjoint (patch L k) (tsupport b) → volt k = 0 ∧ cur k = 0)
    (hcor : ∀ k, IsCorrection (patchCells L Γ k) (volt k) (cur k))
    (hclose : ∀ k p z, p ∈ patch L k → z ∈ patchCells L Γ k →
      ∀ i, |vecDot (D.e i) (intVec z - p)| ≤ rad D i / 2 + 1)
    {y0 : Contact 4 n → ℝ} (hy0 : ∀ w, y0 w = ∑' k, volt k w)
    {h0 : (Fin 4 → ℤ) → Terminal 4 n → ℝ} (hh0 : ∀ z a, h0 z a = ∑' k, cur k z a) :
    (∀ z, IsZeroTotal (h0 z)) ∧ (∀ w, glueSum h0 w = 0) ∧
      (∀ z ∈ latticeNbhd 1 (D.box 1 y), cellVolt y0 z = 0 ∧ ∀ a : Terminal 4 n,
        boxCut D.e (rad D) y (intVec z + a.point) = 1) ∧
      ∀ z ∉ D.box 2 y, cellVolt y0 z = 0 ∧ ∀ a : Terminal 4 n,
        boxCut D.e (rad D) y (intVec z + a.point) = 0 := by
  have hcur : h0 = (1 : ℝ) • ∑ k ∈ Kp, cur k := by
    funext z a
    rw [one_smul, Finset.sum_apply, Finset.sum_apply, hh0]
    refine tsum_eq_sum fun k hk => ?_
    rw [(hfar k (hKp k hk)).2]
    rfl
  refine ⟨fun z => ?_, fun w => ?_, plates_of_load (D := D) he hR8 hsupp
    (fun k hk => (hfar k hk).1) (fun k z hz => (hcor k).volt_eq_zero z hz) hclose hy0⟩
  · unfold IsZeroTotal
    simp only [hcur, one_smul, Finset.sum_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun k _ => (hcor k).isCurrentField.1 z
  · rw [hcur, CompactK2.glueSum_smul_sum, one_mul]
    exact Finset.sum_eq_zero fun k _ => (hcor k).isCurrentField.2 w

end HDHC.ExtE
