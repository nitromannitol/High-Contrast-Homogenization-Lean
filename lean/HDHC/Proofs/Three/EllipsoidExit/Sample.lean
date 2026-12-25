module

public import HDHC.Defs.Walk.SanityChain
public import HDHC.Proofs.Three.EllipsoidExit.Exit
public import HDHC.Proofs.Three.EllipsoidExit.Geometry
public import HDHC.Proofs.Walk.GlobalNetwork
public import HDHC.Proofs.Walk.AdjointObservation.Points
public import HDHC.Proofs.Walk.Closing

/-!
# The exit estimate in one sample

Helper of `HDHC.EllipsoidExit.Stmt`. The function `v` of the probabilities to leave a box `D` solves
`(𝖠 + μ m) v = 0` in `D`. So the estimate of C17a can be iterated on concentric boxes inside `D`,
and (5.8) bounds the energy of the largest of them by the mass.
-/

@[expose] public section

open Matrix
open scoped ENNReal

namespace HDHC.H4

variable {d n : ℕ}

/-- The terminals in the box with the half-sides `R` in the frame `O`. -/
def exitSet (O : Mat d) (R : Fin d → ℝ) : Set (Contact d n) :=
  {y | ∀ i, |(Oᵀ *ᵥ y.point) i| ≤ R i}

/-- The mass near the cells of `Z`, which bounds the energy of `v` there. -/
def massNear (m : Contact d n → ℝ) (Z : Finset (Fin d → ℤ)) : ℝ :=
  ∑ z ∈ Z, ∑ z' ∈ latticeBox (101 * d) z, faceSum z' m

theorem abs_point_sub_le (z : Fin d → ℤ) (a : Terminal d n) (i : Fin d) :
    |(glue z a).point i - intVec z i| ≤ 1 / 2 := by
  have h := congrFun (glue_point z a) i
  rw [Pi.add_apply] at h
  rw [h, add_sub_cancel_left]
  exact AdjointObservation.abs_point_le a i

/-- A terminal at distance at most `100 d` from a cell that meets a small box lies in the large
box. -/
theorem mem_exitSet_of_near (hd : 1 ≤ d) {O : Mat d} (hO : O * Oᵀ = 1) {ρ R : Fin d → ℝ}
    (hR : ∀ i, ρ i + 200 * d ^ 2 ≤ R i) {z : Fin d → ℤ}
    (hz : z ∈ cellsMeeting (frameBox O 0 ρ)) {x : Contact d n}
    (hx : ∀ i, |x.point i - intVec z i| ≤ 100 * d) : x ∈ exitSet O R := by
  obtain ⟨y, hy, hzy⟩ := hz
  intro i
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : |(Oᵀ *ᵥ (x.point - (intVec z + y))) i| ≤ 200 * d ^ 2 := by
    have h2 : ∀ j, |(x.point - (intVec z + y)) j| ≤ 101 * d := by
      intro j
      have h3 := abs_le.1 (hx j)
      have h4 := abs_le.1 (hy j)
      simp only [Pi.sub_apply, Pi.add_apply]
      exact abs_le.2 ⟨by linarith [h3.1, h4.2], by linarith [h3.2, h4.1]⟩
    have h5 := vecNormSq_le_of_abs_le h2
    rw [← vecNormSq_mulVec_of_orthogonal (O := Oᵀ) (by rw [transpose_transpose]; exact hO)] at h5
    refine abs_le_of_vecNormSq_le (by positivity) (h5.trans ?_) i
    have h6 : (d : ℝ) ^ 3 ≤ d ^ 4 := pow_le_pow_right₀ hd' (by norm_num)
    have h7 : (0 : ℝ) ≤ d ^ 4 := by positivity
    have e1 : (d : ℝ) * (101 * (d : ℝ)) ^ 2 = 10201 * (d : ℝ) ^ 3 := by ring
    have e2 : (200 * (d : ℝ) ^ 2) ^ 2 = 40000 * (d : ℝ) ^ 4 := by ring
    linarith
  have h8 : x.point = (intVec z + y) + (x.point - (intVec z + y)) := by abel
  rw [h8, mulVec_add, Pi.add_apply]
  exact (abs_add_le _ _).trans ((add_le_add (mem_frameBox_zero.1 hzy i) h1).trans (hR i))

/-- The sum over the terminals of a cell is at most the sum over the faces near it. -/
theorem sum_glue_le_box (z : Fin d → ℤ) {k : ℕ} (hk : 1 ≤ k) {g : Contact d n → ℝ}
    (hg : ∀ x, 0 ≤ g x) : ∑ a, g (glue z a) ≤ ∑ z' ∈ latticeBox k z, faceSum z' g := by
  classical
  have hinj : Function.Injective (glue (n := n) z) := W3.glue_injective z
  rw [← Finset.sum_image (f := g) hinj.injOn]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := latticeBox k z ×ˢ Finset.univ) ?_
    fun x _ _ => hg x).trans (Finset.sum_product _ _ _).le
  intro x hx
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hx
  refine Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩
  have h : ∀ i, z i - k ≤ (glue z a).1 i ∧ (glue z a).1 i ≤ z i + k := by
    intro i
    simp only [glue]
    split_ifs
    · omega
    · simp only [Pi.sub_apply, Pi.single_apply]
      split_ifs <;> omega
  simp only [latticeBox, Finset.mem_Icc, Pi.le_def]
  exact ⟨fun i => (h i).1, fun i => (h i).2⟩

section Sample

variable {U c₁ c₂ κ₀ t : ℝ} {k : ℕ} {A : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ}
  {m : Contact d n → ℝ}

/-- `v` solves `(𝖠 + t⁻¹ m) v = 0` in the box. -/
theorem exit_equation (hd : 1 ≤ d) (hA : IsNetworkField U c₁ κ₀ A H)
    (hm : IsSpeedMass c₂ k A H m) (ht : 0 < t) (D : Set (Contact d n)) {x : Contact d n}
    (hx : x ∈ D) :
    (globalNet A).op (exitFun (fieldWalk κ₀ A m t) D) x +
      t⁻¹ * m x * exitFun (fieldWalk κ₀ A m t) D x = 0 :=
  op_exitFun (W3.isAdmissible_fieldWalk hd hA ht hm.area_le) hx

/-- The energy of `v` on a box well inside `D` is bounded by the mass near it. -/
theorem massiveEnergy_le (hd : 1 ≤ d) (hA : IsNetworkField U c₁ κ₀ A H)
    (hm : IsSpeedMass c₂ k A H m) (ht : 1 ≤ t) {O : Mat d} (hO : O * Oᵀ = 1) {ρ R : Fin d → ℝ}
    (hR : ∀ i, ρ i + 200 * d ^ 2 ≤ R i) {Z : Finset (Fin d → ℤ)}
    (hZ : cellsMeeting (frameBox O 0 ρ) ⊆ (Z : Set (Fin d → ℤ))) :
    massiveEnergy t A m (exitFun (fieldWalk κ₀ A m t) (exitSet O R)) (frameBox O 0 ρ) ≤
      ENNReal.ofReal (2 * massNear m Z) := by
  classical
  obtain ⟨v, hv⟩ : ∃ v, v = exitFun (fieldWalk κ₀ A m t) (exitSet (n := n) O R) := ⟨_, rfl⟩
  rw [← hv]
  have ht0 : 0 < t := by linarith
  have hW := W3.isAdmissible_fieldWalk (κ₀ := κ₀) hd hA ht0 hm.area_le
  have hv0 : ∀ x, 0 ≤ v x := fun x => hv ▸ exitFun_nonneg _ _ _
  have hv1 : ∀ x, v x ≤ 1 := fun x => hv ▸ exitFun_le_one hW _ _
  have hm0 : ∀ x, 0 ≤ m x := fun x => (contactArea_pos d n).le.trans (hm.area_le x)
  have hmv : ∀ x, m x * v x ^ 2 ≤ m x := fun x =>
    mul_le_of_le_one_right (hm0 x) (pow_le_one₀ (hv0 x) (hv1 x))
  have hface : ∀ z, 0 ≤ faceSum z m := fun z => Finset.sum_nonneg fun s _ => hm0 _
  have hnear : ∀ z, 0 ≤ ∑ z' ∈ latticeBox (101 * d) z, faceSum z' m := fun z =>
    Finset.sum_nonneg fun _ _ => hface _
  have hcell : ∀ z ∈ cellsMeeting (frameBox O 0 ρ),
      cellE A z v + t⁻¹ * ∑ a, m (glue z a) * v (glue z a) ^ 2 ≤
        2 * ∑ z' ∈ latticeBox (101 * d) z, faceSum z' m := by
    intro z hz
    obtain ⟨h, hplate, -⟩ := hm.plates_transpose
    have heq : ∀ x, h z x ≠ 0 → (globalNet A).op v x + t⁻¹ * m x * v x = 0 := by
      intro x hx
      rw [hv]
      refine exit_equation hd hA hm ht0 _ (mem_exitSet_of_near hd hO hR hz fun i => ?_)
      have h1 : ‖x.point - intVec z‖ < 100 * d := by
        by_contra h2
        exact hx ((hplate z).zero x (not_lt.1 h2))
      exact (norm_le_pi_norm (x.point - intVec z) i).trans h1.le
    have h1 : cellE A z v ≤
        1 / 2 * ∑ z' ∈ latticeBox (101 * d) z, faceSum z' fun x => m x * v x ^ 2 :=
      (CellEnergyBound.proof d n k U κ₀ c₁ c₂ A H m hd hA hm z (h z) (hplate z) v).2 t⁻¹
        (inv_nonneg.2 ht0.le) heq
    have h2 : (∑ z' ∈ latticeBox (101 * d) z, faceSum z' fun x => m x * v x ^ 2) ≤
        ∑ z' ∈ latticeBox (101 * d) z, faceSum z' m :=
      Finset.sum_le_sum fun z' _ => Finset.sum_le_sum fun s _ => hmv _
    have h3 : t⁻¹ * ∑ a, m (glue z a) * v (glue z a) ^ 2 ≤
        ∑ z' ∈ latticeBox (101 * d) z, faceSum z' m := by
      have h4 : 0 ≤ ∑ a, m (glue z a) * v (glue z a) ^ 2 :=
        Finset.sum_nonneg fun a _ => mul_nonneg (hm0 _) (sq_nonneg _)
      refine (mul_le_of_le_one_left h4 (inv_le_one_of_one_le₀ ht)).trans ?_
      exact (Finset.sum_le_sum fun a _ => hmv _).trans
        (sum_glue_le_box z (by omega) hm0)
    have h5 := hnear z
    linarith
  rw [massiveEnergy, massNear, Finset.mul_sum,
    ENNReal.ofReal_sum_of_nonneg fun z _ => mul_nonneg zero_le_two (hnear z)]
  have hle : ∀ z : cellsMeeting (frameBox O 0 ρ),
      ENNReal.ofReal (cellE A z v + t⁻¹ * ∑ a, m (glue z a) * v (glue z a) ^ 2) ≤
        ENNReal.ofReal (2 * ∑ z' ∈ latticeBox (101 * d) (z : Fin d → ℤ), faceSum z' m) :=
    fun z => ENNReal.ofReal_le_ofReal (hcell z z.2)
  refine (ENNReal.tsum_le_tsum hle).trans ?_
  refine (ENNReal.tsum_mono_subtype (fun z => ENNReal.ofReal
    (2 * ∑ z' ∈ latticeBox (101 * d) z, faceSum z' m)) hZ).trans_eq ?_
  exact Finset.tsum_subtype' Z fun z => ENNReal.ofReal
    (2 * ∑ z' ∈ latticeBox (101 * d) z, faceSum z' m)

/-- The mass of `v²` on the starting face is at most `t` times the energy of the point box. -/
theorem sum_start_le (hA : IsNetworkField U c₁ κ₀ A H) (ht : 0 < t)
    {O : Mat d} {v : Contact d n → ℝ} (hm0 : ∀ x, 0 ≤ m x) :
    ENNReal.ofReal (∑ s : FacePlace d n, m (0, s) * v (0, s) ^ 2) ≤
      ENNReal.ofReal t * massiveEnergy t A m v (frameBox O 0 0) := by
  classical
  have h0 : (0 : Fin d → ℤ) ∈ cellsMeeting (frameBox O 0 (0 : Fin d → ℝ)) := by
    refine ⟨0, fun i => by simp, ?_⟩
    have e : intVec (0 : Fin d → ℤ) + 0 = 0 := by
      funext i
      simp [intVec]
    rw [e, mem_frameBox_zero]
    simp
  have h1 : ∑ s : FacePlace d n, m (0, s) * v (0, s) ^ 2 ≤
      ∑ a : Terminal d n, m (glue 0 a) * v (glue 0 a) ^ 2 := by
    obtain ⟨g, hg⟩ : ∃ g : FacePlace d n → Terminal d n, g = fun s => ⟨s.1, true, s.2⟩ :=
      ⟨_, rfl⟩
    have hgl : ∀ s, glue 0 (g s) = (0, s) := fun s => by
      rw [hg]
      simp [glue]
    have hinj : Function.Injective g := fun a b h => by
      have := congrArg (glue (0 : Fin d → ℤ)) h
      rw [hgl, hgl] at this
      exact (Prod.ext_iff.1 this).2
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (s := Finset.univ.image g) (Finset.subset_univ _)
      fun a _ _ => mul_nonneg (hm0 _) (sq_nonneg _))
    rw [Finset.sum_image hinj.injOn]
    exact Finset.sum_congr rfl fun s _ => by rw [hgl]
  have h2 : 0 ≤ cellE A 0 v := ((hA.regular 0).isNetwork).energy_nonneg _
  have h3 : ∑ s : FacePlace d n, m (0, s) * v (0, s) ^ 2 ≤
      t * (cellE A 0 v + t⁻¹ * ∑ a, m (glue 0 a) * v (glue 0 a) ^ 2) := by
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
    exact h1.trans (le_add_of_nonneg_left (mul_nonneg ht.le h2))
  refine (ENNReal.ofReal_le_ofReal h3).trans ?_
  rw [ENNReal.ofReal_mul ht.le]
  refine mul_le_mul_right ?_ _
  exact ENNReal.le_tsum (f := fun z : cellsMeeting (frameBox O 0 (0 : Fin d → ℝ)) =>
    ENNReal.ofReal (cellE A z v + t⁻¹ * ∑ a, m (glue z a) * v (glue z a) ^ 2)) ⟨0, h0⟩

/-- The bound in one sample on the event of C17a: `h17` is the estimate on each pair of successive
boxes. -/
theorem sum_exit_le (hd : 1 ≤ d) (hA : IsNetworkField U c₁ κ₀ A H) (hm : IsSpeedMass c₂ k A H m)
    (ht : 1 ≤ t) {O : Mat d} (hO : O * Oᵀ = 1) {R step : Fin d → ℝ} {J : ℕ}
    (hstep : ∀ i, 0 ≤ step i) (hR : ∀ i, J * step i + 200 * d ^ 2 ≤ R i)
    {Z : Finset (Fin d → ℤ)}
    (hZ : cellsMeeting (frameBox O 0 fun i => J * step i) ⊆ (Z : Set (Fin d → ℤ))) {F : ℝ}
    (hF : 0 ≤ F) {v : Contact d n → ℝ}
    (hv : v = exitFun (fieldWalk κ₀ A m t) (exitSet O R))
    (h17 : ∀ j < J,
      (∀ z ∈ cellsMeeting (frameBox O 0 fun i => ((j + 1 : ℕ) : ℝ) * step i), ∀ y : Terminal d n,
        (globalNet A).op v (glue z y) + t⁻¹ * m (glue z y) * v (glue z y) = 0) →
      massiveEnergy t A m v (frameBox O 0 fun i => (j : ℝ) * step i) ≤
        ENNReal.ofReal F *
          massiveEnergy t A m v (frameBox O 0 fun i => ((j + 1 : ℕ) : ℝ) * step i)) :
    ∑ s : FacePlace d n, m (0, s) * v (0, s) ≤
      √(t * F ^ J) * (faceSum 0 m + massNear m Z) := by
  have ht0 : 0 < t := by linarith
  have hm0 : ∀ x, 0 ≤ m x := fun x => (contactArea_pos d n).le.trans (hm.area_le x)
  have hv0 : ∀ x, 0 ≤ v x := fun x => hv ▸ exitFun_nonneg _ _ _
  have heq : ∀ j ≤ J, ∀ z ∈ cellsMeeting (frameBox O 0 fun i => (j : ℝ) * step i),
      ∀ y : Terminal d n,
        (globalNet A).op v (glue z y) + t⁻¹ * m (glue z y) * v (glue z y) = 0 := by
    intro j hj z hz y
    rw [hv]
    refine exit_equation hd hA hm ht0 _ (mem_exitSet_of_near hd hO
      (ρ := fun i => (j : ℝ) * step i) (fun i => ?_) hz fun i => ?_)
    · have : (j : ℝ) * step i ≤ J * step i :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (hstep i)
      linarith [hR i]
    · have h := abs_point_sub_le z y i
      have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
  have hiter : ∀ j ≤ J, massiveEnergy t A m v (frameBox O 0 fun i => ((0 : ℕ) : ℝ) * step i) ≤
      ENNReal.ofReal F ^ j *
        massiveEnergy t A m v (frameBox O 0 fun i => (j : ℝ) * step i) := by
    intro j
    induction j with
    | zero => intro _; rw [pow_zero, one_mul]
    | succ j ih =>
      intro hj
      refine (ih (by omega)).trans ?_
      rw [pow_succ, mul_assoc]
      exact mul_le_mul_right (h17 j (by omega) (heq (j + 1) hj)) _
  have h0 : (fun i => ((0 : ℕ) : ℝ) * step i) = (0 : Fin d → ℝ) := by
    funext i
    simp
  have hbig := massiveEnergy_le (n := n) hd hA hm ht hO hR hZ
  rw [← hv] at hbig
  have hN : 0 ≤ massNear m Z := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => hm0 _
  have hM : 0 ≤ faceSum 0 m := Finset.sum_nonneg fun _ _ => hm0 _
  have hFJ : 0 ≤ F ^ J := pow_nonneg hF _
  have hQ : ∑ s : FacePlace d n, m (0, s) * v (0, s) ^ 2 ≤ t * F ^ J * (2 * massNear m Z) := by
    have h1 := sum_start_le (m := m) (v := v) (O := O) hA ht0 hm0
    have h2 := hiter J le_rfl
    rw [h0] at h2
    have h3 : massiveEnergy t A m v (frameBox O 0 0) ≤
        ENNReal.ofReal (F ^ J * (2 * massNear m Z)) := by
      rw [ENNReal.ofReal_mul hFJ, ENNReal.ofReal_pow hF]
      exact h2.trans (mul_le_mul_right hbig _)
    have h4 := h1.trans (mul_le_mul_right h3 _)
    rw [← ENNReal.ofReal_mul ht0.le, ← mul_assoc] at h4
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h4
  have hCS : (∑ s : FacePlace d n, m (0, s) * v (0, s)) ^ 2 ≤
      faceSum 0 m * ∑ s : FacePlace d n, m (0, s) * v (0, s) ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun s _ => hm0 _)
      (fun s _ => mul_nonneg (hm0 _) (sq_nonneg _)) fun s _ => le_of_eq (by ring)
  have hfin : (∑ s : FacePlace d n, m (0, s) * v (0, s)) ^ 2 ≤
      (√(t * F ^ J) * (faceSum 0 m + massNear m Z)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    refine hCS.trans ((mul_le_mul_of_nonneg_left hQ hM).trans ?_)
    have h1 : faceSum 0 m * (2 * massNear m Z) ≤ (faceSum 0 m + massNear m Z) ^ 2 := by
      nlinarith only [sq_nonneg (faceSum 0 m), sq_nonneg (massNear m Z)]
    calc faceSum 0 m * (t * F ^ J * (2 * massNear m Z))
        = t * F ^ J * (faceSum 0 m * (2 * massNear m Z)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  exact (abs_le_of_sq_le_sq' hfin (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg hM hN))).2

end Sample

end HDHC.H4
