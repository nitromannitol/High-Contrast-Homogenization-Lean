module

public import HDHC.Proofs.Walk.TransferBounds
public import HDHC.Proofs.Walk.ObservationDifference.Summation

/-!
# The terms of the change estimate for a flux observation

Helpers for nodes (6.7) and (6.11): the energy of `w - l_{C_z}` on the cells near `z`, the face form
of `Σ_C ⟨k_C, ψ⟩`, and the bound of the three terms at one cell.
-/

@[expose] public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC.Change

variable {d n : ℕ}

/-! ## Vectors along adjacent cells -/

theorem abs_apply_le_sqrt (q : Vec d) (j : Fin d) : |q j| ≤ √(vecNormSq q) := by
  refine Real.abs_le_sqrt ?_
  have h := Finset.single_le_sum (f := fun i => q i * q i) (fun i _ => mul_self_nonneg _)
    (Finset.mem_univ j)
  simpa only [sq, vecNormSq, vecDot] using h

theorem vecNormSq_nonneg' (q : Vec d) : 0 ≤ vecNormSq q := by
  simp only [vecNormSq, vecDot]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- If `f` changes by at most `M` (in each component) between adjacent cells of the box, then it
changes by at most `d k M` from the center. -/
theorem abs_sub_le_of_adjacent {k : ℕ} {z z' : Fin d → ℤ} (hz' : z' ∈ latticeBox k z)
    (f : (Fin d → ℤ) → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ y ∈ latticeBox k z, ∀ (i : Fin d) (e : Bool),
      |f y - f (y + Pi.single i (if e then 1 else -1))| ≤ M) :
    |f z' - f z| ≤ (d * k : ℝ) * M := by
  have key : ∀ (N : ℕ) (w : Fin d → ℤ), w ∈ latticeBox k z → ∑ i, (w i - z i).natAbs = N →
      |f w - f z| ≤ N * M := by
    intro N
    induction N with
    | zero =>
      intro w _ hN
      have : w = z := funext fun i => by
        have := Finset.sum_eq_zero_iff.1 hN i (Finset.mem_univ i)
        omega
      simp [this]
    | succ N ih =>
      intro w hw hN
      obtain ⟨i, hi⟩ : ∃ i, w i ≠ z i := by
        by_contra hc
        push Not at hc
        rw [Finset.sum_eq_zero fun i _ => by rw [hc i, sub_self]; rfl] at hN
        omega
      set e : Bool := decide (w i < z i) with he
      set y := w + Pi.single i (if e then (1 : ℤ) else -1) with hy
      have hyi : (y i - z i).natAbs + 1 = (w i - z i).natAbs ∧
          (z i - k ≤ y i ∧ y i ≤ z i + k) := by
        have hb := Interp.mem_latticeBox.1 hw i
        simp only [hy, he, Pi.add_apply, Pi.single_eq_same, decide_eq_true_eq]
        split_ifs <;> omega
      have hyj : ∀ j ≠ i, y j = w j := fun j hj => by
        simp [hy, hj]
      have hybox : y ∈ latticeBox k z := Interp.mem_latticeBox.2 fun j => by
        by_cases hj : j = i
        · subst hj; exact hyi.2
        · rw [hyj j hj]; exact Interp.mem_latticeBox.1 hw j
      have hyN : ∑ j, (y j - z j).natAbs = N := by
        have h1 := Finset.add_sum_erase Finset.univ (fun j => (w j - z j).natAbs)
          (Finset.mem_univ i)
        have h2 := Finset.add_sum_erase Finset.univ (fun j => (y j - z j).natAbs)
          (Finset.mem_univ i)
        have h3 : ∑ j ∈ Finset.univ.erase i, (y j - z j).natAbs =
            ∑ j ∈ Finset.univ.erase i, (w j - z j).natAbs :=
          Finset.sum_congr rfl fun j hj => by rw [hyj j (Finset.ne_of_mem_erase hj)]
        have h4 := hyi.1
        omega
      have hstep := h y hybox i (!e)
      have hback : y + Pi.single i (if (!e) then (1 : ℤ) else -1) = w := by
        have hs : (if (!e) then (1 : ℤ) else -1) = -(if e then (1 : ℤ) else -1) := by
          cases e <;> rfl
        rw [hs, Pi.single_neg, hy, add_neg_cancel_right]
      rw [hback, abs_sub_comm] at hstep
      have htri := abs_sub_le (f w) (f y) (f z)
      have hih := ih y hybox hyN
      push_cast
      linarith
  have hN : ∑ i, (z' i - z i).natAbs ≤ d * k := by
    refine (Finset.sum_le_card_nsmul Finset.univ _ k fun i _ => ?_).trans_eq (by simp)
    have := Interp.mem_latticeBox.1 hz' i
    omega
  exact (key _ z' hz' rfl).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hM)

theorem vecNormSq_sub_le_of_adjacent {k : ℕ} {z z' : Fin d → ℤ} (hz' : z' ∈ latticeBox k z)
    (a : (Fin d → ℤ) → Vec d) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ y ∈ latticeBox k z, ∀ (i : Fin d) (e : Bool),
      vecNormSq (a y - a (y + Pi.single i (if e then 1 else -1))) ≤ D) :
    vecNormSq (a z' - a z) ≤ (d : ℝ) ^ 3 * k ^ 2 * D := by
  have h1 : ∀ j, |a z' j - a z j| ≤ (d * k : ℝ) * √D := fun j =>
    abs_sub_le_of_adjacent hz' (fun y => a y j) (Real.sqrt_nonneg _) fun y hy i e =>
      (abs_apply_le_sqrt (a y - a (y + Pi.single i (if e then 1 else -1))) j).trans
        (Real.sqrt_le_sqrt (h y hy i e))
  have h2 : ∀ j, (a z' - a z) j * (a z' - a z) j ≤ (d * k : ℝ) ^ 2 * D := fun j => by
    have h3 := pow_le_pow_left₀ (abs_nonneg _) (h1 j) 2
    rw [sq_abs, mul_pow, Real.sq_sqrt hD] at h3
    simpa only [← sq, Pi.sub_apply] using h3
  simp only [vecNormSq, vecDot]
  refine (Finset.sum_le_sum fun j _ => h2 j).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-! ## Energies -/

theorem energy_add_le {X : Type*} [Fintype X] {Λ : Matrix X X ℝ} (hΛ : IsNetwork Λ)
    (f g : X → ℝ) : energy Λ (f + g) ≤ 2 * energy Λ f + 2 * energy Λ g := by
  have h := hΛ.energy_nonneg (f - g)
  simp only [energy, pairing_eq_dotProduct, mulVec_add, mulVec_sub, dotProduct_add,
    dotProduct_sub, add_dotProduct, sub_dotProduct] at h ⊢
  linarith

theorem energy_le_price {X : Type} [Fintype X] {Λ : Matrix X X ℝ} (hn : IsNetwork Λ)
    (hi : IsIrreducible Λ) (f : X → ℝ) : energy Λ f ≤ price Λ f 0 :=
  ((PriceValues.proof X Λ hn hi).1 f).2.2.2 ⟨0, by simp [IsZeroTotal], rfl⟩

theorem hasLipBound_cellFlatVolt (q : Vec d) :
    HasLipBound (cellFlatVolt q : Terminal d n → ℝ) (√(vecNormSq q)) := by
  intro x y
  have e : cellFlatVolt q x - cellFlatVolt q y = ∑ i, q i * (x.point i - y.point i) := by
    simp only [cellFlatVolt, vecDot, mul_sub, Finset.sum_sub_distrib]
  rw [e, eucDist]
  refine abs_le.2 ⟨?_, ?_⟩
  · have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => -q i)
      (fun i => x.point i - y.point i)
    simp only [neg_mul, Finset.sum_neg_distrib, neg_sq] at h
    rw [neg_le]
    simpa only [sq, vecNormSq, vecDot, Pi.sub_apply] using h
  · have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ q (fun i => x.point i - y.point i)
    simpa only [sq, vecNormSq, vecDot, Pi.sub_apply] using h

/-! ## The face form of the current term -/

/-- `Σ_{x ∈ P_z} ω (c_z - c_{z + e_i}) · e_i ψ(x)`. -/
noncomputable def faceCurrent (c : (Fin d → ℤ) → Vec d) (ψ : Contact d n → ℝ)
    (z : Fin d → ℤ) : ℝ :=
  ∑ q : FacePlace d n,
    contactArea d n * (c z q.1 - c (z + Pi.single q.1 1) q.1) * ψ (z, q)

private def terminalEquiv (d n : ℕ) : Terminal d n ≃ FacePlace d n × Bool where
  toFun a := (⟨a.dir, a.idx⟩, a.positive)
  invFun p := ⟨p.1.1, p.2, p.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem current_dot (c : (Fin d → ℤ) → Vec d) (ψ : Contact d n → ℝ) (z : Fin d → ℤ) :
    flatCurrent (c z) ⬝ᵥ cellVolt ψ z = ∑ q : FacePlace d n,
      (contactArea d n * c z q.1 * ψ (z, q) -
        contactArea d n * c z q.1 * ψ (z - Pi.single q.1 1, q)) := by
  rw [dotProduct, ← (terminalEquiv d n).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hn : ∀ b : Bool, vecDot (c z) (⟨q.1, b, q.2⟩ : Terminal d n).normal =
      c z q.1 * (if b then 1 else -1) := fun b => by
    simp only [vecDot, Terminal.normal, Terminal.sign, Pi.single_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h1 : ∀ b : Bool, flatCurrent (c z) ((terminalEquiv d n).symm (q, b)) *
        cellVolt ψ z ((terminalEquiv d n).symm (q, b)) =
      contactArea d n * (c z q.1 * (if b then 1 else -1)) *
        ψ (glue z ⟨q.1, b, q.2⟩) := fun b => by
    rw [← hn]; rfl
  rw [Fintype.sum_bool, h1, h1]
  have e1 : glue z (⟨q.1, true, q.2⟩ : Terminal d n) = (z, q) := rfl
  have e2 : glue z (⟨q.1, false, q.2⟩ : Terminal d n) = (z - Pi.single q.1 1, q) := rfl
  rw [e1, e2]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  ring

theorem tsum_flatCurrent (c : (Fin d → ℤ) → Vec d) {B : Set (Fin d → ℤ)} (hB : B.Finite)
    (hc : ∀ z ∉ B, c z = 0) (ψ : Contact d n → ℝ) :
    Summable (faceCurrent c ψ) ∧
      ∑' z, flatCurrent (c z) ⬝ᵥ cellVolt ψ z = ∑' z, faceCurrent c ψ z := by
  have fin : ∀ (s : (Fin d → ℤ) → ℝ), (∀ z, c z = 0 → s z = 0) → Summable s := fun s hs =>
    summable_of_ne_finset_zero (s := hB.toFinset) fun z hz =>
      hs z (hc z (by simpa using hz))
  set F : FacePlace d n → (Fin d → ℤ) → ℝ :=
    fun q z => contactArea d n * c z q.1 * ψ (z, q) with hF
  set G : FacePlace d n → (Fin d → ℤ) → ℝ :=
    fun q z => contactArea d n * c z q.1 * ψ (z - Pi.single q.1 1, q) with hG
  have sF : ∀ q, Summable (F q) := fun q => fin _ fun z h => by
    simp only [hF, h, Pi.zero_apply, mul_zero, zero_mul]
  have sG : ∀ q, Summable (G q) := fun q => fin _ fun z h => by
    simp only [hG, h, Pi.zero_apply, mul_zero, zero_mul]
  have sG' : ∀ q, Summable fun z => G q (z + Pi.single q.1 1) := fun q =>
    (sG q).comp_injective (add_left_injective (Pi.single q.1 1 : Fin d → ℤ))
  have hK : ∀ z, faceCurrent c ψ z = ∑ q, (F q z - G q (z + Pi.single q.1 1)) := fun z =>
    Finset.sum_congr rfl fun q _ => by
      simp only [hF, hG, add_sub_cancel_right]; ring
  have sK : ∀ q, Summable fun z => F q z - G q (z + Pi.single q.1 1) := fun q =>
    (sF q).sub (sG' q)
  refine ⟨(summable_sum fun q _ => sK q).congr fun z => (hK z).symm, ?_⟩
  rw [tsum_congr hK, tsum_congr fun z => current_dot c ψ z,
    Summable.tsum_finsetSum fun q _ => sK q]
  have sK' : ∀ q, Summable fun z => F q z - G q z := fun q => (sF q).sub (sG q)
  rw [Summable.tsum_finsetSum fun q _ => sK' q]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [(sF q).tsum_sub (sG q), (sF q).tsum_sub (sG' q)]
  congr 1
  exact ((Equiv.addRight (Pi.single q.1 1)).tsum_eq (G q)).symm

/-- The current term at one cell, from the differences of `c` and the size of `ψ` on `P_z`. -/
theorem abs_faceCurrent_le (c : (Fin d → ℤ) → Vec d) (ψ : Contact d n → ℝ) (z : Fin d → ℤ)
    {M : ℝ} (hc : ∀ i, vecNormSq (c z - c (z + Pi.single i 1)) ≤ M) :
    |faceCurrent c ψ z| ≤ √M * ∑ q : FacePlace d n, contactArea d n * |ψ (z, q)| := by
  rw [faceCurrent, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  have hω := (contactArea_pos d n).le
  rw [abs_mul, abs_mul, abs_of_nonneg hω]
  have h1 : |c z q.1 - c (z + Pi.single q.1 1) q.1| ≤ √M :=
    (abs_apply_le_sqrt (c z - c (z + Pi.single q.1 1)) q.1).trans (Real.sqrt_le_sqrt (hc q.1))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hω) (abs_nonneg _)).trans_eq ?_
  ring

/-! ## Sums over `P_z` -/

theorem sum_face_le_sum_terminal (z : Fin d → ℤ) {g : Contact d n → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ∑ q : FacePlace d n, g (z, q) ≤ ∑ a : Terminal d n, g (glue z a) := by
  rw [← (terminalEquiv d n).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun q _ => ?_
  exact Finset.single_le_sum
    (f := fun b => g (glue z ((terminalEquiv d n).symm (q, b)))) (fun _ _ => hg _)
    (Finset.mem_univ true)

/-- `Σ_{P_z} ω |u - 𝒫u| ≤ 4 d e`, from the two bounds of (6.8). -/
theorem sum_face_sub_interp_le (hd : 1 ≤ d) (u : Contact d n → ℝ) (z : Fin d → ℤ) {b e : ℝ}
    (hP : ∀ y, y - intVec z ∈ closedCell d → |interp u y - b| ≤ e)
    (hu : √(areaNormSq fun a => cellVolt u z a - b) ≤ e) :
    ∑ q : FacePlace d n, contactArea d n * |u (z, q) - interp u (Contact.point (z, q))| ≤
      4 * d * e := by
  have hω := (contactArea_pos d n).le
  have he : 0 ≤ e := (Real.sqrt_nonneg _).trans hu
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h2d : √(2 * (d : ℝ)) ≤ 2 * d :=
    (Real.sqrt_le_left (by positivity)).2 (le_self_pow₀ (by linarith) two_ne_zero)
  have hmass : ∑ q : FacePlace d n, contactArea d n ≤ 2 * d := by
    refine (sum_face_le_sum_terminal z (g := fun _ => contactArea d n) fun _ => hω).trans_eq ?_
    exact sum_contactArea d n
  have hosc : ∑ q : FacePlace d n, contactArea d n * |u (z, q) - b| ≤ 2 * d * e := by
    refine (sum_face_le_sum_terminal z (g := fun x => contactArea d n * |u x - b|)
      fun _ => mul_nonneg hω (abs_nonneg _)).trans ?_
    have h := Transfer.sum_mul_abs_le Finset.univ (fun _ : Terminal d n => contactArea d n)
      (fun a => cellVolt u z a - b) fun _ => hω
    rw [sum_contactArea] at h
    refine h.trans (mul_le_mul h2d ?_ (Real.sqrt_nonneg _) (by positivity))
    refine le_trans (Real.sqrt_le_sqrt (le_of_eq ?_)) hu
    exact Finset.sum_congr rfl fun a _ => by rw [Real.norm_eq_abs, sq_abs]
  have hterm : ∀ q : FacePlace d n,
      contactArea d n * |u (z, q) - interp u (Contact.point (z, q))| ≤
        contactArea d n * |u (z, q) - b| + contactArea d n * e := by
    intro q
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hω
    refine (abs_sub_le _ b _).trans (add_le_add le_rfl ?_)
    rw [abs_sub_comm]
    exact hP _ (Transfer.face_point z q)
  refine (Finset.sum_le_sum fun q _ => hterm q).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  exact (add_le_add hosc (mul_le_mul_of_nonneg_right hmass he)).trans_eq (by ring)

end HDHC.Change
