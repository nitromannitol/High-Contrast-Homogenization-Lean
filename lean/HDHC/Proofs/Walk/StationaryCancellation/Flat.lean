module

public import HDHC.Defs.Cube.Basic
public import HDHC.Defs.Network.Facts
public import HDHC.Defs.Walk.Pairs
public import HDHC.Proofs.Walk.StationaryParts.Faces

/-!
# Flat data on the cells, and the two cells of a terminal

Helpers of packet W10. Midpoint integration: the flat current `ω q · n` has total zero, moment `q`,
and pairs with a voltage to `q · g_C(v)`. It is a current field. A terminal of a cell is a terminal
of exactly one other cell.
-/

public section

open Matrix

namespace HDHC.WalkW10

variable {d n : ℕ}

/-! ## Sums over the terminals of a cell -/

theorem sum_terminal_faces (F : Terminal d n → ℝ) :
    ∑ a, F a = ∑ j : Fin d, ∑ s : ({k : Fin d // k ≠ j} → Fin (3 ^ n)),
      (F ⟨j, true, s⟩ + F ⟨j, false, s⟩) := by
  rw [← (Terminal.equivSigma d n).symm.sum_comp F, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun s _ => Fintype.sum_bool _

theorem flatCurrent_eq (q : Vec d) (a : Terminal d n) :
    flatCurrent q a = contactArea d n * (q a.dir * a.sign) := by
  simp [flatCurrent, vecDot, Terminal.normal, Pi.single_apply]

theorem flatCurrent_opposite (q : Vec d) (a : Terminal d n) :
    flatCurrent q a.opposite = -flatCurrent q a := by
  obtain ⟨j, b, s⟩ := a
  cases b <;> simp [flatCurrent_eq, Terminal.opposite, Terminal.sign]

theorem sum_flatCurrent (q : Vec d) : IsZeroTotal (flatCurrent q : Terminal d n → ℝ) := by
  rw [IsZeroTotal, sum_terminal_faces]
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun s _ => ?_
  simp [flatCurrent_eq, Terminal.sign]

/-- The moment `j_C(ω q · n)` is `q`. -/
theorem cellMoment_flatCurrent (q : Vec d) :
    cellMoment (flatCurrent q : Terminal d n → ℝ) = q := by
  funext i
  have h : ∀ (j : Fin d) (s : {k : Fin d // k ≠ j} → Fin (3 ^ n)),
      (⟨j, true, s⟩ : Terminal d n).point i * flatCurrent q (⟨j, true, s⟩ : Terminal d n) +
        (⟨j, false, s⟩ : Terminal d n).point i * flatCurrent q (⟨j, false, s⟩ : Terminal d n) =
      if j = i then contactArea d n * q i else 0 := by
    intro j s
    by_cases hj : j = i
    · subst hj
      simp [flatCurrent_eq, Terminal.point, Terminal.sign]
      ring
    · simp [flatCurrent_eq, Terminal.point, Terminal.sign, Ne.symm hj, hj]
  have hc : ((3 : ℝ) ^ n) ^ (d - 1) * contactArea d n = 1 := by
    rw [contactArea, mesh, ← mul_pow, mul_inv_cancel₀ (by positivity), one_pow]
  have hcard : Fintype.card ({k : Fin d // k ≠ i} → Fin (3 ^ n)) = (3 ^ n) ^ (d - 1) := by
    simp [Fintype.card_subtype_compl]
  rw [cellMoment, sum_terminal_faces, Finset.sum_eq_single i]
  · simp only [h, ↓reduceIte, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    push_cast
    rw [← mul_assoc, hc, one_mul]
  · intro j _ hj
    exact Finset.sum_eq_zero fun s _ => by rw [h, ite_eq_right hj]
  · simp

/-- `‖ω q · n‖²_{ω⁻¹} = 2 |q|²`. -/
theorem currentNormSq_flatCurrent (q : Vec d) :
    currentNormSq (flatCurrent q : Terminal d n → ℝ) = 2 * vecNormSq q := by
  have hω := contactArea_pos d n
  have hc : ((3 : ℝ) ^ n) ^ (d - 1) * contactArea d n = 1 := by
    rw [contactArea, mesh, ← mul_pow, mul_inv_cancel₀ (by positivity), one_pow]
  have h : ∀ a : Terminal d n, ‖flatCurrent q a‖ ^ 2 / contactArea d n =
      contactArea d n * q a.dir ^ 2 := by
    intro a
    rw [Real.norm_eq_abs, sq_abs, flatCurrent_eq]
    have : a.sign ^ 2 = 1 := by unfold Terminal.sign; split_ifs <;> norm_num
    field_simp
    rw [this, mul_one]
  simp only [currentNormSq, h]
  rw [sum_terminal_faces, vecNormSq, vecDot, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcard : Fintype.card ({k : Fin d // k ≠ j} → Fin (3 ^ n)) = (3 ^ n) ^ (d - 1) := by
    simp [Fintype.card_subtype_compl]
  simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  push_cast
  linear_combination (2 * q j ^ 2) * hc

theorem flatCurrent_dotProduct (q : Vec d) (v : Terminal d n → ℝ) :
    flatCurrent q ⬝ᵥ v = vecDot q (cellSlope v) := by
  simp only [dotProduct, flatCurrent, vecDot, cellSlope, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring

/-- A current of total zero pairs with `p · x` to `p · j_C(h)`; constants do not count. -/
theorem dotProduct_flat {h : Terminal d n → ℝ} (hh : IsZeroTotal h) (p : Vec d) (c : ℝ) :
    h ⬝ᵥ (fun a => vecDot p a.point + c) = vecDot p (cellMoment h) := by
  have hc : ∑ a, h a * c = 0 := by rw [← Finset.sum_mul, hh, zero_mul]
  simp only [dotProduct, mul_add, Finset.sum_add_distrib, hc, add_zero]
  simp only [vecDot, cellMoment, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring

theorem dotProduct_add_const {h : Terminal d n → ℝ} (hh : IsZeroTotal h) (v : Terminal d n → ℝ)
    (c : ℝ) : h ⬝ᵥ (fun a => v a + c) = h ⬝ᵥ v := by
  have hc : ∑ a, h a * c = 0 := by rw [← Finset.sum_mul, hh, zero_mul]
  simp only [dotProduct, mul_add, Finset.sum_add_distrib, hc, add_zero]

/-! ## The two cells of a terminal -/

theorem glue_step (z : Fin d → ℤ) (a : Terminal d n) : glue (z + a.step) a.opposite = glue z a := by
  obtain ⟨j, b, s⟩ := a
  cases b
  · refine Prod.ext ?_ rfl
    simp [glue, Terminal.opposite, Terminal.step, Pi.single_neg, sub_eq_add_neg]
  · refine Prod.ext ?_ rfl
    simp [glue, Terminal.opposite, Terminal.step]

theorem step_opposite (a : Terminal d n) : a.opposite.step = -a.step := by
  obtain ⟨j, b, s⟩ := a
  cases b <;> simp [Terminal.opposite, Terminal.step, Pi.single_neg]

theorem opposite_ne (a : Terminal d n) : a.opposite ≠ a := by
  obtain ⟨j, b, s⟩ := a
  cases b <;> simp [Terminal.opposite]

theorem step_ne_zero (a : Terminal d n) : a.step ≠ 0 := by
  obtain ⟨j, b, s⟩ := a
  intro h
  have := congrFun h j
  cases b <;> simp [Terminal.step] at this

theorem glue_eq_glue_iff (z z' : Fin d → ℤ) (a b : Terminal d n) :
    glue z' b = glue z a ↔ (z' = z ∧ b = a) ∨ (z' = z + a.step ∧ b = a.opposite) := by
  constructor
  swap
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [rfl, glue_step z a]
  intro h
  obtain ⟨j, β, s⟩ := a
  obtain ⟨k, γ, t⟩ := b
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [glue] at h1 h2
  obtain ⟨rfl, ht⟩ := Sigma.mk.inj_iff.1 h2
  obtain rfl := eq_of_heq ht
  cases β <;> cases γ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1
  · exact .inl ⟨sub_left_inj.1 h1, rfl⟩
  · refine .inr ⟨?_, rfl⟩
    simp [h1, Terminal.step, Pi.single_neg, sub_eq_add_neg]
  · refine .inr ⟨?_, rfl⟩
    simp [← h1, Terminal.step]
  · exact .inl ⟨h1, rfl⟩

/-- `Σ_{C ∋ x} f_C(x)` has the two terms of the cells that contain `x`. -/
theorem glueSum_glue (f : (Fin d → ℤ) → Terminal d n → ℝ) (z : Fin d → ℤ) (a : Terminal d n) :
    glueSum f (glue z a) = f z a + f (z + a.step) a.opposite := by
  have hne : z ≠ z + a.step := fun h => step_ne_zero a (by simpa using h.symm)
  have hz : ∀ w, w ∉ ({z, z + a.step} : Finset (Fin d → ℤ)) →
      (∑ b, if glue w b = glue z a then f w b else 0) = 0 := by
    intro w hw
    refine Finset.sum_eq_zero fun b _ => ite_eq_right fun h => hw ?_
    rcases (glue_eq_glue_iff _ _ _ _).1 h with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  rw [glueSum, tsum_eq_sum hz, Finset.sum_pair hne]
  congr 1
  · rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      refine ite_eq_right fun h => ?_
      rcases (glue_eq_glue_iff _ _ _ _).1 h with ⟨-, h⟩ | ⟨h, -⟩
      exacts [hb h, hne h]
    · simp
  · rw [Finset.sum_eq_single a.opposite]
    · simp [glue_step]
    · intro b _ hb
      refine ite_eq_right fun h => ?_
      rcases (glue_eq_glue_iff _ _ _ _).1 h with ⟨h, -⟩ | ⟨-, h⟩
      exacts [hne h.symm, hb h]
    · simp

theorem exists_glue (x : Contact d n) : ∃ z, ∃ a : Terminal d n, x = glue z a :=
  ⟨x.1, ⟨x.2.1, true, x.2.2⟩, rfl⟩

theorem glueSum_add (f g : (Fin d → ℤ) → Terminal d n → ℝ) (x : Contact d n) :
    glueSum (f + g) x = glueSum f x + glueSum g x := by
  obtain ⟨z, a, rfl⟩ := exists_glue x
  simp only [glueSum_glue, Pi.add_apply]
  ring

theorem glueSum_neg (f : (Fin d → ℤ) → Terminal d n → ℝ) (x : Contact d n) :
    glueSum (-f) x = -glueSum f x := by
  obtain ⟨z, a, rfl⟩ := exists_glue x
  simp only [glueSum_glue, Pi.neg_apply]
  ring

theorem isCurrentField_add {f g : (Fin d → ℤ) → Terminal d n → ℝ} (hf : IsCurrentField f)
    (hg : IsCurrentField g) : IsCurrentField (f + g) :=
  ⟨fun z => by
    simp only [IsZeroTotal, Pi.add_apply, Finset.sum_add_distrib]
    rw [show ∑ a, f z a = 0 from hf.1 z, show ∑ a, g z a = 0 from hg.1 z, add_zero],
    fun x => by rw [glueSum_add, hf.2, hg.2, add_zero]⟩

theorem isCurrentField_neg {f : (Fin d → ℤ) → Terminal d n → ℝ} (hf : IsCurrentField f) :
    IsCurrentField (-f) :=
  ⟨fun z => by
    simp only [IsZeroTotal, Pi.neg_apply, Finset.sum_neg_distrib]
    rw [show ∑ a, f z a = 0 from hf.1 z, neg_zero],
    fun x => by rw [glueSum_neg, hf.2, neg_zero]⟩

theorem isCurrentField_flat (q : Vec d) :
    IsCurrentField fun _ : Fin d → ℤ => (flatCurrent q : Terminal d n → ℝ) := by
  refine ⟨fun _ => sum_flatCurrent q, fun x => ?_⟩
  obtain ⟨z, a, rfl⟩ := exists_glue x
  rw [glueSum_glue, flatCurrent_opposite, add_neg_cancel]

/-- A function on `𝒳` that is constant on every cell is constant. -/
theorem const_of_cellVolt_const (hd : 1 ≤ d) {v : Contact d n → ℝ}
    (h : ∀ z (a b : Terminal d n), v (glue z a) = v (glue z b)) (x y : Contact d n) :
    v x = v y := by
  have hpos : ∀ j : Fin d, Nonempty ({k : Fin d // k ≠ j} → Fin (3 ^ n)) := fun _ =>
    ⟨fun _ => ⟨0, by positivity⟩⟩
  let t : Terminal d n := ⟨⟨0, hd⟩, true, (hpos _).some⟩
  set c : (Fin d → ℤ) → ℝ := fun z => v (glue z t) with hc
  have hstep : ∀ (z : Fin d → ℤ) (j : Fin d), c (z + Pi.single j 1) = c z := by
    intro z j
    let a : Terminal d n := ⟨j, true, (hpos j).some⟩
    have h1 : glue (z + Pi.single j 1) a.opposite = glue z a := by
      simpa [Terminal.step, a] using glue_step z a
    calc c (z + Pi.single j 1) = v (glue (z + Pi.single j 1) a.opposite) := h _ _ _
      _ = v (glue z a) := by rw [h1]
      _ = c z := h _ _ _
  have hint : ∀ (z : Fin d → ℤ) (j : Fin d) (m : ℤ), c (z + Pi.single j m) = c z := by
    intro z j m
    induction m using Int.induction_on with
    | zero => simp
    | succ k ih => rw [Pi.single_add, ← add_assoc, hstep, ih]
    | pred k ih =>
      have := hstep (z + Pi.single j (-(k : ℤ) - 1)) j
      rw [add_assoc, ← Pi.single_add, sub_add_cancel] at this
      rw [← this, ih]
  have hsum : ∀ (z : Fin d → ℤ) (B : Finset (Fin d)), c (∑ j ∈ B, Pi.single j (z j)) = c 0 := by
    intro z B
    induction B using Finset.induction_on with
    | empty => simp
    | insert j B hj ih => rw [Finset.sum_insert hj, add_comm, hint, ih]
  have hall : ∀ z, c z = c 0 := fun z => by
    conv_lhs => rw [← Finset.univ_sum_single z]
    exact hsum z _
  obtain ⟨z, a, rfl⟩ := exists_glue x
  obtain ⟨w, b, rfl⟩ := exists_glue y
  rw [h z a t, h w b t]
  exact (hall z).trans (hall w).symm

end HDHC.WalkW10
