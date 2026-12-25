module

public import HDHC.Proofs.ThreeStart.SeparateMoments.Cell
public import HDHC.Proofs.Walk.GlobalNetwork.Glue
public import HDHC.Defs.Walk.Observation

/-!
# The divergence of the cell moments of a current field

Helper for `SeparateMoments.Stmt`. The pairing of a current field with the hat function of a corner
is zero. Expanded in the coordinates of the cells this says that the lattice divergence of the
moments `j_i`, corrected by second differences of the higher moments, vanishes.
-/

@[expose] public section

noncomputable section

open Matrix

namespace HDHC.T4

variable {n : ℕ}

/-- The unit vector of the lattice. -/
abbrev unit (i : Fin 3) : Fin 3 → ℤ := Pi.single i 1

/-- The moment `W_S` of the current of a cell. -/
def cornerMoment (h : (Fin 3 → ℤ) → Terminal 3 n → ℝ) (S : Finset (Fin 3)) (z : Fin 3 → ℤ) :
    ℝ :=
  ∑ a, h z a * ∏ i ∈ S, corner i a

/-- The hat function of the lower corner of the cell `C_y`. -/
private def hat (y : Fin 3 → ℤ) (c : Contact 3 n) : ℝ :=
  ∏ i, max 0 (1 - |c.point i - (y i - 1 / 2)|)

private def off (s : Fin 3 → Bool) : Fin 3 → ℤ := fun i => if s i then 1 else 0

private theorem hat_glue (y : Fin 3 → ℤ) (s : Fin 3 → Bool) (a : Terminal 3 n) :
    hat y (glue (y - off s) a) =
      ∏ i, (if s i then corner i a else 1 - corner i a) := by
  refine Finset.prod_congr rfl fun i _ => ?_
  have h0 := corner_nonneg i a
  have h1 := corner_le_one i a
  have h2 : (glue (y - off s) a).point i - (y i - 1 / 2) = corner i a - (off s i : ℝ) := by
    rw [glue_point]
    simp only [Pi.add_apply, intVec, Pi.sub_apply, corner]
    push_cast
    ring
  rw [h2]
  unfold off
  split_ifs
  · rw [Int.cast_one, abs_of_nonpos (by linarith), max_eq_right (by linarith)]
    ring
  · rw [Int.cast_zero, sub_zero, abs_of_nonneg h0, max_eq_right (by linarith)]

private theorem mem_of_hat_ne_zero {y z : Fin 3 → ℤ} {a : Terminal 3 n}
    (h : hat y (glue z a) ≠ 0) : ∃ s : Fin 3 → Bool, z = y - off s := by
  have h1 : ∀ i, z i - y i = 0 ∨ z i - y i = -1 := by
    intro i
    have h2 := Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ i)
    have h3 : |(glue z a).point i - (y i - 1 / 2)| < 1 := by
      by_contra h4
      exact h2 (max_eq_left (by linarith [not_lt.1 h4]))
    have h5 : (glue z a).point i - (y i - 1 / 2) = ((z i - y i : ℤ) : ℝ) + corner i a := by
      rw [glue_point]
      simp only [Pi.add_apply, intVec, corner]
      push_cast
      ring
    rw [h5, abs_lt] at h3
    have h6 := corner_nonneg i a
    have h7 := corner_le_one i a
    have h8 : ((-2 : ℤ) : ℝ) < ((z i - y i : ℤ) : ℝ) := by push_cast at h3 ⊢; linarith
    have h9 : ((z i - y i : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast at h3 ⊢; linarith
    rw [Int.cast_lt] at h8 h9
    omega
  refine ⟨fun i => decide (z i - y i = -1), funext fun i => ?_⟩
  simp only [Pi.sub_apply, off, decide_eq_true_eq]
  rcases h1 i with h2 | h2
  · rw [ite_eq_right (by omega)]
    omega
  · rw [ite_eq_left h2]
    omega

/-- A current field pairs to zero with a function whose support meets only contacts of the cells
of `C` and of no other cell. -/
private theorem sum_cells_mul_eq_zero {h : (Fin 3 → ℤ) → Terminal 3 n → ℝ}
    (hh : IsCurrentField h) (C : Finset (Fin 3 → ℤ)) (φ : Contact 3 n → ℝ)
    (hφ : ∀ z a, φ (glue z a) ≠ 0 → z ∈ C) : ∑ z ∈ C, ∑ a, h z a * φ (glue z a) = 0 := by
  obtain ⟨P, hP⟩ : ∃ P : Finset (Contact 3 n), ∀ z ∈ C, ∀ a, glue z a ∈ P :=
    ⟨C.biUnion fun z => Finset.univ.image (glue z), fun z hz a =>
      Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩⟩
  have h1 : ∀ z ∈ C, ∑ a, h z a * φ (glue z a) =
      ∑ c ∈ P, φ c * ∑ a, if glue z a = c then h z a else 0 := by
    intro z hz
    simp only [Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_ite_eq P (glue z a) fun c => φ c * h z a, ite_eq_left (hP z hz a), mul_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [← Finset.mul_sum]
  by_cases h0 : φ c = 0
  · rw [h0, zero_mul]
  have h2 : ∑ z ∈ C, ∑ a, (if glue z a = c then h z a else 0) = glueSum h c := by
    refine (tsum_eq_sum fun z hz => Finset.sum_eq_zero fun a _ => ?_).symm
    refine ite_eq_right fun hc => hz (hφ z a ?_)
    rw [hc]
    exact h0
  rw [h2, hh.2, mul_zero]

/-- The pairing with the hat function, over the eight cells of the corner. -/
private theorem sum_hat_eq_zero {h : (Fin 3 → ℤ) → Terminal 3 n → ℝ} (hh : IsCurrentField h)
    (y : Fin 3 → ℤ) :
    ∑ s : Fin 3 → Bool, ∑ a, h (y - off s) a *
      (∏ i, (if s i then corner i a else 1 - corner i a)) = 0 := by
  simp only [← hat_glue y]
  have hinj : Function.Injective fun s : Fin 3 → Bool => y - off s := by
    intro s s' hs
    funext i
    have := congrFun (sub_right_injective hs) i
    simp only [off] at this
    cases h1 : s i <;> cases h2 : s' i <;> simp [h1, h2] at this <;> rfl
  have h1 := sum_cells_mul_eq_zero hh
    (Finset.univ.image fun s : Fin 3 → Bool => y - off s) (hat y) fun z a h => by
      obtain ⟨s, hs⟩ := mem_of_hat_ne_zero h
      exact Finset.mem_image.2 ⟨s, Finset.mem_univ _, hs.symm⟩
  rwa [Finset.sum_image fun s _ s' _ h => hinj h] at h1

private theorem sum_cube (g : (Fin 3 → Bool) → ℝ) :
    ∑ s, g s = g ![false, false, false] + g ![true, false, false] + g ![false, true, false] +
      g ![false, false, true] + g ![true, true, false] + g ![true, false, true] +
      g ![false, true, true] + g ![true, true, true] := by
  have h : (Finset.univ : Finset (Fin 3 → Bool)) =
      {![false, false, false], ![true, false, false], ![false, true, false],
        ![false, false, true], ![true, true, false], ![true, false, true],
        ![false, true, true], ![true, true, true]} := by decide
  rw [h]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ring

/-- The identity of the hat function in terms of the moments `W_S`. -/
private theorem moment_identity {h : (Fin 3 → ℤ) → Terminal 3 n → ℝ} (hh : IsCurrentField h)
    (y : Fin 3 → ℤ) :
    let e0 := unit 0
    let e1 := unit 1
    let e2 := unit 2
    let W := cornerMoment h
    (W {0} (y - e0) - W {0} y) + (W {1} (y - e1) - W {1} y) + (W {2} (y - e2) - W {2} y) +
    (W {0, 1} y - W {0, 1} (y - e0) - W {0, 1} (y - e1) + W {0, 1} (y - e0 - e1)) +
    (W {0, 2} y - W {0, 2} (y - e0) - W {0, 2} (y - e2) + W {0, 2} (y - e0 - e2)) +
    (W {1, 2} y - W {1, 2} (y - e1) - W {1, 2} (y - e2) + W {1, 2} (y - e1 - e2)) +
    (-W {0, 1, 2} y + W {0, 1, 2} (y - e0) + W {0, 1, 2} (y - e1) + W {0, 1, 2} (y - e2) -
      W {0, 1, 2} (y - e0 - e1) - W {0, 1, 2} (y - e0 - e2) - W {0, 1, 2} (y - e1 - e2) +
      W {0, 1, 2} (y - e0 - e1 - e2)) = 0 := by
  intro e0 e1 e2 W
  have h0 := sum_hat_eq_zero hh y
  rw [sum_cube] at h0
  have o0 : y - off ![false, false, false] = y := by
    funext i
    fin_cases i <;> simp [off]
  have o1 : y - off ![true, false, false] = y - e0 := by
    funext i
    fin_cases i <;> simp [off, e0]
  have o2 : y - off ![false, true, false] = y - e1 := by
    funext i
    fin_cases i <;> simp [off, e1]
  have o3 : y - off ![false, false, true] = y - e2 := by
    funext i
    fin_cases i <;> simp [off, e2]
  have o4 : y - off ![true, true, false] = y - e0 - e1 := by
    funext i
    fin_cases i <;> simp [off, e0, e1]
  have o5 : y - off ![true, false, true] = y - e0 - e2 := by
    funext i
    fin_cases i <;> simp [off, e0, e2]
  have o6 : y - off ![false, true, true] = y - e1 - e2 := by
    funext i
    fin_cases i <;> simp [off, e1, e2]
  have o7 : y - off ![true, true, true] = y - e0 - e1 - e2 := by
    funext i
    fin_cases i <;> simp [off, e0, e1, e2]
  rw [o0, o1, o2, o3, o4, o5, o6, o7] at h0
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Bool.false_eq_true, ite_true, ite_false] at h0
  have hz : ∑ a, h y a = 0 := hh.1 y
  have p01 : ∀ a : Terminal 3 n, ∏ i ∈ ({0, 1} : Finset (Fin 3)), corner i a =
      corner 0 a * corner 1 a := fun a => Finset.prod_pair (by decide)
  have p02 : ∀ a : Terminal 3 n, ∏ i ∈ ({0, 2} : Finset (Fin 3)), corner i a =
      corner 0 a * corner 2 a := fun a => Finset.prod_pair (by decide)
  have p12 : ∀ a : Terminal 3 n, ∏ i ∈ ({1, 2} : Finset (Fin 3)), corner i a =
      corner 1 a * corner 2 a := fun a => Finset.prod_pair (by decide)
  have p012 : ∀ a : Terminal 3 n, ∏ i ∈ ({0, 1, 2} : Finset (Fin 3)), corner i a =
      corner 0 a * corner 1 a * corner 2 a := fun a => by
    rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide), mul_assoc]
  linear_combination (norm := skip) h0 - hz
  simp only [W, cornerMoment, Finset.prod_singleton, p01, p02, p12, p012, zero_add, add_zero]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_eq_zero fun a _ => by ring

/-- The higher moments that correct `j_0` and `j_1`: `Z_01 = W_01 + ∂_2^* W_012`. -/
def corr01 (h : (Fin 3 → ℤ) → Terminal 3 n → ℝ) (z : Fin 3 → ℤ) : ℝ :=
  cornerMoment h {0, 1} z + (cornerMoment h {0, 1, 2} (z - unit 2) - cornerMoment h {0, 1, 2} z)

/-- The corrected moments `j'`; their lattice divergence vanishes. -/
def solMoment (h : (Fin 3 → ℤ) → Terminal 3 n → ℝ) (i : Fin 3) (z : Fin 3 → ℤ) : ℝ :=
  cellMoment (h z) i +
    ![(corr01 h (z - unit 1) - corr01 h z) +
        (cornerMoment h {0, 2} (z - unit 2) - cornerMoment h {0, 2} z),
      cornerMoment h {1, 2} (z - unit 2) - cornerMoment h {1, 2} z, 0] i

theorem sum_div_solMoment {h : (Fin 3 → ℤ) → Terminal 3 n → ℝ} (hh : IsCurrentField h)
    (y : Fin 3 → ℤ) : ∑ i, (solMoment h i (y - unit i) - solMoment h i y) = 0 := by
  have h1 := moment_identity hh y
  have hj : ∀ i z, cellMoment (h z) i = cornerMoment h {i} z := fun i z =>
    cellMoment_eq_dot_corner (hh.1 z) i
  simp only [Fin.sum_univ_three, solMoment, corr01, hj, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  linear_combination h1

end HDHC.T4
