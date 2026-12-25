module

public import HDHC.Defs.Network.Facts

/-!
# Helpers for `NonlinearTest`: hat functions on the boundary grids of the unit cell

Proof of `(3.10)_0`, *Interpolation*: the multilinear hat functions of the grid of side `3^{-k}`,
their partition of unity, and `I_k I_j = I_j` for `j ≤ k`, on the boundary of the cell.
-/

public section

namespace HDHC.NonlinearTestAux

variable {d j k : ℕ}

/-- The grid point `-1/2 + l 3^{-k}`. -/
@[expose] noncomputable def node (k l : ℕ) : ℝ := -(1 / 2) + l * mesh k

/-- The hat function of the grid point `l`. -/
@[expose] noncomputable def hat (k l : ℕ) (t : ℝ) : ℝ := max 0 (1 - |t - node k l| / mesh k)

theorem pow_mul_mesh (k : ℕ) : (3 : ℝ) ^ k * mesh k = 1 := mul_inv_cancel₀ (by positivity)

theorem node_succ (k l : ℕ) : node k (l + 1) = node k l + mesh k := by
  unfold node; push_cast; ring

theorem hat_nonneg (k l : ℕ) (t : ℝ) : 0 ≤ hat k l t := le_max_left _ _

theorem continuous_hat (k l : ℕ) : Continuous (hat k l) := by
  unfold hat; fun_prop

theorem abs_lt_of_hat_ne_zero {k l : ℕ} {t : ℝ} (h : hat k l t ≠ 0) : |t - node k l| < mesh k := by
  by_contra h1
  refine h (max_eq_left ?_)
  rw [sub_nonpos, le_div_iff₀ (mesh_pos k)]
  linarith

theorem abs_node_le {k l : ℕ} (hl : l ≤ 3 ^ k) : |node k l| ≤ 1 / 2 := by
  have h1 : (l : ℝ) * mesh k ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right ?_ (mesh_pos k).le).trans_eq (pow_mul_mesh k)
    exact_mod_cast hl
  have h2 : 0 ≤ (l : ℝ) * mesh k := mul_nonneg (Nat.cast_nonneg _) (mesh_pos k).le
  unfold node
  rw [abs_le]; constructor <;> linarith

theorem exists_interval (k : ℕ) {t : ℝ} (ht : |t| ≤ 1 / 2) :
    ∃ p : ℕ, p < 3 ^ k ∧ node k p ≤ t ∧ t ≤ node k (p + 1) := by
  have h := abs_le.1 ht
  set u := (t + 1 / 2) * 3 ^ k with hu
  have hu0 : 0 ≤ u := mul_nonneg (by linarith) (by positivity)
  have hut : t = -(1 / 2) + u * mesh k := by
    rw [hu, mul_assoc, pow_mul_mesh]; ring
  have huk : u ≤ 3 ^ k := by
    rw [hu]; exact mul_le_of_le_one_left (by positivity) (by linarith)
  have h3 : 0 < 3 ^ k := by positivity
  refine ⟨min ⌊u⌋₊ (3 ^ k - 1), by omega, ?_, ?_⟩
  · have h1 : ((min ⌊u⌋₊ (3 ^ k - 1) : ℕ) : ℝ) ≤ u :=
      le_trans (by exact_mod_cast min_le_left _ _) (Nat.floor_le hu0)
    rw [hut]; unfold node
    have := mul_le_mul_of_nonneg_right h1 (mesh_pos k).le
    linarith
  · have h1 : u ≤ ((min ⌊u⌋₊ (3 ^ k - 1) + 1 : ℕ) : ℝ) := by
      rcases le_total ⌊u⌋₊ (3 ^ k - 1) with h2 | h2
      · rw [min_eq_left h2]; push_cast; exact (Nat.lt_floor_add_one u).le
      · rw [min_eq_right h2, Nat.sub_add_cancel h3]; simpa using huk
    rw [hut]; unfold node
    have := mul_le_mul_of_nonneg_right h1 (mesh_pos k).le
    linarith

/-- On one grid interval a hat function is `1 - s`, `s` or `0`. -/
theorem hat_of_mem {p : ℕ} (l : ℕ) {t : ℝ} (h1 : node k p ≤ t) (h2 : t ≤ node k (p + 1)) :
    hat k l t = if l = p then 1 - (t - node k p) / mesh k
      else if l = p + 1 then (t - node k p) / mesh k else 0 := by
  have hm := mesh_pos k
  rw [node_succ] at h2
  set s := (t - node k p) / mesh k with hs
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hm.le
  have hs1 : s ≤ 1 := (div_le_one hm).2 (by linarith)
  have e : |t - node k l| / mesh k = |s - ((l : ℝ) - p)| := by
    have e1 : s - ((l : ℝ) - p) = (t - node k l) / mesh k := by
      rw [hs]; unfold node; field_simp; ring
    rw [e1, abs_div, abs_of_pos hm]
  unfold hat
  rw [e]
  split_ifs with ha hb
  · subst ha
    rw [sub_self, sub_zero, abs_of_nonneg hs0, max_eq_right (by linarith)]
  · subst hb
    have : s - (((p + 1 : ℕ) : ℝ) - p) = s - 1 := by push_cast; ring
    rw [this, abs_of_nonpos (by linarith), max_eq_right (by linarith)]
    ring
  · refine max_eq_left ?_
    rcases lt_or_gt_of_ne ha with h | h
    · have h3 : (l : ℝ) + 1 ≤ p := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith
    · have h3 : (p : ℝ) + 2 ≤ l := by exact_mod_cast (show p + 2 ≤ l by omega)
      rw [abs_of_nonpos (by linarith)]; linarith

theorem sum_hat_mul {p : ℕ} (hp : p < 3 ^ k) {t : ℝ} (h1 : node k p ≤ t)
    (h2 : t ≤ node k (p + 1)) (f : ℕ → ℝ) :
    ∑ l : Fin (3 ^ k + 1), hat k l t * f l =
      (1 - (t - node k p) / mesh k) * f p + (t - node k p) / mesh k * f (p + 1) := by
  have e : ∀ l : Fin (3 ^ k + 1), hat k l t * f l =
      (if l = ⟨p, by omega⟩ then (1 - (t - node k p) / mesh k) * f p else 0) +
        if l = ⟨p + 1, by omega⟩ then (t - node k p) / mesh k * f (p + 1) else 0 := fun l => by
    rw [hat_of_mem l h1 h2]
    simp only [Fin.ext_iff]
    split_ifs with a b
    · omega
    · rw [a, add_zero]
    · rename_i c; rw [c, zero_add]
    · rw [zero_mul, add_zero]
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem sum_hat (k : ℕ) {t : ℝ} (ht : |t| ≤ 1 / 2) : ∑ l : Fin (3 ^ k + 1), hat k l t = 1 := by
  obtain ⟨p, hp, h1, h2⟩ := exists_interval k ht
  have h := sum_hat_mul hp h1 h2 fun _ => 1
  simpa using h

/-- Piecewise linear interpolation on a finer grid reproduces a coarse hat function. -/
theorem sum_hat_hat (hjk : j ≤ k) (m : ℕ) {t : ℝ} (ht : |t| ≤ 1 / 2) :
    ∑ l : Fin (3 ^ k + 1), hat k l t * hat j m (node k l) = hat j m t := by
  obtain ⟨p, hp, h1, h2⟩ := exists_interval k ht
  rw [sum_hat_mul hp h1 h2 fun l => hat j m (node k l)]
  set N := 3 ^ (k - j) with hN
  set q := p / N with hq
  have hN0 : 0 < N := by positivity
  have hrat : mesh j = (N : ℝ) * mesh k := by
    have h3 : (3 : ℝ) ^ k = 3 ^ (k - j) * 3 ^ j := by rw [← pow_add, Nat.sub_add_cancel hjk]
    have h4 : (3 : ℝ) ^ (k - j) ≠ 0 := by positivity
    simp only [mesh, hN, Nat.cast_pow, Nat.cast_ofNat, h3, mul_inv]
    field_simp
  have hlow : q * N ≤ p := Nat.div_mul_le_self p N
  have hup : p + 1 ≤ (q + 1) * N := Nat.lt_iff_add_one_le.1 <| by
    rw [mul_comm]; exact Nat.lt_mul_div_succ p hN0
  have hnode : ∀ i : ℕ, node j i = node k (i * N) := fun i => by
    unfold node; rw [hrat]; push_cast; ring
  have hmono : ∀ {a b : ℕ}, a ≤ b → node k a ≤ node k b := fun h => by
    unfold node
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 h) (mesh_pos k).le
    linarith
  have c1 : node j q ≤ node k p := by rw [hnode]; exact hmono hlow
  have c2 : node k (p + 1) ≤ node j (q + 1) := by rw [hnode]; exact hmono hup
  have c3 : node k p ≤ node k (p + 1) := hmono (Nat.le_succ p)
  rw [hat_of_mem (k := j) (p := q) m c1 (c3.trans c2),
    hat_of_mem (k := j) (p := q) m (c1.trans c3) c2,
    hat_of_mem (k := j) (p := q) m (c1.trans h1) (h2.trans c2)]
  have hm := mesh_pos k
  have hmj := mesh_pos j
  rw [node_succ]
  split_ifs <;> field_simp <;> ring

/-! ## The grids in `ℝ^d` -/

/-- The vertices of the grid of side `3^{-k}` in the closed cell. -/
abbrev Vertex (d k : ℕ) := Fin d → Fin (3 ^ k + 1)

/-- The position of a vertex. -/
@[expose] noncomputable def vpos (l : Vertex d k) : Vec d := fun i => node k (l i)

/-- The multilinear hat function of a vertex. -/
@[expose] noncomputable def lam (l : Vertex d k) (x : Vec d) : ℝ := ∏ i, hat k (l i) (x i)

/-- The points of the boundary of the cell `Q`. -/
@[expose] def OnBoundary (x : Vec d) : Prop := x ∈ closedCell d ∧ ∃ i, |x i| = 1 / 2

/-- The vertices on the boundary. -/
abbrev BVertex (d k : ℕ) := {l : Vertex d k // ∃ i, (l i : ℕ) = 0 ∨ (l i : ℕ) = 3 ^ k}

theorem vpos_mem (l : Vertex d k) : vpos l ∈ closedCell d := fun i =>
  abs_node_le (Nat.lt_succ_iff.1 (l i).isLt)

theorem onBoundary_vpos (l : BVertex d k) : OnBoundary (vpos l.1) := by
  refine ⟨vpos_mem _, ?_⟩
  obtain ⟨i, h | h⟩ := l.2
  · exact ⟨i, by simp [vpos, node, h]⟩
  · refine ⟨i, ?_⟩
    have e : node k (3 ^ k) = 1 / 2 := by
      unfold node; push_cast; rw [pow_mul_mesh]; norm_num
    simp [vpos, h, e]

theorem onBoundary_point {n : ℕ} (x : Terminal d n) : OnBoundary x.point := by
  refine ⟨x.point_mem, x.dir, ?_⟩
  simp only [Terminal.point, dite_true, Terminal.sign]
  split_ifs <;> norm_num [abs_div]

theorem lam_nonneg (l : Vertex d k) (x : Vec d) : 0 ≤ lam l x :=
  Finset.prod_nonneg fun _ _ => hat_nonneg _ _ _

theorem abs_lt_of_lam_ne_zero {l : Vertex d k} {x : Vec d} (h : lam l x ≠ 0) (i : Fin d) :
    |x i - vpos l i| < mesh k :=
  abs_lt_of_hat_ne_zero (Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ i))

/-- At a point of the boundary only boundary vertices have a weight. -/
theorem sum_bvertex {x : Vec d} (hx : OnBoundary x) (f : Vertex d k → ℝ) :
    ∑ l : BVertex d k, lam l.1 x * f l.1 = ∑ l : Vertex d k, lam l x * f l := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun l : Vertex d k =>
    ∃ i, (l i : ℕ) = 0 ∨ (l i : ℕ) = 3 ^ k) (by simp) fun l => lam l x * f l]
  refine Finset.sum_filter_of_ne fun l _ hl => ?_
  obtain ⟨i, hi⟩ := hx.2
  have h := abs_lt_of_lam_ne_zero (left_ne_zero_of_mul hl) i
  refine ⟨i, ?_⟩
  have hm := mesh_pos k
  have hle : (l i : ℕ) ≤ 3 ^ k := Nat.lt_succ_iff.1 (l i).isLt
  simp only [vpos, node] at h
  have h3 := abs_lt.1 h
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).1 hi with e | e
  · right
    have h5 := pow_mul_mesh k
    have h1 : (3 : ℝ) ^ k * mesh k < (((l i : ℕ) : ℝ) + 1) * mesh k := by
      rw [e] at h3; linarith [h3.1, h3.2]
    have h2 : (3 : ℝ) ^ k < ((l i : ℕ) : ℝ) + 1 := lt_of_mul_lt_mul_right h1 hm.le
    have h4 : 3 ^ k < (l i : ℕ) + 1 := by exact_mod_cast h2
    omega
  · left
    have h1 : ((l i : ℕ) : ℝ) * mesh k < mesh k * 1 := by rw [e] at h3; linarith [h3.1, h3.2]
    have h2 : ((l i : ℕ) : ℝ) < 1 := by
      exact lt_of_mul_lt_mul_left (by rwa [mul_comm ((l i : ℕ) : ℝ)] at h1) hm.le
    have h4 : (l i : ℕ) < 1 := by exact_mod_cast h2
    omega

theorem sum_lam (k : ℕ) {x : Vec d} (hx : OnBoundary x) : ∑ l : BVertex d k, lam l.1 x = 1 := by
  have h := sum_bvertex (k := k) hx fun _ => 1
  simp only [mul_one] at h
  rw [h]
  unfold lam
  rw [← Fintype.prod_sum fun i (l : Fin (3 ^ k + 1)) => hat k l (x i)]
  exact Finset.prod_eq_one fun i _ => sum_hat k (hx.1 i)

/-- `I_k I_j = I_j` for `j ≤ k`, on the boundary. -/
theorem sum_lam_lam (hjk : j ≤ k) (m : Vertex d j) {x : Vec d} (hx : OnBoundary x) :
    ∑ l : BVertex d k, lam l.1 x * lam m (vpos l.1) = lam m x := by
  rw [sum_bvertex hx fun l => lam m (vpos l)]
  unfold lam
  simp only [← Finset.prod_mul_distrib, vpos]
  rw [← Fintype.prod_sum fun i (l : Fin (3 ^ k + 1)) => hat k l (x i) * hat j (m i) (node k l)]
  exact Finset.prod_congr rfl fun i _ => sum_hat_hat hjk _ (hx.1 i)

end HDHC.NonlinearTestAux
