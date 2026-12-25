module

public import HDHC.Statements.CellFour.Elimination
public import HDHC.Defs.Network.Facts
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Proof of `Elimination.Stmt`

The extension of `f` is `H f` for one matrix `H`: the values at the nodes solve a linear system
whose matrix is the block of the network at the nodes, with `1` added on the diagonal at the nodes
that are not joined to a terminal.
-/

@[expose] public section

open Matrix

namespace HDHC

namespace CellA.Elimination

variable {X Y : Type*} [Fintype X] [Fintype Y] {T : Matrix (X ⊕ Y) (X ⊕ Y) ℝ}

/-- Two points are joined if there is a path of positive rates, in either direction. -/
def Joined (T : Matrix (X ⊕ Y) (X ⊕ Y) ℝ) : X ⊕ Y → X ⊕ Y → Prop :=
  Relation.ReflTransGen (Relation.SymmGen fun a b => T a b < 0)

/-- A point is grounded if it is joined to a terminal. -/
def Grounded (T : Matrix (X ⊕ Y) (X ⊕ Y) ℝ) (p : X ⊕ Y) : Prop := ∃ x, Joined T p (Sum.inl x)

omit [Fintype X] [Fintype Y] in
theorem grounded_terminal (x : X) : Grounded T (Sum.inl x) := ⟨x, .refl⟩

/-- There are no rates between grounded points and the others. -/
theorem eq_zero_of_grounded (hT : IsNetwork T) {p q : X ⊕ Y} (hp : ¬Grounded T p)
    (hq : Grounded T q) : T p q = 0 ∧ T q p = 0 := by
  have hpq : p ≠ q := fun h => hp (h ▸ hq)
  obtain ⟨x, hx⟩ := hq
  have h : ¬Relation.SymmGen (fun a b => T a b < 0) p q := fun h =>
    hp ⟨x, Relation.ReflTransGen.head h hx⟩
  exact ⟨le_antisymm (hT.offDiag_nonpos p q hpq) (not_lt.1 fun h' => h (Or.inl h')),
    le_antisymm (hT.offDiag_nonpos q p hpq.symm) (not_lt.1 fun h' => h (Or.inr h'))⟩

/-- A voltage without energy takes equal values at joined points. -/
theorem eq_of_joined (hT : IsNetwork T) {v : X ⊕ Y → ℝ} (hv : energy T v = 0) {p q : X ⊕ Y}
    (h : Joined T p q) : v p = v q := by
  have hnn : ∀ a b : X ⊕ Y, 0 ≤ -T a b * ‖v a - v b‖ ^ 2 := by
    intro a b
    by_cases hab : a = b
    · simp [hab]
    · exact mul_nonneg (neg_nonneg.2 (hT.offDiag_nonpos a b hab)) (sq_nonneg _)
  have h0 : ∑ a, ∑ b, -T a b * ‖v a - v b‖ ^ 2 = 0 := by
    have := hT.energy_eq v
    linarith
  have hterm : ∀ a b, T a b < 0 → v a = v b := by
    intro a b hab
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => hnn a b).1 h0 a (Finset.mem_univ a)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hnn a b).1 h1 b (Finset.mem_univ b)
    have h3 := (mul_eq_zero.1 h2).resolve_left (neg_ne_zero.2 hab.ne)
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3))
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans (hbc.elim (hterm _ _) fun h => (hterm _ _ h).symm)

/-! ## The extension matrix -/

open Classical in
/-- `1` at the nodes that are not grounded, `0` at the others. -/
noncomputable def loose (T : Matrix (X ⊕ Y) (X ⊕ Y) ℝ) (y : Y) : ℝ :=
  if Grounded T (Sum.inr y) then 0 else 1

open Classical in
/-- The matrix of the linear system at the nodes. -/
noncomputable def nodeBlock (T : Matrix (X ⊕ Y) (X ⊕ Y) ℝ) : Matrix Y Y ℝ :=
  T.submatrix Sum.inr Sum.inr + diagonal (loose T)

omit [Fintype X] in
theorem nodeBlock_mulVec (v : Y → ℝ) (y : Y) :
    (nodeBlock T *ᵥ v) y = (∑ y', T (Sum.inr y) (Sum.inr y') * v y') + loose T y * v y := by
  classical
  rw [nodeBlock, add_mulVec, Pi.add_apply, mulVec_diagonal]
  rfl

theorem nodeBlock_injective (hT : IsNetwork T) {v : Y → ℝ} (hv : nodeBlock T *ᵥ v = 0) :
    v = 0 := by
  set w : X ⊕ Y → ℝ := Sum.elim 0 v with hw
  have hl : ∀ y, 0 ≤ loose T y := fun y => by unfold loose; split_ifs <;> norm_num
  have hsum : energy T w + ∑ y, loose T y * v y ^ 2 = 0 := by
    have h1 : energy T w = ∑ y, v y * ∑ y', T (Sum.inr y) (Sum.inr y') * v y' := by
      rw [energy, pairing_eq_dotProduct]
      simp [dotProduct, mulVec, hw, Fintype.sum_sum_type]
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun y _ => ?_
    have h2 := congrFun hv y
    rw [nodeBlock_mulVec, Pi.zero_apply] at h2
    linear_combination v y * h2
  have h3 : 0 ≤ ∑ y, loose T y * v y ^ 2 :=
    Finset.sum_nonneg fun y _ => mul_nonneg (hl y) (sq_nonneg _)
  have h4 := hT.energy_nonneg w
  have h5 : energy T w = 0 := by linarith
  have h6 : ∑ y, loose T y * v y ^ 2 = 0 := by linarith
  funext y
  by_cases hg : Grounded T (Sum.inr y)
  · obtain ⟨x, hx⟩ := hg
    simpa [hw] using eq_of_joined hT h5 hx
  · have h7 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ =>
      mul_nonneg (hl y) (sq_nonneg (v y))).1 h6 y (Finset.mem_univ y)
    simpa [loose, hg] using h7

open Classical in
/-- The matrix `H` of the extension. -/
noncomputable def ext (T : Matrix (X ⊕ Y) (X ⊕ Y) ℝ) : Matrix (X ⊕ Y) X ℝ :=
  fromRows 1 (-((nodeBlock T)⁻¹ * T.submatrix Sum.inr Sum.inl))

omit [Fintype X] in
open Classical in
theorem ext_inl (x x' : X) : ext T (Sum.inl x) x' = (1 : Matrix X X ℝ) x x' := rfl

open Classical in
theorem ext_mulVec_inl (f : X → ℝ) (x : X) : (ext T *ᵥ f) (Sum.inl x) = f x := by
  rw [ext, fromRows_mulVec, Sum.elim_inl, one_mulVec]

theorem mulVec_ext_inr (hT : IsNetwork T) (f : X → ℝ) (y : Y) :
    (T *ᵥ (ext T *ᵥ f)) (Sum.inr y) = 0 := by
  classical
  set B : Matrix Y X ℝ := T.submatrix Sum.inr Sum.inl with hB
  set v : Y → ℝ := -((nodeBlock T)⁻¹ *ᵥ (B *ᵥ f)) with hv
  have hdet : IsUnit (nodeBlock T).det := by
    refine (Matrix.isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 fun a b hab => ?_)
    exact sub_eq_zero.1 (nodeBlock_injective hT (by rw [mulVec_sub, hab, sub_self]))
  have hMv : nodeBlock T *ᵥ v = -(B *ᵥ f) := by
    rw [hv, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hext : ext T *ᵥ f = Sum.elim f v := by
    rw [ext, fromRows_mulVec, one_mulVec, neg_mulVec, ← mulVec_mulVec]
  have huv : (fun y => loose T y * v y) = 0 := by
    refine nodeBlock_injective hT (funext fun y' => ?_)
    rw [nodeBlock_mulVec, Pi.zero_apply]
    by_cases hg : Grounded T (Sum.inr y')
    · have h0 : ∀ z, T (Sum.inr y') (Sum.inr z) * (loose T z * v z) = 0 := by
        intro z
        by_cases hz : Grounded T (Sum.inr z)
        · simp [loose, hz]
        · rw [(eq_zero_of_grounded hT hz hg).2, zero_mul]
      rw [Finset.sum_eq_zero fun z _ => h0 z]
      simp [loose, hg]
    · have h0 : ∀ z, T (Sum.inr y') (Sum.inr z) * (loose T z * v z) =
          T (Sum.inr y') (Sum.inr z) * v z := by
        intro z
        by_cases hz : Grounded T (Sum.inr z)
        · simp [(eq_zero_of_grounded hT hg hz).1]
        · simp [loose, hz]
      have h1 : (B *ᵥ f) y' = 0 := Finset.sum_eq_zero fun x _ => by
        change T (Sum.inr y') (Sum.inl x) * f x = 0
        rw [(eq_zero_of_grounded hT hg (grounded_terminal x)).1, zero_mul]
      have h2 := congrFun hMv y'
      rw [nodeBlock_mulVec, Pi.neg_apply, h1, neg_zero] at h2
      rw [Finset.sum_congr rfl fun z _ => h0 z]
      simpa [loose, hg] using h2
  have h3 := congrFun hMv y
  rw [nodeBlock_mulVec, Pi.neg_apply, show loose T y * v y = 0 from congrFun huv y,
    add_zero] at h3
  have h4 : (T *ᵥ Sum.elim f v) (Sum.inr y) =
      (B *ᵥ f) y + ∑ y', T (Sum.inr y) (Sum.inr y') * v y' := by
    simp [mulVec, dotProduct, Fintype.sum_sum_type, hB]
  rw [hext, h4, h3, add_neg_cancel]

/-- `Elim(T)`. -/
noncomputable def elim (T : Matrix (X ⊕ Y) (X ⊕ Y) ℝ) : Matrix X X ℝ :=
  (T * ext T).submatrix Sum.inl id

theorem mul_ext_inr (hT : IsNetwork T) (y : Y) (x : X) : (T * ext T) (Sum.inr y) x = 0 := by
  classical
  have h := mulVec_ext_inr hT (Pi.single x 1) y
  rwa [mulVec_mulVec, mulVec_single_one] at h

theorem elim_mulVec (f : X → ℝ) (x : X) : (elim T *ᵥ f) x = (T *ᵥ (ext T *ᵥ f)) (Sum.inl x) := by
  rw [mulVec_mulVec]
  rfl

theorem isNodeExtension_ext (hT : IsNetwork T) (f : X → ℝ) : IsNodeExtension T f (ext T *ᵥ f) :=
  ⟨ext_mulVec_inl f, mulVec_ext_inr hT f⟩

theorem isElimination_elim (hT : IsNetwork T) : IsElimination T (elim T) := fun f =>
  ⟨ext T *ᵥ f, isNodeExtension_ext hT f, elim_mulVec f⟩

/-- All extensions of `f` give the same current at the terminals. -/
theorem mulVec_inl_of_extension (hT : IsNetwork T) {f : X → ℝ} {fh : X ⊕ Y → ℝ}
    (h : IsNodeExtension T f fh) (x : X) : (T *ᵥ fh) (Sum.inl x) = (elim T *ᵥ f) x := by
  set w := fh - ext T *ᵥ f with hw
  have hwl : ∀ x, w (Sum.inl x) = 0 := fun x => by
    rw [hw, Pi.sub_apply, h.eq_terminal, ext_mulVec_inl, sub_self]
  have hwr : ∀ y, (T *ᵥ w) (Sum.inr y) = 0 := fun y => by
    rw [hw, mulVec_sub, Pi.sub_apply, mulVec_ext_inr hT, sub_zero]
    exact h.eq_zero y
  have hE : energy T w = 0 := by
    rw [energy, pairing_eq_dotProduct]
    refine Finset.sum_eq_zero fun p _ => ?_
    rcases p with x | y
    · rw [hwl, zero_mul]
    · rw [hwr, mul_zero]
  have h1 : (T *ᵥ w) (Sum.inl x) = 0 := by
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hq : Grounded T q
    · obtain ⟨x', hx'⟩ := hq
      rw [eq_of_joined hT hE hx', hwl, mul_zero]
    · change T (Sum.inl x) q * w q = 0
      rw [(eq_zero_of_grounded hT hq (grounded_terminal x)).2, zero_mul]
  rw [hw, mulVec_sub, Pi.sub_apply, ← elim_mulVec] at h1
  exact sub_eq_zero.1 h1

theorem eq_elim (hT : IsNetwork T) {Λ : Matrix X X ℝ} (h : IsElimination T Λ) : Λ = elim T := by
  refine mulVec_injective (funext fun f => funext fun x => ?_)
  obtain ⟨fh, hfh, hx⟩ := h f
  rw [hx x, mulVec_inl_of_extension hT hfh]

/-! ## Maximum principle -/

/-- An extension is below `r` if `f` is, and if it is below `r` at the nodes that are not
grounded. -/
theorem le_of_extension (hT : IsNetwork T) [Nonempty X] {f : X → ℝ} {fh : X ⊕ Y → ℝ}
    (h : IsNodeExtension T f fh) {r : ℝ} (hf : ∀ x, f x ≤ r)
    (hl : ∀ p, ¬Grounded T p → fh p ≤ r) (p : X ⊕ Y) : fh p ≤ r := by
  classical
  have : Nonempty (X ⊕ Y) := ⟨Sum.inl (Classical.arbitrary X)⟩
  obtain ⟨p0, hp0⟩ := Finite.exists_max fh
  refine (hp0 p).trans (not_lt.1 fun hlt => ?_)
  set S : Finset (X ⊕ Y) := Finset.univ.filter fun q => fh q = fh p0 with hS
  have hmem : ∀ q, q ∈ S ↔ fh q = fh p0 := fun q => by simp [hS]
  have hout : ∀ a ∈ S, ∀ b ∈ Sᶜ, T a b = 0 := by
    intro a ha b hb
    have ha' := (hmem a).1 ha
    rcases a with x | y
    · rw [h.eq_terminal] at ha'
      linarith [hf x]
    have h0 : ∑ q, T (Sum.inr y) q * (fh q - fh p0) = 0 := by
      have h1 : ∑ q, T (Sum.inr y) q * fh q = 0 := by
        simpa only [smul_eq_mul] using h.eq_zero y
      simp only [mul_sub, Finset.sum_sub_distrib, h1, ← Finset.sum_mul, hT.row_sum, zero_mul,
        sub_zero]
    have h2 : ∀ q ∈ Finset.univ, 0 ≤ T (Sum.inr y) q * (fh q - fh p0) := by
      intro q _
      by_cases hq : Sum.inr y = q
      · rw [← hq, ha', sub_self, mul_zero]
      · exact mul_nonneg_of_nonpos_of_nonpos (hT.offDiag_nonpos _ _ hq)
          (sub_nonpos.2 (hp0 q))
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg h2).1 h0 b (Finset.mem_univ b)
    have hb' : fh b ≠ fh p0 := fun e => (Finset.mem_compl.1 hb) ((hmem b).2 e)
    exact (mul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 hb')
  have hin : ∀ a ∈ Sᶜ, ∀ b ∈ S, T a b = 0 := by
    have hbal : ∑ b ∈ S, ∑ a ∈ Sᶜ, T a b = 0 := by
      have h1 : ∑ a ∈ S, ∑ b ∈ S, T a b + ∑ a ∈ S, ∑ b ∈ Sᶜ, T a b = 0 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun a _ => by rw [Finset.sum_add_sum_compl, hT.row_sum]
      have h2 : ∑ b ∈ S, ∑ a ∈ S, T a b + ∑ b ∈ S, ∑ a ∈ Sᶜ, T a b = 0 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun b _ => by rw [Finset.sum_add_sum_compl, hT.col_sum]
      have h3 : ∑ a ∈ S, ∑ b ∈ Sᶜ, T a b = 0 :=
        Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero (hout a ha)
      have h4 : ∑ a ∈ S, ∑ b ∈ S, T a b = ∑ b ∈ S, ∑ a ∈ S, T a b := Finset.sum_comm
      linarith
    intro a ha b hb
    have hnp : ∀ b ∈ S, ∀ a ∈ Sᶜ, T a b ≤ 0 := fun b hb a ha =>
      hT.offDiag_nonpos a b fun e => (Finset.mem_compl.1 ha) (e ▸ hb)
    have h1 := (Finset.sum_eq_zero_iff_of_nonpos fun b hb =>
      Finset.sum_nonpos (hnp b hb)).1 hbal b hb
    exact (Finset.sum_eq_zero_iff_of_nonpos (hnp b hb)).1 h1 a ha
  have hstep : ∀ a b, Relation.SymmGen (fun a b => T a b < 0) a b → a ∈ S → b ∈ S := by
    intro a b hab ha
    by_contra hb
    have hb' := Finset.mem_compl.2 hb
    rcases hab with h' | h'
    · rw [hout a ha b hb'] at h'
      exact lt_irrefl _ h'
    · rw [hin b hb' a ha] at h'
      exact lt_irrefl _ h'
  have hclosed : ∀ q, Joined T p0 q → q ∈ S := by
    intro q hq
    induction hq with
    | refl => exact (hmem _).2 rfl
    | tail _ hbc ih => exact hstep _ _ hbc ih
  have hng : ¬Grounded T p0 := by
    rintro ⟨x, hx⟩
    have h1 := (hmem _).1 (hclosed _ hx)
    rw [h.eq_terminal] at h1
    linarith [hf x]
  exact not_lt.2 (hl p0 hng) hlt

open Classical in
theorem exists_extension_bounded (hT : IsNetwork T) [Nonempty X] (f : X → ℝ) :
    ∃ fh, IsNodeExtension T f fh ∧
      ∀ r r' : ℝ, (∀ x, r ≤ f x ∧ f x ≤ r') → ∀ q, r ≤ fh q ∧ fh q ≤ r' := by
  set c := f (Classical.arbitrary X) with hc
  set g := ext T *ᵥ f with hg
  set fh : X ⊕ Y → ℝ := fun p => if Grounded T p then g p else c with hfh
  have hext : IsNodeExtension T f fh := by
    constructor
    · intro x
      simp only [hfh, ite_eq_left (grounded_terminal (T := T) x)]
      exact ext_mulVec_inl f x
    · intro y
      simp only [smul_eq_mul]
      by_cases hy : Grounded T (Sum.inr y)
      · rw [← mulVec_ext_inr hT f y]
        refine Finset.sum_congr rfl fun q _ => ?_
        change T (Sum.inr y) q * fh q = T (Sum.inr y) q * g q
        by_cases hq : Grounded T q
        · simp only [hfh, ite_eq_left hq]
        · rw [(eq_zero_of_grounded hT hq hy).2, zero_mul, zero_mul]
      · have h1 : ∀ q, T (Sum.inr y) q * fh q = T (Sum.inr y) q * c := by
          intro q
          by_cases hq : Grounded T q
          · rw [(eq_zero_of_grounded hT hy hq).1, zero_mul, zero_mul]
          · simp only [hfh, ite_eq_right hq]
        rw [Finset.sum_congr rfl fun q _ => h1 q, ← Finset.sum_mul, hT.row_sum, zero_mul]
  refine ⟨fh, hext, fun r r' hr q => ?_⟩
  have hfl : ∀ p, ¬Grounded T p → fh p = c := fun p hp => by simp only [hfh, ite_eq_right hp]
  constructor
  · have hneg : IsNodeExtension T (-f) (-fh) :=
      ⟨fun x => by simp [hext.eq_terminal], fun y => by
        simp only [Pi.neg_apply, smul_neg, Finset.sum_neg_distrib, hext.eq_zero, neg_zero]⟩
    have h := le_of_extension hT hneg (r := -r) (fun x => neg_le_neg (hr x).1)
      (fun p hp => by
        rw [Pi.neg_apply, hfl p hp]
        exact neg_le_neg (hr _).1) q
    exact neg_le_neg_iff.1 h
  · exact le_of_extension hT hext (fun x => (hr x).2)
      (fun p hp => (hfl p hp).le.trans (hr _).2) q

/-! ## The properties of `Elim(T)` -/

theorem isNetwork_elim (hT : IsNetwork T) : IsNetwork (elim T) := by
  classical
  refine ⟨fun x x' hx => ?_, fun x => ?_, fun x' => ?_⟩
  · have : Nonempty X := ⟨x⟩
    obtain ⟨fh, hfh, hb⟩ := exists_extension_bounded hT (Pi.single x' (1 : ℝ) : X → ℝ)
    have hb' := hb 0 1 fun z => by
      rcases eq_or_ne z x' with h | h
      · rw [h, Pi.single_eq_same]
        norm_num
      · rw [Pi.single_eq_of_ne h]
        norm_num
    have h1 := mulVec_inl_of_extension hT hfh x
    rw [mulVec_single_one, col_apply] at h1
    rw [← h1]
    refine Finset.sum_nonpos fun q _ => ?_
    by_cases hq : Sum.inl x = q
    · rw [← hq, hfh.eq_terminal, Pi.single_eq_of_ne hx, mul_zero]
    · exact mul_nonpos_of_nonpos_of_nonneg (hT.offDiag_nonpos _ _ hq) (hb' q).1
  · have h1 : IsNodeExtension T (fun _ : X => (1 : ℝ)) (fun _ => 1) :=
      ⟨fun _ => rfl, fun y => by simp [hT.row_sum]⟩
    have h2 := mulVec_inl_of_extension hT h1 x
    simp only [mulVec, dotProduct, mul_one, hT.row_sum] at h2
    exact h2.symm
  · have h1 : ∑ p, (T * ext T) p x' = 0 := by
      simp only [mul_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun q _ => by rw [← Finset.sum_mul, hT.col_sum, zero_mul]
    rw [Fintype.sum_sum_type] at h1
    simpa [mul_ext_inr hT, elim] using h1

theorem elim_transpose (hT : IsNetwork T) : elim Tᵀ = (elim T)ᵀ := by
  classical
  have key : ∀ {S S' : Matrix (X ⊕ Y) (X ⊕ Y) ℝ}, IsNetwork S →
      (ext S')ᵀ * (S * ext S) = elim S := by
    intro S S' hS
    ext x x'
    rw [mul_apply, Fintype.sum_sum_type]
    simp only [mul_ext_inr hS, mul_zero, Finset.sum_const_zero, add_zero, transpose_apply, ext_inl,
      one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  have h1 := congrArg Matrix.transpose (key (S := T) (S' := Tᵀ) hT)
  rw [transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc,
    key (S := Tᵀ) (S' := T) hT.transpose] at h1
  exact h1

/-! ## Vector voltages -/

variable {m : ℕ}

theorem exists_extension_volt (hT : IsNetwork T) (f : X → Volt m) :
    ∃ fh, IsNodeExtension T f fh := by
  refine ⟨fun q => ∑ x, ext T q x • f x, fun x => ?_, fun y => ?_⟩
  · classical
    simp [ext_inl, one_apply, ite_smul]
  · simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [← Finset.sum_smul, ← mul_apply, mul_ext_inr hT, zero_smul]

theorem sum_smul_of_extension (hT : IsNetwork T) {f : X → Volt m} {fh : X ⊕ Y → Volt m}
    (h : IsNodeExtension T f fh) (x : X) :
    ∑ q, T (Sum.inl x) q • fh q = ∑ x', elim T x x' • f x' := by
  refine PiLp.ext fun i => ?_
  have hi : IsNodeExtension T (fun x => f x i) (fun q => fh q i) := by
    refine ⟨fun x => by rw [h.eq_terminal], fun y => ?_⟩
    simpa using congrArg (fun v : Volt m => v i) (h.eq_zero y)
  simpa [mulVec, dotProduct] using mulVec_inl_of_extension hT hi x

theorem pairing_eq_sum_inner {Z : Type*} [Fintype Z] (M : Matrix Z Z ℝ) (a b : Z → Volt m) :
    pairing M a b = ∑ p, inner ℝ (a p) (∑ q, M p q • b q) := by
  simp only [pairing, inner_sum, real_inner_smul_right]

theorem pairing_of_extension (hT : IsNetwork T) {f : X → Volt m} {fh : X ⊕ Y → Volt m}
    (h : IsNodeExtension T f fh) (g : X ⊕ Y → Volt m) :
    pairing T g fh = pairing (elim T) (fun x => g (Sum.inl x)) f := by
  rw [pairing_eq_sum_inner, pairing_eq_sum_inner, Fintype.sum_sum_type]
  simp only [h.eq_zero, inner_zero_right, Finset.sum_const_zero, add_zero,
    sum_smul_of_extension hT h]

/-! ## Borel measurability -/

section Measurable

variable {α Z : Type*} [MeasurableSpace α] [Fintype Z] [DecidableEq Z]

theorem measurable_det {M : α → Matrix Z Z ℝ} (h : ∀ i j, Measurable fun a => M a i j) :
    Measurable fun a => (M a).det := by
  simp only [det_apply]
  exact Finset.measurable_sum _ fun σ _ =>
    (Finset.measurable_prod _ fun i _ => h _ _).const_smul _

theorem measurable_inv_entry {M : α → Matrix Z Z ℝ} (h : ∀ i j, Measurable fun a => M a i j)
    (i j : Z) : Measurable fun a => (M a)⁻¹ i j := by
  simp only [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
  refine (measurable_det h).inv.mul (measurable_det fun k l => ?_)
  simp only [updateRow_apply]
  split_ifs
  · exact measurable_const
  · exact h k l

end Measurable

theorem measurable_loose (y : Y) :
    Measurable fun T : Matrix (X ⊕ Y) (X ⊕ Y) ℝ => loose T y := by
  classical
  let S : Matrix (X ⊕ Y) (X ⊕ Y) ℝ → (X ⊕ Y → X ⊕ Y → Prop) := fun T a b => T a b < 0
  have hS : Measurable S := by
    refine Measurable.of_eval fun a => Measurable.of_eval fun b => ?_
    refine measurableSet_setOfPred.1 (measurableSet_lt ?_ measurable_const)
    exact (measurable_pi_apply b).comp (measurable_pi_apply a)
  let g : (X ⊕ Y → X ⊕ Y → Prop) → ℝ := fun s =>
    if ∃ x, Relation.ReflTransGen (Relation.SymmGen s) (Sum.inr y) (Sum.inl x) then 0 else 1
  have h : (fun T : Matrix (X ⊕ Y) (X ⊕ Y) ℝ => loose T y) = g ∘ S :=
    funext fun T => if_congr Iff.rfl rfl rfl
  rw [h]
  exact (measurable_of_finite g).comp hS

theorem measurable_elim : Measurable (elim : Matrix (X ⊕ Y) (X ⊕ Y) ℝ → Matrix X X ℝ) := by
  classical
  have hentry : ∀ a b : X ⊕ Y,
      Measurable fun T : Matrix (X ⊕ Y) (X ⊕ Y) ℝ => T a b := fun a b =>
    (measurable_pi_apply b).comp (measurable_pi_apply a)
  have hblock : ∀ i j : Y,
      Measurable fun T : Matrix (X ⊕ Y) (X ⊕ Y) ℝ => nodeBlock T i j := by
    intro i j
    simp only [nodeBlock, Matrix.add_apply, submatrix_apply, diagonal_apply]
    refine (hentry _ _).add ?_
    split_ifs
    · exact measurable_loose i
    · exact measurable_const
  have hext : ∀ (q : X ⊕ Y) (x : X),
      Measurable fun T : Matrix (X ⊕ Y) (X ⊕ Y) ℝ => ext T q x := by
    rintro (x' | y) x
    · simp only [ext_inl]
      exact measurable_const
    · change Measurable fun T : Matrix (X ⊕ Y) (X ⊕ Y) ℝ =>
        -∑ y', (nodeBlock T)⁻¹ y y' * T (Sum.inr y') (Sum.inl x)
      exact (Finset.measurable_sum _ fun y' _ =>
        (measurable_inv_entry hblock y y').mul (hentry _ _)).neg
  refine Measurable.of_eval fun x => Measurable.of_eval fun x' => ?_
  change Measurable fun T : Matrix (X ⊕ Y) (X ⊕ Y) ℝ => ∑ q, T (Sum.inl x) q * ext T q x'
  exact Finset.measurable_sum _ fun q _ => (hentry _ _).mul (hext q x')

end CellA.Elimination

open CellA.Elimination in
theorem Elimination.proof : Elimination.Stmt := by
  intro X Y _ _
  refine ⟨fun T hT => ⟨fun hX f => ?_, ⟨elim T, isElimination_elim hT, fun Λ h => eq_elim hT h⟩,
    fun Λ hΛ => ?_⟩, elim, measurable_elim, fun T hT => isElimination_elim hT⟩
  · exact exists_extension_bounded hT f
  obtain rfl := eq_elim hT hΛ
  refine ⟨isNetwork_elim hT, ?_, fun m f => ⟨exists_extension_volt hT f, fun fh hfh => ?_⟩⟩
  · rw [← elim_transpose hT]
    exact isElimination_elim hT.transpose
  refine ⟨?_, fun g => pairing_of_extension hT hfh g⟩
  have h : (fun x => fh (Sum.inl x)) = f := funext hfh.eq_terminal
  rw [energy, pairing_of_extension hT hfh, h, energy]

end HDHC
