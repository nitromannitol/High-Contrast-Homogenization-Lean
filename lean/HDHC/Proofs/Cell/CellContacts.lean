module

public import HDHC.Statements.Cell.CellContacts
public import HDHC.Proofs.Cell.TraceUnique.Faces

/-!
# `CellContacts`: the squares on the faces of a cube are a contact system

Target `HDHC.CellContacts.Stmt`.

The squares of one face are, in the coordinates of the face, the cells of a grid. Each has area
`(3^{-n} side)^{d-1}`, and they are disjoint, so their total area is that of the face.
-/

public section

open MeasureTheory Set

namespace HDHC

open TraceBasic

namespace CellContactsProof

variable {d n : ℕ}

/-- The square of the terminal `x` in the coordinates of its face. -/
private def base (Q : Cube d) (x : Terminal d n) : Set ({j : Fin d // j ≠ x.dir} → ℝ) :=
  univ.pi fun j => Ioo (Q.toBox.lo j + (x.idx j : ℕ) * (Q.side * mesh n))
    (Q.toBox.lo j + ((x.idx j : ℕ) + 1) * (Q.side * mesh n))

private theorem mem_square (Q : Cube d) (x : Terminal d n) (y : Vec d) :
    y ∈ Q.square x ↔
      y x.dir = faceVal Q.toBox x.dir x.positive ∧ faceProj x.dir y ∈ base Q x := by
  have h1 : Q.position x x.dir = faceVal Q.toBox x.dir x.positive := by
    cases h : x.positive <;>
      simp [Cube.position, Terminal.point, Terminal.sign, faceVal, Cube.toBox, h] <;> ring
  have h2 : ∀ (j : Fin d) (h : j ≠ x.dir), |y j - Q.position x j| < Q.side * mesh n / 2 ↔
      y j ∈ Ioo (Q.toBox.lo j + (x.idx ⟨j, h⟩ : ℕ) * (Q.side * mesh n))
        (Q.toBox.lo j + ((x.idx ⟨j, h⟩ : ℕ) + 1) * (Q.side * mesh n)) := by
    intro j h
    have hp : Q.position x j = Q.toBox.lo j + (x.idx ⟨j, h⟩ : ℕ) * (Q.side * mesh n) +
        Q.side * mesh n / 2 := by
      simp [Cube.position, Terminal.point, Cube.toBox, h]
      ring
    rw [abs_sub_lt_iff, hp, mem_Ioo]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  change (_ ∧ _) ↔ _
  rw [h1]
  refine and_congr_right' ?_
  constructor
  · exact fun h j _ => (h2 j.1 j.2).1 (h j.1 j.2)
  · exact fun h j hj => (h2 j hj).2 (h ⟨j, hj⟩ trivial)

private theorem measurableSet_square (Q : Cube d) (x : Terminal d n) :
    MeasurableSet (Q.square x) := by
  have h : Q.square x = {y | y x.dir = faceVal Q.toBox x.dir x.positive} ∩
      faceProj x.dir ⁻¹' base Q x := by
    ext y; exact mem_square Q x y
  rw [h]
  exact (measurableSet_eq_fun (measurable_pi_apply _) measurable_const).inter
    ((MeasurableSet.univ_pi fun _ => measurableSet_Ioo).preimage
      (contDiff_faceProj x.dir).continuous.measurable)

private theorem step_le (Q : Cube d) (hQ : 0 < Q.side) (j : Fin d) (k : Fin (3 ^ n)) :
    Q.toBox.lo j ≤ Q.toBox.lo j + (k : ℕ) * (Q.side * mesh n) ∧
      Q.toBox.lo j + ((k : ℕ) + 1) * (Q.side * mesh n) ≤ Q.toBox.hi j := by
  have hm : 0 < mesh n := by unfold mesh; positivity
  have hk : ((k : ℕ) : ℝ) + 1 ≤ 3 ^ n := by
    have h : (k : ℕ) + 1 ≤ 3 ^ n := k.2
    exact_mod_cast h
  have h1 : ((k : ℕ) + 1 : ℝ) * (Q.side * mesh n) ≤ Q.side := by
    calc ((k : ℕ) + 1 : ℝ) * (Q.side * mesh n) ≤ 3 ^ n * (Q.side * mesh n) :=
          mul_le_mul_of_nonneg_right hk (by positivity)
      _ = Q.side := by unfold mesh; field_simp
  refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
  have e : Q.toBox.hi j = Q.toBox.lo j + Q.side := by simp [Cube.toBox]; ring
  rw [e]
  linarith

private theorem base_subset (Q : Cube d) (hQ : 0 < Q.side) (x : Terminal d n) :
    base Q x ⊆ Q.toBox.faceBase x.dir := fun _ hy j _ =>
  have h := step_le Q hQ j.1 (x.idx j)
  ⟨h.1.trans_lt (hy j trivial).1, (hy j trivial).2.trans_le h.2⟩

private theorem nondeg (Q : Cube d) (hQ : 0 < Q.side) : Q.toBox.IsNondegenerate := fun i => by
  simp only [Cube.toBox]; linarith

/-- The face of the terminal sees the square as `base`; the other faces do not see it. -/
private theorem faceMeasure_square (Q : Cube d) (hQ : 0 < Q.side) (x : Terminal d n)
    (i : Fin d) (b : Bool) :
    Q.toBox.faceMeasure i (faceVal Q.toBox i b) (Q.square x) =
      if (i, b) = (x.dir, x.positive) then volume (base Q x) else 0 := by
  rw [Box.faceMeasure, Measure.map_apply (measurable_facePoint _ _) (measurableSet_square Q x),
    Measure.restrict_apply ((measurableSet_square Q x).preimage (measurable_facePoint _ _))]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    congr 1
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_square, facePoint_self, faceProj_facePoint,
      true_and]
    exact ⟨fun h => h.1, fun h => ⟨h, base_subset Q hQ x h⟩⟩
  · refine measure_mono_null (fun y hy => ?_) measure_empty
    obtain ⟨hy1, hy2⟩ := hy
    rw [mem_preimage, mem_square] at hy1
    by_cases hi : i = x.dir
    · subst hi
      rw [facePoint_self] at hy1
      have hb : b ≠ x.positive := fun hb => h (by rw [hb])
      have hne := (nondeg Q hQ x.dir).ne
      have he := hy1.1
      cases b <;> cases hp : x.positive <;> simp_all [faceVal, Ne.symm]
    · have h3 := base_subset Q hQ x hy1.2 ⟨i, hi⟩ trivial
      change facePoint i (faceVal Q.toBox i b) y i ∈ Ioo (Q.toBox.lo i) (Q.toBox.hi i) at h3
      rw [facePoint_self] at h3
      cases b <;> simp [faceVal] at h3

private theorem volume_base (Q : Cube d) (hQ : 0 < Q.side) (x : Terminal d n) :
    volume (base Q x) = ENNReal.ofReal ((Q.side * mesh n) ^ (d - 1)) := by
  have hm : 0 < mesh n := by unfold mesh; positivity
  have h : ∀ j : {j : Fin d // j ≠ x.dir},
      Q.toBox.lo j + ((x.idx j : ℕ) + 1) * (Q.side * mesh n) -
        (Q.toBox.lo j + (x.idx j : ℕ) * (Q.side * mesh n)) = Q.side * mesh n := fun _ => by ring
  rw [base, Real.volume_pi_Ioo]
  simp only [h]
  rw [Finset.prod_const, Finset.card_univ, ENNReal.ofReal_pow (by positivity)]
  simp [Fintype.card_subtype_compl]

private theorem surface_square (Q : Cube d) (hQ : 0 < Q.side) (x : Terminal d n) :
    Q.toBox.surface (Q.square x) = ENNReal.ofReal ((Q.side * mesh n) ^ (d - 1)) := by
  rw [surface_eq_sum, Measure.finsetSum_apply]
  simp only [faceMeasure_square Q hQ, Prod.mk.eta]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, volume_base Q hQ]

private theorem disjoint_square (Q : Cube d) (hQ : 0 < Q.side) :
    Pairwise fun x y : Terminal d n => Disjoint (Q.square x) (Q.square y) := by
  intro x y hxy
  refine disjoint_left.2 fun z hx hy => hxy ?_
  rw [mem_square] at hx hy
  obtain ⟨i, b, k⟩ := x
  obtain ⟨i', b', k'⟩ := y
  have hstep : 0 < Q.side * mesh n := by unfold mesh; positivity
  by_cases hi : i = i'
  · subst hi
    have hb : b = b' := by
      have h := hx.1.symm.trans hy.1
      have hne := (nondeg Q hQ i).ne
      cases b <;> cases b' <;> simp_all [faceVal, Ne.symm]
    subst hb
    have hk : k = k' := by
      funext j
      have h1 := hx.2 j trivial
      have h2 := hy.2 j trivial
      have h3 : ((k j : ℕ) : ℝ) < (k' j : ℕ) + 1 := by
        refine lt_of_mul_lt_mul_right ?_ hstep.le
        linarith [h1.1, h2.2]
      have h4 : ((k' j : ℕ) : ℝ) < (k j : ℕ) + 1 := by
        refine lt_of_mul_lt_mul_right ?_ hstep.le
        linarith [h2.1, h1.2]
      have h5 : (k j : ℕ) < (k' j : ℕ) + 1 := by exact_mod_cast h3
      have h6 : (k' j : ℕ) < (k j : ℕ) + 1 := by exact_mod_cast h4
      exact Fin.ext (by omega)
    rw [hk]
  · have h1 := base_subset Q hQ _ hy.2 ⟨i, hi⟩ trivial
    have h2 : z i ∈ Ioo (Q.toBox.lo i) (Q.toBox.hi i) := h1
    rw [hx.1] at h2
    cases b <;> simp [faceVal] at h2

private theorem cover_face (Q : Cube d) (hQ : 0 < Q.side) (i : Fin d) (b : Bool) :
    Q.toBox.faceMeasure i (faceVal Q.toBox i b) (⋃ x : Terminal d n, Q.square x)ᶜ = 0 := by
  set μ := Q.toBox.faceMeasure i (faceVal Q.toBox i b) with hμ
  have : IsFiniteMeasure μ := Q.toBox.isFiniteMeasure_faceMeasure _ _
  have hm : 0 < mesh n := by unfold mesh; positivity
  let t : ({j : Fin d // j ≠ i} → Fin (3 ^ n)) → Set (Vec d) := fun k => Q.square ⟨i, b, k⟩
  have ht : ∀ k, μ (t k) = ENNReal.ofReal ((Q.side * mesh n) ^ (d - 1)) := fun k => by
    rw [hμ, faceMeasure_square Q hQ ⟨i, b, k⟩]
    simp only [↓reduceIte]
    exact volume_base Q hQ _
  have hU : μ (⋃ k, t k) = μ univ := by
    rw [measure_iUnion (fun k l hkl => disjoint_square Q hQ
      (fun h => hkl (by cases h; rfl))) fun k => measurableSet_square Q _, tsum_fintype]
    change ∑ k, μ (t k) = μ univ
    simp only [ht]
    have hside : ∀ j : {j : Fin d // j ≠ i}, Q.toBox.hi j - Q.toBox.lo j = Q.side := fun j => by
      simp [Cube.toBox]
    rw [hμ, Box.faceMeasure_univ]
    simp only [hside]
    rw [Finset.sum_const, Finset.prod_const, Finset.card_univ, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_pow hQ.le]
    have hc : Fintype.card {j : Fin d // j ≠ i} = d - 1 := by simp [Fintype.card_subtype_compl]
    rw [hc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    push_cast
    rw [← mul_pow]
    congr 1
    unfold mesh
    field_simp
  have h0 : μ (⋃ k, t k)ᶜ = 0 := by
    rw [measure_compl (MeasurableSet.iUnion fun k => measurableSet_square Q _)
      (measure_ne_top _ _), hU, tsub_self]
  refine measure_mono_null (compl_subset_compl.2 ?_) h0
  exact iUnion_subset fun k => subset_iUnion (fun x : Terminal d n => Q.square x) ⟨i, b, k⟩

end CellContactsProof

open CellContactsProof in
theorem CellContacts.proof : CellContacts.Stmt := by
  intro d Q hQ n σ hσ
  have hm : 0 < mesh n := by unfold mesh; positivity
  refine ⟨⟨measurableSet_square Q, fun x => ?_, disjoint_square Q hQ, ?_, fun _ => hσ⟩,
    fun x => ?_⟩
  · change 0 < Q.toBox.surface (Q.square x)
    rw [surface_square Q hQ, ENNReal.ofReal_pos]
    positivity
  · change Q.toBox.surface (⋃ x : Terminal d n, Q.square x)ᶜ = 0
    rw [surface_eq_sum, Measure.finsetSum_apply]
    exact Finset.sum_eq_zero fun p _ => cover_face Q hQ p.1 p.2
  · rw [measureReal_def, surface_square Q hQ, ENNReal.toReal_ofReal (by positivity), contactArea,
      mul_pow, mul_comm]

end HDHC
