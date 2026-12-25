module

public import HDHC.Defs.Three.Change
public import HDHC.Proofs.Compact.EllipsoidCells
public import HDHC.Proofs.Compact.LocalMinimum.Region
public import HDHC.Proofs.Three.EllipsoidExit.Shape
public import HDHC.Proofs.Three.LongRecord.Constants

/-!
# Repeated enlargements by ellipsoids

Two enlargements and a neighborhood of cells are contained in one enlargement with the factor `Γ₁ +
Γ₂ + 3 d`.
-/

@[expose] public section

open Matrix

namespace HDHC.EllChange

variable {d : ℕ}

theorem mem_enlargeCells {L : Mat d} {D : Set (Fin d → ℤ)} {z : Fin d → ℤ} :
    z ∈ enlargeCells L D ↔
      ∃ z' ∈ D, ∃ y ∈ closedCell d, intVec z + y ∈ ellipsoid (intVec z') L := by
  simp only [enlargeCells, cellsMeeting, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨y, hy, z', hz', h⟩
    exact ⟨z', hz', y, hy, h⟩
  · rintro ⟨z', hz', y, hy, h⟩
    exact ⟨y, hy, z', hz', h⟩

theorem enlargeCells_mono (A : Mat d) (D : Set (Fin d → ℤ)) {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) :
    enlargeCells (a • A) D ⊆ enlargeCells (b • A) D := by
  intro z hz
  obtain ⟨z', hz', y, hy, hm⟩ := mem_enlargeCells.1 hz
  exact mem_enlargeCells.2 ⟨z', hz', y, hy, ellipsoid_smul_subset _ A ha h hm⟩

/-- Two enlargements are contained in one. -/
theorem enlargeCells_comp {L : Mat d} (hL : L.PosDef) (hr : HasRadiusGE L 1)
    (D : Set (Fin d → ℤ)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    enlargeCells (a • L) (enlargeCells (b • L) D) ⊆ enlargeCells ((a + b + d) • L) D := by
  intro z hz
  obtain ⟨z₁, hz₁, y, hy, w, hw, hm⟩ := mem_enlargeCells.1 hz
  obtain ⟨z₂, hz₂, y₁, hy₁, w₁, hw₁, hm₁⟩ := mem_enlargeCells.1 hz₁
  refine mem_enlargeCells.2 ⟨z₂, hz₂, y, hy, ?_⟩
  have hab : 0 < a + b := by linarith
  have h1 : intVec z₂ + ((a + b) • L) *ᵥ ((a + b)⁻¹ • (a • w + b • w₁)) ∈
      ellipsoid (intVec z₂) ((a + b) • L) := by
    refine ⟨_, ?_, rfl⟩
    have h2 : ∀ v : Vec d, vecNormSq v < 1 → ‖WithLp.toLp 2 v‖ < 1 := fun v hv => by
      rw [← sq_lt_one_iff₀ (norm_nonneg _), norm_toLp_sq]; exact hv
    rw [← norm_toLp_sq]
    refine (sq_lt_one_iff₀ (norm_nonneg _)).2 ?_
    have e : WithLp.toLp 2 ((a + b)⁻¹ • (a • w + b • w₁)) =
        (a + b)⁻¹ • (a • WithLp.toLp 2 w + b • WithLp.toLp 2 w₁) := rfl
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ hab, mul_one]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]
    have := mul_lt_mul_of_pos_left (h2 w hw) ha
    have := mul_lt_mul_of_pos_left (h2 w₁ hw₁) hb
    linarith
  refine mem_ellipsoid_add hL hr hab (Nat.cast_nonneg d) h1 ?_
  have h3 : intVec z + y - (intVec z₂ + ((a + b) • L) *ᵥ ((a + b)⁻¹ • (a • w + b • w₁))) =
      -y₁ := by
    have e : ((a + b) • L) *ᵥ ((a + b)⁻¹ • (a • w + b • w₁)) = a • (L *ᵥ w) + b • (L *ᵥ w₁) := by
      rw [mulVec_smul, smul_mulVec, smul_smul, inv_mul_cancel₀ hab.ne', one_smul, mulVec_add,
        mulVec_smul, mulVec_smul]
    rw [hm, e, eq_sub_of_add_eq hm₁, smul_mulVec, smul_mulVec]
    abel
  rw [h3]
  have hd2 : (d : ℝ) * (1 / 2) ^ 2 ≤ (d : ℝ) ^ 2 := by
    have : (d : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero d
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  exact (HDHC.vecNormSq_le_of_abs_le fun i => by
    rw [Pi.neg_apply, abs_neg]; exact hy₁ i).trans hd2

/-- A neighborhood of an enlargement is contained in a larger one. -/
theorem latticeBox_enlargeCells {L : Mat d} (hL : L.PosDef) (hr : HasRadiusGE L 1)
    (D : Set (Fin d → ℤ)) {a : ℝ} (ha : 0 < a) {k : ℕ} {z z' : Fin d → ℤ}
    (hz : z ∈ enlargeCells (a • L) D) (hz' : z' ∈ latticeBox k z) :
    z' ∈ enlargeCells ((a + k * d) • L) D := by
  obtain ⟨z₁, hz₁, y, hy, hm⟩ := mem_enlargeCells.1 hz
  refine mem_enlargeCells.2 ⟨z₁, hz₁, y, hy, ?_⟩
  refine mem_ellipsoid_add hL hr ha (by positivity) hm ?_
  have h1 : ∀ i, |(intVec z' + y - (intVec z + y)) i| ≤ (k : ℝ) := by
    intro i
    simp only [latticeBox, Finset.mem_Icc, Pi.le_def] at hz'
    have h2 : (z i : ℝ) - k ≤ z' i := by exact_mod_cast hz'.1 i
    have h3 : (z' i : ℝ) ≤ z i + k := by exact_mod_cast hz'.2 i
    simp only [Pi.sub_apply, Pi.add_apply, intVec]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine (HDHC.vecNormSq_le_of_abs_le h1).trans ?_
  have : (d : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero d
  rw [mul_pow]
  nlinarith [sq_nonneg (k : ℝ)]

/-- The enlargement of a set in a ball is finite. -/
theorem finite_enlargeCells (L : Mat d) {D : Set (Fin d → ℤ)} {z₀ : Fin d → ℤ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hD : D ⊆ latticeBall z₀ ρ) : (enlargeCells L D).Finite := by
  obtain ⟨k, hk⟩ := exists_nat_ge (ρ + opNorm L + 1 / 2)
  refine (Set.finite_Icc (fun i => z₀ i - (k : ℤ)) fun i => z₀ i + k).subset fun z hz => ?_
  have h := LongRecord.enlarge_subset hρ hD hz
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> have h3 := abs_le.1 ((h i).trans hk)
  · have : (z₀ i : ℝ) - k ≤ z i := by linarith [h3.1]
    exact_mod_cast this
  · have : (z i : ℝ) ≤ z₀ i + k := by linarith [h3.2]
    exact_mod_cast this

/-- The factors of the enlargements: two factors and `3 d` give one factor. -/
theorem factor_le {b G₁ G₂ : ℝ} (hb : 2 ≤ b) (h₁ : 0 ≤ G₁) (h₂ : 0 ≤ G₂) :
    b ^ G₁ + b ^ G₂ + (3 : ℕ) * (d : ℝ) ≤ b ^ (G₁ + G₂ + (3 * d + 2)) := by
  have hb0 : 0 < b := by linarith
  have e1 : 1 ≤ b ^ G₁ := Real.one_le_rpow (by linarith) h₁
  have e2 : 1 ≤ b ^ G₂ := Real.one_le_rpow (by linarith) h₂
  have e3 : (3 * d + 2 : ℝ) ≤ b ^ (3 * (d : ℝ) + 2) := by
    have h : ((3 * d + 2 : ℕ) : ℝ) ≤ 2 ^ (3 * d + 2) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := 3 * d + 2)).le
    push_cast at h
    refine h.trans ?_
    rw [show 3 * (d : ℝ) + 2 = ((3 * d + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    exact pow_le_pow_left₀ two_pos.le hb _
  rw [Real.rpow_add hb0, Real.rpow_add hb0]
  have e4 : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  have e5 : 1 ≤ b ^ G₁ * b ^ G₂ := one_le_mul_of_one_le_of_one_le e1 e2
  have e6 : b ^ G₁ ≤ b ^ G₁ * b ^ G₂ := le_mul_of_one_le_right (by linarith) e2
  have e7 : b ^ G₂ ≤ b ^ G₁ * b ^ G₂ := le_mul_of_one_le_left (by linarith) e1
  calc b ^ G₁ + b ^ G₂ + (3 : ℕ) * (d : ℝ) ≤ b ^ G₁ * b ^ G₂ * (3 * d + 2) := by
        push_cast
        nlinarith [mul_le_mul_of_nonneg_right e5 (by positivity : 0 ≤ 3 * (d : ℝ))]
    _ ≤ _ := mul_le_mul_of_nonneg_left e3 (by linarith)

end HDHC.EllChange
