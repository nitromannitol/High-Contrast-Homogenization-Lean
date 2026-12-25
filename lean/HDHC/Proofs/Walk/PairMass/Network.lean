module

public import HDHC.Defs.Walk.Observation
public import HDHC.Proofs.Network.PriceAttained
public import HDHC.Proofs.Walk.AreaOscillation.Faces
public import HDHC.Proofs.Walk.SquareIdentity.Rate
public import HDHC.Statements.Walk.GlobalNetwork
public import HDHC.Statements.Walk.PlateVoltage
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sums on the joined network

Helper for (5.6)-(5.8): which terminals a cell has, the sum of the joined currents of the cells
against a voltage, the carré-du-champ of a voltage, its sum over all terminals, and the plates of a
field of regular cell maps.
-/

public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

namespace WalkW5

variable {d n : ℕ}

/-! ## The two cells of a terminal -/

theorem mem_contactCells_glue (z : Fin d → ℤ) (a : Terminal d n) :
    z ∈ contactCells (glue z a) := by
  obtain ⟨i, p, s⟩ := a
  cases p <;> simp [contactCells, glue]

theorem exists_glue_eq {z : Fin d → ℤ} {x : Contact d n} (h : z ∈ contactCells x) :
    ∃ a : Terminal d n, glue z a = x := by
  obtain ⟨w, i, s⟩ := x
  simp only [contactCells, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl
  · exact ⟨⟨i, true, s⟩, by simp [glue]⟩
  · exact ⟨⟨i, false, s⟩, by simp [glue]⟩

/-- The terminals of the cells of `T`. -/
def cellContacts (n : ℕ) (T : Finset (Fin d → ℤ)) : Finset (Contact d n) :=
  (T ×ˢ Finset.univ).image fun p => glue p.1 p.2

theorem glue_mem_cellContacts {T : Finset (Fin d → ℤ)} {z : Fin d → ℤ} (hz : z ∈ T)
    (a : Terminal d n) : glue z a ∈ cellContacts n T :=
  Finset.mem_image.2 ⟨(z, a), Finset.mem_product.2 ⟨hz, Finset.mem_univ _⟩, rfl⟩

theorem mem_cellContacts {T : Finset (Fin d → ℤ)} {x : Contact d n} :
    x ∈ cellContacts n T ↔ ∃ z ∈ T, ∃ a : Terminal d n, glue z a = x := by
  simp [cellContacts]

/-- The terminals of the positive faces of `z` are terminals of the cell `z`. -/
theorem mk_mem_cellContacts {T : Finset (Fin d → ℤ)} {z : Fin d → ℤ} (hz : z ∈ T)
    (s : FacePlace d n) : (z, s) ∈ cellContacts n T := by
  obtain ⟨i, s⟩ := s
  exact mem_cellContacts.2 ⟨z, hz, ⟨i, true, s⟩, by simp [glue]⟩

/-- A sum of nonnegative terms over the terminals of `T` is at most the sum cell by cell. -/
theorem sum_cellContacts_le {T : Finset (Fin d → ℤ)} {f : Contact d n → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ cellContacts n T, f x ≤ ∑ z ∈ T, ∑ a, f (glue z a) := by
  refine (Finset.sum_image_le_of_nonneg fun x _ => hf x).trans (le_of_eq ?_)
  rw [Finset.sum_product]

/-- A sum of nonnegative terms over the positive faces of one cell of `T`. -/
theorem faceSum_le_sum_cellContacts {T : Finset (Fin d → ℤ)} {z : Fin d → ℤ} (hz : z ∈ T)
    {f : Contact d n → ℝ} (hf : ∀ x, 0 ≤ f x) : faceSum z f ≤ ∑ x ∈ cellContacts n T, f x := by
  rw [faceSum, ← Finset.sum_image (f := f) (g := fun s : FacePlace d n => (z, s))
    (fun s _ t _ h => (Prod.ext_iff.1 h).2)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => hf x
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.1 hx
  exact mk_mem_cellContacts hz s

/-! ## Joined currents -/

theorem glueSum_eq_sum {T : Finset (Fin d → ℤ)} {f : (Fin d → ℤ) → Terminal d n → ℝ}
    {φ : Contact d n → ℝ} (h : ∀ z ∉ T, ∀ a, φ (glue z a) * f z a = 0) (x : Contact d n) :
    φ x * glueSum f x = ∑ z ∈ T, ∑ a, if glue z a = x then φ x * f z a else 0 := by
  have h1 : φ x * glueSum f x = ∑' z, ∑ a, if glue z a = x then φ x * f z a else 0 := by
    rw [glueSum, ← tsum_mul_left]
    refine tsum_congr fun z => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [mul_ite, mul_zero]
  rw [h1]
  refine tsum_eq_sum fun z hz => Finset.sum_eq_zero fun a _ => ?_
  split_ifs with h2
  · rw [← h2]
    exact h z hz a
  · rfl

/-- The sum of the joined currents against a function is the sum cell by cell. -/
theorem tsum_mul_glueSum {T : Finset (Fin d → ℤ)} {f : (Fin d → ℤ) → Terminal d n → ℝ}
    {φ : Contact d n → ℝ} (h : ∀ z ∉ T, ∀ a, φ (glue z a) * f z a = 0) :
    ∑' x, φ x * glueSum f x = ∑ z ∈ T, ∑ a, φ (glue z a) * f z a := by
  classical
  rw [tsum_eq_sum (s := cellContacts n T)]
  · simp_rw [glueSum_eq_sum h]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_ite_eq, ite_eq_left (glue_mem_cellContacts hz a)]
  · intro x hx
    rw [glueSum_eq_sum h]
    refine Finset.sum_eq_zero fun z hz => Finset.sum_eq_zero fun a _ => ite_eq_right fun h2 => ?_
    exact hx (h2 ▸ glue_mem_cellContacts hz a)

theorem glueSum_nonneg {f : (Fin d → ℤ) → Terminal d n → ℝ} (h : ∀ z a, 0 ≤ f z a)
    (x : Contact d n) : 0 ≤ glueSum f x :=
  tsum_nonneg fun z => Finset.sum_nonneg fun a _ => by split_ifs <;> simp [h]

/-! ## The carré-du-champ -/

section Rate

variable {ι V : Type*} {L : RateNetwork ι V}

/-- One edge of `Γ_L(g w) ≤ 8 w² Γ_L(h) + 2 Γ_L(w)` for `g = (h - a)²` with `h, a ∈ [0, 1]`. -/
theorem gamma_cut_le (hL : L.IsRegular) {h : V → ℝ} {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1) (w : V → ℝ) (x : V) :
    L.gamma (fun y => (h y - a) ^ 2 * w y) x ≤ 8 * (w x ^ 2 * L.gamma h x) + 2 * L.gamma w x := by
  have h1 : ∀ y, ((h x - a) ^ 2 * w x - (h y - a) ^ 2 * w y) ^ 2 ≤
      8 * w x ^ 2 * (h x - h y) ^ 2 + 2 * (w x - w y) ^ 2 := by
    intro y
    have hx := hh x
    have hy := hh y
    have hgy : (h y - a) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one, abs_le]
      exact ⟨by linarith, by linarith⟩
    have hsum : (h x - a + (h y - a)) ^ 2 ≤ 4 := by
      have h2 : |h x - a + (h y - a)| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
      have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      rw [sq_abs] at h3
      linarith
    have h4 : ((h x - a) ^ 2 - (h y - a) ^ 2) ^ 2 ≤ 4 * (h x - h y) ^ 2 := by
      have h5 : (h x - a) ^ 2 - (h y - a) ^ 2 = (h x - h y) * (h x - a + (h y - a)) := by ring
      rw [h5, mul_pow, mul_comm 4]
      exact mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    have h6 : (h x - a) ^ 2 * w x - (h y - a) ^ 2 * w y =
        w x * ((h x - a) ^ 2 - (h y - a) ^ 2) + (h y - a) ^ 2 * (w x - w y) := by ring
    have h7 : ((h y - a) ^ 2 * (w x - w y)) ^ 2 ≤ (w x - w y) ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (sq_nonneg _) hgy)
    have h8 := mul_le_mul_of_nonneg_left h4 (sq_nonneg (w x))
    rw [h6]
    refine add_sq_le.trans ?_
    rw [mul_pow]
    linear_combination 2 * h8 + 2 * h7
  have hs : ∀ f : V → ℝ, Summable fun e : ι × V => (L.rate e.1 x e.2 : ℝ) * (f x - f e.2) ^ 2 :=
    fun f => summable_rate_mul hL x _
  have h2 : ∑' e : ι × V, (L.rate e.1 x e.2 : ℝ) *
        ((h x - a) ^ 2 * w x - (h e.2 - a) ^ 2 * w e.2) ^ 2 ≤
      ∑' e : ι × V, (8 * w x ^ 2 * ((L.rate e.1 x e.2 : ℝ) * (h x - h e.2) ^ 2) +
        2 * ((L.rate e.1 x e.2 : ℝ) * (w x - w e.2) ^ 2)) := by
    refine Summable.tsum_le_tsum (fun e => ?_) (summable_rate_mul hL x _)
      (((hs h).mul_left _).add ((hs w).mul_left _))
    have h3 := mul_le_mul_of_nonneg_left (h1 e.2) (NNReal.coe_nonneg (L.rate e.1 x e.2))
    linear_combination h3
  rw [Summable.tsum_add ((hs h).mul_left _) ((hs w).mul_left _), tsum_mul_left,
    tsum_mul_left] at h2
  simp only [RateNetwork.gamma]
  linear_combination (1 / 2 : ℝ) * h2

end Rate

/-! ## The joined network -/

/-- A rate of the joined network through the cell `z` joins two terminals of `z`. -/
theorem exists_of_globalNet_rate_ne_zero {B : (Fin d → ℤ) → CellMap d n} {z : Fin d → ℤ}
    {x y : Contact d n} (h : (globalNet B).rate z x y ≠ 0) :
    (∃ a, glue z a = x) ∧ ∃ b, glue z b = y := by
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  split_ifs at hb with h1
  · exact ⟨⟨a, h1.1⟩, ⟨b, h1.2.1⟩⟩
  · exact absurd rfl hb

/-- `Γ(f)` vanishes at `x` if `f` vanishes on all terminals of the two cells of `x`. -/
theorem globalNet_gamma_eq_zero {B : (Fin d → ℤ) → CellMap d n} {f : Contact d n → ℝ}
    {x : Contact d n} (h : ∀ z ∈ contactCells x, ∀ a, f (glue z a) = 0) :
    (globalNet B).gamma f x = 0 := by
  rw [RateNetwork.gamma]
  refine mul_eq_zero_of_right _ ((tsum_congr fun e => ?_).trans tsum_zero)
  by_cases h0 : (globalNet B).rate e.1 x e.2 = 0
  · simp [h0]
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := exists_of_globalNet_rate_ne_zero h0
  have hz : e.1 ∈ contactCells x := ha ▸ mem_contactCells_glue e.1 a
  have h1 : f x = 0 := ha ▸ h e.1 hz a
  have h2 : f e.2 = 0 := hb ▸ h e.1 hz b
  simp [h1, h2]

theorem isRegular_globalNet (hG : GlobalNetwork.Stmt) (hd : 1 ≤ d)
    {B : (Fin d → ℤ) → CellMap d n} (hB : ∀ z, IsNetwork (B z)) : (globalNet B).IsRegular :=
  (hG d n hd B hB).1

theorem transpose_globalNet (hG : GlobalNetwork.Stmt) (hd : 1 ≤ d)
    {B : (Fin d → ℤ) → CellMap d n} (hB : ∀ z, IsNetwork (B z)) :
    (globalNet B).transpose = globalNet fun z => (B z)ᵀ :=
  (hG d n hd B hB).2.1

theorem op_globalNet (hG : GlobalNetwork.Stmt) (hd : 1 ≤ d)
    {B : (Fin d → ℤ) → CellMap d n} (hB : ∀ z, IsNetwork (B z)) (v : Contact d n → ℝ)
    (x : Contact d n) : (globalNet B).op v x = glueSum (fun z => B z *ᵥ cellVolt v z) x :=
  (hG d n hd B hB).2.2.1 v x

/-- The sum of `Γ(w)` over all terminals is the sum of the energies of the cells, for `w`
vanishing on the terminals of all cells outside `T`. -/
theorem hasSum_globalNet_gamma (hG : GlobalNetwork.Stmt) (hd : 1 ≤ d)
    {B : (Fin d → ℤ) → CellMap d n} (hB : ∀ z, IsNetwork (B z)) {T : Finset (Fin d → ℤ)}
    {w : Contact d n → ℝ} (hw : ∀ z ∉ T, ∀ a, w (glue z a) = 0) :
    HasSum ((globalNet B).gamma w) (∑ z ∈ T, energy (B z) (cellVolt w z)) := by
  have hsupp : ∀ x ∉ cellContacts n T, (globalNet B).gamma w x = 0 := by
    intro x hx
    refine globalNet_gamma_eq_zero fun z _ a => ?_
    by_cases hz : z ∈ T
    · rename_i hzx
      obtain ⟨b, hb⟩ := exists_glue_eq hzx
      exact absurd (hb ▸ glue_mem_cellContacts hz b) hx
    · exact hw z hz a
  have hsum : Summable ((globalNet B).gamma w) := summable_of_ne_finset_zero hsupp
  suffices h : ∑' x, (globalNet B).gamma w x = ∑ z ∈ T, energy (B z) (cellVolt w z) from
    h ▸ hsum.hasSum
  have hreg := isRegular_globalNet hG hd hB
  have h1 : ∀ z ∉ T, ∀ a, w (glue z a) * (B z *ᵥ cellVolt w z) a = 0 := fun z hz a => by
    rw [hw z hz a, zero_mul]
  have hsq : ∀ z ∉ T, cellVolt (fun y => w y ^ 2) z = 0 := fun z hz => by
    funext a
    simp [cellVolt, hw z hz a]
  have h2 : ∀ z ∉ T, ∀ a, (1 : ℝ) * (B z *ᵥ cellVolt (fun y => w y ^ 2) z) a = 0 :=
    fun z hz a => by rw [hsq z hz, mulVec_zero]; simp
  have h3 : (globalNet B).gamma w = fun x =>
      w x * glueSum (fun z => B z *ᵥ cellVolt w z) x -
        1 / 2 * (1 * glueSum (fun z => B z *ᵥ cellVolt (fun y => w y ^ 2) z) x) := by
    funext x
    rw [gamma_eq_op hreg, op_globalNet hG hd hB, op_globalNet hG hd hB, one_mul]
  have hs1 : Summable fun x => w x * glueSum (fun z => B z *ᵥ cellVolt w z) x := by
    refine summable_of_ne_finset_zero (s := cellContacts n T) fun x hx => ?_
    rw [glueSum_eq_sum (φ := w) h1]
    refine Finset.sum_eq_zero fun z hz => Finset.sum_eq_zero fun a _ => ite_eq_right fun h => hx ?_
    exact h ▸ glue_mem_cellContacts hz a
  have hs2 : Summable fun x =>
      (1 : ℝ) * glueSum (fun z => B z *ᵥ cellVolt (fun y => w y ^ 2) z) x := by
    refine summable_of_ne_finset_zero (s := cellContacts n T) fun x hx => ?_
    rw [glueSum_eq_sum (φ := fun _ => (1 : ℝ)) h2]
    refine Finset.sum_eq_zero fun z hz => Finset.sum_eq_zero fun a _ => ite_eq_right fun h => hx ?_
    exact h ▸ glue_mem_cellContacts hz a
  rw [h3, hs1.tsum_sub (hs2.mul_left _), tsum_mul_left, tsum_mul_glueSum (φ := w) h1,
    tsum_mul_glueSum (φ := fun _ => (1 : ℝ)) h2]
  have h4 : ∑ z ∈ T, ∑ a, (1 : ℝ) * (B z *ᵥ cellVolt (fun y => w y ^ 2) z) a = 0 := by
    refine Finset.sum_eq_zero fun z _ => ?_
    simp only [one_mul]
    exact PriceN2.sum_mulVec_of_col_sum (hB z).col_sum _
  rw [h4, mul_zero, sub_zero]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [energy, pairing_eq_dotProduct]
  rfl

/-! ## Positions of terminals -/

/-- The terminals of the cell `z` have maximum distance at most `1/2` from `z`. -/
theorem norm_glue_point_sub_le (z : Fin d → ℤ) (a : Terminal d n) :
    ‖(glue z a).point - intVec z‖ ≤ 1 / 2 := by
  rw [glue_point, add_sub_cancel_left, pi_norm_le_iff_of_nonneg (by norm_num)]
  exact fun i => a.point_mem i

theorem norm_point_sub_le_of_mem {x : Contact d n} {z : Fin d → ℤ} (h : z ∈ contactCells x) :
    ‖x.point - intVec z‖ ≤ 1 / 2 := by
  obtain ⟨a, rfl⟩ := exists_glue_eq h
  exact norm_glue_point_sub_le z a

theorem natCast_le_norm_intVec_sub {k : ℕ} {w z : Fin d → ℤ} (h : w ∉ latticeBox k z) :
    (k : ℝ) + 1 ≤ ‖intVec w - intVec z‖ := by
  have h1 : ∃ i, (k : ℤ) + 1 ≤ |w i - z i| := by
    by_contra h2
    push Not at h2
    refine h (Finset.mem_Icc.2 ⟨fun i => ?_, fun i => ?_⟩)
    · have := abs_lt.1 (h2 i)
      change z i - (k : ℤ) ≤ w i
      omega
    · have := abs_lt.1 (h2 i)
      change w i ≤ z i + (k : ℤ)
      omega
  obtain ⟨i, hi⟩ := h1
  refine le_trans ?_ (norm_le_pi_norm (intVec w - intVec z) i)
  have h3 : ((k : ℝ) + 1) ≤ |(w i : ℝ) - z i| := by exact_mod_cast hi
  simpa [intVec, Real.norm_eq_abs] using h3

/-- A terminal of a cell far from `z` is far from `z`. -/
theorem le_norm_point_sub_of_notMem {k : ℕ} {x : Contact d n} {w z : Fin d → ℤ}
    (hw : w ∈ contactCells x) (h : w ∉ latticeBox k z) : (k : ℝ) + 1 / 2 ≤
      ‖x.point - intVec z‖ := by
  have h1 := natCast_le_norm_intVec_sub h
  have h2 := norm_point_sub_le_of_mem hw
  have h3 := norm_sub_le_norm_sub_add_norm_sub (intVec w) x.point (intVec z)
  rw [norm_sub_rev (intVec w) x.point] at h3
  linarith

theorem fst_mem_contactCells (x : Contact d n) : x.1 ∈ contactCells x :=
  Finset.mem_insert_self _ _

/-! ## Plates -/

variable {L : RateNetwork (Fin d → ℤ) (Contact d n)} {z : Fin d → ℤ} {h : Contact d n → ℝ}

theorem plate_eq_zero_of_notMem (hh : IsPlate L z h) {x : Contact d n} {w : Fin d → ℤ}
    (hw : w ∈ contactCells x) (hfar : w ∉ latticeBox (100 * d) z) : h x = 0 := by
  refine hh.zero x ?_
  have := le_norm_point_sub_of_notMem hw hfar
  push_cast at this
  linarith

theorem plate_finite_support (hh : IsPlate L z h) : h.support.Finite := by
  refine (cellContacts n (latticeBox (100 * d) z)).finite_toSet.subset fun x hx => ?_
  by_contra h0
  refine hx (plate_eq_zero_of_notMem hh (fst_mem_contactCells x) fun h1 => h0 ?_)
  exact mk_mem_cellContacts h1 x.2

/-- `Γ(h_z)` of a plate vanishes off the terminals of the cells near `z`. -/
theorem plate_gamma_eq_zero (hd : 1 ≤ d) {B : (Fin d → ℤ) → CellMap d n}
    (hh : IsPlate L z h) {x : Contact d n} {w : Fin d → ℤ} (hw : w ∈ contactCells x)
    (hfar : w ∉ latticeBox (101 * d) z) : (globalNet B).gamma h x = 0 := by
  refine globalNet_gamma_eq_zero fun c hc a => hh.zero _ ?_
  have h1 := le_norm_point_sub_of_notMem hw hfar
  have h3 := norm_point_sub_le_of_mem hc
  have h4 := norm_glue_point_sub_le c a
  have h5 := norm_sub_le_norm_sub_add_norm_sub x.point (intVec c) (intVec z)
  have h6 := norm_sub_le_norm_sub_add_norm_sub (intVec c) (glue c a).point (intVec z)
  rw [norm_sub_rev (intVec c) (glue c a).point] at h6
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  push_cast at h1
  linarith

/-- The hypothesis of `PlateVoltage` for a field of regular cell maps. -/
theorem isPlateMap_of_regular {U c₁ H : ℝ} (hH : 1 ≤ H) {A : CellMap d n}
    (hA : IsRegularCellMap U c₁ H A) : IsPlateMap ((|c₁| + 1) * H ^ (|c₁| + 1)) A := by
  refine ⟨hA.isNetwork, hA.isIrreducible, fun ℓ b hb hℓ => ?_⟩
  refine (hA.bounds.voltage ℓ b hb hℓ).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  have hH0 : (0 : ℝ) ≤ H := zero_le_one.trans hH
  refine (mul_le_mul_of_nonneg_right (le_abs_self c₁) (Real.rpow_nonneg hH0 _)).trans ?_
  exact mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le hH
    (by linarith [le_abs_self c₁])) (Real.rpow_nonneg hH0 _) (by positivity)

end WalkW5

end HDHC
