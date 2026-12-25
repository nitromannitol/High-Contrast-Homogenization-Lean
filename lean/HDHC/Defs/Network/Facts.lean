module

public import HDHC.Defs.Network.Class
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Fintype.BigOperators

/-!
# Elementary facts on terminals, area means and energies
-/

@[expose] public section

namespace HDHC

noncomputable section

theorem mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity

theorem contactArea_pos (d n : ℕ) : 0 < contactArea d n := pow_pos (mesh_pos n) _

/-- The terminals, as a sum over the faces of the squares of a face. -/
def Terminal.equivSigma (d n : ℕ) :
    Terminal d n ≃ Σ i : Fin d, Bool × ({j : Fin d // j ≠ i} → Fin (3 ^ n)) where
  toFun x := ⟨x.dir, x.positive, x.idx⟩
  invFun y := ⟨y.1, y.2.1, y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem Terminal.card (d n : ℕ) : Fintype.card (Terminal d n) = d * (2 * (3 ^ n) ^ (d - 1)) := by
  rw [Fintype.card_congr (Terminal.equivSigma d n)]
  simp [Fintype.card_sigma, Fintype.card_subtype_compl]

/-- The total weight of the terminals of a cell is `2 d`. -/
theorem sum_contactArea (d n : ℕ) : ∑ _x : Terminal d n, contactArea d n = 2 * (d : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, Terminal.card, nsmul_eq_mul, contactArea, mesh]
  push_cast
  rw [inv_pow]
  field_simp

theorem Terminal.point_mem {d n : ℕ} (x : Terminal d n) : x.point ∈ closedCell d := by
  intro j
  by_cases h : j = x.dir
  · simp only [Terminal.point, h, dite_true, Terminal.sign]
    split_ifs <;> norm_num [abs_le]
  · simp only [Terminal.point, h, dite_false]
    have h1 : ((x.idx ⟨j, h⟩ : ℕ) : ℝ) + 1 ≤ 3 ^ n := by
      exact_mod_cast (x.idx ⟨j, h⟩).isLt
    have h2 : (0 : ℝ) ≤ ((x.idx ⟨j, h⟩ : ℕ) : ℝ) := Nat.cast_nonneg _
    have h3 : (3 : ℝ) ^ n * mesh n = 1 := mul_inv_cancel₀ (by positivity)
    have h4 := mesh_pos n
    rw [abs_le]
    constructor <;> nlinarith

theorem eucDist_nonneg {d : ℕ} (x y : Vec d) : 0 ≤ eucDist x y := Real.sqrt_nonneg _

theorem eucDist_le_of_mem {d : ℕ} {x y : Vec d} (hx : x ∈ closedCell d) (hy : y ∈ closedCell d) :
    eucDist x y ≤ √(d : ℝ) := by
  refine Real.sqrt_le_sqrt ?_
  change ∑ i, (x - y) i * (x - y) i ≤ (d : ℝ)
  calc ∑ i, (x - y) i * (x - y) i ≤ ∑ _i : Fin d, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 := abs_le.1 (hx i)
        have h2 := abs_le.1 (hy i)
        simp only [Pi.sub_apply]
        nlinarith
    _ = d := by simp

section Energy

variable {X : Type*} [Fintype X] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- `S(f) = ½ Σ j(x, y) |f(x) - f(y)|²` with `j(x, y) = - Λ x y`. The terms with `x = y` vanish. -/
theorem IsNetwork.energy_eq {Λ : Matrix X X ℝ} (h : IsNetwork Λ) (f : X → V) :
    energy Λ f = 1 / 2 * ∑ x, ∑ y, -Λ x y * ‖f x - f y‖ ^ 2 := by
  have h1 : ∑ x, ∑ y, Λ x y * ‖f x‖ ^ 2 = 0 := by simp [← Finset.sum_mul, h.row_sum]
  have h2 : ∑ x, ∑ y, Λ x y * ‖f y‖ ^ 2 = 0 := by
    rw [Finset.sum_comm]; simp [← Finset.sum_mul, h.col_sum]
  have h3 : ∑ x, ∑ y, -Λ x y * ‖f x - f y‖ ^ 2 = 2 * energy Λ f -
      ∑ x, ∑ y, Λ x y * ‖f x‖ ^ 2 - ∑ x, ∑ y, Λ x y * ‖f y‖ ^ 2 := by
    simp only [energy, pairing, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [norm_sub_sq_real]
    ring
  rw [h3, h1, h2]
  ring

theorem IsNetwork.energy_nonneg {Λ : Matrix X X ℝ} (h : IsNetwork Λ) (f : X → V) :
    0 ≤ energy Λ f := by
  rw [h.energy_eq]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_)
  by_cases hxy : x = y
  · simp [hxy]
  · exact mul_nonneg (neg_nonneg.2 (h.offDiag_nonpos x y hxy)) (sq_nonneg _)

end Energy

section Area

variable {d n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [InnerProductSpace ℝ V] in
theorem areaNormSq_nonneg (f : Terminal d n → V) : 0 ≤ areaNormSq f :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (contactArea_pos d n).le (sq_nonneg _)

theorem areaMean_const (hd : 1 ≤ d) (v : V) : areaMean (fun _ : Terminal d n => v) = v := by
  have h : (2 * (d : ℝ)) ≠ 0 := by positivity
  rw [areaMean, ← Finset.sum_smul, sum_contactArea, smul_smul, inv_mul_cancel₀ h, one_smul]

theorem areaMean_add (f g : Terminal d n → V) :
    areaMean (fun x => f x + g x) = areaMean f + areaMean g := by
  simp only [areaMean, smul_add, Finset.sum_add_distrib]

theorem areaMean_sub (f g : Terminal d n → V) :
    areaMean (fun x => f x - g x) = areaMean f - areaMean g := by
  simp only [areaMean, smul_sub, Finset.sum_sub_distrib]

theorem norm_areaMean_le (f : Terminal d n → V) :
    ‖areaMean f‖ ≤ (2 * (d : ℝ))⁻¹ * ∑ x, contactArea d n * ‖f x‖ := by
  rw [areaMean, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_))
    (by positivity)
  rw [norm_smul, Real.norm_of_nonneg (contactArea_pos d n).le]

theorem norm_areaMean_le_of_le (hd : 1 ≤ d) {f : Terminal d n → V} {c : ℝ}
    (h : ∀ x, ‖f x‖ ≤ c) : ‖areaMean f‖ ≤ c := by
  have hd' : (2 * (d : ℝ)) ≠ 0 := by positivity
  refine (norm_areaMean_le f).trans ?_
  calc (2 * (d : ℝ))⁻¹ * ∑ x : Terminal d n, contactArea d n * ‖f x‖
      ≤ (2 * (d : ℝ))⁻¹ * ∑ _x : Terminal d n, contactArea d n * c := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (h x) (contactArea_pos d n).le) (by positivity)
    _ = c := by rw [← Finset.sum_mul, sum_contactArea, ← mul_assoc, inv_mul_cancel₀ hd', one_mul]

/-- The square of the mean is at most the area norm (Cauchy-Schwarz). -/
theorem norm_areaMean_sq_le (hd : 1 ≤ d) (f : Terminal d n → V) :
    ‖areaMean f‖ ^ 2 ≤ areaNormSq f := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hω := contactArea_pos d n
  have h1 := norm_areaMean_le f
  have h2 : (∑ x, contactArea d n * ‖f x‖) ^ 2 ≤ 2 * d * areaNormSq f := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Terminal d n => √(contactArea d n)) (fun x => √(contactArea d n) * ‖f x‖)
    simpa only [← mul_assoc, Real.mul_self_sqrt hω.le, mul_pow, Real.sq_sqrt hω.le,
      sum_contactArea, areaNormSq] using h
  have h3 := areaNormSq_nonneg f
  have h4 : 0 ≤ ∑ x, contactArea d n * ‖f x‖ :=
    Finset.sum_nonneg fun _ _ => mul_nonneg hω.le (norm_nonneg _)
  calc ‖areaMean f‖ ^ 2 ≤ ((2 * (d : ℝ))⁻¹ * ∑ x, contactArea d n * ‖f x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = ((2 * (d : ℝ))⁻¹) ^ 2 * (∑ x, contactArea d n * ‖f x‖) ^ 2 := mul_pow _ _ _
    _ ≤ ((2 * (d : ℝ))⁻¹) ^ 2 * (2 * d * areaNormSq f) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = (2 * (d : ℝ))⁻¹ * areaNormSq f := by field_simp
    _ ≤ 1 * areaNormSq f :=
        mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (by linarith)) h3
    _ = areaNormSq f := one_mul _

end Area

section Components

variable {d n m : ℕ}

theorem energy_eq_sum_components {X : Type*} [Fintype X] (Λ : Matrix X X ℝ) (z : X → Volt m) :
    energy Λ z = ∑ i, energy Λ (fun x => z x i) := by
  simp only [energy, pairing, PiLp.inner_apply, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_comm

theorem areaNormSq_eq_sum_components (z : Terminal d n → Volt m) :
    areaNormSq z = ∑ i, areaNormSq (fun x => z x i) := by
  simp only [areaNormSq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  exact Finset.sum_comm

theorem areaMean_component (z : Terminal d n → Volt m) (i : Fin m) :
    areaMean (fun x => z x i) = areaMean z i := by
  simp [areaMean]

/-- The bound (10) for vector voltages. -/
theorem IsTestRegular.areaNormSq_le {l B : ℝ} {P : CellMap d n} (h : IsTestRegular l B P)
    {z : Terminal d n → Volt m} (hz : areaMean z = 0) : areaNormSq z ≤ B * energy P z := by
  rw [areaNormSq_eq_sum_components, energy_eq_sum_components, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa [areaMean_component, hz] using h.mean fun x => z x i

theorem pairing_smul {X V : Type*} [Fintype X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (s : ℝ) (Λ : Matrix X X ℝ) (g f : X → V) : pairing (s • Λ) g f = s * pairing Λ g f := by
  simp only [pairing, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem energy_smul {X V : Type*} [Fintype X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (s : ℝ) (Λ : Matrix X X ℝ) (f : X → V) : energy (s • Λ) f = s * energy Λ f :=
  pairing_smul s Λ f f

/-- The energy of a map of the class is nonnegative. -/
theorem IsTestRegular.energy_nonneg {l B : ℝ} (hB : 0 < B) {P : CellMap d n}
    (h : IsTestRegular l B P) (z : Terminal d n → ℝ) : 0 ≤ energy P z :=
  nonneg_of_mul_nonneg_right ((areaNormSq_nonneg _).trans (h.mean z)) hB

/-- The conditions of the class become weaker when the constant increases. -/
theorem IsTestRegular.mono {l B B' : ℝ} (hl : 0 < l) (hB : 0 < B) (hBB : B ≤ B') {P : CellMap d n}
    (h : IsTestRegular l B P) : IsTestRegular l B' P where
  isNetwork := h.isNetwork
  mean z := (h.mean z).trans (mul_le_mul_of_nonneg_right hBB (h.energy_nonneg hB z))
  test m z δ G hδ hG := h.test m z δ G hδ
    { isGradient := hG.isGradient
      lipschitz := hG.lipschitz
      spatial := fun x hx y hy a => (hG.spatial x hx y hy a).trans <| by
        have h1 : (B' * l)⁻¹ ≤ (B * l)⁻¹ :=
          inv_anti₀ (mul_pos hB hl) (mul_le_mul_of_nonneg_right hBB hl.le)
        have h2 := eucDist_nonneg x y
        gcongr }

/-- A map of the class is irreducible: this is the first bound (10). -/
theorem IsTestRegular.isIrreducible {l B : ℝ} {P : CellMap d n} (h : IsTestRegular l B P) :
    IsIrreducible P := by
  intro f hf x y
  have h1 := h.mean f
  rw [hf, mul_zero] at h1
  have h2 : ∀ x, f x = areaMean f := by
    intro x
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
      mul_nonneg (contactArea_pos d n).le (sq_nonneg ‖f x - areaMean f‖)).1
        (le_antisymm h1 (areaNormSq_nonneg _)) x (Finset.mem_univ x)
    have h4 := (mul_eq_zero.1 h3).resolve_left (contactArea_pos d n).ne'
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4))
  rw [h2 x, h2 y]

theorem InClass.isNetwork {l B : ℝ} (hl : 0 < l) {Λ : CellMap d n} (h : InClass l B Λ) :
    IsNetwork Λ := by
  have h1 := IsTestRegular.isNetwork h |>.smul (inv_nonneg.2 hl.le)
  rwa [smul_smul, inv_mul_cancel₀ hl.ne', one_smul] at h1

theorem InClass.isIrreducible {l B : ℝ} {Λ : CellMap d n} (h : InClass l B Λ) :
    IsIrreducible Λ := fun f hf =>
  IsTestRegular.isIrreducible h f (by rw [energy_smul, hf, mul_zero])

end Components

end

end HDHC
