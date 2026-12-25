module

public import HDHC.Proofs.Walk.TransferBounds.Cell
public import HDHC.Proofs.Walk.ChangeEstimate.Terms

/-!
# The transfer across the gaps on one cell

Helpers for node E44. The first map `A` obeys the bounds (4.2) at the level `U = r²`, and `D` is a
map with the bounds at level one, divided by `r`. Either `χ = 1` on the cell, or `D` is close to
`A`, (5.3).
-/

public section

open Matrix

namespace HDHC.ExtG

variable {d n : ℕ}

/-- The bounds of the two maps on one cell: `A` at the level `r²`, `r D` at level one. -/
structure IsCutPair (r N : ℝ) (A D : CellMap d n) : Prop where
  netA : IsNetwork A
  irrA : IsIrreducible A
  voltA : ∀ (ℓ : Terminal d n → ℝ) (b : ℝ), 0 ≤ b → HasLipBound ℓ b → price A ℓ 0 ≤ N * b ^ 2
  netD : IsNetwork D
  irrD : IsIrreducible D
  boundsD : HasCellBounds 1 N N (r • D)

/-- The comparison (5.3) of the two maps, `q = √r`. -/
structure IsCloseMap (q r N : ℝ) (A D : CellMap d n) : Prop where
  energy_le : ∀ y : Terminal d n → ℝ, energy D y ≤ N * r * energy A y
  pairing_le : ∀ y z : Terminal d n → ℝ,
    |pairing (D - A) z y| ≤ N * q * √(energy A y * energy D z)

/-- On the terminals of a cell `u` and its interpolation `P` are within `e` of the number `b`. -/
structure IsNearConst (e b : ℝ) (u P : Terminal d n → ℝ) : Prop where
  abs_le : ∀ x, |P x - b| ≤ e
  lip : HasLipBound P e
  area_le : √(areaNormSq fun x => u x - b) ≤ e

/-- A cutoff on the terminals of a cell with the Lipschitz constant `b₀`. -/
structure IsCellCutoff (b₀ : ℝ) (χ : Terminal d n → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ χ x
  le_one : ∀ x, χ x ≤ 1
  lip : HasLipBound χ b₀

theorem IsCellCutoff.compl_abs_le {b₀ : ℝ} {χ : Terminal d n → ℝ} (h : IsCellCutoff b₀ χ)
    (x : Terminal d n) : |1 - χ x| ≤ 1 :=
  abs_le.2 ⟨by linarith only [h.le_one x], by linarith only [h.nonneg x]⟩

theorem IsCellCutoff.compl_lip {b₀ : ℝ} {χ : Terminal d n → ℝ} (h : IsCellCutoff b₀ χ) :
    HasLipBound (fun x => 1 - χ x) b₀ := fun x y => by
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  exact h.lip x y

theorem IsCellCutoff.lip_mul {b₀ e b : ℝ} {χ u P : Terminal d n → ℝ} (h : IsCellCutoff b₀ χ)
    (hP : IsNearConst e b u P) : HasLipBound (fun x => χ x * (P x - b)) ((1 + b₀) * e) := by
  refine Transfer.hasLipBound_mul (fun x => ?_) h.lip hP.abs_le fun x y => ?_
  · rw [abs_of_nonneg (h.nonneg x)]
    exact h.le_one x
  · rw [sub_sub_sub_cancel_right]
    exact hP.lip x y

section Pair

variable {r N : ℝ} {A D : CellMap d n}

/-- (c4) for `D`, with the factor `r⁻¹`. -/
theorem IsCutPair.voltD (h : IsCutPair r N A D) (hr : 0 < r) (ℓ : Terminal d n → ℝ) (b : ℝ)
    (hb : 0 ≤ b) (hℓ : HasLipBound ℓ b) : price D ℓ 0 ≤ N * b ^ 2 / r := by
  have h1 := h.boundsD.voltage ℓ b hb hℓ
  have h2 := PriceN2.price_smul D ℓ 0 hr.le
  rw [smul_zero] at h2
  rw [h2] at h1
  rw [le_div_iff₀ hr]
  linarith only [h1]

/-- The energy of `θ w` for a function `θ` with values in `[-1, 1]`. -/
theorem IsCutPair.energy_mul_le (h : IsCutPair r N A D) {θ : Terminal d n → ℝ}
    {b₀ : ℝ} (hb₀ : 0 ≤ b₀) (hθ : HasLipBound θ b₀) (hθ1 : ∀ x, |θ x| ≤ 1)
    (w : Terminal d n → ℝ) :
    r * energy D (θ * w) ≤ N * (r * energy D w) + N * b₀ ^ 2 * (r * energy D w + areaNormSq w) := by
  have h1 := h.boundsD.product θ w b₀ 1 hb₀ hθ hθ1
  rw [energy_smul, energy_smul] at h1
  linarith only [h1]

/-- (c3) for `D`: the commutator with a function with the Lipschitz constant `b₀`. -/
theorem IsCutPair.comm_le (h : IsCutPair r N A D) {θ : Terminal d n → ℝ} {b₀ : ℝ}
    (hb₀ : 0 ≤ b₀) (hθ : HasLipBound θ b₀) (v w : Terminal d n → ℝ) (hr : 0 < r) :
    r * |commutator D θ v ⬝ᵥ w| ≤ N * b₀ * (√(r * energy D v) * √(r * energy D w) +
      √(areaNormSq v) * √(r * energy D w) + √(areaNormSq w) * √(r * energy D v)) := by
  have h1 := h.boundsD.comm θ v w b₀ hb₀ hθ
  have h2 : commutator (r • D) θ v = r • commutator D θ v := by
    rw [commutator, commutator, smul_mulVec, smul_mulVec, mul_smul_comm, smul_sub]
  have h3 : 0 ≤ r * energy D v := mul_nonneg hr.le (h.netD.energy_nonneg v)
  rw [h2, smul_dotProduct, smul_eq_mul, abs_mul, abs_of_pos hr, energy_smul, energy_smul, one_mul,
    Real.sqrt_mul h3] at h1
  exact h1

end Pair

/-- The splitting of `⟨D 𝒯u, v⟩ - ⟨A u, 𝒯v⟩`, with `u' = u - bu`, `v' = v - bv`, `θ = 1 - χ`. -/
theorem transfer_split {A D : CellMap d n} (hA : IsNetwork A) (hD : IsNetwork D)
    (χ u v P Q : Terminal d n → ℝ) (bu bv : ℝ) :
    (D *ᵥ fun x => (1 - χ x) * u x + χ x * P x) ⬝ᵥ v -
        (A *ᵥ u) ⬝ᵥ (fun x => (1 - χ x) * v x + χ x * Q x) =
      (D *ᵥ fun x => χ x * (P x - bu)) ⬝ᵥ v - (A *ᵥ u) ⬝ᵥ (fun x => χ x * (Q x - bv)) +
        ((D *ᵥ ((fun x => 1 - χ x) * fun x => u x - bu)) ⬝ᵥ (fun x => v x - bv) -
          (A *ᵥ fun x => u x - bu) ⬝ᵥ ((fun x => 1 - χ x) * fun x => v x - bv)) := by
  have e1 : (fun x => (1 - χ x) * u x + χ x * P x) = fun x =>
      ((fun x => χ x * (P x - bu)) + (fun x => 1 - χ x) * fun x => u x - bu) x - -bu := by
    funext x; simp only [Pi.add_apply, Pi.mul_apply]; ring
  have e2 : (fun x => (1 - χ x) * v x + χ x * Q x) = fun x =>
      ((fun x => χ x * (Q x - bv)) + (fun x => 1 - χ x) * fun x => v x - bv) x - -bv := by
    funext x; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [e1, e2, Transfer.mulVec_sub_const hD, Transfer.mulVec_dot_sub_const hA,
    Transfer.mulVec_dot_sub_const hD, Transfer.mulVec_sub_const hA, mulVec_add, add_dotProduct,
    dotProduct_add]
  ring

/-- The remainder of the splitting is the commutator and the difference of the two maps. -/
theorem remainder_eq (A D : CellMap d n) (θ u v : Terminal d n → ℝ) :
    (D *ᵥ (θ * u)) ⬝ᵥ v - (A *ᵥ u) ⬝ᵥ (θ * v) =
      commutator D θ u ⬝ᵥ v + pairing (D - A) (θ * v) u := by
  have h : (θ * (D *ᵥ u)) ⬝ᵥ v = (D *ᵥ u) ⬝ᵥ (θ * v) :=
    Finset.sum_congr rfl fun x _ => by simp only [Pi.mul_apply]; ring
  rw [commutator, sub_dotProduct, h, pairing_eq_dotProduct, sub_mulVec, dotProduct_sub,
    dotProduct_comm (θ * v), dotProduct_comm (θ * v)]
  ring

/-- The numbers in the estimate on one cell: `q⁴ = U`, `r = q²`, the constants, and square roots of
bounds for the energies of `u` and `v`. -/
structure IsCellScale (q r N b₀ K su sv : ℝ) : Prop where
  one_le_q : 1 ≤ q
  sq_q : q ^ 2 = r
  one_le_N : 1 ≤ N
  nonneg_b₀ : 0 ≤ b₀
  one_le_K : 1 ≤ K
  nonneg_su : 0 ≤ su
  nonneg_sv : 0 ≤ sv

section Estimate

variable {q r N b₀ K su sv bu bv : ℝ} {A D : CellMap d n} {χ u v P Q : Terminal d n → ℝ}

/-- **The estimate on one cell**: the pairings differ by at most `U^{1/4}` times the energies. -/
theorem abs_cutCell_le (hs : IsCellScale q r N b₀ K su sv) (h : IsCutPair r N A D)
    (hχ : IsCellCutoff b₀ χ) (hu : energy A u ≤ su ^ 2) (hv : energy D v ≤ sv ^ 2)
    (hP : IsNearConst (K * (r * su)) bu u P) (hQ : IsNearConst (K * (q * sv)) bv v Q)
    (hcase : (∀ x, χ x = 1) ∨ IsCloseMap q r N A D) :
    |(D *ᵥ fun x => (1 - χ x) * u x + χ x * P x) ⬝ᵥ v -
        (A *ᵥ u) ⬝ᵥ fun x => (1 - χ x) * v x + χ x * Q x| ≤
      9 * N ^ 2 * (1 + b₀) * K * (q * (su * sv)) := by
  obtain ⟨hq, hqr, hN, hb₀, hK, hsu, hsv⟩ := hs
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hr0 : 0 < r := hqr ▸ pow_pos hq0 2
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hb1 : 1 ≤ 1 + b₀ := by linarith only [hb₀]
  have hb10 : 0 ≤ 1 + b₀ := zero_le_one.trans hb1
  set X := q * (su * sv) with hX
  have hX0 : 0 ≤ X := mul_nonneg hq0.le (mul_nonneg hsu hsv)
  have hEu : 0 ≤ energy A u := h.netA.energy_nonneg u
  have hEv : 0 ≤ energy D v := h.netD.energy_nonneg v
  have hN2 : N ≤ N ^ 2 := le_self_pow₀ hN two_ne_zero
  -- the interpolated terms
  have hT1 : |(D *ᵥ fun x => χ x * (P x - bu)) ⬝ᵥ v| ≤ 2 * N * (1 + b₀) * K * X := by
    have h1 := h.voltD hr0 _ _ (mul_nonneg hb10 (mul_nonneg hK0 (mul_nonneg hr0.le hsu)))
      (hχ.lip_mul hP)
    refine (Transfer.abs_mulVec_left_le h.netD h.irrD _ v h1).trans
      (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
    have e : N * ((1 + b₀) * (K * (r * su))) ^ 2 / r = N * ((1 + b₀) * K * su) ^ 2 * q ^ 2 := by
      rw [hqr]; field_simp
    rw [e]
    calc N * ((1 + b₀) * K * su) ^ 2 * q ^ 2 * (2 * energy D v)
        ≤ N * ((1 + b₀) * K * su) ^ 2 * q ^ 2 * (2 * sv ^ 2) := by gcongr
      _ = 2 * N * ((1 + b₀) * K * X) ^ 2 := by rw [hX]; ring
      _ ≤ 4 * N ^ 2 * ((1 + b₀) * K * X) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith only [hN2, hN0]) (sq_nonneg _)
      _ = (2 * N * (1 + b₀) * K * X) ^ 2 := by ring
  have hT2 : |(A *ᵥ u) ⬝ᵥ fun x => χ x * (Q x - bv)| ≤ 2 * N * (1 + b₀) * K * X := by
    have h1 := h.voltA _ _ (mul_nonneg hb10 (mul_nonneg hK0 (mul_nonneg hq0.le hsv)))
      (hχ.lip_mul hQ)
    refine (Transfer.abs_mulVec_right_le h.netA h.irrA _ u h1).trans
      (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
    calc N * ((1 + b₀) * (K * (q * sv))) ^ 2 * (2 * energy A u)
        ≤ N * ((1 + b₀) * (K * (q * sv))) ^ 2 * (2 * su ^ 2) := by gcongr
      _ = 2 * N * ((1 + b₀) * K * X) ^ 2 := by rw [hX]; ring
      _ ≤ 4 * N ^ 2 * ((1 + b₀) * K * X) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith only [hN2, hN0]) (sq_nonneg _)
      _ = (2 * N * (1 + b₀) * K * X) ^ 2 := by ring
  -- the terms with `1 - χ`
  set θ : Terminal d n → ℝ := fun x => 1 - χ x with hθ
  set u' : Terminal d n → ℝ := fun x => u x - bu with hu'
  set v' : Terminal d n → ℝ := fun x => v x - bv with hv'
  have hR : |(D *ᵥ (θ * u')) ⬝ᵥ v' - (A *ᵥ u') ⬝ᵥ (θ * v')| ≤
      5 * N ^ 2 * (1 + b₀) * K * X := by
    rcases hcase with h1 | hc
    · have e : θ = 0 := by funext x; simp only [hθ, h1, sub_self, Pi.zero_apply]
      rw [e, zero_mul, zero_mul, mulVec_zero, zero_dotProduct, dotProduct_zero, sub_zero, abs_zero]
      positivity
    have eu : energy A u' = energy A u := Transfer.energy_sub_const h.netA u bu
    have euD : energy D u' = energy D u := Transfer.energy_sub_const h.netD u bu
    have ev : energy D v' = energy D v := Transfer.energy_sub_const h.netD v bv
    have hau : √(areaNormSq u') ≤ K * (r * su) := hP.area_le
    have hav : √(areaNormSq v') ≤ K * (q * sv) := hQ.area_le
    have hav2 : areaNormSq v' ≤ (K * (q * sv)) ^ 2 := (Real.sqrt_le_left (by positivity)).1 hav
    have hsuD : √(r * energy D u') ≤ N * (r * su) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [euD]
      calc r * energy D u ≤ r * (N * r * su ^ 2) := by
            refine mul_le_mul_of_nonneg_left ((hc.energy_le u).trans ?_) hr0.le
            exact mul_le_mul_of_nonneg_left hu (by positivity)
        _ = N * (r * su) ^ 2 := by ring
        _ ≤ N ^ 2 * (r * su) ^ 2 := mul_le_mul_of_nonneg_right hN2 (sq_nonneg _)
        _ = (N * (r * su)) ^ 2 := by ring
    have hsvD : √(r * energy D v') ≤ q * sv := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [ev, mul_pow, hqr]
      exact mul_le_mul_of_nonneg_left hv hr0.le
    -- the commutator
    have hC : |commutator D θ u' ⬝ᵥ v'| ≤ 3 * N ^ 2 * b₀ * K * X := by
      have h1 := h.comm_le hb₀ hχ.compl_lip u' v' hr0
      have h2 : √(r * energy D u') * √(r * energy D v') + √(areaNormSq u') * √(r * energy D v') +
          √(areaNormSq v') * √(r * energy D u') ≤ r * (3 * N * K * X) := by
        have t1 : √(r * energy D u') * √(r * energy D v') ≤ N * (r * su) * (q * sv) :=
          mul_le_mul hsuD hsvD (Real.sqrt_nonneg _) (by positivity)
        have t2 : √(areaNormSq u') * √(r * energy D v') ≤ K * (r * su) * (q * sv) :=
          mul_le_mul hau hsvD (Real.sqrt_nonneg _) (by positivity)
        have t3 : √(areaNormSq v') * √(r * energy D u') ≤ K * (q * sv) * (N * (r * su)) :=
          mul_le_mul hav hsuD (Real.sqrt_nonneg _) (by positivity)
        have hrX : 0 ≤ r * X := mul_nonneg hr0.le hX0
        have hNK : N ≤ N * K := le_mul_of_one_le_right hN0 hK
        have hKN : K ≤ N * K := le_mul_of_one_le_left hK0 hN
        calc _ ≤ (N + K + N * K) * (r * X) := by rw [hX]; linarith only [t1, t2, t3]
          _ ≤ (3 * (N * K)) * (r * X) :=
              mul_le_mul_of_nonneg_right (by linarith only [hNK, hKN]) hrX
          _ = r * (3 * N * K * X) := by ring
      have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg hN0 hb₀))
      refine le_of_mul_le_mul_left (h3.trans_eq ?_) hr0
      ring
    -- the difference
    have hE : energy D (θ * v') ≤ (2 * N * (1 + b₀) * K * sv) ^ 2 := by
      have h1 := h.energy_mul_le hb₀ hχ.compl_lip hχ.compl_abs_le v'
      rw [ev] at h1
      have h4 : r * energy D v ≤ r * sv ^ 2 := mul_le_mul_of_nonneg_left hv hr0.le
      have h5 : areaNormSq v' ≤ r * (K * sv) ^ 2 := hav2.trans_eq (by rw [← hqr]; ring)
      have h6 : r * energy D (θ * v') ≤
          N * (r * sv ^ 2) + N * b₀ ^ 2 * (r * sv ^ 2 + r * (K * sv) ^ 2) :=
        h1.trans (by gcongr)
      have h7 : energy D (θ * v') ≤ N * sv ^ 2 * (1 + b₀ ^ 2 * (1 + K ^ 2)) := by
        refine le_of_mul_le_mul_left (h6.trans_eq ?_) hr0
        ring
      have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
      have hb2 : 1 ≤ (1 + b₀) ^ 2 := one_le_pow₀ hb1
      have hb3 : b₀ ^ 2 ≤ (1 + b₀) ^ 2 := pow_le_pow_left₀ hb₀ (by linarith only) 2
      have h8 : 1 + b₀ ^ 2 * (1 + K ^ 2) ≤ 4 * ((1 + b₀) ^ 2 * K ^ 2) := by
        have a1 : 1 ≤ (1 + b₀) ^ 2 * K ^ 2 := one_le_mul_of_one_le_of_one_le hb2 hK2
        have a2 : b₀ ^ 2 * (1 + K ^ 2) ≤ (1 + b₀) ^ 2 * (2 * K ^ 2) :=
          mul_le_mul hb3 (by linarith only [hK2]) (by positivity) (sq_nonneg _)
        linarith only [a1, a2]
      calc energy D (θ * v') ≤ N ^ 2 * sv ^ 2 * (4 * ((1 + b₀) ^ 2 * K ^ 2)) :=
            h7.trans (mul_le_mul (mul_le_mul_of_nonneg_right hN2 (sq_nonneg _)) h8
              (by positivity) (by positivity))
        _ = (2 * N * (1 + b₀) * K * sv) ^ 2 := by ring
    have hF : |pairing (D - A) (θ * v') u'| ≤ 2 * N ^ 2 * (1 + b₀) * K * X := by
      refine (hc.pairing_le u' (θ * v')).trans ?_
      have h1 : √(energy A u' * energy D (θ * v')) ≤ su * (2 * N * (1 + b₀) * K * sv) := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [eu, mul_pow]
        exact mul_le_mul hu hE (h.netD.energy_nonneg _) (sq_nonneg _)
      refine (mul_le_mul_of_nonneg_left h1 (mul_nonneg hN0 hq0.le)).trans_eq ?_
      rw [hX]; ring
    rw [remainder_eq]
    refine (abs_add_le _ _).trans ((add_le_add hC hF).trans ?_)
    have h9 : 0 ≤ N ^ 2 * K * X := by positivity
    linarith only [h9]
  rw [transfer_split h.netA h.netD χ u v P Q bu bv]
  refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) hR).trans ?_)
  have h10 : N * ((1 + b₀) * K * X) ≤ N ^ 2 * ((1 + b₀) * K * X) :=
    mul_le_mul_of_nonneg_right hN2 (by positivity)
  linarith only [hT1, hT2, h10]

/-- **The energy of the transferred voltage** on one cell. -/
theorem energy_cutCell_le (hs : IsCellScale q r N b₀ K su sv) (h : IsCutPair r N A D)
    (hχ : IsCellCutoff b₀ χ) (hu : energy A u ≤ su ^ 2)
    (hP : IsNearConst (K * (r * su)) bu u P)
    (hcase : (∀ x, χ x = 1) ∨ IsCloseMap q r N A D) :
    energy D (fun x => (1 - χ x) * u x + χ x * P x) ≤
      8 * N ^ 2 * (1 + b₀) ^ 2 * K ^ 2 * (r * su ^ 2) := by
  obtain ⟨hq, hqr, hN, hb₀, hK, hsu, -⟩ := hs
  have hr1 : 1 ≤ r := hqr ▸ one_le_pow₀ hq
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hN2 : N ≤ N ^ 2 := le_self_pow₀ hN two_ne_zero
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have hb2 : 1 ≤ (1 + b₀) ^ 2 := one_le_pow₀ (by linarith only [hb₀])
  have hb3 : b₀ ^ 2 ≤ (1 + b₀) ^ 2 := pow_le_pow_left₀ hb₀ (by linarith only) 2
  set Y := r * su ^ 2 with hY
  have hY0 : 0 ≤ Y := mul_nonneg hr0.le (sq_nonneg _)
  set θ : Terminal d n → ℝ := fun x => 1 - χ x with hθ
  set u' : Terminal d n → ℝ := fun x => u x - bu with hu'
  set M := N ^ 2 * (1 + b₀) ^ 2 * K ^ 2 with hM
  have e1 : (fun x => (1 - χ x) * u x + χ x * P x) = fun x =>
      ((fun x => χ x * (P x - bu)) + θ * u') x - -bu := by
    funext x; simp only [Pi.add_apply, Pi.mul_apply, hθ, hu']; ring
  have h1 : energy D (fun x => χ x * (P x - bu)) ≤ M * Y := by
    refine (Change.energy_le_price h.netD h.irrD _).trans ((h.voltD hr0 _ _ (by positivity)
      (hχ.lip_mul hP)).trans ?_)
    have e : N * ((1 + b₀) * (K * (r * su))) ^ 2 / r = N * ((1 + b₀) ^ 2 * K ^ 2 * Y) := by
      rw [hY]; field_simp
    rw [e]
    exact (mul_le_mul_of_nonneg_right hN2 (by positivity)).trans_eq (by rw [hM]; ring)
  have h2 : energy D (θ * u') ≤ 3 * M * Y := by
    rcases hcase with h3 | hc
    · have e : θ * u' = 0 := by funext x; simp only [hθ, h3, sub_self, Pi.mul_apply, zero_mul,
        Pi.zero_apply]
      have e0 : energy D (0 : Terminal d n → ℝ) = 0 := by simp [energy, pairing]
      rw [e, e0]
      positivity
    have euD : energy D u' = energy D u := Transfer.energy_sub_const h.netD u bu
    have hau : areaNormSq u' ≤ (K * (r * su)) ^ 2 :=
      (Real.sqrt_le_left (by positivity)).1 hP.area_le
    have h4 := h.energy_mul_le hb₀ hχ.compl_lip hχ.compl_abs_le u'
    rw [euD] at h4
    have h5 : energy D u ≤ N * Y := (hc.energy_le u).trans (by
      rw [hY, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hu (by positivity))
    have h6 : r * energy D (θ * u') ≤
        N * (r * (N * Y)) + N * b₀ ^ 2 * (r * (N * Y) + (K * (r * su)) ^ 2) :=
      h4.trans (by gcongr)
    have h7 : energy D (θ * u') ≤ N ^ 2 * Y + b₀ ^ 2 * (N ^ 2 * Y) + b₀ ^ 2 * (N * K ^ 2 * Y) := by
      refine le_of_mul_le_mul_left (h6.trans_eq ?_) hr0
      rw [hY]; ring
    have a0 : 0 ≤ N ^ 2 * Y := by positivity
    have a1 : N ^ 2 * Y ≤ M * Y := by
      have : 1 * 1 ≤ (1 + b₀) ^ 2 * K ^ 2 := mul_le_mul hb2 hK2 zero_le_one (sq_nonneg _)
      calc N ^ 2 * Y = N ^ 2 * Y * (1 * 1) := by ring
        _ ≤ N ^ 2 * Y * ((1 + b₀) ^ 2 * K ^ 2) := mul_le_mul_of_nonneg_left this a0
        _ = M * Y := by rw [hM]; ring
    have a2 : b₀ ^ 2 * (N ^ 2 * Y) ≤ M * Y := by
      calc b₀ ^ 2 * (N ^ 2 * Y) ≤ (1 + b₀) ^ 2 * (N ^ 2 * Y) * K ^ 2 :=
            (mul_le_mul_of_nonneg_right hb3 a0).trans
              (le_mul_of_one_le_right (by positivity) hK2)
        _ = M * Y := by rw [hM]; ring
    have a3 : b₀ ^ 2 * (N * K ^ 2 * Y) ≤ M * Y := by
      calc b₀ ^ 2 * (N * K ^ 2 * Y) ≤ (1 + b₀) ^ 2 * (N ^ 2 * K ^ 2 * Y) := by gcongr
        _ = M * Y := by rw [hM]; ring
    linarith only [h7, a1, a2, a3]
  rw [e1, Transfer.energy_sub_const h.netD]
  refine (Change.energy_add_le h.netD _ _).trans ?_
  have e : 8 * N ^ 2 * (1 + b₀) ^ 2 * K ^ 2 * Y = 8 * (M * Y) := by rw [hM]; ring
  rw [e]
  linarith only [h1, h2]

end Estimate

end HDHC.ExtG
