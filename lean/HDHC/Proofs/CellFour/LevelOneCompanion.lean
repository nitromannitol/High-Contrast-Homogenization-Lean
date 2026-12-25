module

public import HDHC.Statements.CellFour.LevelOneCompanion
import HDHC.Proofs.Network.ClassCellBounds
import HDHC.Proofs.Network.PriceDefect
import HDHC.Proofs.Network.PriceValues
import HDHC.Proofs.Walk.CompanionInstances
import HDHC.Proofs.Walk.ConstantMono
import HDHC.Defs.Network.CellFacts

/-!
# Proof of `LevelOneCompanion.Stmt`

The comparison of the prices of `Λ₁` and `Λ_U` gives the comparison of `D` and `A` after scaling,
also for the transposed maps. Minimizing the price over the current gives the energies, and the
defect of the current `A y` gives the pairing. The class of `Λ₁` at level one gives the four bounds
for `√U D` at level one, hence for `D` at level `U`, and the companion follows.
-/

@[expose] public section

open Matrix

namespace HDHC

private theorem LevelOneCompanion.energy_smul_map {X : Type*} [Fintype X] (Λ : Matrix X X ℝ)
    (s : ℝ) (f : X → ℝ) : energy (s • Λ) f = s * energy Λ f := by
  rw [energy, energy, pairing_eq_dotProduct, pairing_eq_dotProduct, smul_mulVec, dotProduct_smul,
    smul_eq_mul]

private theorem LevelOneCompanion.irreducible_smul {X : Type*} [Fintype X] {Λ : Matrix X X ℝ}
    (h : IsIrreducible Λ) {s : ℝ} (hs : s ≠ 0) : IsIrreducible (s • Λ) := by
  intro f hf
  rw [LevelOneCompanion.energy_smul_map] at hf
  exact h f ((mul_eq_zero.1 hf).resolve_left hs)

/-- The four bounds at level one for `L` give the four bounds at level `U` for `L / √U`. -/
private theorem LevelOneCompanion.bounds_scaled {d n : ℕ} {U c M : ℝ} {L : CellMap d n}
    (h : HasCellBounds 1 c M L) (hn : IsNetwork L) (hi : IsIrreducible L) (hU : 1 ≤ U)
    (hM : 0 ≤ M) : HasCellBounds U c M ((√U)⁻¹ • L) := by
  have hr : 1 ≤ √U := Real.one_le_sqrt.2 hU
  have hr0 : 0 < √U := zero_lt_one.trans_le hr
  have hr2 : √U * √U = U := Real.mul_self_sqrt (zero_le_one.trans hU)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (√U)⁻¹ := ⟨_, rfl⟩
  rw [← hs]
  have hs0 : 0 < s := hs ▸ inv_pos.2 hr0
  have hs1 : s ≤ 1 := hs ▸ inv_le_one_of_one_le₀ hr
  have hsr : s * √U = 1 := hs ▸ inv_mul_cancel₀ hr0.ne'
  have hUs : U * s = √U := by linear_combination √U * hsr - s * hr2
  have hE : ∀ v : Terminal d n → ℝ, 0 ≤ energy L v := fun v => hn.energy_nonneg v
  refine ⟨fun v => ?_, fun ℓ b hb hℓ => ?_, fun ℓ v b t hb hℓ ht => ?_,
    fun ℓ v w b hb hℓ => ?_⟩
  · rw [LevelOneCompanion.energy_smul_map]
    have h1 := h.mean v
    have h2 := mul_le_mul_of_nonneg_left hr (mul_nonneg hM (hE v))
    have h3 : M * U * (s * energy L v) = M * energy L v * √U := by
      rw [← hUs]
      ring
    rw [h3]
    linear_combination h1 + h2
  · have h1 := (PriceValues.proof _ L hn hi).2 ℓ 0 (by simp [IsZeroTotal])
    have h2 := h1.2.2.2 s hs0
    rw [smul_zero] at h2
    have h3 := PriceN2.price_nonneg hn hi ℓ (h := 0) (by simp [IsZeroTotal])
    rw [h2]
    exact (mul_le_of_le_one_left h3 hs1).trans (h.voltage ℓ b hb hℓ)
  · rw [LevelOneCompanion.energy_smul_map, LevelOneCompanion.energy_smul_map]
    have h1 := mul_le_mul_of_nonneg_left (h.product ℓ v b t hb hℓ ht) hs0.le
    have hA := areaNormSq_nonneg v
    have h2 : s * areaNormSq v ≤ areaNormSq v := mul_le_of_le_one_left hA hs1
    have h3 : s * energy L v ≤ U * (s * energy L v) :=
      le_mul_of_one_le_left (mul_nonneg hs0.le (hE v)) hU
    have h4 := mul_le_mul_of_nonneg_left (add_le_add h3 h2) (mul_nonneg hM (sq_nonneg b))
    linear_combination h1 + h4
  · have hc : commutator (s • L) ℓ v = s • commutator L ℓ v := by
      simp only [commutator, smul_mulVec, smul_sub, mul_smul_comm]
    have hroot : ∀ u : Terminal d n → ℝ, s * √(energy L u) ≤ √(s * energy L u) := by
      intro u
      rw [Real.sqrt_mul hs0.le]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      exact Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_of_le_one_left hs0.le hs1)
    rw [hc, smul_dotProduct, smul_eq_mul, abs_mul, abs_of_pos hs0,
      LevelOneCompanion.energy_smul_map, LevelOneCompanion.energy_smul_map]
    have h1 := mul_le_mul_of_nonneg_left (h.comm ℓ v w b hb hℓ) hs0.le
    have h2 : U * (s * energy L v) * (s * energy L w) = 1 * energy L v * energy L w := by
      linear_combination (energy L v * energy L w) * (s * hUs + hsr)
    rw [h2]
    have h3 : s * √(1 * energy L v * energy L w) ≤ √(1 * energy L v * energy L w) :=
      mul_le_of_le_one_left (Real.sqrt_nonneg _) hs1
    have h4 := mul_le_mul_of_nonneg_left (hroot w) (Real.sqrt_nonneg (areaNormSq v))
    have h5 := mul_le_mul_of_nonneg_left (hroot v) (Real.sqrt_nonneg (areaNormSq w))
    have h6 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h3 h4) h5) (mul_nonneg hM hb)
    refine h1.trans (le_trans (le_of_eq ?_) h6)
    ring

/-- The constant of a companion may be enlarged, from any nonnegative constant. -/
private theorem LevelOneCompanion.companion_mono {d n : ℕ} {U c c' H : ℝ} {A B : CellMap d n}
    (h : IsCompanion U c H A B) (hn : IsNetwork A) (hi : IsIrreducible A) (hU : 0 ≤ U)
    (hH : 1 ≤ H) (hc : 0 ≤ c) (hcc : c ≤ c') : IsCompanion U c' H A B := by
  have hM : c * H ^ c ≤ c' * H ^ c' := mul_rpow_self_mono hc hcc hH
  have hN : ∀ v : Terminal d n → ℝ, 0 ≤ localNormSq U A v := fun v =>
    add_nonneg (mul_nonneg hU (hn.energy_nonneg v)) (areaNormSq_nonneg v)
  have hcomm : ∀ B' : CellMap d n, HasCompanionComm U (c * H ^ c) A B' →
      HasCompanionComm U (c' * H ^ c') A B' := fun B' h' ℓ v w b hb hℓ => by
    refine (h' ℓ v w b hb hℓ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM hb) (Real.sqrt_nonneg _)) ?_)
    positivity
  refine ⟨h.toIsPlateMap.mono hM, fun v k hk => ?_, fun ℓ v b s hb hℓ hs => ?_,
    hcomm _ h.comm, hcomm _ h.comm_transpose⟩
  · exact (h.price_le v k hk).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcc (Real.sqrt_nonneg _))
      (PriceN2.price_nonneg hn hi v hk))
  · exact (h.product ℓ v b s hb hℓ hs).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hM (sq_nonneg _)) (hN v))

theorem LevelOneCompanion.proof : LevelOneCompanion.Stmt := by
  intro d hd C κ hC hκ
  obtain ⟨c₁, hc₁, hclass⟩ := ClassCellBounds.proof d hd
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = max (c₁ * C ^ 2) (max (2 * C) (max c₁ κ)) := ⟨_, rfl⟩
  have h01 : c₁ * C ^ 2 ≤ c₀ := hc₀ ▸ le_max_left _ _
  have h02 : 2 * C ≤ c₀ := hc₀ ▸ (le_max_left _ _).trans (le_max_right _ _)
  have h03 : c₁ ≤ c₀ :=
    hc₀ ▸ ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have h04 : κ ≤ c₀ :=
    hc₀ ▸ ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have h05 : 1 ≤ c₀ := hc₁.trans h03
  obtain ⟨c', hc', hinst⟩ := CompanionInstances.proof d c₀ hd h05
  refine ⟨max c₀ c', h05.trans (le_max_left _ _), ?_⟩
  intro n U H hU hH ΛU Λ₁ hΛU hΛ₁ hcomp A D hAD
  have hr : 1 ≤ √U := Real.one_le_sqrt.2 hU
  have hr0 : 0 < √U := zero_lt_one.trans_le hr
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  have hB : 1 ≤ C * H ^ C :=
    one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow hH (zero_le_one.trans hC))
  have hM0 : 0 ≤ c₁ * (C * H ^ C) ^ 2 := mul_nonneg (zero_le_one.trans hc₁) (sq_nonneg _)
  have hM : c₁ * (C * H ^ C) ^ 2 ≤ c₀ * H ^ c₀ := by
    have h1 : (H ^ C) ^ 2 = H ^ (2 * C) := by
      rw [← Real.rpow_mul_natCast hH0, mul_comm C]
      norm_num
    rw [mul_pow, h1, ← mul_assoc]
    exact mul_le_mul h01 (Real.rpow_le_rpow_of_exponent_le hH h02) (Real.rpow_nonneg hH0 _)
      (zero_le_one.trans h05)
  obtain ⟨hnU, hiU, hbU, hbUt⟩ := hclass n U _ hU hB ΛU hΛU
  have hΛ₁' : InClass (√1) (C * H ^ C) Λ₁ := by rwa [Real.sqrt_one]
  obtain ⟨hn1, hi1, hb1, hb1t⟩ := hclass n 1 _ le_rfl hB Λ₁ hΛ₁'
  simp only [Real.sqrt_one, inv_one, one_smul] at hb1 hb1t
  have hprice : ∀ y k : Terminal d n → ℝ, IsZeroTotal k →
      price Λ₁ y k ≤ κ * √U * price ΛU y k := by
    intro y k hk
    rcases hcomp with h | ⟨h1, h2⟩
    · have := (h.price_le y k hk).1
      rwa [div_one] at this
    · rw [h2, h1, Real.sqrt_one, mul_one]
      exact le_mul_of_one_le_left (PriceN2.price_nonneg hnU hiU y hk) (by linarith)
  -- the two orientations: `A = K / √U` and `D = L / √U`
  obtain ⟨K, L, hA, hD, hnK, hiK, hnL, hiL, hbK, hbL, hKL⟩ : ∃ K L : CellMap d n,
      A = (√U)⁻¹ • K ∧ D = (√U)⁻¹ • L ∧ IsNetwork K ∧ IsIrreducible K ∧ IsNetwork L ∧
        IsIrreducible L ∧ HasCellBounds U c₁ (c₁ * (C * H ^ C) ^ 2) ((√U)⁻¹ • K) ∧
        HasCellBounds 1 c₁ (c₁ * (C * H ^ C) ^ 2) L ∧
        ∀ y k : Terminal d n → ℝ, IsZeroTotal k → price L y k ≤ κ * √U * price K y k := by
    rcases hAD with ⟨hA, hD⟩ | ⟨hA, hD⟩
    · exact ⟨ΛU, Λ₁, hA, hD, hnU, hiU, hn1, hi1, hbU, hb1, hprice⟩
    · refine ⟨ΛUᵀ, Λ₁ᵀ, hA, hD, hnU.transpose, hiU.transpose, hn1.transpose, hi1.transpose,
        hbUt, hb1t, fun y k hk => ?_⟩
      have hk' : IsZeroTotal (-k) := by
        simpa [IsZeroTotal, Finset.sum_neg_distrib] using hk
      rw [((PriceValues.proof _ Λ₁ hn1 hi1).2 y k hk).2.2.1,
        ((PriceValues.proof _ ΛU hnU hiU).2 y k hk).2.2.1]
      exact hprice y (-k) hk'
  have hs0 : 0 < (√U)⁻¹ := inv_pos.2 hr0
  have hnA : IsNetwork A := hA ▸ hnK.smul hs0.le
  have hiA : IsIrreducible A := hA ▸ LevelOneCompanion.irreducible_smul hiK hs0.ne'
  have hnD : IsNetwork D := hD ▸ hnL.smul hs0.le
  have hiD : IsIrreducible D := hD ▸ LevelOneCompanion.irreducible_smul hiL hs0.ne'
  -- the prices
  have hQ : ∀ y k : Terminal d n → ℝ, IsZeroTotal k → price D y k ≤ κ * √U * price A y k := by
    intro y k hk
    have hk' : IsZeroTotal (√U • k) := by
      simp only [IsZeroTotal, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [show ∑ x, k x = 0 from hk, mul_zero]
    have hsk : (√U)⁻¹ • √U • k = k := inv_smul_smul₀ hr0.ne' k
    have h1 := (((PriceValues.proof _ L hnL hiL).2 y _ hk').2.2.2) _ hs0
    have h2 := (((PriceValues.proof _ K hnK hiK).2 y _ hk').2.2.2) _ hs0
    rw [hsk] at h1 h2
    rw [hD, hA, h1, h2]
    refine (mul_le_mul_of_nonneg_left (hKL y _ hk') hs0.le).trans_eq ?_
    ring
  have hE : ∀ y : Terminal d n → ℝ, energy D y ≤ κ * √U * energy A y := by
    intro y
    obtain ⟨k, hk, hkA⟩ := (((PriceValues.proof _ A hnA hiA).1 y).2.2).1
    have h1 : energy D y ≤ price D y k :=
      (((PriceValues.proof _ D hnD hiD).1 y).2.2).2 ⟨k, hk, rfl⟩
    rw [hkA]
    exact h1.trans (hQ y k hk)
  have hdiag : ∀ x, D x x ≤ κ * √U * A x x := by
    intro x
    have h : ∀ Λ : CellMap d n, energy Λ (Pi.single x (1 : ℝ)) = Λ x x := by
      intro Λ
      rw [energy, pairing_eq_dotProduct, mulVec_single_one, single_one_dotProduct]
      rfl
    have := hE (Pi.single x 1)
    rwa [h, h] at this
  have hpair : ∀ y z : Terminal d n → ℝ, |pairing (D - A) z y| ≤
      2 * √κ * √(√U) * √(energy A y * energy D z) := by
    intro y z
    have hAy : IsZeroTotal (A *ᵥ y) := by
      simp only [IsZeroTotal, mulVec, dotProduct]
      rw [Finset.sum_comm]
      simp [← Finset.sum_mul, hnA.col_sum]
    have h1 := PriceDefect.proof _ D hnD hiD y _ z hAy
    have h2 : price A y (A *ᵥ y) = 2 * energy A y := (((PriceValues.proof _ A hnA hiA).1 y)).1
    have h3 := hQ y _ hAy
    rw [h2] at h3
    have h4 : pairing (D - A) z y = -((A *ᵥ y - D *ᵥ y) ⬝ᵥ z) := by
      rw [pairing_eq_dotProduct, sub_mulVec, dotProduct_comm, ← neg_dotProduct, neg_sub]
    have hEz : 0 ≤ energy D z := hnD.energy_nonneg z
    have hEy : 0 ≤ energy A y := hnA.energy_nonneg y
    have hκ0 : 0 ≤ κ := by linarith
    have h5 : (2 * √κ * √(√U) * √(energy A y * energy D z)) ^ 2
        = 4 * κ * √U * (energy A y * energy D z) := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hκ0, Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt (mul_nonneg hEy hEz)]
      ring
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [h4, neg_sq, h5]
    have h6 := mul_le_mul_of_nonneg_right h3 hEz
    linear_combination h1 + 2 * h6
  -- the regularity and the companion
  have hAreg : IsRegularCellMap U c₀ H A :=
    ⟨hnA, hiA, (hA ▸ hbK).mono hnA hU0 h03 hM⟩
  have hDreg : IsRegularCellMap U c₀ H D :=
    ⟨hnD, hiD, (hD ▸ LevelOneCompanion.bounds_scaled hbL hnL hiL hU hM0).mono hnD hU0 h03 hM⟩
  have hLD : √U • D = L := by rw [hD, smul_inv_smul₀ hr0.ne']
  have hLreg : IsRegularCellMap 1 c₀ H (√U • D) := by
    rw [hLD]
    exact ⟨hnL, hiL, hbL.mono hnL zero_le_one h03 hM⟩
  have hcompanion : IsCompanion U c' H A D :=
    (hinst n U H hU hH A hAreg).2 D hLreg fun v k hk =>
      (hQ v k hk).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h04 (Real.sqrt_nonneg _))
        (PriceN2.price_nonneg hnA hiA v hk))
  exact ⟨hQ, hE, hdiag, hpair, hLreg.mono_const zero_le_one hH (le_max_left _ _),
    hDreg.mono_const hU0 hH (le_max_left _ _),
    LevelOneCompanion.companion_mono hcompanion hnA hiA hU0 hH (zero_le_one.trans hc')
      (le_max_right _ _)⟩

end HDHC
