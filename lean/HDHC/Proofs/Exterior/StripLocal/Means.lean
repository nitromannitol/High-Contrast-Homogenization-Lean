module

public import HDHC.Proofs.Compact.DifferenceCost.Levels
public import HDHC.Proofs.Compact.MeanPotential
public import HDHC.Proofs.Compact.MeanPotential.Means
public import HDHC.Proofs.Compact.RadiusCovering.Norms
public import HDHC.Proofs.Exterior.StripLocal.Linear

/-!
# The last mean of a strip

Helper of `StripLocal.Stmt`. The length `n_*` of the last mean, the matrix `n_* A_W` with its norms,
and small facts on norms and constants.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.X7

open HDHC.MeanPotential

variable {d n : ℕ}

/-! ## Small facts -/

theorem opNorm_mul_le' (A B : Mat d) : opNorm (A * B) ≤ opNorm A * opNorm B := by
  unfold opNorm
  rw [map_mul]
  exact norm_mul_le _ _

theorem opNorm_smul' {t : ℝ} (ht : 0 ≤ t) (A : Mat d) : opNorm (t • A) = t * opNorm A := by
  unfold opNorm
  rw [map_smul, norm_smul, Real.norm_of_nonneg ht]

theorem opNorm_zero' : opNorm (0 : Mat d) = 0 := by
  unfold opNorm
  rw [map_zero, norm_zero]

theorem opNorm_one_le : opNorm (1 : Mat d) ≤ 1 := by
  unfold opNorm
  rw [map_one]
  exact ContinuousLinearMap.norm_id_le

/-- A constant is below the same power of any number at least two. -/
theorem le_rpow_self {a x : ℝ} (ha : 0 ≤ a) (hx : 2 ≤ x) : a ≤ x ^ a := by
  refine le_trans ?_ (Real.rpow_le_rpow zero_le_two hx ha)
  have h1 := one_add_mul_self_le_rpow_one_add (s := (1 : ℝ)) (by norm_num) (p := max a 1)
    (le_max_right _ _)
  rw [one_add_one_eq_two] at h1
  rcases le_total a 1 with h | h
  · exact h.trans (Real.one_le_rpow one_le_two ha)
  · rw [max_eq_left h] at h1
    linarith

theorem kernelMean_const {χ : Vec d → ℝ} (hχ : IsBump χ) {L : Mat d} (hL : L.PosDef) (κ : ℝ) :
    kernelMean χ L (fun _ => κ) = fun _ => κ := by
  funext x
  have h : ∫ y, meanKernel χ L (x - y) = 1 := by
    rw [integral_sub_left_eq_self (meanKernel χ L) volume x]
    exact integral_meanKernel hχ hL
  change ∫ y, meanKernel χ L (x - y) • κ = κ
  rw [integral_smul_const, h, one_smul]

variable {S : Type} [MeasurableSpace S]

omit [MeasurableSpace S] in
theorem stripMean_last (E K : ℝ) (N₁ i₀ : ℕ) (G : ℕ → Level d n S) :
    stripMean E K N₁ G (Fin.last (N₁ + i₀)) =
      (2 ^ i₀ * (G N₁).radius Exterior.bet (1 / 4) E K) • (G N₁).A := by
  unfold stripMean
  rw [Fin.val_last]
  split
  · have h : i₀ = 0 := by omega
    subst h
    rw [pow_zero, one_mul]
    rfl
  · rw [Nat.add_sub_cancel_left]

theorem posDef_stripMean [StandardBorelSpace S] {𝔟 : CompactBase} {E₀ : ℝ → ℝ → ℝ}
    (hE₀ : IsThreshold d 𝔟 E₀) {c E K : ℝ} (hd : 3 ≤ d) (hc : 1 ≤ c) (hE : E₀ (1 / 4) c ≤ E)
    {V : CellEnv d S} (hn : 1 ≤ n) (hK : 1 < K) (hV : IsCellEnv 𝔟 K V) {N₁ i₀ : ℕ}
    {F : Level d n S} {G : ℕ → Level d n S} (hchain : IsStripChain 𝔟 V c E K N₁ F G i₀)
    (i : Fin (N₁ + i₀ + 1)) : (stripMean E K N₁ G i).PosDef := by
  have hsh : IsShape Exterior.bet (1 / 4) := by
    constructor <;> norm_num [Exterior.bet, Exterior.eps]
  obtain ⟨κ, -, hκ⟩ := DiffCost.exists_levelBounds LevelDecay.proof d 𝔟 c hd hc
  have h : ∀ j ≤ N₁, 0 < (G j).radius Exterior.bet (1 / 4) E K ∧ (G j).A.PosDef := by
    intro j hj
    have hG := hchain.level j hj
    have hU : 0 < (G j).U := by linarith [hG.one_le]
    obtain ⟨h1, -, -⟩ := hE₀.one_level Exterior.bet (1 / 4) c E hsh hc hE n S V K hn hK hV _ hG
    exact ⟨lt_of_lt_of_le (Real.rpow_pos_of_pos hU _) h1,
      (hκ n S V K hn hK hV _ hG).posDef⟩
  unfold stripMean
  split
  · next hi => exact (h i hi).2.smul (h i hi).1
  · exact (h N₁ le_rfl).2.smul (mul_pos (pow_pos two_pos _) (h N₁ le_rfl).1)

/-! ## The length of the last mean -/

/-- What is used of the length `n_*` of the last mean `n_* A_W`. -/
structure LastLength (K κ E : ℝ) (F W : Level d n S) (ns : ℝ) : Prop where
  one_le : 1 ≤ ns
  U_le_sq : F.U ≤ ns ^ 2
  le_sq : ns ≤ F.U ^ (2 : ℝ)
  low : F.radius Exterior.bet (1 / 4) E K * F.U ^ (Exterior.sig / 2) ≤ ns
  posDef : (ns • W.A).PosDef
  norm_le : opNorm (ns • W.A) ≤ (2 * K) ^ (E + 2 * κ + 1) * F.U ^ (13 / 10 : ℝ)
  inv_eq : (ns • W.A)⁻¹ = ns⁻¹ • W.A⁻¹
  norm_inv_le : opNorm (ns • W.A)⁻¹ ≤ (2 * K) ^ κ / ns

omit [MeasurableSpace S] in
theorem lastLength {K κ E : ℝ} {F W : Level d n S} {ns : ℝ} (hd1 : 1 ≤ d) (hK : 1 < K)
    (hκ0 : 0 ≤ κ) (hU1 : 1 ≤ F.U) (hFb : DiffCost.LevelBounds K κ F)
    (hWb : DiffCost.LevelBounds K κ W) (hW1 : 1 ≤ W.U) (hWF : W.U ≤ F.U) (hFM : F.M.PosSemidef)
    (hSFlow : F.U ^ Exterior.bet ≤ F.radius Exterior.bet (1 / 4) E K)
    (hnslow : F.radius Exterior.bet (1 / 4) E K * F.U ^ (Exterior.sig / 2) ≤ ns)
    (hnsup : ns ≤ 2 * (F.radius Exterior.bet (1 / 4) E K * F.U ^ (Exterior.sig / 2)))
    (hUC : (2 * K) ^ (E + κ + 1) ≤ F.U) : LastLength K κ E F W ns := by
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hU0 : 0 < F.U := by linarith
  have hW0' : 0 < W.U := by linarith
  have hKp : ∀ a b : ℝ, a ≤ b → (2 * K) ^ a ≤ (2 * K) ^ b := fun a b h =>
    Real.rpow_le_rpow_of_exponent_le h2K1 h
  have hUp : ∀ a b : ℝ, a ≤ b → F.U ^ a ≤ F.U ^ b := fun a b h =>
    Real.rpow_le_rpow_of_exponent_le hU1 h
  have hKpos : ∀ a : ℝ, 0 < (2 * K) ^ a := fun a => Real.rpow_pos_of_pos h2K0 a
  have hUpos : ∀ a : ℝ, 0 < F.U ^ a := fun a => Real.rpow_pos_of_pos hU0 a
  obtain ⟨SF, hSF⟩ : ∃ SF, SF = F.radius Exterior.bet (1 / 4) E K := ⟨_, rfl⟩
  rw [← hSF] at hSFlow hnslow hnsup
  have hbet0 : 0 ≤ Exterior.bet := by norm_num [Exterior.bet, Exterior.eps]
  have hSF1 : 1 ≤ SF := (Real.one_le_rpow hU1 hbet0).trans hSFlow
  have hSF0 : 0 < SF := by linarith
  have hsig0 : 0 ≤ Exterior.sig / 2 := by norm_num [Exterior.sig]
  have hns1 : 1 ≤ ns := (one_le_mul_of_one_le_of_one_le hSF1
    (Real.one_le_rpow hU1 hsig0)).trans hnslow
  have hns0 : 0 < ns := by linarith
  have hnsU : F.U ≤ ns ^ 2 := by
    have h1 : F.U ^ (1 / 2 : ℝ) ≤ ns := by
      refine (hUp _ Exterior.bet (by norm_num [Exterior.bet, Exterior.eps])).trans
        (hSFlow.trans ?_)
      exact (le_mul_of_one_le_right hSF0.le (Real.one_le_rpow hU1 hsig0)).trans hnslow
    have h2 := pow_le_pow_left₀ (hUpos _).le h1 2
    rw [← Real.rpow_natCast (F.U ^ (1 / 2 : ℝ)), ← Real.rpow_mul hU0.le] at h2
    norm_num at h2
    exact h2
  have hSFup : SF ≤ (2 * K) ^ (E + κ) * F.U ^ (Exterior.bet + 1 / 4) := by
    rw [hSF]
    exact hFb.radius_le hd1 hK hκ0 hU0 hFM (psdSqrt_mul_self hFM) (by norm_num) (by norm_num)
  have hns45 : ns ≤ (2 * K) ^ (E + κ + 1) * F.U ^ (4 / 5 : ℝ) := by
    refine hnsup.trans ?_
    have h1 : F.U ^ (Exterior.bet + 1 / 4) * F.U ^ (Exterior.sig / 2) ≤ F.U ^ (4 / 5 : ℝ) := by
      rw [← Real.rpow_add hU0]
      exact hUp _ _ (by norm_num [Exterior.bet, Exterior.eps, Exterior.sig])
    have h2 : 2 * (2 * K) ^ (E + κ) ≤ (2 * K) ^ (E + κ + 1) := by
      rw [Real.rpow_add h2K0 (E + κ) 1, Real.rpow_one, mul_comm]
      exact mul_le_mul_of_nonneg_left h2K (hKpos _).le
    calc 2 * (SF * F.U ^ (Exterior.sig / 2))
        ≤ 2 * ((2 * K) ^ (E + κ) * F.U ^ (Exterior.bet + 1 / 4) * F.U ^ (Exterior.sig / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSFup (hUpos _).le) zero_le_two
      _ = 2 * (2 * K) ^ (E + κ) *
          (F.U ^ (Exterior.bet + 1 / 4) * F.U ^ (Exterior.sig / 2)) := by ring
      _ ≤ (2 * K) ^ (E + κ + 1) * F.U ^ (4 / 5 : ℝ) :=
          mul_le_mul h2 h1 (mul_nonneg (hUpos _).le (hUpos _).le) (hKpos _).le
  have hnsU2 : ns ≤ F.U ^ (2 : ℝ) := by
    refine hns45.trans ((mul_le_mul hUC (hUp _ 1 (by norm_num)) (hUpos _).le hU0.le).trans_eq ?_)
    rw [Real.rpow_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
  have hWA : opNorm W.A ≤ (2 * K) ^ κ * √W.U := hWb.opNorm_le hK hκ0 hW1
  have hWAi : opNorm W.A⁻¹ ≤ (2 * K) ^ κ := hWb.opNorm_inv_le hK hκ0
  have hsW : √W.U ≤ F.U ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow hW0'.le hWF (by norm_num)
  have hN : opNorm (ns • W.A) ≤ (2 * K) ^ (E + 2 * κ + 1) * F.U ^ (13 / 10 : ℝ) := by
    rw [opNorm_smul' hns0.le]
    refine (mul_le_mul hns45 (hWA.trans (mul_le_mul_of_nonneg_left hsW (hKpos _).le))
      (opNorm_nonneg _) (mul_nonneg (hKpos _).le (hUpos _).le)).trans_eq ?_
    rw [mul_mul_mul_comm, ← Real.rpow_add h2K0, ← Real.rpow_add hU0,
      show E + κ + 1 + κ = E + 2 * κ + 1 by ring, show (4 / 5 : ℝ) + 1 / 2 = 13 / 10 by norm_num]
  have hinv : (ns • W.A)⁻¹ = ns⁻¹ • W.A⁻¹ := by
    refine inv_eq_right_inv ?_
    rw [smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hns0.ne', one_smul,
      Matrix.mul_nonsing_inv _ hWb.isUnit_det]
  have hI : opNorm (ns • W.A)⁻¹ ≤ (2 * K) ^ κ / ns := by
    rw [hinv, opNorm_smul' (inv_nonneg.2 hns0.le), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hWAi hns0.le
  exact ⟨hns1, hnsU, hnsU2, hSF ▸ hnslow, hWb.posDef.smul hns0, hN, hinv, hI⟩

/-! ## The bounds of `LastFields` for one kernel -/

variable (V : CellEnv d S)

/-- The three bounds of `LastFields` for the means `f` and `j` of the two fields with one kernel. -/
def LastBounds (K C δ E ns : ℝ) (F W : Level d n S) (f j : Sample d S → Vec d) : Prop :=
  meanNormSq V (fun x => W.A *ᵥ f x) ≤
      lossFactor K F.U C δ * ENNReal.ofReal (F.U *
        (F.radius Exterior.bet (1 / 4) E K * F.U ^ (2 * Exterior.eta)) ^ 2 / ns ^ 2) ∧
    meanNormSq V (fun x => W.A⁻¹ *ᵥ (j x - W.Km *ᵥ f x)) ≤
      lossFactor K F.U C δ * ENNReal.ofReal (F.U / W.U *
        (F.radius Exterior.bet (1 / 4) E K * F.U ^ (2 * Exterior.eta)) ^ 2 / ns ^ 2) ∧
    ∫⁻ x, ENNReal.ofReal (F.form (f x, j x)) ∂V.law ≤
      lossFactor K F.U C δ * ENNReal.ofReal
        ((F.radius Exterior.bet (1 / 4) E K * F.U ^ (2 * Exterior.eta)) ^ 2 / ns ^ 2)

end HDHC.X7
