module

public import HDHC.Defs.ThreeStart.Fields
public import HDHC.Statements.ThreeStart.CubeMeanDecay
public import HDHC.Statements.ThreeStart.CubeMeanOneLevel
public import HDHC.Statements.ThreeStart.FieldMeans
public import HDHC.Statements.ThreeStart.LongTail
public import HDHC.Statements.ThreeStart.OneLevelTrial
public import HDHC.Statements.ThreeStart.StartSolutions
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Assembly: the two bounds for the mean price of a cube, d = 3

Nodes T3.5, corollary (76'): the trial at one level with the decay of T3.3, respectively of T3.10.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

/-- There is an even smooth probability density supported in the unit ball. -/
theorem exists_isBump (d : ℕ) : ∃ ρ : Vec d → ℝ, IsBump ρ := by
  have hd : (0 : ℝ) < d + 1 := by positivity
  let f : ContDiffBump (0 : Vec d) :=
    ⟨1 / (2 * (d + 1)), 1 / (d + 1), by positivity, by
      apply one_div_lt_one_div_of_lt hd; linarith⟩
  refine ⟨f.normed volume, f.contDiff_normed, ?_, f.nonneg_normed, f.normed_neg,
    f.integral_normed⟩
  rw [f.tsupport_normed_eq]
  intro x hx
  refine ⟨x, ?_, by simp⟩
  have hx' : ‖x‖ ≤ 1 / (d + 1 : ℝ) := mem_closedBall_zero_iff.1 hx
  have h1 : ∀ i, x i * x i ≤ (1 / (d + 1 : ℝ)) ^ 2 := fun i => by
    rw [← sq, ← sq_abs (x i)]
    exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm x i).trans hx') 2
  calc vecNormSq x = ∑ i, x i * x i := rfl
    _ ≤ ∑ _i : Fin d, (1 / (d + 1 : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ => h1 i
    _ = d / (d + 1 : ℝ) ^ 2 := by simp [div_eq_mul_inv]
    _ < 1 := by rw [div_lt_one (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) d]

/-- The decay hypothesis of `OneLevelTrial` with `A₀ = (2KU)^e`. -/
def HasFieldDecay (s : WalkConst) (a p : ℝ) (ρ : Vec 3 → ℝ) : Prop :=
  ∃ e : ℝ, 0 ≤ e ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv 3 n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → E.HasAdmissibleMass s U →
      ∀ T Km, E.IsMeanMatrix U T Km → ∀ b u₁ u₂, E.IsMinPair U T Km b u₁ u₂ →
      ∀ (m : ℕ) (χ : Vec 3 → ℝ), IsKernel 2 χ → ∀ (y : Vec 3) (z : Fin 3 → ℤ),
        E.fieldMean U ρ b u₁ u₂ χ ((2 ^ m : ℝ) • 1) a y z ≤
          ENNReal.ofReal ((2 * K * U) ^ e * (2 ^ m : ℝ) ^ (-p) * (meanForm T Km b.1 b.2 / √U))

theorem cubeMean_of_decay (hsol : StartSolutions.Stmt) (htr : OneLevelTrial.Stmt)
    {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2) (hp1 : p ≠ 1)
    (hdec : ∀ (s : WalkConst) (a : ℝ) (ρ : Vec 3 → ℝ), 0 ≤ a → IsBump ρ → HasFieldDecay s a p ρ)
    (s : WalkConst) : ∃ c : ℝ,
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv 3 n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → E.HasAdmissibleMass s U →
      ∀ T Km, E.IsMeanMatrix U T Km → ∀ (z₀ : Fin 3 → ℤ) (L : ℕ), 1 ≤ L → ∀ q r : Vec 3,
        ∫⁻ x, ENNReal.ofReal
            (cubePrice (fun z => physMap U (E.field x z)) (cubeCells z₀ L) (q, r)) ∂E.law ≤
          ENNReal.ofReal ((1 + (2 * K * U) ^ c * (L : ℝ) ^ (-min p 1)) * meanForm T Km q r) := by
  obtain ⟨c₀, hsol⟩ := hsol 3 s le_rfl
  obtain ⟨a, ha, htr⟩ := htr s
  obtain ⟨ρ, hρ⟩ := exists_isBump 3
  obtain ⟨c, htr⟩ := htr ρ p hρ hp0 hp2 hp1
  obtain ⟨e, he, hdec⟩ := hdec s a ρ ha hρ
  refine ⟨c + e, ?_⟩
  intro n S _ _ E K U hK hU hE hm T Km hT z₀ L hL q r
  have hKU : 1 ≤ 2 * K * U := by nlinarith
  obtain ⟨u₁, h1, -⟩ := hsol n S E K U hK hU hE hm E (Or.inl rfl) (splitSlope T Km q r 1)
  obtain ⟨u₂, h2, -⟩ := hsol n S E K U hK hU hE hm E.transpose (Or.inr rfl)
    (splitSlope T Km q r (-1))
  have hu : E.IsMinPair U T Km (q, r) u₁ u₂ := ⟨h1, h2⟩
  have h := (htr n S E K U hK hU hE hm T Km hT (q, r) u₁ u₂ hu ((2 * K * U) ^ e)
    (Real.one_le_rpow hKU he) (hdec n S E K U hK hU hE hm T Km hT (q, r) u₁ u₂ hu) z₀ L hL).2
  rwa [← Real.rpow_add (by linarith)] at h

/-- (76') from T3.3 and T3.5. -/
theorem cubeMeanDecay_of (hsol : StartSolutions.Stmt) (htr : OneLevelTrial.Stmt)
    (hf : FieldMeans.Stmt) : CubeMeanDecay.Stmt := by
  intro s
  have key := cubeMean_of_decay hsol htr (p := 9 / 10) (by norm_num) (by norm_num) (by norm_num)
    (fun s a ρ ha hρ => ?_) s
  · rwa [min_eq_left (by norm_num : (9 / 10 : ℝ) ≤ 1)] at key
  obtain ⟨c, hf⟩ := hf s ρ a hρ ha (1 / 20) (by norm_num)
  refine ⟨max c 0 + 4, by positivity, ?_⟩
  intro n S _ _ E K U hK hU hE hm T Km hT b u₁ u₂ hu m χ hχ y z
  have hl : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  refine (hf n S E K U hK hU hE hm T Km hT b u₁ u₂ hu (2 ^ m) χ hl hχ y z).trans ?_
  have hU0 : 0 < U := by linarith
  have hKU : 1 ≤ 2 * K * U := by nlinarith
  set l : ℝ := 2 ^ m
  have hl0 : 0 < l := by linarith
  have hG : 0 ≤ meanForm T Km b.1 b.2 / √U := by
    refine div_nonneg ?_ (Real.sqrt_nonneg _)
    have h1 := hT.posDef.posSemidef.dotProduct_mulVec_nonneg b.1
    have h2 := hT.posDef.inv.posSemidef.dotProduct_mulVec_nonneg (b.2 - Km *ᵥ b.1)
    simp only [star_trivial] at h1 h2
    exact add_nonneg h1 h2
  rw [lossFactor, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hG)
  have h1 : (2 * K) ^ c ≤ (2 * K * U) ^ max c 0 :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)).trans
      (Real.rpow_le_rpow (by linarith) (by nlinarith) (le_max_right _ _))
  have h2 : (U * l) ^ (1 / 20 : ℝ) ≤ U * l ^ (1 / 20 : ℝ) := by
    rw [Real.mul_rpow hU0.le hl0.le]
    gcongr
    simpa using Real.rpow_le_rpow_of_exponent_le hU (by norm_num : (1 / 20 : ℝ) ≤ 1)
  have h3 : U * min 1 (U ^ 2 / l) ≤ U ^ 3 * l⁻¹ := by
    calc U * min 1 (U ^ 2 / l) ≤ U * (U ^ 2 / l) := by gcongr; exact min_le_right _ _
      _ = U ^ 3 * l⁻¹ := by ring
  have h4 : l ^ (1 / 20 : ℝ) * l⁻¹ ≤ l ^ (-(9 / 10) : ℝ) := by
    rw [← Real.rpow_neg_one l, ← Real.rpow_add hl0]
    exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  have h5 : U ^ 4 ≤ (2 * K * U) ^ (4 : ℝ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact pow_le_pow_left₀ hU0.le (by nlinarith) 4
  have h0 : 0 ≤ min 1 (U ^ 2 / l) := by positivity
  calc (2 * K) ^ c * (U * l) ^ (1 / 20 : ℝ) * (U * min 1 (U ^ 2 / l))
      ≤ (2 * K * U) ^ max c 0 * (U * l ^ (1 / 20 : ℝ)) * (U ^ 3 * l⁻¹) := by gcongr
    _ = (2 * K * U) ^ max c 0 * U ^ 4 * (l ^ (1 / 20 : ℝ) * l⁻¹) := by ring
    _ ≤ (2 * K * U) ^ max c 0 * (2 * K * U) ^ (4 : ℝ) * l ^ (-(9 / 10) : ℝ) := by gcongr
    _ = _ := by rw [← Real.rpow_add (by linarith)]

/-- T3.11 from T3.10 and T3.5. -/
theorem cubeMeanOneLevel_of (hsol : StartSolutions.Stmt) (htr : OneLevelTrial.Stmt)
    (hf : LongTail.Stmt) : CubeMeanOneLevel.Stmt := by
  intro s
  have key := cubeMean_of_decay hsol htr (p := 26 / 25) (by norm_num) (by norm_num) (by norm_num)
    (fun s a ρ ha hρ => ?_) s
  · rwa [min_eq_right (by norm_num : (1 : ℝ) ≤ 26 / 25)] at key
  obtain ⟨c, hf⟩ := hf s ρ 1 a hρ zero_le_one ha
  refine ⟨max c 0, le_max_right _ _, ?_⟩
  intro n S _ _ E K U hK hU hE hm T Km hT b u₁ u₂ hu m χ hχ y z
  have hl : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hKU : 2 ≤ 2 * K * U := by nlinarith
  have hone : opNorm (1 : Mat 3) ≤ 1 := by
    rw [opNorm, map_one]
    exact ContinuousLinearMap.norm_id_le
  have hrad : HasRadiusGE ((2 ^ m : ℝ) • (1 : Mat 3)) 1 := fun w => by
    have h1 : vecNormSq (((2 ^ m : ℝ) • (1 : Mat 3)) *ᵥ w) = (2 ^ m : ℝ) ^ 2 * vecNormSq w := by
      rw [smul_mulVec, one_mulVec]
      simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : 0 ≤ vecNormSq w := by
      simp only [vecNormSq, vecDot]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rw [h1]
    gcongr
  refine (hf n S E K U hK hU hE hm T Km hT b u₁ u₂ hu 1 (2 ^ m) χ PosDef.one
    (by rw [inv_one, Real.rpow_one]; linarith) hl hrad hχ y z).trans ?_
  have hG : 0 ≤ meanForm T Km b.1 b.2 / √U := by
    refine div_nonneg ?_ (Real.sqrt_nonneg _)
    have h1 := hT.posDef.posSemidef.dotProduct_mulVec_nonneg b.1
    have h2 := hT.posDef.inv.posSemidef.dotProduct_mulVec_nonneg (b.2 - Km *ᵥ b.1)
    simp only [star_trivial] at h1 h2
    exact add_nonneg h1 h2
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hG)
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)) (by positivity)

end HDHC
