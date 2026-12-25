import HDHCPlane.Proofs.Cube.Caccioppoli
import HDHCPlane.Proofs.Kernel.Localization.Column
import HDHCPlane.Statements.Kernel.AverageBounds
import HDHCPlane.Statements.Kernel.Localization

/-!
# Lemma `l:local`, proof

Proof of `HDHC.Plane.Localization.Stmt` (node S19), from `AverageBounds.Stmt` and `Growth.Stmt` as
hypotheses: the minimality of the local functions, Caccioppoli on the cube `n + Q_T`, the regularity
(D8) on `E_{2ϱ}(y)`, `l:disc` with the bumps, and the mixture that gives `K_{r,ϱ}`.
-/

open MeasureTheory Set

namespace HDHC.Plane

open P10

/-- S19, `l:local`, from `l:avg` and `l:growth`. -/
theorem Localization.proof_of (hA : AverageBounds.Stmt) (hG : Growth.Stmt) :
    Localization.Stmt := by
  intro c hc
  obtain ⟨Cc, hCc1, hCacc⟩ := Caccioppoli.proof c.γ hc.γ_nonneg hc.γ_lt_one
  obtain ⟨K, hK0, hdual⟩ := bump_duality c.γ hc.γ_nonneg hc.γ_lt_one
  obtain ⟨mA, CA, hCA1, hAvg⟩ := hA c hc
  obtain ⟨Cμ, hCμ0, hmom⟩ := moment_le
  have hCc0 : 0 ≤ Cc := zero_le_one.trans hCc1
  have hCA0 : 0 < CA := one_pos.trans_le hCA1
  have hcC0 : 0 ≤ c.C := zero_le_one.trans hc.one_le_C
  have hκ := hc.κ_pos
  set p : ℕ := ⌈1 / (1 - c.γ)⌉₊ with hp
  set m₁ : ℕ := ⌈(mA : ℝ) / c.κ⌉₊ with hm₁
  set C₁ : ℝ := max 4 (4 * (4 * CA) ^ (c.κ⁻¹)) with hC₁
  set Cξ : ℝ := 4 * K * (4 * (1 + c.C)) * (48 * (6 * Cc)) with hCξ
  have hCξ0 : 0 ≤ Cξ := by positivity
  refine ⟨C₁, m₁, mA + p + 4, le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro N _
  obtain ⟨CN, hCN⟩ := GaussMixture.proof.2.2.1 N
  set AH : ℝ := K * (2 * c.C) * (48 * (6 * Cc)) * Cμ with hAH
  set AT : ℝ := (2 + CA) * (1 + Cξ) * (max CN 0 * 4 ^ N) with hAT
  have hAH0 : 0 ≤ AH := by positivity
  have hAT0 : 0 ≤ AT := by
    have : 0 ≤ max CN 0 := le_max_right _ _
    positivity
  refine ⟨max 1 (max (4 * (AH + AT)) (2 * Cξ)), le_max_left _ _, ?_⟩
  intro Λ sbar a φ σ X H hom y r ϱ T u hr hϱ2 hϱ hT hu
  have hΛ1 := hom.isHomMatrix.one_le
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ1
  have hq := hom.isHomMatrix.isShape
  obtain ⟨hgrφ, hgrσ⟩ := hasGrowth_of_growth hG hc hom
  set q := shape sbar with hqdef
  set n := nearest 1 y with hn
  set X0 := X n with hX0
  have hX1 : 1 ≤ X0 := hom.one_le_X n
  have hX00 : 0 < X0 := one_pos.trans_le hX1
  set Y := max r X0 with hY
  have hY0 : 0 < Y := lt_max_of_lt_left hr
  have hϱ0 : 0 < ϱ := by linarith
  have hC₁4 : 4 ≤ C₁ := le_max_left _ _
  have h4Y : 4 * Y ≤ ϱ :=
    le_trans (mul_le_mul_of_nonneg_right
      (le_trans hC₁4 (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hΛ1))) hY0.le) hϱ
  have h4X : 4 * X0 ≤ ϱ := le_trans (by gcongr; exact le_max_right _ _) h4Y
  have hC₁X : C₁ * Λ ^ m₁ * X0 ≤ ϱ :=
    le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) hϱ
  obtain ⟨⟨jT, hjT⟩, hT1, hT2⟩ := hT
  have hΛϱ : ϱ ≤ Λ * ϱ := le_mul_of_one_le_left hϱ0.le hΛ1
  have hTϱ : 72 * Λ * ϱ ≤ T := hT1
  have hTbig : ϱ ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  -- the cubes `n + Q_T` and `U_k`
  set Q : Cube 2 := latticeCube n jT with hQdef
  have hQside : Q.side = T := hjT.symm
  have hQc : ∀ i, Q.center i = (n i : ℝ) := fun _ => rfl
  have hQ0 : 0 < Q.side := hQside ▸ hT0
  set k := nearest T y with hk
  set U : Cube 2 := localCube T k with hUdef
  have hUside : U.side = 3 * T := rfl
  have hUc : ∀ i, U.center i = T * (k i : ℝ) := fun _ => rfl
  have hgood : IsGood c.γ Λ Q a :=
    hom.cube_good n jT (by rw [← hjT]; change X0 ≤ T; linarith)
  obtain ⟨hclQ, hQsQ, hE2, hvolh, hvolQs⟩ := local_geometry (y := y) (Q := Q) (U := U) hΛ1 hq
    hϱ2 hT1 hT2 hQside hUside hQc hUc
  set ω := localOsc T φ y with hω
  have hω0 : 0 ≤ ω :=
    le_max_of_le_left (mul_nonneg (inv_nonneg.2 hT0.le) (Real.sqrt_nonneg _))
  set B : ℝ := (AH + AT) * Λ ^ (mA + p + 4) *
    ((Y / r) ^ 2 * (Y / ϱ) ^ (99 / 100 : ℝ) * ω + (1 + ω) * (r / ϱ) ^ N) with hB
  have hB0 : 0 ≤ B := by positivity
  -- one column
  have hcol : ∀ i : Fin 2, ∃ ξ : Vec 2, vecLen ξ ≤ Cξ * Λ ^ (p + 3) * ω ∧ ∀ j : Fin 2,
      |localG q r ϱ u y j i - ((Pi.single i 1 - ξ : Vec 2) j +
          matVecMul (heatGrad q r φ y) (Pi.single i 1 - ξ) j)| ≤ B ∧
      |localF a.field q r ϱ u y j i - (matVecMul sbar (Pi.single i 1 - ξ) j +
          matVecMul (rot * heatGrad q r σ y) (Pi.single i 1 - ξ) j)| ≤ B := by
    intro i
    obtain ⟨ξ, hξ, hent⟩ := local_column hc hom hgrφ hgrσ (y := y) (r := r) (ϱ := ϱ) (T := T)
      (mA := mA) (p := p) (Q := Q) (U := U) (k := k) (hu i) hT0 hr hϱ2 h4X hQside hUside hclQ rfl
      hQsQ hE2 hvolh hvolQs hCc0 (Nat.le_ceil _) (hCacc Λ Q a hgood) hK0 hCA0
      (fun s R => hdual Λ q a y s R hΛ1 hq)
      (fun s e j hs hXs => ((hAvg Λ sbar a φ σ X H hom y).1 s e j hs).1 hXs)
      (hmom r hr (ϱ / 4))
      (small_factor (mA := mA) (m₁ := m₁) hCA0 hκ hΛ1 hX00 hϱ0 (Nat.le_ceil _) hC₁X)
    have hξ' : vecLen ξ ≤ Cξ * Λ ^ (p + 3) * ω := by
      refine hξ.trans (le_of_eq ?_)
      rw [hCξ, hω]
    refine ⟨ξ, hξ', fun j => ?_⟩
    set e' : Vec 2 := Pi.single i 1 - ξ with he'
    have h2 : vecLen e' ≤ (1 + Cξ) * Λ ^ (p + 3) * (1 + ω) :=
      vecLen_single_sub_le i hξ' hCξ0 hω0 (one_le_pow₀ hΛ1)
    have h1 : (mixLaw r).real (Ioi (ϱ / 4)) ≤ max CN 0 * 4 ^ N * (r / ϱ) ^ N := by
      refine (hCN r (ϱ / 4) hr (by linarith)).trans ?_
      have e : (r / (ϱ / 4)) ^ N = 4 ^ N * (r / ϱ) ^ N := by
        rw [← mul_pow]
        congr 1
        ring
      rw [e, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (by norm_num) _))
        (pow_nonneg (div_nonneg hr.le hϱ0.le) _)
    have hfinal := column_arith (mA := mA) (p := p) (K := K) (cC := c.C) (Cc := Cc) (Cμ := Cμ)
      (CA := CA) (Cξ := Cξ) (M := max CN 0 * 4 ^ N) (ω := ω) (V := Y / r)
      (Z := (Y / ϱ) ^ (99 / 100 : ℝ)) (R := (r / ϱ) ^ N) hΛ1 hK0 hcC0 hCc0 hCμ0 hCA0.le hCξ0
      (mul_nonneg (le_max_right _ _) (pow_nonneg (by norm_num) _)) hω0
      (Real.rpow_nonneg (div_nonneg hY0.le hϱ0.le) _) (pow_nonneg (div_nonneg hr.le hϱ0.le) _)
      h2 measureReal_nonneg h1
    rw [← hAH, ← hAT, ← hB] at hfinal
    exact ⟨(hent j).1.trans hfinal, (hent j).2.trans hfinal⟩
  -- assembly of the columns
  choose ξ hξ hent using hcol
  set Ξ : Mat 2 := Matrix.of fun j i => ξ i j with hΞ
  have hcolΞ : ∀ (M : Mat 2) (j i : Fin 2),
      (M * (1 - Ξ)) j i = matVecMul M (Pi.single i 1 - ξ i) j := by
    intro M j i
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.sub_apply, Matrix.one_apply, hΞ, Matrix.of_apply, Pi.sub_apply, Pi.single_apply]
  have hC1 : 4 * (AH + AT) ≤ max 1 (max (4 * (AH + AT)) (2 * Cξ)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hC2 : 2 * Cξ ≤ max 1 (max (4 * (AH + AT)) (2 * Cξ)) :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨Ξ, ?_, ?_⟩
  · have h1 : ∀ j i, |Ξ j i| ≤ Cξ * Λ ^ (p + 3) * ω := by
      intro j i
      refine le_trans ?_ (hξ i)
      refine Real.abs_le_sqrt ?_
      change (ξ i j) ^ 2 ≤ vecNormSq (ξ i)
      simp only [vecNormSq, vecDot, Fin.sum_univ_two, sq]
      fin_cases j
      · exact le_add_of_nonneg_right (mul_self_nonneg _)
      · exact le_add_of_nonneg_left (mul_self_nonneg _)
    refine (opNorm_le_two_mul (by positivity) h1).trans ?_
    have h2 : Λ ^ (p + 3) ≤ Λ ^ (mA + p + 4) := pow_le_pow_right₀ hΛ1 (by omega)
    calc 2 * (Cξ * Λ ^ (p + 3) * ω) = 2 * Cξ * Λ ^ (p + 3) * ω := by ring
      _ ≤ _ := by gcongr
  · have h1 : opNorm (localG q r ϱ u y - (1 + heatGrad q r φ y) * (1 - Ξ)) ≤ 2 * B := by
      refine opNorm_le_two_mul hB0 fun j i => ?_
      have e : ((1 + heatGrad q r φ y) * (1 - Ξ)) j i =
          (Pi.single i 1 - ξ i : Vec 2) j +
            matVecMul (heatGrad q r φ y) (Pi.single i 1 - ξ i) j := by
        rw [add_mul, one_mul, Matrix.add_apply, hcolΞ]
        congr 1
        rw [Matrix.sub_apply, Matrix.one_apply, hΞ, Matrix.of_apply, Pi.sub_apply,
          Pi.single_apply]
      rw [Matrix.sub_apply, e]
      exact (hent i j).1
    have h2 : opNorm (localF a.field q r ϱ u y -
        (sbar + rot * heatGrad q r σ y) * (1 - Ξ)) ≤ 2 * B := by
      refine opNorm_le_two_mul hB0 fun j i => ?_
      have e : ((sbar + rot * heatGrad q r σ y) * (1 - Ξ)) j i =
          matVecMul sbar (Pi.single i 1 - ξ i) j +
            matVecMul (rot * heatGrad q r σ y) (Pi.single i 1 - ξ i) j := by
        rw [add_mul, Matrix.add_apply, hcolΞ, hcolΞ]
      rw [Matrix.sub_apply, e]
      exact (hent i j).2
    refine (add_le_add h1 h2).trans ?_
    have h3 : 0 ≤ Λ ^ (mA + p + 4) *
        ((Y / r) ^ 2 * (Y / ϱ) ^ (99 / 100 : ℝ) * ω + (1 + ω) * (r / ϱ) ^ N) := by positivity
    calc 2 * B + 2 * B = 4 * (AH + AT) * (Λ ^ (mA + p + 4) *
          ((Y / r) ^ 2 * (Y / ϱ) ^ (99 / 100 : ℝ) * ω + (1 + ω) * (r / ϱ) ^ N)) := by
          rw [hB]; ring
      _ ≤ max 1 (max (4 * (AH + AT)) (2 * Cξ)) * (Λ ^ (mA + p + 4) *
          ((Y / r) ^ 2 * (Y / ϱ) ^ (99 / 100 : ℝ) * ω + (1 + ω) * (r / ϱ) ^ N)) :=
        mul_le_mul_of_nonneg_right hC1 h3
      _ = _ := by ring

end HDHC.Plane
