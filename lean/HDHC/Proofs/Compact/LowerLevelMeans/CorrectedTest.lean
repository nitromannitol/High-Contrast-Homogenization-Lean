module

public import HDHC.Proofs.Compact.LowerLevelMeans.Patches
public import HDHC.Proofs.Compact.LowerLevelMeans.Truncation
public import HDHC.Proofs.Compact.SampleVarianceSplit
public import HDHC.Proofs.Walk.UnitPriceBounds
public import HDHC.Proofs.Walk.AdjointObservation.Glue
public import HDHC.Statements.Compact.LowerLevelLoads

/-!
# The corrected test

The test load `ψ b₁` of price at most one at the lower level `Z`, corrected by the family of C3a,
pairs with a voltage `g` with `Afg = t⁻¹ m φ` in mean square at most `lossFactor · e`, where `e`
bounds the energy of `g` and the mass of `φ` on one cell. Used with `LowerLevelLoads` as a
hypothesis.

Main results: `CompactK12.sq_fluxValue_le` (one sample), `CompactK12.exists_correctedLoad` (the
corrected load and its cost) and `CompactK12.exists_correctedTest` (the mean).
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.CompactK12

/-! ## One sample -/

section Sample

variable {d n : ℕ}

theorem isZeroTotal_network_mulVec {X : Type*} [Fintype X] [DecidableEq X] {A : Matrix X X ℝ}
    (hA : IsNetwork A) (v : X → ℝ) : IsZeroTotal (A *ᵥ v) := by
  change ∑ x, ∑ y, A x y * v y = 0
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [← Finset.sum_mul, hA.col_sum, zero_mul]

theorem isZeroTotal_add' {X : Type*} [Fintype X] {f g : X → ℝ} (hf : IsZeroTotal f)
    (hg : IsZeroTotal g) : IsZeroTotal (f + g) := by
  unfold IsZeroTotal at *
  simp only [Pi.add_apply, Finset.sum_add_distrib, hf, hg, add_zero]

theorem cauchy_two {a b c e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) :
    √(a * c) + √(b * e) ≤ √(a + b) * √(c + e) := by
  have h := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset Bool)
    (f := fun i => cond i a b) (g := fun i => cond i c e)
    (fun i => by cases i <;> assumption) (fun i => by cases i <;> assumption)
  simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false] at h
  rwa [Real.sqrt_mul ha, Real.sqrt_mul hb]

/-- The observation of the data `a`, `c` of the voltage `g`, after the correction `(y, h)` of the
flat pairs: `|𝓕(g)|² ≤ (Σ_S (2E_C(g) + t⁻¹ Σ m φ²)) (Σ_S (Q_U(Flat_C + Y_C) + t⁻¹ Σ m y²))`, if
`Afg = t⁻¹ m φ`. -/
theorem sq_fluxValue_le {U t c₁ : ℝ} (hd : 1 ≤ d) (hU : 1 ≤ U) (ht : 0 < t)
    {A : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ} (hH : ∀ z, 1 ≤ H z)
    (hA : ∀ z, IsRegularCellMap U c₁ (H z) (A z)) {m φ g y : Contact d n → ℝ}
    (hm : ∀ x, 0 ≤ m x) {h : (Fin d → ℤ) → Terminal d n → ℝ} {S : Finset (Fin d → ℤ)}
    (hcor : IsCorrection (S : Set (Fin d → ℤ)) y h) {a c : (Fin d → ℤ) → Vec d}
    (hsupp : ∀ z ∉ S, a z = 0 ∧ c z = 0)
    (heq : ∀ x, glueSum (fun z => A z *ᵥ cellVolt g z) x = t⁻¹ * m x * φ x) :
    Observation.fluxValue U A a c g ^ 2 ≤
      (∑ z ∈ S, (2 * cellE A z g + t⁻¹ * faceSum z fun x => m x * φ x ^ 2)) *
        ∑ z ∈ S, (unitPrice U (A z) (cellFlatVolt (a z) + cellVolt y z)
            (flatCurrent (c z) + h z) + t⁻¹ * faceSum z fun x => m x * y x ^ 2) := by
  classical
  have hU0 : 0 < U := by linarith
  have hsU : 0 < √U := Real.sqrt_pos.2 hU0
  have ht0 : 0 ≤ t⁻¹ := (inv_pos.2 ht).le
  have hnet : ∀ z, IsNetwork (A z) := fun z => (hA z).isNetwork
  obtain ⟨cP, -, hP⟩ := UnitPriceBounds.proof d c₁ hd
  -- the functional as a sum over `S`
  have h1 : Observation.fluxValue U A a c g = ∑ z ∈ S,
      ((A z *ᵥ cellVolt g z) ⬝ᵥ cellFlatVolt (a z) +
        (√U)⁻¹ * (flatCurrent (c z) ⬝ᵥ cellVolt g z)) := by
    refine tsum_eq_sum fun z hz => ?_
    have e1 : (cellFlatVolt (0 : Vec d) : Terminal d n → ℝ) = 0 := by
      funext x; simp [cellFlatVolt, vecDot]
    have e2 : (flatCurrent (0 : Vec d) : Terminal d n → ℝ) = 0 := by
      funext x; simp [flatCurrent, vecDot]
    rw [(hsupp z hz).1, (hsupp z hz).2, e1, e2, dotProduct_zero, zero_dotProduct, mul_zero,
      add_zero]
  -- the currents of the correction cancel
  have h2 : ∑ z ∈ S, h z ⬝ᵥ cellVolt g z = 0 := by
    have hs := AdjointObservation.hasSum_glueSum_mul (F := h) (s := S)
      (fun z hz => hcor.current_eq_zero z (by simpa using hz)) g
    refine hs.unique ?_
    have e : (fun x => glueSum h x * g x) = fun _ => (0 : ℝ) :=
      funext fun x => by rw [hcor.isCurrentField.2 x, zero_mul]
    rw [e]
    exact hasSum_zero
  -- the correction of the voltage meets the equation
  have h3 : ∑ z ∈ S, (A z *ᵥ cellVolt g z) ⬝ᵥ cellVolt y z =
      ∑ z ∈ S, t⁻¹ * faceSum z fun x => m x * φ x * y x := by
    set F : (Fin d → ℤ) → Terminal d n → ℝ :=
      fun z => if z ∈ S then A z *ᵥ cellVolt g z else 0 with hF
    have hF0 : ∀ z ∉ S, F z = 0 := fun z hz => by simp [hF, hz]
    have hy0 : ∀ x : Contact d n, x.1 ∉ S → y x = 0 := by
      intro x hx
      exact congrFun (hcor.volt_eq_zero x.1 (by simpa using hx)) ⟨x.2.1, true, x.2.2⟩
    have hy1 : ∀ x : Contact d n, ∀ z ∈ contactCells x, z ∉ S → y x = 0 := by
      intro x z hz hzS
      simp only [contactCells, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hy0 x hzS
      · have hz := congrFun (hcor.volt_eq_zero _ (by simpa using hzS))
          ⟨x.2.1, false, x.2.2⟩
        have e : glue (x.1 + Pi.single x.2.1 1) (⟨x.2.1, false, x.2.2⟩ : Terminal d n) = x := by
          simp [glue]
        simpa [cellVolt, e] using hz
    have hglue : ∀ x, glueSum F x * y x = (t⁻¹ * m x * φ x) * y x := by
      intro x
      by_cases hyx : y x = 0
      · rw [hyx, mul_zero, mul_zero]
      rw [← heq x]
      refine congrArg (· * y x) (tsum_congr fun z => Finset.sum_congr rfl fun b _ => ?_)
      by_cases hb : glue z b = x
      · have hz : z ∈ S := by
          by_contra hz
          exact hyx (hy1 x z (AdjointObservation.mem_contactCells_of_glue hb) hz)
        simp [hF, hz]
      · rw [ite_eq_right hb, ite_eq_right hb]
    have hs := AdjointObservation.hasSum_glueSum_mul (F := F) (s := S) hF0 y
    have e1 : ∑ z ∈ S, F z ⬝ᵥ cellVolt y z = ∑ z ∈ S, (A z *ᵥ cellVolt g z) ⬝ᵥ cellVolt y z :=
      Finset.sum_congr rfl fun z hz => by simp [hF, hz]
    rw [e1] at hs
    refine hs.unique ?_
    have hsupp' : ∀ x ∉ S ×ˢ (Finset.univ : Finset (FacePlace d n)),
        glueSum F x * y x = 0 := by
      intro x hx
      rw [hy0 x (fun h => hx (Finset.mem_product.2 ⟨h, Finset.mem_univ _⟩)), mul_zero]
    have h4 := hasSum_sum_of_ne_finset_zero (L := .unconditional _) hsupp'
    have e2 : ∑ x ∈ S ×ˢ (Finset.univ : Finset (FacePlace d n)), glueSum F x * y x =
        ∑ z ∈ S, t⁻¹ * faceSum z fun x => m x * φ x * y x := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [faceSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hglue]
      ring
    rwa [e2] at h4
  -- the pairing on one cell
  set l : (Fin d → ℤ) → Terminal d n → ℝ := fun z => cellFlatVolt (a z) + cellVolt y z with hl
  set k : (Fin d → ℤ) → Terminal d n → ℝ := fun z => flatCurrent (c z) + h z with hk
  set v : (Fin d → ℤ) → Terminal d n → ℝ := fun z => cellVolt g z with hv
  set J : (Fin d → ℤ) → ℝ := fun z =>
    (√U)⁻¹ * pairPairing (v z) (√U • (A z *ᵥ v z)) (l z) (k z) with hJ
  have h4 : Observation.fluxValue U A a c g =
      ∑ z ∈ S, (J z - t⁻¹ * faceSum z fun x => m x * φ x * y x) := by
    have e : ∀ z, (A z *ᵥ cellVolt g z) ⬝ᵥ cellFlatVolt (a z) +
        (√U)⁻¹ * (flatCurrent (c z) ⬝ᵥ cellVolt g z) =
        J z - (A z *ᵥ cellVolt g z) ⬝ᵥ cellVolt y z - (√U)⁻¹ * (h z ⬝ᵥ cellVolt g z) := by
      intro z
      simp only [hJ, hl, hk, hv, pairPairing, dotProduct_add, smul_dotProduct, smul_eq_mul]
      rw [dotProduct_comm (cellVolt g z) (flatCurrent (c z)),
        dotProduct_comm (cellVolt g z) (h z)]
      field_simp
      ring
    have e4 : ∑ z ∈ S, (√U)⁻¹ * (h z ⬝ᵥ cellVolt g z) = 0 := by
      rw [← Finset.mul_sum, h2, mul_zero]
    rw [h1, Finset.sum_congr rfl fun z _ => e z, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      e4, sub_zero, h3, ← Finset.sum_sub_distrib]
  -- the bounds on one cell
  set E : (Fin d → ℤ) → ℝ := fun z => cellE A z g with hE
  set M : (Fin d → ℤ) → ℝ := fun z => t⁻¹ * faceSum z fun x => m x * φ x ^ 2 with hM
  set Q : (Fin d → ℤ) → ℝ := fun z => unitPrice U (A z) (l z) (k z) with hQ
  set N : (Fin d → ℤ) → ℝ := fun z => t⁻¹ * faceSum z fun x => m x * y x ^ 2 with hN
  have hE0 : ∀ z, 0 ≤ E z := fun z => (hnet z).energy_nonneg _
  have hfs : ∀ (w : Contact d n → ℝ) z, 0 ≤ faceSum z fun x => m x * w x ^ 2 := fun w z =>
    Finset.sum_nonneg fun s _ => mul_nonneg (hm _) (sq_nonneg _)
  have hM0 : ∀ z, 0 ≤ M z := fun z => mul_nonneg ht0 (hfs φ z)
  have hN0 : ∀ z, 0 ≤ N z := fun z => mul_nonneg ht0 (hfs y z)
  have hzk : ∀ z, IsZeroTotal (k z) := fun z =>
    isZeroTotal_add' (WalkW10.sum_flatCurrent (c z)) (hcor.isCurrentField.1 z)
  have hzg : ∀ z, IsZeroTotal (√U • (A z *ᵥ v z)) := fun z => by
    have := isZeroTotal_network_mulVec (hnet z) (v z)
    unfold IsZeroTotal at this ⊢
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, this, mul_zero]
  have hQ0 : ∀ z, 0 ≤ Q z := fun z =>
    (hE0 z |> fun _ => (hnet z).energy_nonneg (l z)).trans
      ((hP n U (H z) hU (hH z) (A z) (hA z)).2.2.1 (l z) (k z) (hzk z))
  have hJb : ∀ z, |J z| ≤ √(2 * E z * Q z) := by
    intro z
    obtain ⟨hdu, hsol, -, -⟩ := hP n U (H z) hU (hH z) (A z) (hA z)
    have h := hdu (v z) (√U • (A z *ᵥ v z)) (l z) (k z) (hzg z) (hzk z)
    rw [hsol (v z)] at h
    simp only [hJ]
    rw [abs_mul, abs_inv, abs_of_pos hsU, inv_mul_eq_div]
    exact h
  have hMb : ∀ z, |t⁻¹ * faceSum z fun x => m x * φ x * y x| ≤ √(M z * N z) := by
    intro z
    refine Real.abs_le_sqrt ?_
    have hcs : (faceSum z fun x => m x * φ x * y x) ^ 2 ≤
        (faceSum z fun x => m x * φ x ^ 2) * faceSum z fun x => m x * y x ^ 2 := by
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun s _ => mul_nonneg (hm _)
        (sq_nonneg _)) (fun s _ => mul_nonneg (hm _) (sq_nonneg _)) fun s _ => le_of_eq ?_
      ring
    calc (t⁻¹ * faceSum z fun x => m x * φ x * y x) ^ 2
        = t⁻¹ ^ 2 * (faceSum z fun x => m x * φ x * y x) ^ 2 := by ring
      _ ≤ t⁻¹ ^ 2 * ((faceSum z fun x => m x * φ x ^ 2) * faceSum z fun x => m x * y x ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = M z * N z := by simp only [hM, hN]; ring
  have h5 : |Observation.fluxValue U A a c g| ≤
      √(∑ z ∈ S, (2 * E z + M z)) * √(∑ z ∈ S, (Q z + N z)) := by
    rw [h4]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun z _ => ?_).trans (Real.sum_sqrt_mul_sqrt_le S
      (f := fun z => 2 * E z + M z) (g := fun z => Q z + N z)
      (fun z => add_nonneg (mul_nonneg zero_le_two (hE0 z)) (hM0 z))
      (fun z => add_nonneg (hQ0 z) (hN0 z)))
    refine (abs_sub _ _).trans ((add_le_add (hJb z) (hMb z)).trans ?_)
    exact cauchy_two (mul_nonneg zero_le_two (hE0 z)) (hM0 z) (hQ0 z) (hN0 z)
  have hX0 : 0 ≤ ∑ z ∈ S, (2 * E z + M z) := Finset.sum_nonneg fun z _ =>
    add_nonneg (mul_nonneg zero_le_two (hE0 z)) (hM0 z)
  have hY0 : 0 ≤ ∑ z ∈ S, (Q z + N z) := Finset.sum_nonneg fun z _ => add_nonneg (hQ0 z) (hN0 z)
  have h6 := pow_le_pow_left₀ (abs_nonneg _) h5 2
  rwa [sq_abs, mul_pow, Real.sq_sqrt hX0, Real.sq_sqrt hY0] at h6

end Sample

theorem energy_add_const_network {X : Type*} [Fintype X] {Λ : Matrix X X ℝ} (h : IsNetwork Λ)
    (f : X → ℝ) (a : ℝ) : energy Λ (fun x => f x + a) = energy Λ f := by
  simp [h.energy_eq]

/-- Two voltages with the same differences have the same energy on every cell. -/
theorem cellE_eq_of_diff {d n : ℕ} {A : (Fin d → ℤ) → CellMap d n} (hA : IsNetwork (A 0))
    {v w : Contact d n → ℝ} (h : ∀ y y', v y - v y' = w y - w y') :
    cellE A 0 v = cellE A 0 w := by
  rcases isEmpty_or_nonempty (Terminal d n) with hn | ⟨⟨a₀⟩⟩
  · exact congrArg (energy (A 0)) (funext fun a => hn.elim a)
  have e : cellVolt v 0 = fun a => cellVolt w 0 a + (cellVolt v 0 a₀ - cellVolt w 0 a₀) := by
    funext a
    have := h (glue 0 a) (glue 0 a₀)
    simp only [cellVolt]
    linarith
  rw [cellE, cellE, e, energy_add_const_network hA]

theorem lossFactor_mono {K U C C' δ : ℝ} (hK : 1 < K) (hU : 0 ≤ U) (h : C ≤ C') :
    lossFactor K U C δ ≤ lossFactor K U C' δ :=
  ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (by linarith) h) (Real.rpow_nonneg hU _))

theorem ofReal_mul_lossFactor {K U C C' δ a : ℝ} (hK : 1 < K) (ha : a ≤ (2 * K) ^ C') :
    ENNReal.ofReal a * lossFactor K U C δ ≤ lossFactor K U (C' + C) δ := by
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal ha) _).trans_eq ?_
  unfold lossFactor
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg h2K0.le _), Real.rpow_add h2K0, mul_assoc]

/-! ## The corrected load -/

theorem self_le_two_mul_rpow {K x : ℝ} (hK : 1 < K) (hx : 1 ≤ x) : x ≤ (2 * K) ^ x := by
  have h := one_add_mul_self_le_rpow_one_add (s := 1) (by norm_num) hx
  calc x ≤ 1 + x * 1 := by linarith
    _ ≤ (1 + 1) ^ x := h
    _ ≤ (2 * K) ^ x := Real.rpow_le_rpow (by norm_num) (by linarith) (by linarith)

theorem form_smul {d n : ℕ} {S : Type*} (W : Level d n S) (t : ℝ) (b : BlockVec d) :
    W.form (t • b) = t ^ 2 * W.form b := by
  unfold Level.form meanForm
  have e : (t • b).2 - W.Km *ᵥ (t • b).1 = t • (b.2 - W.Km *ᵥ b.1) := by
    rw [Prod.smul_fst, Prod.smul_snd, mulVec_smul, smul_sub]
  rw [e, Prod.smul_fst, mulVec_smul, mulVec_smul]
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- `L = r A_Z` with `r ≥ S_Z` has the shortest radius at least one. -/
theorem posDef_and_radius {d : ℕ} {𝔟 : CompactBase} {E₀ : ℝ → ℝ → ℝ} (hd : 1 ≤ d)
    (hE₀ : IsThreshold d 𝔟 E₀) {β e c E : ℝ} (hs : IsShape β e) (hc : 1 ≤ c) (hE : E₀ e c ≤ E)
    {n : ℕ} {S : Type} [MeasurableSpace S] [StandardBorelSpace S] {V : CellEnv d S} {K : ℝ}
    (hn : 1 ≤ n) (hK : 1 < K) (hV : IsCellEnv 𝔟 K V) {W : Level d n S} (hW : IsLevel V c W)
    {r : ℝ} (hr : W.radius β e E K ≤ r) :
    1 ≤ W.radius β e E K ∧ 0 < r ∧ (r • W.A).PosDef ∧ (W.L β e E K).PosDef ∧
      HasRadiusGE (r • W.A) 1 := by
  obtain ⟨h1, h2, -⟩ := hE₀.one_level β e c E hs hc hE n S V K hn hK hV W hW
  have hU := hW.one_le
  have hβ : 0 ≤ β := by linarith [hs.half_lt]
  have hUβ : 1 ≤ W.U ^ β := Real.one_le_rpow hU hβ
  have hS : 1 ≤ W.radius β e E K := hUβ.trans h1
  have hS0 : 0 < W.radius β e E K := by linarith
  have hr0 : 0 < r := hS0.trans_le hr
  have hA := posDef_levelA hW
  have hrad : 1 ≤ (10 * (d : ℝ) * W.U ^ β) ^ 2 := by
    have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have : 1 ≤ 10 * (d : ℝ) * W.U ^ β := by nlinarith
    exact one_le_pow₀ this
  refine ⟨hS, hr0, hA.smul hr0, hA.smul hS0, fun w => ?_⟩
  have h3 := h2 w
  have e1 : (r • W.A) *ᵥ w = (r / W.radius β e E K) • ((W.L β e E K) *ᵥ w) := by
    rw [Level.L, smul_mulVec, smul_mulVec, smul_smul, div_mul_cancel₀ _ hS0.ne']
  have e2 : vecNormSq ((r • W.A) *ᵥ w) =
      (r / W.radius β e E K) ^ 2 * vecNormSq ((W.L β e E K) *ᵥ w) := by
    rw [e1]
    simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hw : 0 ≤ vecNormSq w := vecNormSq_nonneg w
  have hratio : 1 ≤ (r / W.radius β e E K) ^ 2 :=
    one_le_pow₀ ((one_le_div hS0).2 hr)
  rw [e2, one_pow, one_mul]
  calc vecNormSq w ≤ (10 * (d : ℝ) * W.U ^ β) ^ 2 * vecNormSq w := le_mul_of_one_le_left hw hrad
    _ ≤ vecNormSq ((W.L β e E K) *ᵥ w) := h3
    _ ≤ (r / W.radius β e E K) ^ 2 * vecNormSq ((W.L β e E K) *ᵥ w) :=
        le_mul_of_one_le_left (vecNormSq_nonneg _) hratio

/-- **The corrected load**, C3a applied to `ψ b₁`: a correction supported in a set `S` of at most
`(2K)^C V` cells, whose cost is at most `Σ_k Z_k P_k` with `Σ_k P_k ≤ (2K)^C / V`. -/
theorem exists_correctedLoad (hlow : LowerLevelLoads.Stmt) (d : ℕ) (𝔟 : CompactBase)
    (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ) (hd : 3 ≤ d) (h𝔟 : 2000 ≤ 𝔟.compare)
    (hE₀ : IsThreshold d 𝔟 E₀) (hs : IsShape β e) (hm : 2 ≤ m₀)
    (hC : CompactBound d 𝔟 E₀ β e m₀) (c E : ℝ) (hc : 1 ≤ c) (hE : E₀ e c ≤ E) :
    ∃ prof : WalkConst → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ, ∃ Cg : ℝ, 0 ≤ Cg ∧
      ∀ (s : WalkConst) (N : ℕ) (A : ℝ), 0 ≤ A →
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
      1 ≤ n → 1 < K → ∀ (F W : Level d n S), IsLevel V c W →
      ∀ (m : Sample d S → Contact d n → ℝ) (κ₀ t : ℝ), IsMassLevel 𝔟 s K c V F m κ₀ →
      IsChainBelow V 𝔟.compare c N F W →
      (2 * K) ^ (-A) * (F.U * W.radius β e E K ^ 2) ≤ t → 0 < t →
      ∀ (r : ℝ) (χ : Vec d → ℝ) (y : Vec d), W.radius β e E K ≤ r → IsKernel (m₀ + d + 2) χ →
      ∀ b₁ : BlockVec d, W.form b₁ ≤ 1 →
      ∃ (K₀ Sc : Finset (Fin d → ℤ)) (Z : (Fin d → ℤ) → Sample d S → ℝ≥0∞)
        (P : (Fin d → ℤ) → ℝ≥0∞) (yv : Sample d S → Contact d n → ℝ)
        (hc : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ),
        IsTameFamily V.law (prof s N A 0) K F.U Z ∧
        ∑ k ∈ K₀, P k ≤ ENNReal.ofReal ((2 * K) ^ Cg / (r • W.A).det) ∧
        (Sc.card : ℝ≥0∞) ≤ ENNReal.ofReal ((2 * K) ^ Cg * (r • W.A).det) ∧
        (∀ z ∉ Sc, sampleWeight χ (r • W.A) y z = 0) ∧
        ∀ᵐ x ∂V.law, IsCorrection (Sc : Set (Fin d → ℤ)) (yv x) (hc x) ∧
          ∑ z ∈ Sc, (ENNReal.ofReal (unitPrice F.U (F.field x z)
                (cellFlatVolt (sampleWeight χ (r • W.A) y z • b₁.1) + cellVolt (yv x) z)
                (flatCurrent (sampleWeight χ (r • W.A) y z • b₁.2) + hc x z)) +
              ENNReal.ofReal (t⁻¹ * faceSum z fun y' => m x y' * yv x y' ^ 2)) ≤
            ∑ k ∈ K₀, Z k x * P k := by
  classical
  obtain ⟨G, prof, r₀, hG, hlow⟩ := hlow d 𝔟 E₀ β e m₀ hd h𝔟 hE₀ hs hm hC c E hc hE
  have hd1 : 1 ≤ d := by omega
  set v : ℝ := (volume (eucBall d)).toReal with hv
  have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
  have hvol : volume (eucBall d) = ENNReal.ofReal v :=
    (ENNReal.ofReal_toReal volume_eucBall_lt_top.ne).symm
  set M₀ : ℕ := (∑ i ∈ Finset.range (m₀ + d + 1 + 1), d ^ i) * (16 * d + 1) ^ d with hM₀
  set Cg : ℝ := (G + (4 + 2 * d)) * d + ((M₀ : ℝ) + 1) * (v + 1) with hCg
  have hCg0 : 0 ≤ Cg :=
    add_nonneg (mul_nonneg (add_nonneg hG (add_nonneg (by norm_num)
      (mul_nonneg zero_le_two (Nat.cast_nonneg d)))) (Nat.cast_nonneg d))
      (mul_nonneg (add_nonneg (Nat.cast_nonneg M₀) zero_le_one) (add_nonneg hv0 zero_le_one))
  refine ⟨prof, Cg, hCg0, fun s N A hA n S _ _ V K hn hK F W hW m κ₀ t hF hchain hat ht r χ y
    hr hχ b₁ hb₁ => ?_⟩
  have hV := hF.cellEnv
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  obtain ⟨hS1, hr0, hL, hLW, hrad⟩ := posDef_and_radius hd1 hE₀ hs hc hE hn hK hV hW hr
  set L : Mat d := r • W.A with hLdef
  set LW : Mat d := W.L β e E K with hLWdef
  have hS0 : 0 < W.radius β e E K := by linarith
  set θ : ℝ := W.radius β e E K / r with hθ
  have hθ0 : 0 ≤ θ := div_nonneg hS0.le hr0.le
  have hθ1 : θ ≤ 1 := (div_le_one hr0).2 hr
  have hLWθ : LW = θ • L := by
    rw [hLWdef, hLdef, Level.L, smul_smul, hθ, div_mul_cancel₀ _ hr0.ne']
  set bf := loadFn χ L y b₁ with hbf
  have hbfl : IsLoadField (m₀ + d + 1) bf :=
    isLoadField_loadFn hχ.contDiff hχ.hasCompactSupport hL y b₁ _
  set T : Set (Vec d) := tsupport (weightFn χ L y) with hT
  have hTL : T ⊆ ellipsoid y L := tsupport_weightFn_subset hχ.support hL y
  -- the families of C3a
  obtain ⟨Y, hY, hlow⟩ := hlow n S V K hn hK hV W hW
  obtain ⟨Z, hZ, -, hbound⟩ := hlow s N A 0 F m κ₀ t hA le_rfl hF hchain hat ht
  set K₀ : Finset (Fin d → ℤ) := (finite_patches_meeting hd1 hLW y hTL).toFinset with hK₀
  have hK₀m : ∀ k, k ∈ K₀ ↔ (patch LW k ∩ T).Nonempty := fun k => by
    rw [hK₀, Set.Finite.mem_toFinset]
    rfl
  set Γ : ℝ := (2 * K) ^ G with hΓ
  have hΓ1 : 1 ≤ Γ := Real.one_le_rpow h2K hG
  have hcells : (⋃ k ∈ K₀, patchCells LW Γ k).Finite := by
    refine (finite_cells_of_mem L y (Γ + 3 + d)).subset (Set.iUnion₂_subset fun k hk z hz => ?_)
    exact intVec_mem_of_mem_patchCells hL hrad hθ0 hθ1 hLWθ (by linarith) hTL
      ((hK₀m k).1 hk) hz
  set Sc : Finset (Fin d → ℤ) := hcells.toFinset with hSc
  have hmemSc : ∀ z, z ∈ Sc ↔ ∃ k ∈ K₀, z ∈ patchCells LW Γ k := fun z => by
    rw [hSc, Set.Finite.mem_toFinset, Set.mem_iUnion₂]
    exact ⟨fun ⟨k, hk, h⟩ => ⟨k, hk, h⟩, fun ⟨k, hk, h⟩ => ⟨k, hk, h⟩⟩
  have hcellsub : ∀ k ∈ K₀, patchCells LW Γ k ⊆ (Sc : Set (Fin d → ℤ)) :=
    fun k hk z hz => Finset.mem_coe.2 ((hmemSc z).2 ⟨k, hk, hz⟩)
  have hψ : ∀ z ∉ Sc, sampleWeight χ L y z = 0 := by
    intro z hz
    by_contra h0
    have hzT : intVec z ∈ T := subset_tsupport _ (by rwa [Function.mem_support, weightFn_intVec])
    obtain ⟨k, hk⟩ : ∃ k, Y.bump k (intVec z) ≠ 0 := by
      by_contra h
      have h' : ∀ k, Y.bump k (intVec z) = 0 := fun k => by
        by_contra hk
        exact h ⟨k, hk⟩
      have h1 := hY.sum_bump (intVec z)
      simp only [h', tsum_zero] at h1
      exact zero_ne_one h1
    obtain ⟨w, hw, he⟩ := hY.support_bump k (subset_tsupport _ hk)
    refine hz ((hmemSc z).2 ⟨k, (hK₀m k).2 ⟨intVec z, ?_, hzT⟩, ?_⟩)
    · refine ⟨(2 : ℝ)⁻¹ • w, ?_, ?_⟩
      · have e : vecNormSq ((2 : ℝ)⁻¹ • w) = (4 : ℝ)⁻¹ * vecNormSq w := by
          simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        have h0 : 0 ≤ vecNormSq w := vecNormSq_nonneg w
        rw [e]; linarith
      · rw [he, mulVec_smul, smul_mulVec, smul_smul]
        norm_num
        rfl
    · refine ⟨0, fun i => by simp, Γ⁻¹ • w, ?_, ?_⟩
      · have e : vecNormSq (Γ⁻¹ • w) = (Γ⁻¹) ^ 2 * vecNormSq w := by
          simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        have h0 : 0 ≤ vecNormSq w := vecNormSq_nonneg w
        have h1 : (Γ⁻¹) ^ 2 ≤ 1 :=
          pow_le_one₀ (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ hΓ1)
        rw [e]
        exact (mul_le_of_le_one_left h0 h1).trans_lt hw
      · rw [add_zero, he, mulVec_smul, smul_mulVec, smul_smul,
          inv_mul_cancel₀ (by linarith : Γ ≠ 0), one_smul]
  set P : (Fin d → ℤ) → ℝ≥0∞ := fun k => patchIntegral W.form LW (m₀ + d + 1) bf k with hP
  have hdet : 0 < L.det := hL.det_pos
  -- the derivatives of the load
  have hder : ∀ i ≤ m₀ + d + 1, ∀ (j : Fin i → Fin d) (x : Vec d),
      W.form (coordDeriv LW j bf x) =
        (coordDeriv LW j (weightFn χ L y) x) ^ 2 * W.form b₁ := by
    intro i _ j x
    rw [hbf, coordDeriv_loadFn hχ.contDiff, form_smul]
  have hzero : ∀ k ∉ K₀, P k = 0 := by
    intro k hk
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => ?_
    refine setLIntegral_eq_zero (measurableSet_patch hLW k) fun x hx => ?_
    have hxT : x ∉ T := fun h => hk ((hK₀m k).2 ⟨x, hx, h⟩)
    rw [Pi.zero_apply, hder i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) j x,
      coordDeriv_weightFn_eq_zero _ _ _ _ hxT]
    simp
  have hPsum : ∑ k ∈ K₀, P k ≤ ENNReal.ofReal ((2 * K) ^ Cg / L.det) := by
    have h := sum_patchIntegral_le hd1 hLW K₀ W.form (m₀ + d + 1) bf (T := T)
      (isClosed_tsupport _).measurableSet (L.det⁻¹ ^ 2) (fun i hi j x => ?_)
      fun i hi j x hx => ?_
    · refine h.trans ?_
      have hTv : volume T ≤ ENNReal.ofReal (L.det * v) := by
        refine (measure_mono hTL).trans_eq ?_
        rw [volume_ellipsoid, abs_of_pos hdet, hvol, ← ENNReal.ofReal_mul hdet.le]
      have e1 : (∑ i ∈ Finset.range (m₀ + d + 1 + 1), (d : ℝ≥0∞) ^ i) *
          (((16 * d + 1) ^ d : ℕ) : ℝ≥0∞) = ENNReal.ofReal M₀ := by
        rw [ENNReal.ofReal_natCast, hM₀]
        push_cast
        ring
      rw [e1]
      refine (mul_le_mul_right (mul_le_mul_right hTv _) _).trans ?_
      rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e2 : (M₀ : ℝ) * (L.det⁻¹ ^ 2 * (L.det * v)) = (M₀ * v) / L.det := by
        field_simp
      rw [e2]
      refine div_le_div_of_nonneg_right ?_ hdet.le
      have h1 : (M₀ : ℝ) * v ≤ ((M₀ : ℝ) + 1) * (v + 1) := by
        have : (0 : ℝ) ≤ M₀ := Nat.cast_nonneg _
        nlinarith
      have h2 : ((M₀ : ℝ) + 1) * (v + 1) ≤ Cg := by
        rw [hCg]
        have : 0 ≤ (G + (4 + 2 * d)) * d := by positivity
        linarith
      have h3 : 1 ≤ ((M₀ : ℝ) + 1) * (v + 1) :=
        one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg _))
          (le_add_of_nonneg_left hv0)
      exact (h1.trans (self_le_two_mul_rpow hK h3)).trans
        (Real.rpow_le_rpow_of_exponent_le h2K h2)
    · rw [hder i hi j x]
      have h1 := abs_coordDeriv_weightFn_le hχ (A := W.A) (r := r) (s := W.radius β e E K) hr0
        hS0.le hr hdet y (k := i) (by omega) j x
      have h2 : (coordDeriv LW j (weightFn χ L y) x) ^ 2 ≤ L.det⁻¹ ^ 2 := by
        have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rwa [sq_abs] at h3
      exact (mul_le_mul_of_nonneg_left hb₁ (sq_nonneg _)).trans ((mul_one _).le.trans h2)
    · rw [hder i hi j x, coordDeriv_weightFn_eq_zero _ _ _ _ hx]
      simp
  have hcard : (Sc.card : ℝ≥0∞) ≤ ENNReal.ofReal ((2 * K) ^ Cg * L.det) := by
    have h := card_cells_le hL hrad (a := Γ + 3 + d) (by positivity) y Sc fun z hz => by
      obtain ⟨k, hk, h⟩ := (hmemSc z).1 hz
      exact intVec_mem_of_mem_patchCells hL hrad hθ0 hθ1 hLWθ (by linarith) hTL
        ((hK₀m k).1 hk) h
    refine h.trans ?_
    rw [hvol, ← ENNReal.ofReal_mul hdet.le, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have h42 : (1 : ℝ) ≤ 4 + 2 * d := by linarith
    have h1 : Γ + 3 + d + d ≤ (2 * K) ^ (G + (4 + 2 * d)) := by
      rw [Real.rpow_add h2K0, ← hΓ]
      have h2 := self_le_two_mul_rpow hK h42
      have h3 : Γ + 3 + d + d ≤ Γ * (4 + 2 * d) := by nlinarith
      exact h3.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
    have h4 : (Γ + 3 + d + d) ^ d ≤ (2 * K) ^ ((G + (4 + 2 * d)) * d) := by
      rw [Real.rpow_mul h2K0.le, Real.rpow_natCast]
      exact pow_le_pow_left₀ (by positivity) h1 d
    have h5 : v ≤ (2 * K) ^ (((M₀ : ℝ) + 1) * (v + 1)) := by
      have h6 : 1 ≤ v + 1 := le_add_of_nonneg_left hv0
      refine (le_add_of_nonneg_right zero_le_one).trans ((self_le_two_mul_rpow hK h6).trans
        (Real.rpow_le_rpow_of_exponent_le h2K ?_))
      exact le_mul_of_one_le_left (by linarith) (le_add_of_nonneg_left (Nat.cast_nonneg _))
    have h7 : (Γ + 3 + d + d) ^ d * v ≤ (2 * K) ^ Cg := by
      rw [hCg, Real.rpow_add h2K0]
      exact mul_le_mul h4 h5 hv0 (Real.rpow_nonneg h2K0.le _)
    calc (Γ + 3 + d + d) ^ d * (L.det * v) = (Γ + 3 + d + d) ^ d * v * L.det := by ring
      _ ≤ (2 * K) ^ Cg * L.det := mul_le_mul_of_nonneg_right h7 hdet.le
  refine ⟨K₀, Sc, Z, P, fun x => Y.sumVolt bf x, fun x => Y.sumCurrent bf x, hZ, hPsum, hcard,
    hψ, ?_⟩
  filter_upwards [hbound, hY.isCorrection, hY.eq_zero] with x hb hcor hz
  have hdis : ∀ k ∉ K₀, Y.volt k bf x = 0 ∧ Y.current k bf x = 0 := by
    intro k hk
    refine hz k bf hbfl (Set.disjoint_left.2 fun w hw hw' => hk ((hK₀m k).2 ⟨w, hw, ?_⟩))
    exact tsupport_loadFn_subset χ L y b₁ hw'
  have ev : Y.sumVolt bf x = fun y' => ∑ k ∈ K₀, Y.volt k bf x y' :=
    funext fun y' => tsum_eq_sum fun k hk => by rw [(hdis k hk).1, Pi.zero_apply]
  have ec : Y.sumCurrent bf x = fun z a => ∑ k ∈ K₀, Y.current k bf x z a :=
    funext fun z => funext fun a => tsum_eq_sum fun k hk => by
      rw [(hdis k hk).2, Pi.zero_apply, Pi.zero_apply]
  have hcz : ∀ k ∈ K₀, ∀ z ∉ Sc, Y.current k bf x z = 0 := fun k hk z hz =>
    (hcor k bf hbfl).current_eq_zero z fun h => hz (by simpa using hcellsub k hk h)
  have hsc : IsCorrection (Sc : Set (Fin d → ℤ)) (Y.sumVolt bf x) (Y.sumCurrent bf x) := by
    refine ⟨⟨fun z => ?_, fun y' => ?_⟩, fun z hz => ?_, fun z hz => ?_⟩
    · rw [ec]
      change ∑ a, ∑ k ∈ K₀, Y.current k bf x z a = 0
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun k _ => (hcor k bf hbfl).isCurrentField.1 z
    · have h1 : ∀ z ∉ Sc, Y.sumCurrent bf x z = 0 := fun z hz => by
        rw [ec]
        funext a
        exact Finset.sum_eq_zero fun k hk => by rw [hcz k hk z hz, Pi.zero_apply]
      rw [AdjointObservation.glueSum_eq_sum h1, ec]
      have h2 : ∀ k ∈ K₀, ∑ z ∈ Sc, ∑ a, (if glue z a = y' then Y.current k bf x z a else 0) =
          0 := by
        intro k hk
        rw [← AdjointObservation.glueSum_eq_sum (hcz k hk)]
        exact (hcor k bf hbfl).isCurrentField.2 y'
      have h3 : ∀ z a, (if glue z a = y' then ∑ k ∈ K₀, Y.current k bf x z a else 0) =
          ∑ k ∈ K₀, if glue z a = y' then Y.current k bf x z a else 0 := by
        intro z a
        split_ifs
        · rfl
        · rw [Finset.sum_const_zero]
      simp only [h3]
      rw [Finset.sum_congr rfl fun z _ => Finset.sum_comm, Finset.sum_comm]
      exact Finset.sum_eq_zero h2
    · rw [ec]
      funext a
      exact Finset.sum_eq_zero fun k hk => by
        rw [hcz k hk z (by simpa using hz), Pi.zero_apply]
    · rw [ev]
      funext a
      refine Finset.sum_eq_zero fun k hk => ?_
      have h := (hcor k bf hbfl).volt_eq_zero z fun h =>
        hz (hcellsub k hk h)
      exact congrFun h a
  refine ⟨hsc, ?_⟩
  have h1 := (hb bf hbfl).1
  have h2 : ∑' k, Z k x * patchIntegral W.form LW (m₀ + d + 1) bf k = ∑ k ∈ K₀, Z k x * P k :=
    tsum_eq_sum fun k hk => by
      change Z k x * P k = 0
      rw [hzero k hk, mul_zero]
  rw [h2] at h1
  refine le_trans ?_ h1
  unfold massCost
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_)) (ENNReal.sum_le_tsum Sc)
  rw [Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  rfl

/-! ## The mean -/

/-- **The corrected test**: `𝔼 |𝓕(g)|² ≲_U e` for the load `ψ b₁` of price at most one at the lower
level and a voltage `g` with `Afg = t⁻¹ m φ`, on either side. -/
theorem exists_correctedTest (hlow : LowerLevelLoads.Stmt) (d : ℕ) (𝔟 : CompactBase)
    (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ) (hd : 3 ≤ d) (h𝔟 : 2000 ≤ 𝔟.compare)
    (hE₀ : IsThreshold d 𝔟 E₀) (hs : IsShape β e) (hm : 2 ≤ m₀)
    (hC : CompactBound d 𝔟 E₀ β e m₀) (c E : ℝ) (hc : 1 ≤ c) (hE : E₀ e c ≤ E)
    (s : WalkConst) (N : ℕ) (A δ p C₁ : ℝ) (hA : 0 ≤ A) (hδ : 0 < δ) (hp : 1 < p)
    (hC₁ : 0 ≤ C₁) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
      1 ≤ n → 1 < K → ∀ (F W : Level d n S), IsLevel V c W →
      ∀ (m : Sample d S → Contact d n → ℝ) (κ₀ t : ℝ), IsMassLevel 𝔟 s K c V F m κ₀ →
      IsChainBelow V 𝔟.compare c N F W →
      (2 * K) ^ (-A) * (F.U * W.radius β e E K ^ 2) ≤ t → 0 < t →
      ∀ (r : ℝ) (χ : Vec d → ℝ) (y : Vec d), W.radius β e E K ≤ r → IsKernel (m₀ + d + 2) χ →
      ∀ b₁ : BlockVec d, W.form b₁ ≤ 1 → ∀ (side : Bool)
        (g φ : Sample d S → Contact d n → ℝ) (X : (Fin d → ℤ) → Sample d S → ℝ≥0∞) (e' : ℝ≥0∞),
      (∀ᵐ x ∂V.law, ∀ y', glueSum (fun z => (F.sideEnv V m κ₀ side).field x z *ᵥ
          cellVolt (g x) z) y' = t⁻¹ * m x y' * φ x y') →
      (∀ z, Measurable (X z)) →
      (∀ᵐ x ∂V.law, ∀ z, ENNReal.ofReal (2 * cellE ((F.sideEnv V m κ₀ side).field x) z (g x) +
          t⁻¹ * faceSum z fun y' => m x y' * φ x y' ^ 2) ≤ X z x) →
      (∀ z, ∫⁻ x, X z x ∂V.law ≤ e') →
      (∀ z, (∫⁻ x, X z x ^ p ∂V.law) ^ (1 / p) ≤ ENNReal.ofReal ((2 * K * F.U) ^ C₁) * e') →
      ∫⁻ x, ENNReal.ofReal (fluxSample (F.sideEnv V m κ₀ side) F.U
          (sampleWeight χ (r • W.A) y) (b₁.1, sideSign side • b₁.2) g x ^ 2) ∂V.law ≤
        lossFactor K F.U C δ * e' := by
  obtain ⟨prof, Cg, hCg, hload⟩ :=
    exists_correctedLoad hlow d 𝔟 E₀ β e m₀ hd h𝔟 hE₀ hs hm hC c E hc hE
  obtain ⟨Ct, hCt, htr⟩ := lintegral_mul_le_of_tame (prof s N A 0) hp hC₁ hδ
  refine ⟨Ct + 2 * Cg, by positivity,
    fun n S _ _ V K hn hK F W hW m κ₀ t hF hchain hat ht r χ y hr hχ b₁ hb₁ side g φ X e' heq
      hXm hX hXe hXp => ?_⟩
  obtain ⟨K₀, Sc, Z, P, yv, hc', hZ, hPsum, hcard, hψ, hae⟩ :=
    hload s N A hA n S V K hn hK F W hW m κ₀ t hF hchain hat ht r χ y hr hχ b₁ hb₁
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hU := hF.level.one_le
  have henv := isEnvironment_side hF side
  have hd1 : 1 ≤ d := by omega
  set ψ := sampleWeight χ (r • W.A) y with hψdef
  -- one sample
  have hpt : ∀ᵐ x ∂V.law, ENNReal.ofReal (fluxSample (F.sideEnv V m κ₀ side) F.U ψ
      (b₁.1, sideSign side • b₁.2) g x ^ 2) ≤ ∑ k ∈ K₀, P k * ∑ z ∈ Sc, X z x * Z k x := by
    have hnet := henv.isNetworkField
    have hsp := henv.isSpeedMass
    rw [sideEnv_law] at hnet hsp
    filter_upwards [hae, heq, hX, hnet, hsp] with x hx hxeq hxX hxn hxs
    obtain ⟨hcor, hcost⟩ := hx
    set Af := (F.sideEnv V m κ₀ side).field x with hAf
    have hmass : (F.sideEnv V m κ₀ side).mass x = m x := by cases side <;> rfl
    rw [hmass] at hxs
    have hm0 : ∀ y', 0 ≤ m x y' := fun y' =>
      (AdjointObservation.contactArea_pos d n).le.trans (hxs.area_le y')
    have hcor' : IsCorrection (Sc : Set (Fin d → ℤ)) (yv x) (sideSign side • hc' x) := by
      cases side
      · simpa [sideSign] using hcor
      · refine ⟨⟨fun z => ?_, fun y' => ?_⟩, fun z hz => ?_, hcor.volt_eq_zero⟩
        · have h := hcor.isCurrentField.1 z
          unfold IsZeroTotal at h ⊢
          simp only [sideSign, ↓reduceIte, neg_smul, one_smul, Pi.neg_apply,
            Finset.sum_neg_distrib, h, neg_zero]
        · have h := hcor.isCurrentField.2 y'
          have e : sideSign true • hc' x = fun z a => -hc' x z a := by
            funext z a
            simp [sideSign]
          rw [e]
          change glueSum (-(hc' x)) y' = 0
          rw [WalkW10.glueSum_neg, h, neg_zero]
        · rw [Pi.smul_apply, hcor.current_eq_zero z hz, smul_zero]
    have hsupp : ∀ z ∉ Sc, ψ z • b₁.1 = 0 ∧ ψ z • (sideSign side • b₁.2) = 0 := fun z hz => by
      rw [hψ z hz, zero_smul, zero_smul]
      exact ⟨rfl, rfl⟩
    have h1 := sq_fluxValue_le (U := F.U) (t := t) hd1 hU ht (A := Af)
      (H := (F.sideEnv V m κ₀ side).weights x) (fun z => hxn.one_le_H z)
      (fun z => hxn.regular z) (φ := φ x) (g := g x) hm0 hcor' hsupp hxeq
    have hprice : ∀ z, unitPrice F.U (Af z) (cellFlatVolt (ψ z • b₁.1) + cellVolt (yv x) z)
        (flatCurrent (ψ z • (sideSign side • b₁.2)) + (sideSign side • hc' x) z) =
        unitPrice F.U (F.field x z) (cellFlatVolt (ψ z • b₁.1) + cellVolt (yv x) z)
          (flatCurrent (ψ z • b₁.2) + hc' x z) := by
      intro z
      cases side
      · simp only [sideSign, Bool.false_eq_true, ↓reduceIte, one_smul]
        rfl
      · have e1 : flatCurrent (ψ z • (sideSign true • b₁.2)) + (sideSign true • hc' x) z =
            -(flatCurrent (ψ z • b₁.2) + hc' x z : Terminal d n → ℝ) := by
          funext a
          simp only [sideSign, ↓reduceIte, neg_smul, one_smul, smul_neg, Pi.add_apply,
            Pi.neg_apply, flatCurrent, vecDot]
          simp only [neg_mul, Finset.sum_neg_distrib]
          ring
        have e2 : Af z = (F.field x z)ᵀ := rfl
        rw [e1, e2, unitPrice, unitPrice, price_transpose, smul_neg, neg_neg]
    simp only [hprice] at h1
    have hE0 : ∀ z, 0 ≤ cellE Af z (g x) := fun z => (hxn.regular z).isNetwork.energy_nonneg _
    have hfs : ∀ (w : Contact d n → ℝ) z, 0 ≤ t⁻¹ * faceSum z fun y' => m x y' * w y' ^ 2 :=
      fun w z => mul_nonneg (inv_nonneg.2 ht.le)
        (Finset.sum_nonneg fun _ _ => mul_nonneg (hm0 _) (sq_nonneg _))
    have hQ0 : ∀ z, 0 ≤ unitPrice F.U (F.field x z)
        (cellFlatVolt (ψ z • b₁.1) + cellVolt (yv x) z)
        (flatCurrent (ψ z • b₁.2) + hc' x z) := by
      intro z
      rw [← hprice z]
      obtain ⟨cP, -, hP⟩ := UnitPriceBounds.proof d s.c hd1
      have hz : IsZeroTotal (flatCurrent (ψ z • (sideSign side • b₁.2)) +
          (sideSign side • hc' x) z) :=
        isZeroTotal_add' (WalkW10.sum_flatCurrent _) (hcor'.isCurrentField.1 z)
      exact ((hxn.regular z).isNetwork.energy_nonneg _).trans
        ((hP n F.U _ hU (hxn.one_le_H z) (Af z) (hxn.regular z)).2.2.1 _ _ hz)
    have hX0 : ∀ z, 0 ≤ 2 * cellE Af z (g x) + t⁻¹ * faceSum z fun y' => m x y' * φ x y' ^ 2 :=
      fun z => add_nonneg (mul_nonneg zero_le_two (hE0 z)) (hfs _ z)
    have hQN : ∀ z, 0 ≤ unitPrice F.U (F.field x z)
        (cellFlatVolt (ψ z • b₁.1) + cellVolt (yv x) z) (flatCurrent (ψ z • b₁.2) + hc' x z) +
        t⁻¹ * faceSum z fun y' => m x y' * yv x y' ^ 2 := fun z => add_nonneg (hQ0 z) (hfs _ z)
    have h2 := ENNReal.ofReal_le_ofReal h1
    rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun z _ => hX0 z),
      ENNReal.ofReal_sum_of_nonneg fun z _ => hX0 z,
      ENNReal.ofReal_sum_of_nonneg fun z _ => hQN z] at h2
    refine h2.trans ?_
    have h3 : ∑ z ∈ Sc, ENNReal.ofReal (unitPrice F.U (F.field x z)
        (cellFlatVolt (ψ z • b₁.1) + cellVolt (yv x) z) (flatCurrent (ψ z • b₁.2) + hc' x z) +
        t⁻¹ * faceSum z fun y' => m x y' * yv x y' ^ 2) ≤ ∑ k ∈ K₀, Z k x * P k := by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_)) hcost
      rw [ENNReal.ofReal_add (hQ0 z) (hfs _ z)]
    refine (mul_le_mul' (Finset.sum_le_sum fun z _ => hxX z) h3).trans_eq ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul]
    ring
  -- the mean
  have hXZ : ∀ k z, ∫⁻ x, X z x * Z k x ∂V.law ≤ lossFactor K F.U Ct δ * e' := fun k z =>
    htr _ V.law K F.U e' (X z) (Z k) hK hU (hXm z) (hZ.measurable k) (hZ.tame k) (hXe z) (hXp z)
  have hmeas : ∀ k, Measurable fun x => ∑ z ∈ Sc, X z x * Z k x := fun k =>
    Finset.measurable_sum _ fun z _ => (hXm z).mul (hZ.measurable k)
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_finsetSum _ fun k _ => (hmeas k).const_mul _]
  have h1 : ∀ k, ∫⁻ x, P k * ∑ z ∈ Sc, X z x * Z k x ∂V.law ≤
      P k * (Sc.card * (lossFactor K F.U Ct δ * e')) := by
    intro k
    rw [lintegral_const_mul _ (hmeas k),
      lintegral_finsetSum (f := fun z x => X z x * Z k x) Sc
        fun z _ => (hXm z).mul (hZ.measurable k)]
    refine mul_le_mul_right ((Finset.sum_le_sum fun z _ => hXZ k z).trans_eq ?_) _
    rw [Finset.sum_const, nsmul_eq_mul]
  refine (Finset.sum_le_sum fun k _ => h1 k).trans ?_
  rw [← Finset.sum_mul]
  refine (mul_le_mul' hPsum (mul_le_mul_left hcard _)).trans ?_
  obtain ⟨-, -, hL, -, -⟩ := posDef_and_radius hd1 hE₀ hs hc hE hn hK hF.cellEnv hW hr
  have hdet := hL.det_pos
  have hfac : ENNReal.ofReal ((2 * K) ^ Cg / (r • W.A).det) *
      ENNReal.ofReal ((2 * K) ^ Cg * (r • W.A).det) = ENNReal.ofReal ((2 * K) ^ (2 * Cg)) := by
    rw [← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg h2K0.le _) hdet.le),
      show (2 : ℝ) * Cg = Cg + Cg from two_mul _,
      Real.rpow_add h2K0]
    congr 1
    field_simp
  have hloss : ENNReal.ofReal ((2 * K) ^ (2 * Cg)) * lossFactor K F.U Ct δ =
      lossFactor K F.U (Ct + 2 * Cg) δ := by
    unfold lossFactor
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg h2K0.le _), Real.rpow_add h2K0]
    congr 1
    ring
  rw [← mul_assoc, ← mul_assoc, hfac, hloss]

end HDHC.CompactK12
