module

public import HDHC.Proofs.Cube.CubeTiling
public import HDHC.Proofs.Cube.CubeWellPosed
public import HDHC.Proofs.ThreeStart.FluxResponse.Pair
public import HDHC.Proofs.Walk.PairMassCube
public import HDHC.Proofs.Walk.PlateVoltage
public import HDHC.Proofs.Walk.UnitPriceBounds
public import HDHC.Statements.ThreeStart.FluxResponse

/-!
# Flux against effective response on a cube

Target `FluxResponse.Stmt`. Part (a), `PairMassCube.Stmt`, is taken from the part Walk.

For a unit vector `a` let `Y = (y, j)` be a minimizer at the load `(a, -D₀ᵀ a)` and
`V = (v, √U 𝖠 v)`. Then `a · Σ F_C(v)` is the pairing of `V` with `Y` minus the pairing of `√U 𝖠 v`
with the voltage of `Y` minus the flat voltage. The first is small because `Y` has small dual energy
`‖j + Λᵀ y‖²_{S⁻¹} = 𝒬(y, j) + 2 y · j`, the second by (a).
-/

public section

open Matrix

namespace HDHC

namespace ThreeT2

variable {d n : ℕ}

/-! ## The mean matrices -/

/-- `|T a|² ≤ τ² |a|²` for a positive definite `T` with `a · T a ≤ τ |a|²`. -/
private theorem vecNormSq_mulVec_le {T : Mat d} (hT : T.PosDef) {τ : ℝ} (hτ : 0 ≤ τ)
    (h : ∀ a : Vec d, a ⬝ᵥ T *ᵥ a ≤ τ * vecNormSq a) (a : Vec d) :
    vecNormSq (T *ᵥ a) ≤ τ ^ 2 * vecNormSq a := by
  have hsym : Tᵀ = T := by
    have := hT.1.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hpos : ∀ b : Vec d, 0 ≤ b ⬝ᵥ T *ᵥ b := fun b => by
    simpa using hT.posSemidef.dotProduct_mulVec_nonneg b
  set b := T *ᵥ a with hb
  have hab : a ⬝ᵥ T *ᵥ b = vecNormSq b := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsym, ← hb]
    rfl
  have hba : b ⬝ᵥ T *ᵥ a = vecNormSq b := by rw [← hb]; rfl
  have hq : ∀ x : ℝ, 0 ≤ (b ⬝ᵥ T *ᵥ b) * (x * x) + 2 * vecNormSq b * x + a ⬝ᵥ T *ᵥ a := by
    intro x
    have h0 := hpos (a + x • b)
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hab, hba] at h0
    linear_combination h0
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  have hb0 : 0 ≤ vecNormSq b := vecNormSq_nonneg b
  have ha0 : 0 ≤ vecNormSq a := vecNormSq_nonneg a
  rcases hb0.eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  have h1 : vecNormSq b * vecNormSq b ≤ (τ ^ 2 * vecNormSq a) * vecNormSq b := by
    have h2 : (b ⬝ᵥ T *ᵥ b) * (a ⬝ᵥ T *ᵥ a) ≤ (τ * vecNormSq b) * (τ * vecNormSq a) :=
      mul_le_mul (h b) (h a) (hpos a) (mul_nonneg hτ hb0)
    linear_combination (1 / 4 : ℝ) * hd + h2
  exact le_of_mul_le_mul_right h1 h0

private theorem vecNormSq_sub_le (a b : Vec d) :
    vecNormSq (a - b) ≤ 2 * vecNormSq a + 2 * vecNormSq b := by
  simp only [vecNormSq, vecDot, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.sub_apply]
  exact Finset.sum_le_sum fun i _ => by
    linear_combination mul_self_nonneg (a i + b i)

/-! ## Cubes and masses -/

private theorem cubeCells_eq_Icc (z₀ : Fin d → ℤ) (s : ℕ) :
    cubeCells z₀ s = Finset.Icc z₀ fun i => z₀ i + s - 1 := by
  ext z
  simp only [cubeCells, Fintype.mem_piFinset, Finset.mem_Ico, Finset.mem_Icc, Pi.le_def,
    ← forall_and]
  exact forall_congr' fun i => by omega

private theorem mass_nonneg {N : ℕ} {D : MassData d n N} {U c : ℝ}
    {A : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ} (hD : D.IsAdmissible U c A H)
    (x : Contact d n) : 0 ≤ D.mass x := by
  have hg : ∀ (L : RateNetwork (Fin d → ℤ) (Contact d n)) (h : Contact d n → ℝ),
      0 ≤ L.gamma h x := fun L h =>
    mul_nonneg (by norm_num)
      (tsum_nonneg fun e => mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _))
  have hb : 0 ≤ glueSum D.base x :=
    tsum_nonneg fun z => Finset.sum_nonneg fun a _ => by
      split_ifs
      · exact hD.base_nonneg z a
      · exact le_rfl
  have ht : 0 ≤ ∑' z, ∑ α, ((globalNet (D.map α z)).gamma (D.plate α z) x +
      (globalNet fun z' => (D.map α z z')ᵀ).gamma (D.plateT α z) x) :=
    tsum_nonneg fun z => Finset.sum_nonneg fun α _ => add_nonneg (hg _ _) (hg _ _)
  have := (contactArea_pos d n).le
  rw [MassData.mass]
  positivity

/-! ## The load -/

/-- At the load `(a, -(T + K)ᵀ a)` with `|a| = 1`: `q = K a - T a`, `a · q = -a · T a`,
`G(a, q) = 2 a · T a` and `|q|² ≤ 4 τ²`. -/
private theorem load_facts {T Km : Mat d} {τ : ℝ} (hT : T.PosDef) (hKm : Kmᵀ = -Km) (hτ : 1 ≤ τ)
    (hb : ∀ a : Vec d, a ⬝ᵥ T *ᵥ a ≤ τ * vecNormSq a ∧ vecNormSq (Km *ᵥ a) ≤ τ ^ 2 * vecNormSq a)
    {a₀ : Vec d} (ha₀ : vecNormSq a₀ = 1) :
    ∃ q : Vec d, q = -((T + Km)ᵀ *ᵥ a₀) ∧ vecDot a₀ q = -(a₀ ⬝ᵥ T *ᵥ a₀) ∧
      meanForm T Km a₀ q = 2 * (a₀ ⬝ᵥ T *ᵥ a₀) ∧ vecNormSq q ≤ 4 * τ ^ 2 ∧
      0 ≤ a₀ ⬝ᵥ T *ᵥ a₀ ∧ a₀ ⬝ᵥ T *ᵥ a₀ ≤ τ := by
  have hsym : Tᵀ = T := by
    have := hT.1.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hskew : a₀ ⬝ᵥ Km *ᵥ a₀ = 0 := by
    have h1 : a₀ ⬝ᵥ Km *ᵥ a₀ = -(a₀ ⬝ᵥ Km *ᵥ a₀) := by
      conv_lhs => rw [dotProduct_mulVec, ← mulVec_transpose, hKm, neg_mulVec, neg_dotProduct,
        dotProduct_comm]
    linarith
  refine ⟨Km *ᵥ a₀ - T *ᵥ a₀, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [transpose_add, hsym, hKm, add_mulVec, neg_mulVec]
    abel
  · change a₀ ⬝ᵥ (Km *ᵥ a₀ - T *ᵥ a₀) = _
    rw [dotProduct_sub, hskew, zero_sub]
  · have h1 : Km *ᵥ a₀ - T *ᵥ a₀ - Km *ᵥ a₀ = -(T *ᵥ a₀) := by abel
    have h2 : T⁻¹ *ᵥ (T *ᵥ a₀) = a₀ := by
      rw [mulVec_mulVec, nonsing_inv_mul T (isUnit_iff_ne_zero.2 hT.det_pos.ne'), one_mulVec]
    rw [meanForm, h1, mulVec_neg, neg_dotProduct_neg, h2, dotProduct_comm (T *ᵥ a₀), two_mul]
  · have h1 := vecNormSq_sub_le (Km *ᵥ a₀) (T *ᵥ a₀)
    have h2 := (hb a₀).2
    have h3 := vecNormSq_mulVec_le hT (by linarith) (fun a => (hb a).1) a₀
    rw [ha₀, mul_one] at h2 h3
    linarith
  · simpa using hT.posSemidef.dotProduct_mulVec_nonneg a₀
  · have := (hb a₀).1
    rwa [ha₀, mul_one] at this

/-! ## The sum of the unit prices of the difference -/

private theorem sum_unitPrice_le {U c₁ cu h τ ε T₀ : ℝ} (hU : 1 ≤ U) (hh : 1 ≤ h) (hτ : 1 ≤ τ)
    (hε : 0 ≤ ε) (hcu : 1 ≤ cu) (hT₀τ : T₀ ≤ τ) {Q : Finset (Fin d → ℤ)}
    {A : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ} (hH : ∀ z, 1 ≤ H z)
    (hreg : ∀ z, IsRegularCellMap U c₁ (H z) (A z)) (hHh : ∀ z ∈ Q, H z ≤ h)
    (hu : ∀ z (p q : Vec d), unitPrice U (A z) (flatVolt p z) (flatCurrent q) ≤
      cu * H z ^ cu * (vecNormSq p + 2 * vecNormSq q))
    {a₀ q : Vec d} (ha₀ : vecNormSq a₀ = 1) (hq : vecNormSq q ≤ 4 * τ ^ 2)
    {y j : (Fin d → ℤ) → Terminal d n → ℝ} (hadm : IsAdmissiblePair Q (a₀, q) y j)
    (hprice : ∑ z ∈ Q, price (physMap U (A z)) (y z) (j z) ≤
      (Q.card : ℝ) * ((1 + ε) * (2 * T₀))) :
    ∑ z ∈ Q, unitPrice U (A z) (cellVolt (diffVolt Q a₀ y) z) (j z - flatCurrent q) ≤
      (Q.card : ℝ) * (22 * cu * h ^ cu * τ ^ 2 * (1 + ε)) := by
  have hU0 : 0 < U := zero_lt_one.trans_le hU
  have hsU : 1 ≤ √U := Real.one_le_sqrt.2 hU
  have hsm : ∀ k : Terminal d n → ℝ, IsZeroTotal k → IsZeroTotal ((√U)⁻¹ • k) := fun k hk => by
    unfold IsZeroTotal at hk ⊢
    simp only [Pi.smul_apply, ← Finset.smul_sum, hk, smul_zero]
  have hunit : ∀ z ∈ Q,
      unitPrice U (A z) (cellVolt (diffVolt Q a₀ y) z) (j z - flatCurrent q) ≤
        2 * price (physMap U (A z)) (y z) (j z) + 2 * (cu * h ^ cu * (9 * τ ^ 2)) := by
    intro z hz
    have hA := hreg z
    have hjz := hadm.zeroTotal z hz
    have hgz : IsZeroTotal (flatCurrent q : Terminal d n → ℝ) := isZeroTotal_flatCurrent q
    have h1 : unitPrice U (A z) (cellVolt (diffVolt Q a₀ y) z) (j z - flatCurrent q) ≤
        2 * unitPrice U (A z) (y z) (j z) +
          2 * unitPrice U (A z) (flatVolt a₀ z) (flatCurrent q) := by
      have e1 : cellVolt (diffVolt Q a₀ y) z = y z - flatVolt a₀ z := by
        rw [cellVolt_diffVolt hadm hz]
        rfl
      unfold unitPrice
      rw [e1, smul_sub]
      exact price_sub_le hA.isNetwork hA.isIrreducible _ _ (hsm _ hjz) (hsm _ hgz)
    have h2 : unitPrice U (A z) (y z) (j z) ≤ price (physMap U (A z)) (y z) (j z) := by
      rw [price_physMap hU0]
      exact le_mul_of_one_le_left
        (PriceN2.price_nonneg hA.isNetwork hA.isIrreducible _ (hsm _ hjz)) hsU
    have h3 : unitPrice U (A z) (flatVolt a₀ z) (flatCurrent q) ≤ cu * h ^ cu * (9 * τ ^ 2) := by
      refine (hu z a₀ q).trans ?_
      have hHz0 : 0 ≤ H z := zero_le_one.trans (hH z)
      refine mul_le_mul (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hHz0 (hHh z hz) (by linarith)) (by linarith)) ?_ ?_
        (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _))
      · have : 1 ≤ τ ^ 2 := one_le_pow₀ hτ
        rw [ha₀]
        linarith
      · exact add_nonneg (vecNormSq_nonneg _) (mul_nonneg zero_le_two (vecNormSq_nonneg _))
    linarith
  refine (Finset.sum_le_sum hunit).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have h1 : 2 * ((1 + ε) * (2 * T₀)) + 2 * (cu * h ^ cu * (9 * τ ^ 2)) ≤
      22 * cu * h ^ cu * τ ^ 2 * (1 + ε) := by
    have hB : 1 ≤ cu * h ^ cu :=
      one_le_mul_of_one_le_of_one_le hcu (Real.one_le_rpow hh (by linarith))
    have hτ2 : τ ≤ τ ^ 2 := le_self_pow₀ hτ two_ne_zero
    have h2 : (1 + ε) * T₀ ≤ (1 + ε) * (cu * h ^ cu * τ ^ 2) := by
      refine mul_le_mul_of_nonneg_left (hT₀τ.trans (hτ2.trans ?_)) (by linarith)
      exact le_mul_of_one_le_left (sq_nonneg τ) hB
    have h3 : 0 ≤ ε * (cu * h ^ cu * τ ^ 2) :=
      mul_nonneg hε (mul_nonneg (by linarith) (sq_nonneg τ))
    linear_combination 4 * h2 + 18 * h3
  have h4 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) Q.card)
  linear_combination 2 * hprice + h4

/-! ## The constants -/

/-- The arithmetic of the two parts: `X = J - √U C` with `J` small by the good cube and `C` bounded
by (a). -/
private theorem final_bound {X J C W F E N U τ ε h s T₀ cP cu c : ℝ} (hτ : 1 ≤ τ) (hU : 1 ≤ U)
    (hε : 0 ≤ ε) (hh : 1 ≤ h) (hE : 0 ≤ E) (hF : 0 ≤ F) (hN : 0 < N) (hcP : 1 ≤ cP)
    (hcu : 1 ≤ cu) (hc : 176 * cP * cu + cP + cu + 6 ≤ c) (hT₀ : T₀ ≤ τ)
    (hX : X = J - √U * C) (hJ : J ^ 2 ≤ (√U * E) * (N * (2 * ε * T₀))) (hC : C ^ 2 ≤ W * F)
    (hW : W ≤ cP * h ^ cP * (4 * s ^ 2) * U * (N * (22 * cu * h ^ cu * τ ^ 2 * (1 + ε)))) :
    (N⁻¹ * X) ^ 2 ≤ c * (τ * U) ^ c * (1 + ε) * (ε * (N⁻¹ * E) + h ^ c * s ^ 2 * (N⁻¹ * F)) := by
  have hU0 : 0 ≤ U := by linarith
  have hsU0 : 0 ≤ √U := Real.sqrt_nonneg U
  have hSU : √U ≤ U := (Real.sqrt_le_left hU0).2 (le_self_pow₀ hU two_ne_zero)
  have hcc : 0 ≤ 176 * cP * cu := by positivity
  have hc4 : 4 ≤ c := by linarith
  have hτU : 1 ≤ τ * U := one_le_mul_of_one_le_of_one_le hτ hU
  have hsq : X ^ 2 ≤ N * (4 * ε * τ * √U * E +
      176 * cP * cu * τ ^ 2 * U ^ 2 * (1 + ε) * (h ^ cP * h ^ cu) * s ^ 2 * F) := by
    have h1 : (√U * E) * (N * (2 * ε * T₀)) ≤ (√U * E) * (N * (2 * ε * τ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hT₀ (by linarith)) hN.le) (mul_nonneg hsU0 hE)
    have h2 : (√U * C) ^ 2 ≤ U * (cP * h ^ cP * (4 * s ^ 2) * U *
        (N * (22 * cu * h ^ cu * τ ^ 2 * (1 + ε))) * F) := by
      rw [mul_pow, Real.sq_sqrt hU0]
      exact mul_le_mul_of_nonneg_left (hC.trans (mul_le_mul_of_nonneg_right hW hF)) hU0
    have h3 := sq_nonneg (J + √U * C)
    rw [hX]
    linear_combination 2 * hJ + 2 * h2 + 2 * h1 + h3
  have hpow2 : (τ * U) ^ 2 ≤ (τ * U) ^ c := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hτU (by push_cast; linarith)
  have hK : 176 * cP * cu * τ ^ 2 * U ^ 2 ≤ c * (τ * U) ^ c := by
    have := mul_le_mul (show 176 * cP * cu ≤ c by linarith) hpow2 (sq_nonneg _) (by linarith)
    linear_combination this
  have h4 : 4 * τ * √U ≤ c * (τ * U) ^ c := by
    have h1 : τ * √U ≤ (τ * U) ^ 2 :=
      (mul_le_mul_of_nonneg_left hSU (by linarith)).trans (le_self_pow₀ hτU two_ne_zero)
    have := mul_le_mul hc4 (h1.trans hpow2) (mul_nonneg (by linarith) hsU0) (by linarith)
    linear_combination this
  have hP : 0 ≤ c * (τ * U) ^ c :=
    mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) c)
  have hhc : h ^ cP * h ^ cu ≤ h ^ c := by
    rw [← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hh (by linarith)
  have hhc0 : 0 ≤ h ^ cP * h ^ cu :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
  set E' := N⁻¹ * E with hE'
  set F' := N⁻¹ * F with hF'
  have hE'0 : 0 ≤ E' := mul_nonneg (inv_nonneg.2 hN.le) hE
  have hF'0 : 0 ≤ F' := mul_nonneg (inv_nonneg.2 hN.le) hF
  have hdiv : (N⁻¹ * X) ^ 2 ≤ 4 * ε * τ * √U * E' +
      176 * cP * cu * τ ^ 2 * U ^ 2 * (1 + ε) * (h ^ cP * h ^ cu) * s ^ 2 * F' := by
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left hsq (sq_nonneg N⁻¹)).trans_eq ?_
    rw [hE', hF']
    field_simp
  have h1 : 4 * ε * τ * √U * E' ≤ c * (τ * U) ^ c * (1 + ε) * (ε * E') := by
    have h2 : c * (τ * U) ^ c ≤ c * (τ * U) ^ c * (1 + ε) :=
      le_mul_of_one_le_right hP (by linarith)
    have := mul_le_mul_of_nonneg_right (h4.trans h2) (mul_nonneg hε hE'0)
    linear_combination this
  have h3 : 176 * cP * cu * τ ^ 2 * U ^ 2 * (1 + ε) * (h ^ cP * h ^ cu) * s ^ 2 * F' ≤
      c * (τ * U) ^ c * (1 + ε) * (h ^ c * s ^ 2 * F') := by
    have h5 : 176 * cP * cu * τ ^ 2 * U ^ 2 * (1 + ε) * (h ^ cP * h ^ cu) ≤
        c * (τ * U) ^ c * (1 + ε) * h ^ c :=
      mul_le_mul (mul_le_mul_of_nonneg_right hK (by linarith)) hhc hhc0
        (mul_nonneg hP (by linarith))
    have := mul_le_mul_of_nonneg_right h5 (mul_nonneg (sq_nonneg s) hF'0)
    linear_combination this
  linear_combination hdiv + h1 + h3

/-- `Σ (if m w f)² ≤ Σ (if m w²) Σ (if m f²)` over the faces of the cells of `Q`. -/
private theorem sq_sum_faceSum_le (Q : Finset (Fin d → ℤ)) {m w f : Contact d n → ℝ}
    (hm : ∀ x, 0 ≤ m x) :
    (∑ z ∈ Q, faceSum z fun x => if contactCells x ⊆ Q then m x * w x * f x else 0) ^ 2 ≤
      (∑ z ∈ Q, faceSum z fun x => if contactCells x ⊆ Q then m x * w x ^ 2 else 0) *
        ∑ z ∈ Q, faceSum z fun x => if contactCells x ⊆ Q then m x * f x ^ 2 else 0 := by
  have h : ∀ g : Contact d n → ℝ, (∑ z ∈ Q, faceSum z g) =
      ∑ x ∈ Q ×ˢ (Finset.univ : Finset (FacePlace d n)), g x := fun g => by
    rw [Finset.sum_product]
    rfl
  have h0 : ∀ (g : Contact d n → ℝ) x, 0 ≤ if contactCells x ⊆ Q then m x * g x ^ 2 else 0 :=
    fun g x => by
      split_ifs
      · exact mul_nonneg (hm _) (sq_nonneg _)
      · exact le_rfl
  rw [h, h, h]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => h0 w x) (fun x _ => h0 f x)
    fun x _ => ?_
  split_ifs
  · exact le_of_eq (by ring)
  · simp

private theorem faceSum_nonneg_sq (Q : Finset (Fin d → ℤ)) {m f : Contact d n → ℝ}
    (hm : ∀ x, 0 ≤ m x) :
    0 ≤ ∑ z ∈ Q, faceSum z fun x => if contactCells x ⊆ Q then m x * f x ^ 2 else 0 :=
  Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun t _ => by
    change 0 ≤ if contactCells ((z, t) : Contact d n) ⊆ Q then m (z, t) * f (z, t) ^ 2 else 0
    split_ifs
    · exact mul_nonneg (hm _) (sq_nonneg _)
    · exact le_rfl

/-- It suffices to bound the components along the unit vectors. -/
private theorem vecNormSq_le_of_unit (M : Vec d) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ a : Vec d, vecNormSq a = 1 → (vecDot a M) ^ 2 ≤ R) : vecNormSq M ≤ R := by
  rcases (vecNormSq_nonneg M).eq_or_lt with h0 | h0
  · rw [← h0]
    exact hR
  set r := √(vecNormSq M) with hr
  have hr2 : r ^ 2 = vecNormSq M := Real.sq_sqrt h0.le
  have hr0 : r ≠ 0 := (Real.sqrt_pos.2 h0).ne'
  have h1 : vecNormSq (r⁻¹ • M) = 1 := by
    have : vecNormSq (r⁻¹ • M) = r⁻¹ * (r⁻¹ * vecNormSq M) := by
      change (r⁻¹ • M) ⬝ᵥ (r⁻¹ • M) = r⁻¹ * (r⁻¹ * (M ⬝ᵥ M))
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    rw [this, ← hr2]
    field_simp
  have h2 : vecDot (r⁻¹ • M) M = r := by
    have : vecDot (r⁻¹ • M) M = r⁻¹ * vecNormSq M := by
      change (r⁻¹ • M) ⬝ᵥ M = r⁻¹ * (M ⬝ᵥ M)
      rw [smul_dotProduct, smul_eq_mul]
    rw [this, ← hr2]
    field_simp
  have h3 := h _ h1
  rwa [h2, hr2] at h3

end ThreeT2

open ThreeT2 in
/-- T3.7(b) from T3.7(a). -/
theorem FluxResponse.proof_of (hpm : PairMassCube.Stmt) : FluxResponse.Stmt := by
  intro d hd
  have : NeZero d := ⟨by omega⟩
  obtain ⟨k, hk⟩ := hpm d hd
  refine ⟨k, fun N c₁ hc₁ => ?_⟩
  obtain ⟨cP, hcP, hP⟩ := hk N c₁ hc₁
  obtain ⟨cu, hcu, hu⟩ := unitPrice_flat_le UnitPriceBounds.proof hd c₁
  have hcc : 0 ≤ 176 * cP * cu := by positivity
  set c : ℝ := 176 * cP * cu + cP + cu + 6 with hc
  refine ⟨c, by linarith, ?_⟩
  intro n U κ₀ A H hN D hD T Km τ hT hKm hτ hb z₀ s hs Q h ε hH hε hgood v f hf
  have hU : 1 ≤ U := hN.one_le_U
  have hU0 : 0 < U := zero_lt_one.trans_le hU
  have hcard : (Q.card : ℝ) = (s : ℝ) ^ d := by
    rw [show Q.card = s ^ d from CubeQ1.card_cubeCells z₀ s, Nat.cast_pow]
  have hsd : (0 : ℝ) < (s : ℝ) ^ d := by
    have : (0 : ℝ) < s := by exact_mod_cast hs
    positivity
  have hQr : (0 : ℝ) < Q.card := by rw [hcard]; exact hsd
  have hz₀ : z₀ ∈ Q := by
    simp only [Q, cubeCells, Fintype.mem_piFinset, Finset.mem_Ico]
    exact fun i => ⟨le_rfl, by omega⟩
  have hbox : ∀ z : Fin d → ℤ, z ∈ latticeBox k z := fun z => by
    simp only [latticeBox, Finset.mem_Icc, Pi.le_def]
    exact ⟨fun i => by omega, fun i => by omega⟩
  have hHh : ∀ z ∈ Q, H z ≤ h := fun z hz => hH z hz z (hbox z)
  have hh : 1 ≤ h := (hN.one_le_H z₀).trans (hHh z₀ hz₀)
  have hm0 := mass_nonneg hD
  have hE0 : 0 ≤ ∑ z ∈ Q, cellE A z v :=
    Finset.sum_nonneg fun z _ => (hN.regular z).isNetwork.energy_nonneg _
  have hF0 := faceSum_nonneg_sq (f := f) Q hm0
  refine vecNormSq_le_of_unit _ ?_ fun a₀ ha₀ => ?_
  · refine mul_nonneg (mul_nonneg (mul_nonneg (by linarith)
      (Real.rpow_nonneg (mul_nonneg (by linarith) hU0.le) _)) (by linarith))
      (add_nonneg (mul_nonneg hε (mul_nonneg (inv_nonneg.2 hsd.le) hE0))
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) (sq_nonneg _))
          (mul_nonneg (inv_nonneg.2 hsd.le) hF0)))
  obtain ⟨q, hq, haq, hG, hq2, hT₀0, hT₀τ⟩ := load_facts hT hKm hτ hb ha₀
  set T₀ : ℝ := a₀ ⬝ᵥ T *ᵥ a₀
  have hΛ : ∀ z, IsNetwork (physMap U (A z)) ∧ IsIrreducible (physMap U (A z)) := fun z =>
    ⟨isNetwork_physMap (hN.regular z).isNetwork,
      isIrreducible_physMap hU0 (hN.regular z).isIrreducible⟩
  -- the minimizer of the cube
  obtain ⟨y, j, hadm, heq⟩ := (((CubeWellPosed.proof d n Q ⟨z₀, hz₀⟩).2
    (fun z => physMap U (A z)) fun z _ => hΛ z).1 (a₀, q)).1
  have hprice : ∑ z ∈ Q, price (physMap U (A z)) (y z) (j z) ≤
      (Q.card : ℝ) * ((1 + ε) * (2 * T₀)) := by
    have h1 := hgood a₀ q
    rw [hG, heq] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hQr.le
    rwa [mul_inv_cancel_left₀ hQr.ne'] at h2
  -- the pairing of `(v, Λ v)` with the minimizer
  set J := ∑ z ∈ Q, (cellVolt v z ⬝ᵥ j z + (physMap U (A z) *ᵥ cellVolt v z) ⬝ᵥ y z) with hJ
  have hJsq : J ^ 2 ≤ (√U * ∑ z ∈ Q, cellE A z v) * ((Q.card : ℝ) * (2 * ε * T₀)) := by
    have hcell := fun z (hz : z ∈ Q) =>
      sq_pairing_le (hΛ z).1 (hΛ z).2 (cellVolt v z) (y z) (hadm.zeroTotal z hz)
    have h1 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Q
      (r := fun z => cellVolt v z ⬝ᵥ j z + (physMap U (A z) *ᵥ cellVolt v z) ⬝ᵥ y z)
      (f := fun z => energy (physMap U (A z)) (cellVolt v z))
      (g := fun z => price (physMap U (A z)) (y z) (j z) + 2 * (y z ⬝ᵥ j z))
      (fun z _ => (hΛ z).1.energy_nonneg _) (fun z hz => (hcell z hz).1)
      (fun z hz => (hcell z hz).2)
    have h2 : ∑ z ∈ Q, energy (physMap U (A z)) (cellVolt v z) = √U * ∑ z ∈ Q, cellE A z v := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => energy_physMap U (A z) (cellVolt v z)
    have h3 : ∑ z ∈ Q, (price (physMap U (A z)) (y z) (j z) + 2 * (y z ⬝ᵥ j z)) ≤
        (Q.card : ℝ) * (2 * ε * T₀) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_volt_dot_current hadm, haq]
      linear_combination hprice
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h3 (mul_nonneg (Real.sqrt_nonneg U) hE0))
  -- the identity
  set C := ∑ z ∈ Q, faceSum z fun x =>
    if contactCells x ⊆ Q then D.mass x * diffVolt Q a₀ y x * f x else 0 with hC
  have hflux : vecDot a₀ (∑ z ∈ Q, fluxDefect U (T + Km) (A z) (cellVolt v z)) = J - √U * C := by
    have h1 := vecDot_sum_flux hadm (fun z => physMap U (A z)) (fun z => (hΛ z).1) (T + Km) hq v
    rw [sum_source hd hadm (fun z => (hN.regular z).isNetwork) hf] at h1
    exact h1
  -- the mass norm of the difference, by (a)
  set W := ∑ z ∈ Q, faceSum z fun x =>
    if contactCells x ⊆ Q then D.mass x * diffVolt Q a₀ y x ^ 2 else 0 with hW
  have hWle : W ≤ cP * h ^ cP * (4 * s ^ 2) * U *
      ((Q.card : ℝ) * (22 * cu * h ^ cu * τ ^ 2 * (1 + ε))) := by
    have hQ' : Finset.Icc z₀ (fun i => z₀ i + s - 1) = Q := (cubeCells_eq_Icc z₀ s).symm
    have h1 := hP n U κ₀ A H hN D hD z₀ s hs h (by rw [hQ']; exact hH) (diffVolt Q a₀ y)
      (fun z => j z - flatCurrent q)
    simp only [hQ'] at h1
    refine (h1 (fun z hz => isZeroTotal_sub_flatCurrent hadm hz)
      (fun x hx => glueSum_sub_flatCurrent hadm hx) fun x _ hx => diffVolt_exterior hx).trans ?_
    have hh0 : 0 ≤ cP * h ^ cP := mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
    have hs2 : ((s : ℝ) + 1) ^ 2 ≤ 4 * s ^ 2 := by
      have h1s : (1 : ℝ) ≤ s := by exact_mod_cast hs
      nlinarith
    refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs2 hh0) hU0.le)
      (sum_unitPrice_le hU hh hτ hε hcu hT₀τ hN.one_le_H hN.regular hHh
        (fun z p q => hu n U (H z) hU (hN.one_le_H z) (A z) (hN.regular z) p q z)
        ha₀ hq2 hadm hprice)
      (Finset.sum_nonneg fun z hz => ?_) (mul_nonneg (mul_nonneg hh0 (by positivity)) hU0.le)
    refine PriceN2.price_nonneg (hN.regular z).isNetwork (hN.regular z).isIrreducible _ ?_
    have h2 := isZeroTotal_sub_flatCurrent hadm hz
    unfold IsZeroTotal at h2 ⊢
    simp only [Pi.smul_apply, ← Finset.smul_sum, h2, smul_zero]
  have hmean : vecDot a₀ (((s : ℝ) ^ d)⁻¹ • ∑ z ∈ Q,
      fluxDefect U (T + Km) (A z) (cellVolt v z)) = ((Q.card : ℝ))⁻¹ *
        vecDot a₀ (∑ z ∈ Q, fluxDefect U (T + Km) (A z) (cellVolt v z)) := by
    rw [hcard]
    exact dotProduct_smul _ a₀ _
  rw [hmean, ← hcard]
  exact final_bound hτ hU hε hh hE0 hF0 hQr hcP hcu hc.ge hT₀τ hflux hJsq
    (sq_sum_faceSum_le Q hm0) hWle

theorem FluxResponse.proof : FluxResponse.Stmt :=
  FluxResponse.proof_of (PairMassCube.proof_of GlobalNetwork.proof PlateVoltage.proof)

end HDHC
