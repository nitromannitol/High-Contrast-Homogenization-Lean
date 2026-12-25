module

public import HDHC.Proofs.Compact.LowerLevelMeans.CorrectedTest
public import HDHC.Proofs.Compact.LowerLevelMeans.LevelBounds
public import HDHC.Proofs.Walk.WalkProjection.Moments

/-!
# The total cost of a flux observation at a lower level

For `LowerLevelFields`: the costs (6.2) of the observation with the data `ψ b₁` are bounded by the
price of the corrected load (6.3) and by the differences of the data, so that `Σ_C d_C` has a loss
profile with the number `1 / V`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.CompactK12

variable {d n : ℕ}

/-! ## The differences of the kernel at neighboring cells -/

theorem abs_kernel_sub_le {m : ℕ} {χ : Vec d → ℝ} (hχ : IsKernel m χ) (hm : 1 ≤ m)
    (u v : Vec d) : |χ u - χ v| ≤ d * ‖u - v‖ := by
  have hdiff : Differentiable ℝ χ := hχ.contDiff.differentiable (by simp)
  have hpartial : ∀ (x : Vec d) (i : Fin d), |fderiv ℝ χ x (Pi.single i 1)| ≤ 1 := by
    intro x i
    have h := hχ.deriv_le 1 hm (fun _ => i) x
    have e : coordDeriv (1 : Mat d) (fun _ : Fin 1 => i) χ x = fderiv ℝ χ x (Pi.single i 1) := by
      unfold coordDeriv
      simp only [one_mulVec]
      rw [iteratedFDeriv_one_apply]
      rw [show (fun w => χ (x + w)) = fun w => χ (x + w) from rfl, fderiv_comp_add_left,
        add_zero]
    rwa [e] at h
  have hbound : ∀ x ∈ (Set.univ : Set (Vec d)), ‖fderiv ℝ χ x‖ ≤ d := by
    intro x _
    refine ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg d) fun w => ?_
    have e : w = ∑ i, w i • (Pi.single i 1 : Vec d) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [e]
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => (?_ : _ ≤ ‖w‖)).trans_eq (by simp)
    rw [map_smul, norm_smul, Real.norm_eq_abs (fderiv ℝ χ x (Pi.single i 1))]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hpartial x i)).trans (norm_le_pi_norm w i)
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ) (fun x _ => hdiff x)
    hbound convex_univ (Set.mem_univ v) (Set.mem_univ u)
  rwa [Real.norm_eq_abs] at h

theorem norm_le_of_vecNormSq_le {w : Vec d} {a : ℝ} (ha : 0 ≤ a) (h : vecNormSq w ≤ a ^ 2) :
    ‖w‖ ≤ a := by
  refine (pi_norm_le_iff_of_nonneg ha).2 fun i => ?_
  rw [Real.norm_eq_abs]
  refine abs_le_of_sq_le_sq (le_trans ?_ h) ha
  have := Finset.single_le_sum (f := fun j => w j * w j) (fun _ _ => mul_self_nonneg _)
    (Finset.mem_univ i)
  rw [sq]
  exact this

/-- `|ψ_z - ψ_{z'}| ≤ d P / (r V)` for neighboring cells, if `|a|² ≤ P |A a|²` and `P ≥ 1`. -/
theorem abs_sampleWeight_sub_le {m : ℕ} {χ : Vec d → ℝ} (hχ : IsKernel m χ) (hm : 1 ≤ m)
    {A : Mat d} {r P : ℝ} (hr : 0 < r) (hA : IsUnit A.det) (hP : 1 ≤ P)
    (hinv : ∀ a, vecNormSq a ≤ P * vecNormSq (A *ᵥ a)) (hdet : 0 < (r • A).det) (y : Vec d)
    (z : Fin d → ℤ) (i : Fin d) {s : ℤ} (hs : |s| = 1) :
    |sampleWeight χ (r • A) y z - sampleWeight χ (r • A) y (z + Pi.single i s)| ≤
      (r • A).det⁻¹ * (d * P / r) := by
  have hr' : IsUnit r := isUnit_iff_ne_zero.2 hr.ne'
  have hinvA : (r • A)⁻¹ = r⁻¹ • A⁻¹ := by
    refine inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hr.ne', one_smul, mul_nonsing_inv _ hA]
  unfold sampleWeight
  rw [← mul_sub, abs_mul, abs_inv, abs_of_pos hdet]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hdet.le)
  refine (abs_kernel_sub_le hχ hm _ _).trans ?_
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
  have e : (r • A)⁻¹ *ᵥ (y - intVec z) - (r • A)⁻¹ *ᵥ (y - intVec (z + Pi.single i s)) =
      r⁻¹ • (A⁻¹ *ᵥ (Pi.single i (s : ℝ))) := by
    rw [← mulVec_sub, hinvA, smul_mulVec]
    refine congrArg _ (congrArg _ (funext fun j => ?_))
    simp only [Pi.sub_apply, intVec, Pi.add_apply, Pi.single_apply]
    split_ifs <;> push_cast <;> ring
  have h1 : vecNormSq (A⁻¹ *ᵥ (Pi.single i (s : ℝ))) ≤ P ^ 2 := by
    have h2 := hinv (A⁻¹ *ᵥ (Pi.single i (s : ℝ)))
    rw [mulVec_mulVec, mul_nonsing_inv _ hA, one_mulVec] at h2
    have h3 : vecNormSq (Pi.single i (s : ℝ) : Vec d) = 1 := by
      have h4 : (s : ℝ) * s = 1 := by
        rcases abs_eq (zero_le_one : (0 : ℤ) ≤ 1) |>.1 hs with h | h <;> simp [h]
      simp [vecNormSq, vecDot, Pi.single_apply, h4]
    rw [h3, mul_one] at h2
    exact h2.trans (le_self_pow₀ hP two_ne_zero)
  rw [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (norm_le_of_vecNormSq_le (by linarith) h1) hr.le

/-- The sum of the data costs of the observation `ψ b₁`. -/
theorem tsum_dataCost_le {U t D : ℝ} (hU : 1 ≤ U) (ψ : (Fin d → ℤ) → ℝ) (b₁ : BlockVec d)
    (Sc : Finset (Fin d → ℤ)) (hψ : ∀ z ∉ Sc, ψ z = 0)
    (hD : ∀ (z : Fin d → ℤ) (i : Fin d) (s : ℤ), |s| = 1 → |ψ z - ψ (z + Pi.single i s)| ≤ D) :
    ∑' z, ENNReal.ofReal (Observation.dataCost U t
        (.flux (fun z => ψ z • b₁.1) (fun z => ψ z • b₁.2)) z) ≤
      ENNReal.ofReal (4 * d * (D ^ 2 * (vecNormSq b₁.1 + vecNormSq b₁.2)) * Sc.card) := by
  classical
  set N : ℝ := vecNormSq b₁.1 + vecNormSq b₁.2 with hN
  have hN0 : 0 ≤ N := add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _)
  have hsm : ∀ (s : ℝ) (v : Vec d), vecNormSq (s • v) = s ^ 2 * vecNormSq v := by
    intro s v
    simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hind : ∀ w : Fin d → ℤ, ∑' z, (if z + w ∈ Sc then (1 : ℝ≥0∞) else 0) = Sc.card := by
    intro w
    refine ((Equiv.addRight w).tsum_eq fun z => if z ∈ Sc then (1 : ℝ≥0∞) else 0).trans ?_
    rw [tsum_eq_sum (s := Sc) fun z hz => ite_eq_right hz,
      Finset.sum_congr rfl fun z hz => ite_eq_left hz, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hterm : ∀ (z : Fin d → ℤ) (i : Fin d) (s : ℤ), |s| = 1 →
      ENNReal.ofReal (vecNormSq (ψ z • b₁.1 - ψ (z + Pi.single i s) • b₁.1) +
          U⁻¹ * vecNormSq (ψ z • b₁.2 - ψ (z + Pi.single i s) • b₁.2)) ≤
        ENNReal.ofReal (D ^ 2 * N) * ((if z + 0 ∈ Sc then 1 else 0) +
          if z + Pi.single i s ∈ Sc then 1 else 0) := by
    intro z i s hs
    have h1 : vecNormSq (ψ z • b₁.1 - ψ (z + Pi.single i s) • b₁.1) +
        U⁻¹ * vecNormSq (ψ z • b₁.2 - ψ (z + Pi.single i s) • b₁.2) ≤
        (ψ z - ψ (z + Pi.single i s)) ^ 2 * N := by
      rw [← sub_smul, ← sub_smul, hsm, hsm, hN, mul_add]
      refine add_le_add le_rfl ?_
      refine mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) (vecNormSq_nonneg _)) ?_
      exact inv_le_one_of_one_le₀ hU
    rw [add_zero]
    by_cases h0 : z ∈ Sc ∨ z + Pi.single i s ∈ Sc
    · have h2 : (ψ z - ψ (z + Pi.single i s)) ^ 2 ≤ D ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hD z i s hs) 2
        rwa [sq_abs] at h
      refine (ENNReal.ofReal_le_ofReal
        (h1.trans (mul_le_mul_of_nonneg_right h2 hN0))).trans ?_
      refine le_mul_of_one_le_right' ?_
      rcases h0 with h | h
      · rw [ite_eq_left h]
        exact le_self_add
      · rw [ite_eq_left h]
        exact le_add_self
    · push Not at h0
      have e : (ψ z - ψ (z + Pi.single i s)) ^ 2 * N = 0 := by
        rw [hψ z h0.1, hψ _ h0.2, sub_self, zero_pow two_ne_zero, zero_mul]
      rw [e] at h1
      rw [ENNReal.ofReal_of_nonpos h1]
      exact zero_le
  have hsum : ∀ (i : Fin d) (s : ℤ), |s| = 1 →
      ∑' z, ENNReal.ofReal (vecNormSq (ψ z • b₁.1 - ψ (z + Pi.single i s) • b₁.1) +
          U⁻¹ * vecNormSq (ψ z • b₁.2 - ψ (z + Pi.single i s) • b₁.2)) ≤
        ENNReal.ofReal (D ^ 2 * N) * (2 * Sc.card) := by
    intro i s hs
    refine (ENNReal.tsum_le_tsum fun z => hterm z i s hs).trans_eq ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, hind, hind, two_mul]
  have e : ∀ z, ENNReal.ofReal (Observation.dataCost U t
        (.flux (fun z => ψ z • b₁.1) (fun z => ψ z • b₁.2)) z) =
      ∑ i : Fin d, ∑ e : Bool, ENNReal.ofReal
        (vecNormSq (ψ z • b₁.1 - ψ (z + Pi.single i (if e then 1 else -1)) • b₁.1) +
          U⁻¹ * vecNormSq
            (ψ z • b₁.2 - ψ (z + Pi.single i (if e then 1 else -1)) • b₁.2)) := by
    intro z
    have h0 : ∀ u v : Vec d, 0 ≤ vecNormSq u + U⁻¹ * vecNormSq v := fun u v =>
      add_nonneg (vecNormSq_nonneg _)
        (mul_nonneg (inv_nonneg.2 (by linarith)) (vecNormSq_nonneg _))
    simp only [Observation.dataCost]
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun e _ => h0 _ _]
    exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_sum_of_nonneg fun e _ => h0 _ _
  rw [tsum_congr e, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  have h2 : ∀ i : Fin d, ∑' z, ∑ e : Bool, ENNReal.ofReal
        (vecNormSq (ψ z • b₁.1 - ψ (z + Pi.single i (if e then 1 else -1)) • b₁.1) +
          U⁻¹ * vecNormSq
            (ψ z • b₁.2 - ψ (z + Pi.single i (if e then 1 else -1)) • b₁.2)) ≤
      2 * (ENNReal.ofReal (D ^ 2 * N) * (2 * Sc.card)) := by
    intro i
    rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (D ^ 2 * N) * (2 * Sc.card))
      fun e _ => hsum i _ (by cases e <;> simp)).trans_eq ?_
    rw [Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
  refine (Finset.sum_le_sum fun i _ => h2 i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h3 : 0 ≤ D ^ 2 * N := mul_nonneg (sq_nonneg _) hN0
  rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg d)) h3),
    ENNReal.ofReal_mul (mul_nonneg (by norm_num) (Nat.cast_nonneg d)),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  ring

/-! ## The total cost -/

theorem unitPrice_zero_zero {d n : ℕ} (hd : 1 ≤ d) {c₁ U H : ℝ} (hU : 1 ≤ U) (hH : 1 ≤ H)
    {A : CellMap d n} (hA : IsRegularCellMap U c₁ H A) : unitPrice U A 0 0 = 0 := by
  obtain ⟨cP, -, hP⟩ := UnitPriceBounds.proof d c₁ hd
  have h := (hP n U H hU hH A hA).2.1 0
  rw [mulVec_zero, smul_zero] at h
  rw [h]
  simp [energy, pairing]

theorem tsum_ofReal_faceSum {f : Contact d n → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑' z, ENNReal.ofReal (faceSum z f) = ∑' x, ENNReal.ofReal (f x) := by
  rw [ENNReal.tsum_prod']
  refine tsum_congr fun z => ?_
  rw [tsum_fintype, faceSum, ENNReal.ofReal_sum_of_nonneg fun _ _ => hf _]

/-- **The total cost** of the observation `ψ b₁` of price at most one at the lower level has the
loss profile of C3a with the number `1 / V`. -/
theorem exists_totalCost_profile (hlow : LowerLevelLoads.Stmt) (hdec : LevelDecay.Stmt) (d : ℕ)
    (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ) (hd : 3 ≤ d)
    (h𝔟 : 2000 ≤ 𝔟.compare) (hE₀ : IsThreshold d 𝔟 E₀) (hs : IsShape β e) (hm : 2 ≤ m₀)
    (hC : CompactBound d 𝔟 E₀ β e m₀) (c E : ℝ) (hc : 1 ≤ c) (hE : E₀ e c ≤ E)
    (s : WalkConst) (N : ℕ) (A : ℝ) (hA : 0 ≤ A) : ∃ prof : ℝ → ℝ → ℝ,
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
      1 ≤ n → 1 < K → ∀ (F W : Level d n S), IsLevel V c W →
      ∀ (m : Sample d S → Contact d n → ℝ) (κ₀ : ℝ), IsMassLevel 𝔟 s K c V F m κ₀ →
      IsChainBelow V 𝔟.compare c N F W →
      ∀ (r : ℝ) (χ : Vec d → ℝ) (y : Vec d), W.radius β e E K ≤ r → IsKernel (m₀ + d + 2) χ →
      ∀ (side : Bool) (b₁ : BlockVec d), W.form (b₁.1, sideSign side • b₁.2) ≤ 1 →
      ∀ t : ℝ, F.U ≤ t → (2 * K) ^ (-A) * (F.U * W.radius β e E K ^ 2) ≤ t →
        HasLossProfile prof K t
          ((F.sideEnv V m κ₀ side).totalCost F.U t (testFlux (sampleWeight χ (r • W.A) y) b₁))
          (ENNReal.ofReal ((r • W.A).det)⁻¹) V.law := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨prof0, Cg, hCg, hload⟩ :=
    exists_correctedLoad hlow d 𝔟 E₀ β e m₀ hd h𝔟 hE₀ hs hm hC c E hc hE
  obtain ⟨Cb, hCb, hbounds⟩ := exists_level_bounds hdec d 𝔟 c hd hc
  set Cd : ℝ := 3 * Cb + Cg + 4 * d ^ 3 with hCd
  have hCd0 : 0 ≤ Cd := by
    rw [hCd]
    positivity
  refine ⟨fun q δ => |prof0 s N A 0 q δ| + Cg + Cd + 7,
    fun n S _ _ V K hn hK F W hW m κ₀ hF hchain r χ y hr hχ side b₁ hb₁ t hUt hat => ?_⟩
  set b₁' : BlockVec d := (b₁.1, sideSign side • b₁.2) with hb₁'
  have hU1 := hF.level.one_le
  have hU0 : 0 < F.U := by linarith
  have ht1 : 1 ≤ t := hU1.trans hUt
  have ht0 : 0 < t := by linarith
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hV := hF.cellEnv
  have hprob := hV.isProbabilityMeasure
  obtain ⟨K₀, Sc, Z, P, yv, hc', hZ, hPsum, hcard, hψ, hae⟩ :=
    hload s N A hA n S V K hn hK F W hW m κ₀ t hF hchain hat ht0 r χ y hr hχ b₁' hb₁
  obtain ⟨hS1, hr0, hL, -, -⟩ := posDef_and_radius hd1 hE₀ hs hc hE hn hK hV hW hr
  set L : Mat d := r • W.A with hLdef
  have hdet : 0 < L.det := hL.det_pos
  set ψ := sampleWeight χ L y with hψdef
  have henv := isEnvironment_side hF side
  set Es := F.sideEnv V m κ₀ side with hEs
  have hlaw : Es.law = V.law := sideEnv_law side
  -- the differences of the data
  obtain ⟨hb1, -, -, -, hb5⟩ := hbounds n S V K hn hK hV W hW
  have hWU1 := hW.one_le
  have hWUr : W.U ≤ r ^ 2 := by
    obtain ⟨h1, -, -⟩ := hE₀.one_level β e c E hs hc hE n S V K hn hK hV W hW
    have h2 : W.U ^ (1 / 2 : ℝ) ≤ W.U ^ β :=
      Real.rpow_le_rpow_of_exponent_le hWU1 hs.half_lt.le
    rw [← Real.sqrt_eq_rpow] at h2
    have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h2.trans (h1.trans hr)) 2
    rwa [Real.sq_sqrt (by linarith)] at h3
  set P₀ : ℝ := (2 * K) ^ Cb with hP₀
  have hP1 : 1 ≤ P₀ := Real.one_le_rpow h2K hCb
  set D : ℝ := L.det⁻¹ * (d * P₀ / r) with hD
  have hDψ : ∀ (z : Fin d → ℤ) (i : Fin d) (s' : ℤ), |s'| = 1 →
      |ψ z - ψ (z + Pi.single i s')| ≤ D := fun z i s' hs' =>
    abs_sampleWeight_sub_le hχ (by omega) hr0 (posDef_levelA hW).det_pos.ne'.isUnit hP1 hb1
      hdet y z i hs'
  have hdata : ∑' z, ENNReal.ofReal (Observation.dataCost F.U t (testFlux ψ b₁) z) ≤
      ENNReal.ofReal ((2 * K) ^ Cd / L.det) := by
    refine (tsum_dataCost_le hU1 ψ b₁ Sc hψ hDψ).trans ?_
    have hN : vecNormSq b₁.1 + vecNormSq b₁.2 ≤ P₀ * W.U := by
      have h1 := hb5 b₁'
      have e : vecNormSq b₁'.2 = vecNormSq b₁.2 := by
        simp only [hb₁', vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_mul_mul_comm, sideSign_mul_self, one_mul]
      rw [e] at h1
      refine h1.trans (mul_le_of_le_one_right (mul_nonneg (by linarith) (by linarith)) hb₁)
    have hcardR : (Sc.card : ℝ) ≤ (2 * K) ^ Cg * L.det := by
      have h := hcard
      rw [← ENNReal.ofReal_natCast] at h
      exact (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (Real.rpow_nonneg h2K0.le _) hdet.le)).1 h
    refine ENNReal.ofReal_le_ofReal ?_
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have h1 : 4 * d * (D ^ 2 * (vecNormSq b₁.1 + vecNormSq b₁.2)) * Sc.card ≤
        4 * d * (D ^ 2 * (P₀ * W.U)) * ((2 * K) ^ Cg * L.det) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hN (sq_nonneg _)) (by positivity)) hcardR
        (Nat.cast_nonneg _) ?_
      exact mul_nonneg (by positivity)
        (mul_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith)))
    refine h1.trans ?_
    have e : 4 * d * (D ^ 2 * (P₀ * W.U)) * ((2 * K) ^ Cg * L.det) =
        (4 * d ^ 3) * (P₀ ^ 3 * (2 * K) ^ Cg) * (W.U / r ^ 2) / L.det := by
      rw [hD]
      field_simp
    have h2 : W.U / r ^ 2 ≤ 1 := (div_le_one (pow_pos hr0 2)).2 hWUr
    have h3 : (4 * (d : ℝ) ^ 3) ≤ (2 * K) ^ (4 * (d : ℝ) ^ 3) := by
      refine self_le_two_mul_rpow hK ?_
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      have := one_le_pow₀ (n := 3) this
      linarith
    have h4 : P₀ ^ 3 * (2 * K) ^ Cg * (2 * K) ^ (4 * (d : ℝ) ^ 3) = (2 * K) ^ Cd := by
      rw [hP₀, hCd, ← Real.rpow_mul_natCast h2K0.le, ← Real.rpow_add h2K0,
        ← Real.rpow_add h2K0]
      congr 1
      push_cast
      ring
    rw [e, ← h4]
    refine div_le_div_of_nonneg_right ?_ hdet.le
    refine (mul_le_of_le_one_right (mul_nonneg (by positivity)
      (mul_nonneg (pow_nonneg (by linarith) _) (Real.rpow_nonneg h2K0.le _))) h2).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left h3
      (mul_nonneg (pow_nonneg (by linarith) _) (Real.rpow_nonneg h2K0.le _))
  -- the total cost of one sample
  have hpt : ∀ᵐ x ∂V.law, Es.totalCost F.U t (testFlux ψ b₁) x ≤
      6 * ∑ k ∈ K₀, Z k x * P k + ENNReal.ofReal ((2 * K) ^ Cd / L.det) := by
    have hnet := henv.isNetworkField
    have hsp := henv.isSpeedMass
    rw [hlaw] at hnet hsp
    filter_upwards [hae, hnet, hsp] with x hx hxn hxs
    obtain ⟨hcor, hcost⟩ := hx
    set Af := Es.field x with hAf
    have hmass : Es.mass x = m x := by rw [hEs]; cases side <;> rfl
    rw [hmass] at hxs
    have hm0 : ∀ y', 0 ≤ m x y' := fun y' =>
      (AdjointObservation.contactArea_pos d n).le.trans (hxs.area_le y')
    set l : (Fin d → ℤ) → Terminal d n → ℝ := fun z => cellFlatVolt (ψ z • b₁.1) with hl
    set kc : (Fin d → ℤ) → Terminal d n → ℝ := fun z => flatCurrent (ψ z • b₁.2) with hkc
    set j : (Fin d → ℤ) → Terminal d n → ℝ := sideSign side • hc' x with hj
    have hl0 : ∀ z ∉ Sc, l z = 0 := fun z hz => by
      funext a
      simp [hl, hψ z hz, cellFlatVolt, vecDot]
    have hkc0 : ∀ z ∉ Sc, kc z = 0 := fun z hz => by
      funext a
      simp [hkc, hψ z hz, flatCurrent, vecDot]
    have hj0 : ∀ z ∉ Sc, j z = 0 := fun z hz => by
      rw [hj, Pi.smul_apply, hcor.current_eq_zero z hz, smul_zero]
    have hjf : IsCurrentField j := by
      cases side
      · simpa [hj, sideSign] using hcor.isCurrentField
      · have e : j = fun z a => -hc' x z a := by
          funext z a
          simp [hj, sideSign]
        refine ⟨fun z => ?_, fun y' => ?_⟩
        · have h := hcor.isCurrentField.1 z
          unfold IsZeroTotal at h ⊢
          simp only [e, Finset.sum_neg_distrib, h, neg_zero]
        · have h := hcor.isCurrentField.2 y'
          rw [e]
          change glueSum (-(hc' x)) y' = 0
          rw [WalkW10.glueSum_neg, h, neg_zero]
    have hyv0 : ∀ y' : Contact d n, y'.1 ∉ Sc → yv x y' = 0 := fun y' hy' =>
      congrFun (hcor.volt_eq_zero y'.1 (by simpa using hy')) ⟨y'.2.1, true, y'.2.2⟩
    have hfin : ∀ (f : (Fin d → ℤ) → Terminal d n → ℝ), (∀ z ∉ Sc, f z = 0) →
        f.support.Finite := fun f hf =>
      Sc.finite_toSet.subset fun z hz => by
        by_contra h
        exact hz (hf z h)
    have hyfin : (yv x).support.Finite :=
      (Sc ×ˢ (Finset.univ : Finset (FacePlace d n))).finite_toSet.subset fun y' hy' => by
        by_contra h
        exact hy' (hyv0 y' fun h' => h (Finset.mem_product.2 ⟨h', Finset.mem_univ _⟩))
    have hCP := CorrectionPrice.proof d n _ F.U Es.rateBound _ _ t Af (Es.weights x) (m x)
      hd1 ht1 hxn hxs l kc j (hfin l hl0) (hfin kc hkc0) (hfin j hj0)
      (fun z => WalkW10.sum_flatCurrent _) hjf (yv x) hyfin
    set w : Contact d n → ℝ :=
      (testFlux ψ b₁).adjoint Es.rateBound F.U t Af (m x) with hw
    change ∑' z, ENNReal.ofReal (energy (Af z) (cellVolt w z - l z)) +
      ENNReal.ofReal t⁻¹ * massNormSq (m x) w ≤ _ at hCP
    have hcost' : Es.totalCost F.U t (testFlux ψ b₁) x = ∑' z,
        ENNReal.ofReal (energy (Af z) (cellVolt w z - l z) +
          t⁻¹ * faceSum z (fun y' => m x y' * w y' ^ 2) +
          Observation.dataCost F.U t (testFlux ψ b₁) z) := by
      unfold WalkEnv.totalCost Observation.cost
      rw [hmass]
      rfl
    have hsplit : Es.totalCost F.U t (testFlux ψ b₁) x ≤
        (∑' z, ENNReal.ofReal (energy (Af z) (cellVolt w z - l z)) +
          ENNReal.ofReal t⁻¹ * massNormSq (m x) w) +
          ∑' z, ENNReal.ofReal (Observation.dataCost F.U t (testFlux ψ b₁) z) := by
      rw [hcost']
      have e : ENNReal.ofReal t⁻¹ * massNormSq (m x) w =
          ∑' z, ENNReal.ofReal (t⁻¹ * faceSum z fun y' => m x y' * w y' ^ 2) := by
        unfold massNormSq
        rw [← tsum_ofReal_faceSum (f := fun y' => m x y' * w y' ^ 2)
          (fun y' => mul_nonneg (hm0 _) (sq_nonneg _)), ← ENNReal.tsum_mul_left]
        exact tsum_congr fun z => (ENNReal.ofReal_mul (inv_nonneg.2 ht0.le)).symm
      rw [e, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
      exact ENNReal.tsum_le_tsum fun z =>
        ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le le_rfl)
    refine hsplit.trans (add_le_add (hCP.trans (mul_le_mul_right ?_ _)) hdata)
    have hprice : ∀ z, unitPrice F.U (Af z) (l z + cellVolt (yv x) z) (kc z + j z) =
        unitPrice F.U (F.field x z) (cellFlatVolt (ψ z • b₁'.1) + cellVolt (yv x) z)
          (flatCurrent (ψ z • b₁'.2) + hc' x z) := by
      intro z
      cases side
      · simp only [hl, hkc, hj, hb₁', sideSign, Bool.false_eq_true, ↓reduceIte, one_smul]
        rfl
      · have e1 : kc z + j z =
            -(flatCurrent (ψ z • b₁'.2) + hc' x z : Terminal d n → ℝ) := by
          funext a
          simp only [hkc, hj, hb₁', sideSign, ↓reduceIte, neg_smul, one_smul, smul_neg,
            Pi.smul_apply, Pi.add_apply, Pi.neg_apply, flatCurrent, vecDot]
          simp only [neg_mul, Finset.sum_neg_distrib]
          ring
        have e2 : Af z = (F.field x z)ᵀ := by rw [hAf, hEs]; rfl
        rw [e1, e2, unitPrice, unitPrice, price_transpose, smul_neg, neg_neg]
    have h1 : ∑' z, ENNReal.ofReal
        (unitPrice F.U (Af z) (l z + cellVolt (yv x) z) (kc z + j z)) =
        ∑ z ∈ Sc, ENNReal.ofReal
          (unitPrice F.U (Af z) (l z + cellVolt (yv x) z) (kc z + j z)) := by
      refine tsum_eq_sum fun z hz => ?_
      rw [hl0 z hz, hcor.volt_eq_zero z (by simpa using hz), hkc0 z hz, hj0 z hz, add_zero,
        unitPrice_zero_zero hd1 hU1 (hxn.one_le_H z) (hxn.regular z), ENNReal.ofReal_zero]
    have h2 : massNormSq (m x) (yv x) =
        ∑ z ∈ Sc, ENNReal.ofReal (faceSum z fun y' => m x y' * yv x y' ^ 2) := by
      unfold massNormSq
      rw [← tsum_ofReal_faceSum (f := fun y' => m x y' * yv x y' ^ 2)
        (fun y' => mul_nonneg (hm0 _) (sq_nonneg _))]
      refine tsum_eq_sum fun z hz => ?_
      have e : (faceSum z fun y' => m x y' * yv x y' ^ 2) = 0 :=
        Finset.sum_eq_zero fun s' _ => by
          change m x (z, s') * yv x (z, s') ^ 2 = 0
          rw [hyv0 (z, s') hz, zero_pow two_ne_zero, mul_zero]
      rw [e, ENNReal.ofReal_zero]
    rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_)) hcost
    rw [hprice, ← ENNReal.ofReal_mul (inv_nonneg.2 ht0.le)]
  -- the profile
  intro q δ hq hδ
  unfold lqNorm
  have hq0 : (0 : ℝ) < q := by linarith
  set f : (Fin d → ℤ) → Sample d S → ℝ≥0∞ := fun k x => 6 * P k * Z k x with hf
  have hfm : ∀ k, Measurable (f k) := fun k => (hZ.measurable k).const_mul _
  have hPtop : ∀ k ∈ K₀, 6 * P k ≠ (⊤ : ℝ≥0∞) := by
    intro k hk
    refine ENNReal.mul_ne_top ENNReal.ofNat_ne_top ?_
    exact (lt_of_le_of_lt (Finset.single_le_sum (f := P) (fun _ _ => zero_le) hk)
      (lt_of_le_of_lt hPsum ENNReal.ofReal_lt_top)).ne
  set R₀ : ℝ≥0∞ := ENNReal.ofReal ((2 * K) ^ Cd / L.det) with hR₀
  have h1 : (∫⁻ x, Es.totalCost F.U t (testFlux ψ b₁) x ^ q ∂V.law) ^ (1 / q) ≤
      (∫⁻ x, (∑ k ∈ K₀, f k x) ^ q ∂V.law) ^ (1 / q) + R₀ := by
    have h2 : (∫⁻ x, Es.totalCost F.U t (testFlux ψ b₁) x ^ q ∂V.law) ^ (1 / q) ≤
        (∫⁻ x, (((fun x => ∑ k ∈ K₀, f k x) + fun _ => R₀ : Sample d S → ℝ≥0∞) x) ^ q
          ∂V.law) ^ (1 / q) := by
      refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (one_div_nonneg.2 hq0.le)
      filter_upwards [hpt] with x hx
      refine ENNReal.rpow_le_rpow (hx.trans_eq ?_) hq0.le
      simp only [Pi.add_apply, hf, Finset.mul_sum]
      refine congrArg (· + R₀) (Finset.sum_congr rfl fun k _ => by ring)
    refine h2.trans ((ENNReal.lintegral_Lp_add_le
      (Finset.measurable_sum K₀ fun k _ => hfm k).aemeasurable aemeasurable_const hq).trans
      (add_le_add le_rfl (le_of_eq ?_)))
    rw [lintegral_const, measure_univ, mul_one, ← ENNReal.rpow_mul,
      mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
  have h3 : (∫⁻ x, (∑ k ∈ K₀, f k x) ^ q ∂V.law) ^ (1 / q) ≤
      (∑ k ∈ K₀, P k) *
        ENNReal.ofReal (6 * ((2 * K) ^ |prof0 s N A 0 q δ| * t ^ δ)) := by
    refine (W8.lintegral_sum_rpow_le hq K₀ f hfm).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    have e : (∫⁻ x, f k x ^ q ∂V.law) ^ (1 / q) = 6 * P k * lqNorm q (Z k) V.law := by
      unfold lqNorm
      have e1 : ∀ x, f k x ^ q = (6 * P k) ^ q * Z k x ^ q := fun x =>
        ENNReal.mul_rpow_of_nonneg _ _ hq0.le
      rw [lintegral_congr e1, lintegral_const_mul' _ _
        (ENNReal.rpow_ne_top_of_nonneg hq0.le (hPtop k hk)),
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hq0.le), ← ENNReal.rpow_mul,
        mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
    have h4 := hZ.tame k q δ hq hδ
    rw [mul_one] at h4
    have h5 : lossFactor K F.U (prof0 s N A 0 q δ) δ ≤
        ENNReal.ofReal ((2 * K) ^ |prof0 s N A 0 q δ| * t ^ δ) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul
        (Real.rpow_le_rpow_of_exponent_le h2K (le_abs_self _))
        (Real.rpow_le_rpow hU0.le hUt hδ.le) (Real.rpow_nonneg hU0.le _)
        (Real.rpow_nonneg h2K0.le _))
    rw [e, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6), ENNReal.ofReal_ofNat]
    refine (mul_le_mul_right (h4.trans h5) _).trans_eq ?_
    ring
  refine h1.trans ((add_le_add (h3.trans (mul_le_mul_left hPsum _)) le_rfl).trans ?_)
  set a₀ : ℝ := |prof0 s N A 0 q δ| with ha₀
  have htδ : 1 ≤ t ^ δ := Real.one_le_rpow ht1 hδ.le
  unfold lossFactor
  rw [hR₀, ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg h2K0.le _) hdet.le),
    ← ENNReal.ofReal_add (mul_nonneg (div_nonneg (Real.rpow_nonneg h2K0.le _) hdet.le)
      (mul_nonneg (by norm_num) (mul_nonneg (Real.rpow_nonneg h2K0.le _)
        (Real.rpow_nonneg ht0.le _))))
      (div_nonneg (Real.rpow_nonneg h2K0.le _) hdet.le),
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg ht0.le _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have ha0 : 0 ≤ a₀ := abs_nonneg _
  have h6 : (2 * K) ^ Cg * (6 * (2 * K) ^ a₀) ≤ (2 * K) ^ (a₀ + Cg + Cd + 6) := by
    have h7 : (6 : ℝ) ≤ (2 * K) ^ (6 : ℝ) := self_le_two_mul_rpow hK (by norm_num)
    calc (2 * K) ^ Cg * (6 * (2 * K) ^ a₀)
        ≤ (2 * K) ^ Cg * ((2 * K) ^ (6 : ℝ) * (2 * K) ^ a₀) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h7
            (Real.rpow_nonneg h2K0.le _)) (Real.rpow_nonneg h2K0.le _)
      _ = (2 * K) ^ (a₀ + Cg + 6) := by
          rw [← Real.rpow_add h2K0, ← Real.rpow_add h2K0]
          congr 1
          ring
      _ ≤ (2 * K) ^ (a₀ + Cg + Cd + 6) :=
          Real.rpow_le_rpow_of_exponent_le h2K (by linarith)
  have h8 : (2 * K) ^ Cd ≤ (2 * K) ^ (a₀ + Cg + Cd + 6) :=
    Real.rpow_le_rpow_of_exponent_le h2K (by linarith)
  have h9 : 2 * (2 * K) ^ (a₀ + Cg + Cd + 6) ≤ (2 * K) ^ (a₀ + Cg + Cd + 7) := by
    have e : a₀ + Cg + Cd + 7 = (a₀ + Cg + Cd + 6) + 1 := by ring
    rw [e, Real.rpow_add h2K0 (a₀ + Cg + Cd + 6), Real.rpow_one, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg h2K0.le _)
  have h10 : (2 * K) ^ Cg / L.det * (6 * ((2 * K) ^ a₀ * t ^ δ)) + (2 * K) ^ Cd / L.det ≤
      (2 * ((2 * K) ^ (a₀ + Cg + Cd + 6))) * t ^ δ * L.det⁻¹ := by
    have h11 : (2 * K) ^ Cg * (6 * ((2 * K) ^ a₀ * t ^ δ)) + (2 * K) ^ Cd ≤
        2 * (2 * K) ^ (a₀ + Cg + Cd + 6) * t ^ δ := by
      have h12 : (2 * K) ^ Cg * (6 * ((2 * K) ^ a₀ * t ^ δ)) ≤
          (2 * K) ^ (a₀ + Cg + Cd + 6) * t ^ δ := by
        refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h6 (by linarith))
      have h13 : (2 * K) ^ Cd ≤ (2 * K) ^ (a₀ + Cg + Cd + 6) * t ^ δ :=
        h8.trans (le_mul_of_one_le_right (Real.rpow_nonneg h2K0.le _) htδ)
      linarith
    have e : (2 * K) ^ Cg / L.det * (6 * ((2 * K) ^ a₀ * t ^ δ)) + (2 * K) ^ Cd / L.det =
        ((2 * K) ^ Cg * (6 * ((2 * K) ^ a₀ * t ^ δ)) + (2 * K) ^ Cd) * L.det⁻¹ := by
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right h11 (inv_nonneg.2 hdet.le)
  refine h10.trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h9 (by linarith))
    (inv_nonneg.2 hdet.le)

end HDHC.CompactK12
