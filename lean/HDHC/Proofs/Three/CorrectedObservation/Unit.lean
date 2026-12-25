module

public import HDHC.Proofs.Compact.LowerLevelMeans.CorrectedTest
public import HDHC.Proofs.Compact.GeneralLoads.Geometry
public import HDHC.Proofs.Compact.SampleVarianceSplit
public import HDHC.Proofs.Network.PriceValues
public import HDHC.Proofs.Three.CorrectedObservation.Good

/-!
# The unit test of a corrected observation

Helpers for `CorrectedObservation.Stmt`. For a unit test the data are the flat data of the test plus
the sum of the patch corrections of C3a over the patches that meet the support of the load, and `g =
y / t`. The deterministic numbers `p⁰_z` are `V⁻²` on the cells of these patches.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.H9

variable {d n : ℕ}

/-! ## Constants -/

/-- The number of derivatives. -/
def derivCount (d h : ℕ) : ℕ := ∑ i ∈ Finset.range (h + 1), d ^ i

/-- The exponent of the two overlaps and the number of derivatives. -/
noncomputable def priceExp (d : ℕ) (G : ℝ) (h : ℕ) : ℝ :=
  ((2 + √d) / patchMesh d + 1 + G) * d + derivCount d h + ((2 + √d) / patchMesh d + 1 + 1) * d

/-- The exponent for the sum of the numbers `p⁰_z`. -/
noncomputable def volExp (d : ℕ) : ℝ :=
  (5 + 2 * d) ^ d * ((volume (eucBall d)).toReal + 1) + 1

theorem priceExp_nonneg (hd : 1 ≤ d) {G : ℝ} (hG : 0 ≤ G) (h : ℕ) : 0 ≤ priceExp d G h := by
  have h1 : 0 < patchMesh d := CompactK5.patchMesh_pos hd
  unfold priceExp
  positivity

theorem volExp_nonneg (d : ℕ) : 0 ≤ volExp d := by
  unfold volExp
  positivity

/-! ## Geometry -/

/-- Points of the support of the load are in a ball about `z₀`. -/
theorem mem_ball_of_mem_ellipsoid {A : Mat d} {K U T CA M' l : ℝ} (hK : 1 < K) (hU : 1 ≤ U)
    (hUT : U ≤ T) (hCA : 0 ≤ CA) (hM' : 0 ≤ M') (hl : 0 < l) (hlT : l ≤ T)
    (hA : ∀ a, vecNormSq (A *ᵥ a) ≤ (2 * K) ^ CA * U * vecNormSq a) {x₀ y : Vec d}
    {z₀ z₁ : Fin d → ℤ} (hy : y ∈ ellipsoid x₀ (l • A))
    (hz₁ : intVec z₁ ∈ ellipsoid x₀ (l • A)) (hz : (latticeSize (z₁ - z₀) : ℝ) ≤ T ^ M') :
    y ∈ ellipsoid (intVec z₀) ((2 * K * T) ^ (M' + CA + d + 5) • (1 : Mat d)) := by
  have hT : 1 ≤ T := hU.trans hUT
  set X : ℝ := 2 * K * T with hX
  have hX2 : 2 ≤ X := by
    have := mul_le_mul_of_nonneg_left hT (by linarith : (0 : ℝ) ≤ 2 * K)
    linarith
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have h2KX : 2 * K ≤ X := le_mul_of_one_le_right (by linarith) hT
  have hTX : T ≤ X := le_mul_of_one_le_left (by linarith) (by linarith)
  set P : ℝ := (2 * K) ^ CA * U with hP
  have hP1 : 1 ≤ P := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by linarith) hCA) hU
  have hPX : P ≤ X ^ CA * X :=
    mul_le_mul (Real.rpow_le_rpow (by linarith) h2KX hCA) (hUT.trans hTX) (by linarith)
      (by positivity)
  have hstep : ∀ v : Vec d, v ∈ ellipsoid x₀ (l • A) → ‖WithLp.toLp 2 (v - x₀)‖ ≤ T * P := by
    rintro v ⟨w, hw, rfl⟩
    have h1 : vecNormSq (A *ᵥ w) ≤ P ^ 2 := by
      refine (hA w).trans ?_
      refine (mul_le_of_le_one_right (by linarith) hw.le).trans ?_
      exact le_self_pow₀ hP1 two_ne_zero
    have h2 : ‖WithLp.toLp 2 (A *ᵥ w)‖ ≤ P := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by linarith), norm_toLp_sq]
      exact h1
    rw [add_sub_cancel_left, smul_mulVec]
    have e : WithLp.toLp 2 (l • (A *ᵥ w)) = l • WithLp.toLp 2 (A *ᵥ w) := rfl
    rw [e, norm_smul, Real.norm_of_nonneg hl.le]
    exact mul_le_mul hlT h2 (norm_nonneg _) (by linarith)
  have hzz : ‖WithLp.toLp 2 (intVec z₁ - intVec z₀)‖ ≤ d * T ^ M' := by
    have h1 : ∀ i, |(intVec z₁ - intVec z₀) i| ≤ T ^ M' := by
      intro i
      have h2 : ((z₁ - z₀) i).natAbs ≤ latticeSize (z₁ - z₀) :=
        Finset.le_sup (f := fun i => ((z₁ - z₀) i).natAbs) (Finset.mem_univ i)
      have h3 : (((z₁ - z₀) i).natAbs : ℝ) ≤ T ^ M' := (Nat.cast_le.2 h2).trans hz
      rw [Nat.cast_natAbs, Int.cast_abs, Pi.sub_apply, Int.cast_sub] at h3
      exact h3
    have h4 := vecNormSq_le_of_abs_le h1
    have hR : 0 ≤ T ^ M' := Real.rpow_nonneg (by linarith) _
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg d) hR), norm_toLp_sq, mul_pow]
    refine h4.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    exact_mod_cast Nat.le_self_pow two_ne_zero d
  have hdist : ‖WithLp.toLp 2 (y - intVec z₀)‖ < X ^ (M' + CA + d + 5) := by
    have e : WithLp.toLp 2 (y - intVec z₀) = WithLp.toLp 2 (y - x₀) -
        WithLp.toLp 2 (intVec z₁ - x₀) + WithLp.toLp 2 (intVec z₁ - intVec z₀) := by
      have e1 : y - intVec z₀ = y - x₀ - (intVec z₁ - x₀) + (intVec z₁ - intVec z₀) := by abel
      rw [e1]
      rfl
    have h1 : ‖WithLp.toLp 2 (y - intVec z₀)‖ ≤ T * P + T * P + d * T ^ M' := by
      rw [e]
      exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add (hstep y hy) (hstep _ hz₁))) hzz)
    have h2 : T * P + T * P ≤ X ^ (M' + CA + d + 3) := by
      have h3 : T * P ≤ X * (X ^ CA * X) := mul_le_mul hTX hPX (by linarith) hX0.le
      have h4 : X * (X * (X ^ CA * X)) = X ^ (CA + 3) := by
        rw [Real.rpow_add hX0, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
        ring
      have h5 : X ^ (CA + 3) ≤ X ^ (M' + CA + d + 3) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by
          have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
          linarith)
      have h6 : 2 * (T * P) ≤ X * (X * (X ^ CA * X)) :=
        mul_le_mul hX2 h3 (mul_nonneg (by linarith) (by linarith)) hX0.le
      linarith
    have h3 : d * T ^ M' ≤ X ^ (M' + CA + d + 3) := by
      have h4 : (d : ℝ) ≤ X ^ d := by
        have h5 : (d : ℝ) ≤ 2 ^ d := by exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
        exact h5.trans (pow_le_pow_left₀ zero_le_two hX2 d)
      have h6 : d * T ^ M' ≤ X ^ d * X ^ M' :=
        mul_le_mul h4 (Real.rpow_le_rpow (by linarith) hTX hM')
          (Real.rpow_nonneg (by linarith) _) (by positivity)
      refine h6.trans ?_
      rw [← Real.rpow_natCast X d, ← Real.rpow_add hX0]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have h7 : X ^ (M' + CA + d + 3) + X ^ (M' + CA + d + 3) ≤ X ^ (M' + CA + d + 4) := by
      have e2 : X ^ (M' + CA + d + 4) = X ^ (M' + CA + d + 3) * X := by
        rw [← Real.rpow_add_one hX0.ne']
        congr 1
        ring
      rw [e2, ← mul_two]
      exact mul_le_mul_of_nonneg_left hX2 (Real.rpow_nonneg hX0.le _)
    have h8 : X ^ (M' + CA + d + 4) < X ^ (M' + CA + d + 5) :=
      Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
    linarith
  have hR0 : 0 < X ^ (M' + CA + d + 5) := Real.rpow_pos_of_pos hX0 _
  refine ⟨(X ^ (M' + CA + d + 5))⁻¹ • (y - intVec z₀),
    CompactK12.vecNormSq_lt_of_norm_lt hR0 hdist, ?_⟩
  rw [smul_mulVec, one_mulVec, smul_smul, mul_inv_cancel₀ hR0.ne', one_smul, add_sub_cancel]

/-! ## Loads -/

/-- The patch integral of the load of the kernel. -/
theorem patchIntegral_loadFn_le {S : Type*} (F : Level d n S) {A : Mat d} {χ : Vec d → ℝ}
    {m₀ : ℕ} (hχ : IsKernel (m₀ + d + 2) χ) {S₀ l : ℝ} (hS : 0 ≤ S₀) (hSl : S₀ ≤ l) (hl : 0 < l)
    (hdet : 0 < (l • A).det) (x₀ : Vec d) {b₁ : BlockVec d} (hb₁ : F.form b₁ ≤ 1)
    (k : Fin d → ℤ) (C₂ : Finset (Fin d → ℤ))
    (hC₂ : ∀ z ∈ patchCells (S₀ • A) 2 k, z ∈ C₂) :
    patchIntegral F.form (S₀ • A) (m₀ + d + 1) (CompactK12.loadFn χ (l • A) x₀ b₁) k ≤
      derivCount d (m₀ + d + 1) *
        (C₂.card * ENNReal.ofReal ((l • A).det⁻¹ ^ 2)) := by
  set c : ℝ≥0∞ := C₂.card * ENNReal.ofReal ((l • A).det⁻¹ ^ 2) with hc
  have hterm : ∀ i ∈ Finset.range (m₀ + d + 1 + 1), ∀ j : Fin i → Fin d,
      ∫⁻ x in patch (S₀ • A) k, ENNReal.ofReal
        (F.form (coordDeriv (S₀ • A) j (CompactK12.loadFn χ (l • A) x₀ b₁) x)) ≤ c := by
    intro i hi j
    have hi' : i ≤ m₀ + d + 2 := by
      have := Finset.mem_range.1 hi
      omega
    have h1 : ∀ x, F.form (coordDeriv (S₀ • A) j (CompactK12.loadFn χ (l • A) x₀ b₁) x) ≤
        (l • A).det⁻¹ ^ 2 := by
      intro x
      rw [CompactK12.coordDeriv_loadFn hχ.contDiff, CompactK12.form_smul]
      have h2 := CompactK12.abs_coordDeriv_weightFn_le hχ (A := A) (r := l) (s := S₀) hl hS hSl
        hdet x₀ (k := i) hi' j x
      have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      rw [sq_abs] at h3
      exact (mul_le_mul_of_nonneg_left hb₁ (sq_nonneg _)).trans ((mul_one _).le.trans h3)
    refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (h1 x)).trans ?_
    rw [setLIntegral_const, hc, mul_comm]
    exact mul_le_mul_left (volume_le_card_cells hC₂) _
  unfold patchIntegral derivCount
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  refine (Finset.sum_le_sum fun j _ => hterm i hi j).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul]

theorem flatCurrent_smul' (r : ℝ) (c : Vec d) :
    (flatCurrent (r • c) : Terminal d n → ℝ) = r • flatCurrent c := by
  funext a
  simp only [flatCurrent, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ## The conclusion for a unit test -/

/-- What the good event gives about one sample, apart from the bounds that depend on `T`. -/
structure IsGoodSample {S : Type} [MeasurableSpace S] (s : WalkConst) (F : Level d n S)
    (V : CellEnv d S) (m : Sample d S → Contact d n → ℝ) (κ₀ t : ℝ) (W : WalkEnv d n S)
    (L : Mat d) (Γ : ℝ) (h : ℕ) (Y : LoadFamily d n S) (Z : (Fin d → ℤ) → Sample d S → ℝ≥0∞)
    (x : Sample d S) : Prop where
  network : ∃ H : (Fin d → ℤ) → ℝ, IsNetworkField F.U s.c κ₀ (F.field x) H ∧
    IsNetworkField F.U s.c κ₀ (fun z => (F.field x z)ᵀ) H
  area : ∀ y, contactArea d n ≤ m x y
  equation : ∀ p y, glueSum (fun z => W.field x z *ᵥ cellVolt (W.volt p t x) z) y =
    -(t⁻¹ * m x y * W.corr p t x y)
  correction : ∀ k b, IsLoadField h b →
    IsCorrection (patchCells L Γ k) (Y.volt k b x) (Y.current k b x)
  bound : ∀ b, IsLoadField h b → ∀ k,
    massCost V F (m x) t 0 x (fun y => Y.bump k y • b y) (Y.volt k b x) (Y.current k b x) ≤
      Z k x * patchIntegral F.form L h b k

theorem IsGoodSample.side_network {S : Type} [MeasurableSpace S] {s : WalkConst}
    {F : Level d n S} {V : CellEnv d S} {m : Sample d S → Contact d n → ℝ} {κ₀ t : ℝ}
    {W : WalkEnv d n S} {L : Mat d} {Γ : ℝ} {h : ℕ} {Y : LoadFamily d n S}
    {Z : (Fin d → ℤ) → Sample d S → ℝ≥0∞} {x : Sample d S}
    (hx : IsGoodSample s F V m κ₀ t W L Γ h Y Z x) {side : Bool}
    (hW : ∀ z, W.field x z = if side then (F.field x z)ᵀ else F.field x z) :
    ∃ H : (Fin d → ℤ) → ℝ, IsNetworkField F.U s.c κ₀ (W.field x) H ∧
      IsNetworkField F.U s.c κ₀ (fun z => (W.field x z)ᵀ) H := by
  obtain ⟨H, h1, h2⟩ := hx.network
  cases side
  · have e : W.field x = F.field x := funext fun z => by rw [hW z]; rfl
    exact ⟨H, e ▸ h1, by rw [e]; exact h2⟩
  · have e : W.field x = fun z => (F.field x z)ᵀ := funext fun z => by rw [hW z]; rfl
    refine ⟨H, e ▸ h2, ?_⟩
    have e' : (fun z => (W.field x z)ᵀ) = F.field x := funext fun z => by
      rw [e, transpose_transpose]
    rw [e']
    exact h1

/-- **The unit test**, step 1 of AC17. -/
theorem unit_conclusion {S : Type} [MeasurableSpace S] (hd : 1 ≤ d) {s : WalkConst}
    {F : Level d n S} {V : CellEnv d S} {m : Sample d S → Contact d n → ℝ} {κ₀ t : ℝ}
    {W : WalkEnv d n S} (hWm : W8.IsMeasurableEnv W) (hWκ : W.rateBound = κ₀) (hWmass : W.mass = m)
    {side : Bool}
    (hWf : ∀ x z, W.field x z = if side then (F.field x z)ᵀ else F.field x z) (ht : 0 < t)
    (hU : 1 ≤ F.U) {m₀ : ℕ} {G S₀ l K T Cg C CA M' M₂ δ δ₁ w₀ : ℝ} (hG : 0 ≤ G) (hK : 1 < K)
    (hUT : F.U ≤ T) (hS : 0 < S₀) (hSl : S₀ ≤ l) (hlT : l ≤ T)
    (hLpos : (l • F.A).PosDef) (hLrad : HasRadiusGE (l • F.A) 1)
    (hWpos : (S₀ • F.A).PosDef) (hWrad : HasRadiusGE (S₀ • F.A) 1)
    (hCA : 0 ≤ CA) (hM' : 0 ≤ M')
    (hA : ∀ a, vecNormSq (F.A *ᵥ a) ≤ (2 * K) ^ CA * F.U * vecNormSq a)
    (hCg : 0 ≤ Cg) (hC : priceExp d G (m₀ + d + 1) + Cg + volExp d + 2 ≤ C) (hCgC : Cg ≤ C)
    (hδ₁ : 0 ≤ δ₁) (hδ : δ₁ + δ₁ ≤ δ)
    {Y : LoadFamily d n S}
    (hY : IsLoadFamily V.law F.net (S₀ • F.A) ((2 * K) ^ G) (m₀ + d + 1) Y)
    {Z : (Fin d → ℤ) → Sample d S → ℝ≥0∞} (good : Set (Sample d S)) (hgm : MeasurableSet good)
    (hgood : V.law goodᶜ ≤ ENNReal.ofReal ((2 * K) ^ Cg * T ^ (-w₀))) {z₀ : Fin d → ℤ}
    (hgx : ∀ x ∈ good,
      IsGoodSample s F V m κ₀ t W (S₀ • F.A) ((2 * K) ^ G) (m₀ + d + 1) Y Z x)
    (hmass : ∀ x ∈ good, ∀ z ∈ latticeBall z₀ (T ^ M₂),
      faceSum z (m x) ≤ (2 * K) ^ Cg * T ^ δ₁ ∧ V.weight (x z) ≤ (2 * K) ^ Cg * T ^ δ₁)
    (hZ : ∀ x ∈ good, ∀ k, (patch (S₀ • F.A) k ∩
        ellipsoid (intVec z₀) ((2 * K * T) ^ (M' + CA + d + 5) • (1 : Mat d))).Nonempty →
      Z k x ≤ lossFactor K T Cg δ₁)
    {χ : Vec d → ℝ} (hχ : IsKernel (m₀ + d + 2) χ) (x₀ : Vec d) {b : BlockVec d}
    (hb : F.sideForm side b ≤ 1)
    (hsupp : (F.unitTest l χ x₀ b).SupportedIn (latticeBall z₀ (T ^ M'))) :
    Conclusion V F m κ₀ t W (F.unitTest l χ x₀ b) (l ^ d * F.A.det)⁻¹
      ((2 * K) ^ (G + 3 + d) • (S₀ • F.A)) K T C δ w₀ M₂ z₀ := by
  classical
  set L : Mat d := l • F.A with hLdef
  set LW : Mat d := S₀ • F.A with hLWdef
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have h2K2 : (2 : ℝ) ≤ 2 * K := by linarith
  have hT : 1 ≤ T := hU.trans hUT
  have hT0 : 0 < T := by linarith
  have hl : 0 < l := hS.trans_le hSl
  have hdet : 0 < L.det := hLpos.det_pos
  have hdetL : L.det = l ^ d * F.A.det := by rw [hLdef, det_smul, Fintype.card_fin]
  set ψ : (Fin d → ℤ) → ℝ := fun z => CompactK12.weightFn χ L x₀ (intVec z) with hψ
  have ho : F.unitTest l χ x₀ b = .flux (fun z => ψ z • b.1) fun z => ψ z • b.2 := by
    simp only [Level.unitTest, hψ, CompactK12.weightFn, hLdef, det_smul, Fintype.card_fin]
  rw [ho] at hsupp ⊢
  have hp0 := priceExp_nonneg hd hG (m₀ + d + 1)
  have hv0 := volExp_nonneg d
  have hC1 : 0 ≤ priceExp d G (m₀ + d + 1) + Cg := add_nonneg hp0 hCg
  by_cases htriv : ∀ z, ψ z • b.1 = 0 ∧ ψ z • b.2 = 0
  · have e1 : (fun z => ψ z • b.1) = fun _ => (0 : Vec d) := funext fun z => (htriv z).1
    have e2 : (fun z => ψ z • b.2) = fun _ => (0 : Vec d) := funext fun z => (htriv z).2
    rw [e1, e2]
    have hv : VanishOff (∅ : Finset (Fin d → ℤ)) (⟨0, 0, 0⟩ : CorrectedData d n) :=
      ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
    refine conclude (cs := s.c) hd hWm hWκ hWmass ht hK hT hCgC hC1 hv0 hC hδ₁ hδ good hgm hgood
      (fun _ => ⟨0, 0, 0⟩) (fun _ _ => measurable_const) (fun _ _ => measurable_const)
      (fun _ => measurable_const) (fun _ => 0) ∅ (by simp) (fun x hx => ?_)
      (fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl, fun _ => rfl⟩)
    refine ⟨(hgx x hx).side_network (hWf x), (hgx x hx).area, hv,
      fun z => by simp [IsZeroTotal], fun p => ?_, fun Q => ?_, hmass x hx⟩
    · simp [WalkEnv.observe, Observation.value, Observation.fluxValue, cellFlatVolt_zero',
        flatCurrent_zero']
    · have h0 : ∀ z, (⟨0, 0, 0⟩ : CorrectedData d n).price F.U t (W.field x) (m x) z = 0 :=
        fun z => price_eq_zero hv _ _ _ _ (Finset.notMem_empty z)
      simp [h0]
  obtain ⟨z₁, hz₁⟩ := not_forall.1 htriv
  have hψ1 : ψ z₁ ≠ 0 := fun h => hz₁ (by rw [h, zero_smul, zero_smul]; exact ⟨rfl, rfl⟩)
  have hz₁ball : (latticeSize (z₁ - z₀) : ℝ) ≤ T ^ M' :=
    by_contra fun h => hz₁ (hsupp z₁ h)
  -- the load
  set σ : ℝ := CompactK12.sideSign side with hσ
  set b₁ : BlockVec d := (b.1, σ • b.2) with hb₁def
  have hb₁ : F.form b₁ ≤ 1 := by
    rw [hb₁def, hσ]
    cases side
    · have e : CompactK12.sideSign false = 1 := rfl
      rw [e, one_smul]
      exact hb
    · have e : CompactK12.sideSign true = -1 := rfl
      rw [e, neg_one_smul]
      exact hb
  set load := CompactK12.loadFn χ L x₀ b₁ with hload
  have hloadf : IsLoadField (m₀ + d + 1) load :=
    CompactK12.isLoadField_loadFn hχ.contDiff hχ.hasCompactSupport hLpos x₀ b₁ _
  have hloadz : ∀ z, load (intVec z) = ψ z • b₁ := fun z => rfl
  set Tψ : Set (Vec d) := tsupport (CompactK12.weightFn χ L x₀) with hTψ
  have hTL : Tψ ⊆ ellipsoid x₀ L := CompactK12.tsupport_weightFn_subset hχ.support hLpos x₀
  have hψT : ∀ z, ψ z ≠ 0 → intVec z ∈ Tψ := fun z h => subset_tsupport _ h
  -- the patches
  set K₀ : Finset (Fin d → ℤ) :=
    (CompactK12.finite_patches_meeting hd hWpos x₀ hTL).toFinset with hK₀
  have hK₀m : ∀ k, k ∈ K₀ ↔ (patch LW k ∩ Tψ).Nonempty := fun k => by
    rw [hK₀, Set.Finite.mem_toFinset]
    rfl
  set Γ₂ : ℝ := (2 * K) ^ G with hΓ₂
  have hΓ1 : 1 ≤ Γ₂ := Real.one_le_rpow h2K hG
  set Γ' : ℝ := (2 * K) ^ (G + 3 + d) with hΓ'
  have hΓ'le : Γ₂ * (3 + d) ≤ Γ' := by
    have e : G + 3 + d = G + (3 + d) := by ring
    rw [hΓ', e, Real.rpow_add h2K0, ← hΓ₂]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have h := CompactK2.le_two_mul_rpow (K := K) (a := 3 + (d : ℝ)) hK.le (by positivity)
    exact h
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hΓ'2 : Γ₂ + 2 + d ≤ Γ' := by
    have h1 : (0 : ℝ) ≤ (Γ₂ - 1) * (d + 2) := mul_nonneg (by linarith) (by linarith)
    nlinarith only [h1, hΓ'le, hd0]
  have hΓ'Γ : Γ₂ + Γ₂ + d ≤ Γ' := by
    have h1 : (0 : ℝ) ≤ (Γ₂ - 1) * (d + 1) := mul_nonneg (by linarith) (by linarith)
    nlinarith only [h1, hΓ'le, hΓ1, hd0]
  -- the bumps
  have hbump : ∀ k z, Y.bump k (intVec z) ≠ 0 → z ∈ patchCells LW Γ₂ k := fun k z h =>
    (CompactK5.mem_of_bump_ne_zero hY hWpos.det_pos.ne' hΓ1 k z h).2
  have hone : ∀ z, ψ z ≠ 0 → ∑ k ∈ K₀, Y.bump k (intVec z) = 1 := by
    intro z hz
    rw [← hY.sum_bump (intVec z)]
    refine (tsum_eq_sum fun k hk => by_contra fun h => hk ?_).symm
    exact (hK₀m k).2 ⟨intVec z,
      (CompactK5.mem_of_bump_ne_zero hY hWpos.det_pos.ne' hΓ1 k z h).1, hψT z hz⟩
  have hsum : ∀ z, ∑ k ∈ K₀, Y.bump k (intVec z) * ψ z = ψ z := by
    intro z
    by_cases hz : ψ z = 0
    · simp [hz]
    · rw [← Finset.sum_mul, hone z hz, one_mul]
  have hfin : (⋃ k ∈ K₀, patchCells LW Γ₂ k).Finite :=
    K₀.finite_toSet.biUnion fun k _ => LoadK6.finite_patchCells LW Γ₂ k
  set B₀ : Finset (Fin d → ℤ) := hfin.toFinset with hB₀
  have hmemB : ∀ z, z ∈ B₀ ↔ ∃ k ∈ K₀, z ∈ patchCells LW Γ₂ k := fun z => by
    rw [hB₀, Set.Finite.mem_toFinset, Set.mem_iUnion₂]
    exact ⟨fun ⟨k, hk, h⟩ => ⟨k, hk, h⟩, fun ⟨k, hk, h⟩ => ⟨k, hk, h⟩⟩
  have hac : ∀ z ∉ B₀, ψ z • b.1 = 0 ∧ ψ z • b.2 = 0 := by
    intro z hz
    have h0 : ψ z = 0 := by
      by_contra h
      obtain ⟨k, hk, hk0⟩ : ∃ k ∈ K₀, Y.bump k (intVec z) ≠ 0 := by
        by_contra h'
        have h'' : ∑ k ∈ K₀, Y.bump k (intVec z) = 0 :=
          Finset.sum_eq_zero fun k hk => by_contra fun h0 => h' ⟨k, hk, h0⟩
        exact zero_ne_one (h''.symm.trans (hone z h))
      exact hz ((hmemB z).2 ⟨k, hk, hbump k z hk0⟩)
    rw [h0, zero_smul, zero_smul]
    exact ⟨rfl, rfl⟩
  -- the corrections
  set yv : Sample d S → Contact d n → ℝ := fun x => ∑ k ∈ K₀, Y.volt k load x with hyv
  set hcur : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ :=
    fun x => ∑ k ∈ K₀, Y.current k load x with hhcur
  have hcor : ∀ x ∈ good, IsCorrection (B₀ : Set (Fin d → ℤ)) (yv x) (hcur x) := by
    intro x hx
    have h : ∑ k ∈ K₀, (Y.volt k load x, Y.current k load x) ∈ LocalMin.corrections B₀ n := by
      refine Submodule.sum_mem _ fun k hk => ?_
      refine IsCorrection.mono (fun z hz => ?_) ((hgx x hx).correction k load hloadf)
      exact Finset.mem_coe.2 ((hmemB z).2 ⟨k, hk, hz⟩)
    change IsCorrection (B₀ : Set (Fin d → ℤ)) _ _ at h
    simpa only [Prod.fst_sum, Prod.snd_sum] using h
  set Y₀ : Sample d S → CorrectedData d n :=
    fun x => fluxData t σ (fun z => ψ z • b.1) (fun z => ψ z • b.2) (yv x) (hcur x) with hY₀
  have hmv : ∀ y, Measurable fun x => yv x y := by
    intro y
    have e : (fun x => yv x y) = fun x => ∑ k ∈ K₀, Y.volt k load x y :=
      funext fun x => Finset.sum_apply _ _ _
    rw [e]
    exact Finset.measurable_fun_sum _ fun k _ => hY.measurable_volt k load hloadf y
  have hmc : ∀ z a, Measurable fun x => hcur x z a := by
    intro z a
    have e : (fun x => hcur x z a) = fun x => ∑ k ∈ K₀, Y.current k load x z a :=
      funext fun x => by
        simp only [hhcur, Finset.sum_apply]
    rw [e]
    exact Finset.measurable_fun_sum _ fun k _ => hY.measurable_current k load hloadf z a
  -- the deterministic numbers
  have hfin₂ : (⋃ k ∈ K₀, patchCells LW 2 k).Finite :=
    K₀.finite_toSet.biUnion fun k _ => LoadK6.finite_patchCells LW 2 k
  set ZP : Finset (Fin d → ℤ) := hfin₂.toFinset with hZP
  set C₂ : (Fin d → ℤ) → Finset (Fin d → ℤ) :=
    fun k => (LoadK6.finite_patchCells LW 2 k).toFinset with hC₂
  have hC₂m : ∀ k z, z ∈ C₂ k ↔ z ∈ patchCells LW 2 k := fun k z => by
    rw [hC₂, Set.Finite.mem_toFinset]
  have hZPm : ∀ k ∈ K₀, ∀ z ∈ C₂ k, z ∈ ZP := fun k hk z hz => by
    rw [hZP, Set.Finite.mem_toFinset]
    exact Set.mem_biUnion hk ((hC₂m k z).1 hz)
  set p₀ : (Fin d → ℤ) → ℝ≥0∞ :=
    fun z => if z ∈ ZP then ENNReal.ofReal (L.det⁻¹ ^ 2) else 0 with hp₀
  have hθ0 : 0 ≤ S₀ / l := div_nonneg hS.le hl.le
  have hθ1 : S₀ / l ≤ 1 := (div_le_one hl).2 hSl
  have hLWθ : LW = (S₀ / l) • L := by
    rw [hLWdef, hLdef, smul_smul, div_mul_cancel₀ _ hl.ne']
  have hB : (l ^ d * F.A.det)⁻¹ = L.det⁻¹ := by rw [hdetL]
  have hp₀sum : ∑' z, p₀ z ≤
      lossFactor K T (volExp d) δ₁ * ENNReal.ofReal (l ^ d * F.A.det)⁻¹ := by
    have h1 : ∑' z, p₀ z = ZP.card * ENNReal.ofReal (L.det⁻¹ ^ 2) := by
      rw [tsum_eq_sum (s := ZP) fun z hz => ite_eq_right hz,
        Finset.sum_congr rfl fun z hz => ite_eq_left hz, Finset.sum_const, nsmul_eq_mul]
    set v : ℝ := (volume (eucBall d)).toReal with hv
    have hv' : volume (eucBall d) = ENNReal.ofReal v :=
      (ENNReal.ofReal_toReal volume_eucBall_lt_top.ne).symm
    have hvnn : 0 ≤ v := ENNReal.toReal_nonneg
    have h2 := CompactK12.card_cells_le hLpos hLrad (a := 2 + 3 + d) (by positivity) x₀ ZP
      fun z hz => by
        rw [hZP, Set.Finite.mem_toFinset, Set.mem_iUnion₂] at hz
        obtain ⟨k, hk, hz⟩ := hz
        exact CompactK12.intVec_mem_of_mem_patchCells hLpos hLrad hθ0 hθ1 hLWθ zero_le_two hTL
          ((hK₀m k).1 hk) hz
    have e5 : (2 : ℝ) + 3 + d + d = 5 + 2 * d := by ring
    rw [e5, hv'] at h2
    have h3 : (5 + 2 * (d : ℝ)) ^ d * v ≤ (2 * K) ^ volExp d := by
      refine le_trans ?_ (CompactK2.le_two_mul_rpow hK.le hv0)
      have h4 : (5 + 2 * (d : ℝ)) ^ d * v ≤ (5 + 2 * (d : ℝ)) ^ d * (v + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      rw [volExp, ← hv]
      linarith
    rw [h1, hB]
    refine (mul_le_mul_left h2 _).trans ?_
    have h5 : ENNReal.ofReal ((5 + 2 * (d : ℝ)) ^ d) *
          (ENNReal.ofReal L.det * ENNReal.ofReal v) * ENNReal.ofReal (L.det⁻¹ ^ 2) =
        ENNReal.ofReal ((5 + 2 * (d : ℝ)) ^ d * v) * ENNReal.ofReal L.det⁻¹ := by
      rw [← ENNReal.ofReal_mul hdet.le, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    rw [h5]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (h3.trans ?_)) _
    exact le_mul_of_one_le_right (Real.rpow_nonneg h2K0.le _) (Real.one_le_rpow hT hδ₁)
  refine conclude (cs := s.c) hd hWm hWκ hWmass ht hK hT hCgC hC1 hv0 hC hδ₁ hδ good hgm hgood Y₀
    (fun z a => ?_) (fun z a => ?_) (fun y => ?_) p₀ B₀ hp₀sum (fun x hx => ?_)
    (fun x₁ h₁ x₂ h₂ D hD z hz => ?_)
  · exact measurable_const.add (hmv (glue z a))
  · exact measurable_const.add ((hmc z a).const_mul σ)
  · exact (hmv y).div_const t
  · have hg := hgx x hx
    have hm0 : ∀ y, 0 ≤ m x y := fun y =>
      (AdjointObservation.contactArea_pos d n).le.trans (hg.area y)
    refine ⟨hg.side_network (hWf x), hg.area,
      vanishOff_fluxData hac (hcor x hx) t σ,
      fun z => isZeroTotal_fluxData _ _ (hcor x hx) t σ z, fun p => ?_, fun Q => ?_,
      hmass x hx⟩
    · have h := sum_term_fluxData hac (hcor x hx) F.U t σ (W.field x) (m := m x)
        (u := W.volt p t x) (φ := W.corr p t x) (hg.equation p)
      exact h.symm
    -- the price in the cells of `Q`
    have hnet : ∀ z, IsNetwork (F.field x z) ∧ IsIrreducible (F.field x z) := by
      obtain ⟨H, h1, -⟩ := hg.network
      exact fun z => ⟨(h1.regular z).isNetwork, (h1.regular z).isIrreducible⟩
    set ν : ℝ := (2 * K) ^ (((2 + √d) / patchMesh d + 1 + G) * d) with hν
    set term : (Fin d → ℤ) → (Fin d → ℤ) → ℝ≥0∞ := fun k z =>
      patchTerm F x (m x) t (fun w => Y.bump k w • load w) (Y.volt k load x)
        (Y.current k load x) z with hterm
    have hcell : ∀ z, ENNReal.ofReal ((Y₀ x).price F.U t (W.field x) (m x) z) ≤
        ENNReal.ofReal ν * ∑ k ∈ K₀, (patchCells LW Γ₂ k).indicator (term k) z := by
      intro z
      obtain ⟨I, hI, hIc⟩ := CompactK5.exists_overlap hd hWrad hK.le hG z
      have h := price_patches_le F x hnet hm0 ht K₀ (patchCells LW Γ₂) Y.bump load b₁ ψ hloadz
        (fun k => Y.volt k load x) (fun k => Y.current k load x)
        (fun k _ => hg.correction k load hloadf) hbump hsum z I hI hIc
      refine le_of_eq_of_le ?_ h
      congr 1
      have hmassterm : t * faceSum z (fun y => m x y * (yv x y / t) ^ 2) =
          t⁻¹ * faceSum z fun y => m x y * yv x y ^ 2 := by
        unfold faceSum
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by field_simp
      have hflat : flatCurrent (n := n) (ψ z • b₁.2) = σ • flatCurrent (ψ z • b.2) := by
        rw [hb₁def, ← flatCurrent_smul', smul_comm]
      have hprice : unitPrice F.U (W.field x z) ((Y₀ x).l z) ((Y₀ x).k z) =
          unitPrice F.U (F.field x z) (cellFlatVolt (ψ z • b₁.1) + cellVolt (yv x) z)
            (flatCurrent (ψ z • b₁.2) + hcur x z) := by
        have el : (Y₀ x).l z = cellFlatVolt (ψ z • b₁.1) + cellVolt (yv x) z := rfl
        have ek : (Y₀ x).k z = flatCurrent (ψ z • b.2) + σ • hcur x z := rfl
        rw [el, ek, hflat, hWf x z, hσ]
        cases side
        · have e : CompactK12.sideSign false = 1 := rfl
          rw [e, one_smul, one_smul]
          rfl
        · have e : CompactK12.sideSign true = -1 := rfl
          rw [e, ite_eq_left rfl, unitPrice, unitPrice, PriceN2.price_transpose]
          congr 1
          module
      change unitPrice F.U (W.field x z) ((Y₀ x).l z) ((Y₀ x).k z) +
        t * faceSum z (fun y => m x y * (yv x y / t) ^ 2) = _
      rw [hprice, hmassterm]
    set KQ : Finset (Fin d → ℤ) :=
      K₀.filter fun k => (patchCells LW Γ₂ k ∩ Q).Nonempty with hKQ
    set M₁ : ℕ := derivCount d (m₀ + d + 1) with hM₁
    have hpatch : ∀ k ∈ KQ, ∑' z : Q, (patchCells LW Γ₂ k).indicator (term k) z ≤
        lossFactor K T Cg δ₁ * (M₁ * ∑ z ∈ C₂ k, p₀ z) := by
      intro k hk
      have hkK : k ∈ K₀ := (Finset.mem_filter.1 hk).1
      have h1 : ∑' z : Q, (patchCells LW Γ₂ k).indicator (term k) z ≤ ∑' z, term k z :=
        (ENNReal.tsum_le_tsum fun z : Q => Set.indicator_le_self _ (term k) z).trans
          (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective (term k))
      rw [← massCost_zero_eq V] at h1
      have h2 := h1.trans (hg.bound load hloadf k)
      have h3 : Z k x ≤ lossFactor K T Cg δ₁ := by
        obtain ⟨y, hyp, hyT⟩ := (hK₀m k).1 hkK
        refine hZ x hx k ⟨y, hyp, ?_⟩
        exact mem_ball_of_mem_ellipsoid hK hU hUT hCA hM' hl hlT hA (hTL hyT)
          (hTL (hψT z₁ hψ1)) hz₁ball
      have h4 : patchIntegral F.form LW (m₀ + d + 1) load k ≤ M₁ * ∑ z ∈ C₂ k, p₀ z := by
        have h5 : ∑ z ∈ C₂ k, p₀ z = (C₂ k).card * ENNReal.ofReal (L.det⁻¹ ^ 2) := by
          rw [Finset.sum_congr rfl fun z hz => ite_eq_left (hZPm k hkK z hz), Finset.sum_const,
            nsmul_eq_mul]
        rw [h5]
        exact patchIntegral_loadFn_le F hχ hS.le hSl hl hdet x₀ hb₁ k (C₂ k)
          fun z hz => (hC₂m k z).2 hz
      exact h2.trans (mul_le_mul' h3 h4)
    set N₂ : ℝ := (2 * K) ^ (((2 + √d) / patchMesh d + 1 + 1) * d) with hN₂
    have hover : ∑ k ∈ KQ, ∑ z ∈ C₂ k, p₀ z ≤
        ENNReal.ofReal N₂ * ∑' z : enlargeCells (Γ' • LW) Q, p₀ z := by
      refine sum_overlap_le KQ C₂ _ p₀ (fun k hk z' hz' => ?_) (fun z => ?_)
      · obtain ⟨z, hz, hzQ⟩ := (Finset.mem_filter.1 hk).2
        exact mem_enlargeCells_of_patch hWpos hWrad two_pos (by linarith) hΓ'2 hz hzQ
          ((hC₂m k z').1 hz')
      · obtain ⟨I, hI, hIc⟩ := CompactK5.exists_overlap hd hWrad hK.le zero_le_one z
        have h1 : KQ.filter (fun k => z ∈ C₂ k) ⊆ I := fun k hk => by
          refine hI k ?_
          rw [Real.rpow_one]
          obtain ⟨q, hq, h⟩ := (hC₂m k z).1 (Finset.mem_filter.1 hk).2
          exact ⟨q, hq, ellipsoid_smul_subset _ LW zero_le_two h2K2 h⟩
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal
          ((Nat.cast_le.2 (Finset.card_le_card h1)).trans hIc)
    have hzero : ∀ k ∈ K₀, k ∉ KQ →
        ∑' z : Q, (patchCells LW Γ₂ k).indicator (term k) z = 0 := by
      intro k hk hkQ
      refine ENNReal.tsum_eq_zero.2 fun z => Set.indicator_of_notMem (fun h => hkQ ?_) _
      exact Finset.mem_filter.2 ⟨hk, z, h, z.2⟩
    have hconst : ENNReal.ofReal ν * (lossFactor K T Cg δ₁ * (M₁ * ENNReal.ofReal N₂)) ≤
        lossFactor K T (priceExp d G (m₀ + d + 1) + Cg) δ₁ := by
      have h1 : (M₁ : ℝ≥0∞) ≤ lossFactor K T M₁ 0 := by
        rw [← ofReal_rpow_eq_lossFactor, ← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (CompactK2.le_two_mul_rpow hK.le (Nat.cast_nonneg _))
      rw [hν, hN₂, ofReal_rpow_eq_lossFactor K T, ofReal_rpow_eq_lossFactor K T]
      refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' h1 le_rfl))).trans ?_
      rw [lossFactor_mul h2K0 hT0, lossFactor_mul h2K0 hT0, lossFactor_mul h2K0 hT0]
      refine lossFactor_le h2K hT (le_of_eq ?_) (le_of_eq (by ring))
      rw [priceExp, ← hM₁]
      ring
    calc ∑' z : Q, ENNReal.ofReal ((Y₀ x).price F.U t (W.field x) (m x) z)
        ≤ ∑' z : Q, ENNReal.ofReal ν * ∑ k ∈ K₀, (patchCells LW Γ₂ k).indicator (term k) z :=
          ENNReal.tsum_le_tsum fun z => hcell z
      _ = ENNReal.ofReal ν * ∑ k ∈ K₀, ∑' z : Q, (patchCells LW Γ₂ k).indicator (term k) z := by
          rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
      _ = ENNReal.ofReal ν * ∑ k ∈ KQ, ∑' z : Q, (patchCells LW Γ₂ k).indicator (term k) z := by
          rw [Finset.sum_subset (Finset.filter_subset _ K₀) hzero]
      _ ≤ ENNReal.ofReal ν * ∑ k ∈ KQ, lossFactor K T Cg δ₁ * (M₁ * ∑ z ∈ C₂ k, p₀ z) :=
          mul_le_mul' le_rfl (Finset.sum_le_sum hpatch)
      _ = ENNReal.ofReal ν *
            (lossFactor K T Cg δ₁ * (M₁ * ∑ k ∈ KQ, ∑ z ∈ C₂ k, p₀ z)) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ ENNReal.ofReal ν * (lossFactor K T Cg δ₁ *
            (M₁ * (ENNReal.ofReal N₂ * ∑' z : enlargeCells (Γ' • LW) Q, p₀ z))) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hover))
      _ = ENNReal.ofReal ν * (lossFactor K T Cg δ₁ * (M₁ * ENNReal.ofReal N₂)) *
            ∑' z : enlargeCells (Γ' • LW) Q, p₀ z := by ring
      _ ≤ _ := mul_le_mul_left hconst _
  -- locality
  have hk : ∀ k ∈ K₀, cellVolt (Y.volt k load x₁) z = cellVolt (Y.volt k load x₂) z ∧
      Y.current k load x₁ z = Y.current k load x₂ z := by
    intro k _
    by_cases hzk : z ∈ patchCells LW Γ₂ k
    · have hnet : ∀ z' ∈ patchCells LW Γ₂ k, F.net (x₁ z') = F.net (x₂ z') := by
        intro z' hz'
        have hz'D : z' ∉ D := fun h => hz
          (mem_enlargeCells_of_patch hWpos hWrad (by linarith) (by linarith) hΓ'Γ hz' h hzk)
        have h := (hD z' hz'D).1
        have hsU : (√F.U)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 (by linarith)).ne'
        exact smul_right_injective _ hsU h
      obtain ⟨e1, e2⟩ := hY.congr_sample k load hloadf x₁ x₂ hnet
      rw [e1, e2]
      exact ⟨rfl, rfl⟩
    · have c1 := (hgx x₁ h₁).correction k load hloadf
      have c2 := (hgx x₂ h₂).correction k load hloadf
      exact ⟨(c1.volt_eq_zero z hzk).trans (c2.volt_eq_zero z hzk).symm,
        (c1.current_eq_zero z hzk).trans (c2.current_eq_zero z hzk).symm⟩
  have hv : cellVolt (yv x₁) z = cellVolt (yv x₂) z := by
    funext a
    simp only [cellVolt, hyv, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k h => congrFun (hk k h).1 a
  have hc : hcur x₁ z = hcur x₂ z := by
    simp only [hhcur, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k h => (hk k h).2
  refine ⟨?_, ?_, fun a => ?_⟩
  · change cellFlatVolt (ψ z • b.1) + cellVolt (yv x₁) z =
      cellFlatVolt (ψ z • b.1) + cellVolt (yv x₂) z
    rw [hv]
  · change flatCurrent (ψ z • b.2) + σ • hcur x₁ z = flatCurrent (ψ z • b.2) + σ • hcur x₂ z
    rw [hc]
  · have h : yv x₁ (z, a) = yv x₂ (z, a) := congrFun hv ⟨a.1, true, a.2⟩
    change yv x₁ (z, a) / t = yv x₂ (z, a) / t
    rw [h]

end HDHC.H9
