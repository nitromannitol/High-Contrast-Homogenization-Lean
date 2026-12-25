module

public import HDHC.Proofs.Compact.LocalMeasurement.Sample
public import HDHC.Proofs.Compact.LocalMeasurement.Level

/-!
# The estimate for one good sample

Helper of `LocalMeasurement.Stmt`. All random bounds are hypotheses here: the chain of levels, the
loads corrected at its levels, the bounds of C14 and C15 for the smoothed cell means, the
interpolation of the solution and the weights.
-/

@[expose] public section

open Matrix MeasureTheory
open scoped ENNReal ContDiff

namespace HDHC.K11

variable {d n : ℕ} {S : Type*}

/-- The factor of the estimate for one sample. -/
noncomputable def estimateFactor (d : ℕ) (M k C PA E' PQ : ℝ) : ℝ :=
  2 * ((d + 4) * M ^ 2 * C * k * PA + √(2 * M) * C * k ^ 2 * PA * d + 3 * √PQ +
    10 * d * (k * √d * C * PA * E' + k ^ 2 * √d * C * (PA ^ 2 * E' + PA * √E')))

/-- The factor of the cost of the corrections. -/
noncomputable def costFactor (d h N : ℕ) (C k cU PX PY PS PM cmpN c2 Λz : ℝ) : ℝ :=
  (N + 2) * (cU * (1 + 2 * d) * k ^ 2 * d * C ^ 2 * PY * c2) +
    2 * (N + 2) * ((N + 1) * (Λz * ((16 * d + 1) ^ d : ℕ) * (numIdx d h) ^ 2 * d *
      (C * 2 ^ h) ^ 2 * (cmpN * (numIdx d h * (2 + (2 * PY + PX) * c2) +
        2 * numIdx d h * (PY + PX + PS * (PY + (PM * √d) ^ (2 * h) * d ^ (2 * h) * PX)) * c2))))

/-- The geometry of the two boxes, the cut-off width `g` and the radii of the chain. -/
structure SampleGeometry (A O : Mat d) (a r r' : Fin d → ℝ) (y₁ : Vec d) (g : ℝ)
    (ball : Set (Vec d)) : Prop where
  frame : IsFrame A O a r g
  outer : ∀ i, r i + g * a i ≤ r' i
  inBall : frameBox O y₁ r' ⊆ ball

theorem sum_latticeBox_two_le {N2 W : Finset (Fin d → ℤ)} (f : (Fin d → ℤ) → ℝ)
    (hf : ∀ z, 0 ≤ f z) (h : ∀ z ∈ N2, latticeBox 2 z ⊆ W) :
    ∑ z ∈ N2, ∑ z' ∈ latticeBox 2 z, f z' ≤ 5 ^ d * ∑ z' ∈ W, f z' := by
  have h1 : ∀ z ∈ N2, ∑ z' ∈ latticeBox 2 z, f z' =
      ∑ z' ∈ W, if z' ∈ latticeBox 2 z then f z' else 0 := by
    intro z hz
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (h z hz)]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun z' _ => ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hf z')
  have h2 : {z ∈ N2 | z' ∈ latticeBox 2 z} ⊆ latticeBox 2 z' := by
    intro z hz
    have h3 := Interp.mem_latticeBox.1 (Finset.mem_filter.1 hz).2
    refine Interp.mem_latticeBox.2 fun i => ?_
    have h4 := h3 i
    omega
  have h5 : (latticeBox 2 z').card = 5 ^ d := by
    have h6 : ∀ i : Fin d, (Finset.Icc (z' i - (2 : ℕ)) (z' i + (2 : ℕ))).card = 5 := fun i => by
      rw [Int.card_Icc]
      omega
    rw [latticeBox, Pi.card_Icc, Finset.prod_congr rfl fun i _ => h6 i, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card h2)) ?_
  rw [h5]
  norm_num

/-- The estimate for one good sample. -/
theorem sample_estimate [MeasurableSpace S] (hd : 1 ≤ d) {V : CellEnv d S} {x : Sample d S}
    {F : Level d n S} (N h : ℕ) (G : ℕ → Level d n S) (hG0 : G 0 = F) (Sr : ℕ → ℝ)
    (hGU : (G N).U = 1) (hSr : ∀ j ≤ N, 0 < Sr j)
    (hlev : ∀ j ≤ N, 1 ≤ (G j).U ∧ (G j).U ≤ F.U ∧ IsUnit (G j).A.det ∧ ((G j).A).PosDef)
    (hFs : F.Km ᵀ = -F.Km) (hFA : IsUnit F.A.det)
    {t D₀ g : ℝ} (hFU : 1 ≤ F.U) (hUt : F.U ≤ t) (hD₀ : 1 ≤ D₀)
    (hg : g⁻¹ ≤ √(F.U / t) / D₀)
    {O : Mat d} {a r r' : Fin d → ℝ} {y₁ : Vec d} {ball : Set (Vec d)}
    (hgeo : SampleGeometry F.A O a r r' y₁ g ball)
    -- constants
    {k C M PI cU PX PY PS PM cmpN c2 Λz PA : ℝ} (hk : IsFrameBound F k) (hC : 1 ≤ C) (hM : 1 ≤ M)
    (hPI : 1 ≤ PI) (hcU : 0 ≤ cU) (hPX : 0 ≤ PX) (hPY : 0 ≤ PY) (hPS : 0 ≤ PS) (hPM : 1 ≤ PM)
    (hcmp : 0 ≤ cmpN) (hc2 : 0 ≤ c2) (hΛz : 0 ≤ Λz) (hUA : F.U ≤ PA * √t)
    (hcut : IsCut F.A (boxCutoff O y₁ r fun i => g * a i) C g h)
    -- the geometry of the chain
    {Γ3 PT : ℝ} {Γj : ℕ → ℝ} (hΓ3 : 0 ≤ Γ3) (hPT : 0 ≤ PT)
    (hAA : ∀ j ≤ N, opNorm (F.A⁻¹ * (G j).A) ≤ PT)
    (hρg : ∀ j ≤ N, Sr j * PT * √d + 1 ≤ g)
    (hρ3 : ∀ j ≤ N, Sr j * PT * √d * (Γ3 + 2) ≤ g / 8)
    (hρ14 : ∀ j ≤ N, 0 ≤ Γj j ∧ Γj j * Sr j * PT ≤ g / 12)
    (hstep : ∀ j < N, Sr j ^ 2 ≤ PS * Sr (j + 1) ^ 2 ∧
      opNorm ((Sr j • (G j).A)⁻¹ * (Sr (j + 1) • (G (j + 1)).A)) ≤ PM)
    (hscale : ∀ j ≤ N, Sr j ^ 2 * F.U ^ 2 ≤ c2 * (G j).U * t)
    (hform : ∀ j ≤ N, ∀ w : Vec d,
      (G j).form (w, F.Km *ᵥ w) ≤ cmpN / (G j).U * vecNormSq (F.A *ᵥ w))
    -- the sample
    {B : (Fin d → ℤ) → CellMap d n} {m v : Contact d n → ℝ} {σ : ℝ} (hσ1 : |σ| = 1)
    (hBn : ∀ z, IsNetwork (B z)) (hBi : ∀ z, IsIrreducible (B z))
    (hFn : ∀ z, IsNetwork (F.field x z)) (hFi : ∀ z, IsIrreducible (F.field x z))
    (hσ : ∀ z (p w : Terminal d n → ℝ), IsZeroTotal w →
      unitPrice F.U (B z) p (σ • w) = unitPrice F.U (F.field x z) p w)
    (hm : ∀ y, contactArea d n ≤ m y)
    {W : Finset (Fin d → ℤ)} (hW : (W : Set (Fin d → ℤ)) = cellsMeeting (frameBox O y₁ r'))
    (hbounds : ∀ z ∈ W, HasCellBounds F.U M M (B z)) (hsol : SolvesOn W B m v t)
    (hinterp : ∀ z : Fin d → ℤ, latticeBox 2 z ⊆ W →
      let bm := boxMean (latticeBox 2 z) v
      let e := PI * √(F.U * ∑ z' ∈ latticeBox 2 z, cellE B z' v)
      (∀ y, y - intVec z ∈ closedCell d → |interp v y - bm| ≤ e ∧
        ∀ y', y' - intVec z ∈ closedCell d → |interp v y - interp v y'| ≤ e * eucDist y y') ∧
      √(areaNormSq fun a => cellVolt v z a - bm) ≤ e)
    (hflat : ∀ z ∈ W, ∀ (ℓ w : Terminal d n → ℝ) (b : ℝ), 0 ≤ b → HasLipBound ℓ b →
      IsZeroTotal w → unitPrice F.U (F.field x z) ℓ w ≤ cU * (b ^ 2 + currentNormSq w))
    {H : ℝ} (hH : ∑ z ∈ W, (cellE B z v + t⁻¹ * ∑ a, m (glue z a) * v (glue z a) ^ 2) ≤ H)
    -- the loads corrected at the levels of the chain
    (Y : ℕ → LoadFamily d n S) (Z : ℕ → (Fin d → ℤ) → Sample d S → ℝ≥0∞)
    (hcorr : ∀ j ≤ N, ∀ k b, IsLoadField h b →
      IsCorrection (patchCells (Sr j • (G j).A) Γ3 k) ((Y j).volt k b x) ((Y j).current k b x))
    (hzero : ∀ j ≤ N, ∀ k b, IsLoadField h b →
      Disjoint (patch (Sr j • (G j).A) k) (tsupport b) →
      (Y j).volt k b x = 0 ∧ (Y j).current k b x = 0)
    (hload : ∀ j ≤ N, ∀ b, IsLoadField h b →
      massCost V F m t 0 x b ((Y j).sumVolt b x) ((Y j).sumCurrent b x) ≤
        ∑' k, Z j k x * patchIntegral (G j).form (Sr j • (G j).A) h b k)
    (hZ : ∀ j ≤ N, ∀ k, (patch (Sr j • (G j).A) k ∩ ball).Nonempty → Z j k x ≤ ENNReal.ofReal Λz)
    -- the smoothed cell means
    (sm : ℕ → Vec d → ℝ) (hsm : ∀ j ≤ N, ContDiff ℝ ∞ (sm j))
    (hosc : ∀ j ≤ N, ∀ 𝒰 : Set (Vec d), IsOpen 𝒰 → 𝒰 ⊆ ball →
      enlarge 𝒰 ((Γj j * Sr j) • (G j).A) ⊆ frameBox O y₁ r' →
      IsSmoothing (G j).A (Sr j) v (sm j) 𝒰 h (PX * F.U * H) (PY * Sr j ^ 2 * F.U * H) ∧
      ∑' z : {z : Fin d → ℤ | intVec z ∈ 𝒰},
        ENNReal.ofReal ((cellStep v (intVec z) - sm j (intVec z)) ^ 2) ≤
          ENNReal.ofReal (PY * Sr j ^ 2 * F.U * H))
    {Zin : Finset (Fin d → ℤ)} (hZin : ∀ z ∈ Zin, z ∈ cellsMeeting (frameBox O y₁ r)) :
    ∑ z ∈ Zin, (cellE B z v + t⁻¹ * ∑ a, m (glue z a) * v (glue z a) ^ 2) ≤
      estimateFactor d M k C PA (PI ^ 2 * 5 ^ d)
        (costFactor d h N C k cU PX PY PS PM cmpN c2 Λz) * H / D₀ := by
  -- basic facts
  have hfr := hgeo.frame
  have hg0 : 0 < g := hfr.gpos
  have ht : 0 < t := lt_of_lt_of_le (zero_lt_one.trans_le hFU) hUt
  have ht1 : 1 ≤ t := hFU.trans hUt
  have hD0 : 0 < D₀ := zero_lt_one.trans_le hD₀
  have hm0 : ∀ y, 0 ≤ m y := fun y => (contactArea_pos d n).le.trans (hm y)
  have hga : ∀ i, 0 < g * a i := fun i => mul_pos hg0 (hfr.pos i)
  have hk1 := hk.one_le
  have hk0 : 0 ≤ k := zero_le_one.trans hk1
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hH0 : 0 ≤ H := by
    refine le_trans (Finset.sum_nonneg fun z _ => add_nonneg ?_ ?_) hH
    · exact (hBn z).energy_nonneg _
    · exact mul_nonneg (inv_nonneg.2 ht.le) (Finset.sum_nonneg fun _ _ =>
        mul_nonneg (hm0 _) (sq_nonneg _))
  have hsym : F.Aᵀ = F.A := transpose_A F
  set η : Vec d → ℝ := boxCutoff O y₁ r fun i => g * a i with hηdef
  -- the three boxes
  set 𝒰 : Set (Vec d) := openRegion O y₁ r a g with h𝒰
  have h𝒰box : 𝒰 ⊆ frameBox O y₁ r' := by
    intro y hy i
    have h1 := hgeo.outer i
    have h2 := hy i
    have h3 := hga i
    linarith only [h1, h2, h3]
  have h𝒰ball : 𝒰 ⊆ ball := h𝒰box.trans hgeo.inBall
  have hsupp23 : tsupport η ⊆ region O y₁ r a g (2 / 3) := by
    refine closure_minimal (fun y hy i => ?_) ?_
    · have h1 := abs_le_of_boxCutoff_ne_zero (O := O) (y₁ := y₁) (r := r)
        (w := fun i => g * a i) hga hy i
      linarith only [h1]
    · have h1 : region O y₁ r a g (2 / 3) =
          ⋂ i, {y | |(Oᵀ *ᵥ (y - y₁)) i| ≤ r i + 2 / 3 * (g * a i)} := by
        ext y
        simp [region]
      rw [h1]
      refine isClosed_iInter fun i => isClosed_le ?_ continuous_const
      exact ((continuous_apply i).comp ((mclm Oᵀ).continuous.comp
        (continuous_id.sub continuous_const))).abs
  have hsupp𝒰 : tsupport η ⊆ 𝒰 := by
    intro y hy i
    have h1 := hsupp23 hy i
    have h2 := hga i
    linarith only [h1, h2]
  have h𝒰bd : ∀ y ∈ 𝒰, ‖y - y₁‖ ≤ √d * ∑ i, |r' i| := fun y hy =>
    norm_sub_le_of_frameBox hfr.eigen.1 (h𝒰box hy)
  have hfin𝒰 : (cellsMeeting 𝒰).Finite := finite_cellsMeeting h𝒰bd
  set Nc : Finset (Fin d → ℤ) := hfin𝒰.toFinset with hNcdef
  have hfin0 : (cellsMeeting (tsupport η)).Finite :=
    finite_cellsMeeting fun y hy => h𝒰bd y (hsupp𝒰 hy)
  set Z0 : Finset (Fin d → ℤ) := hfin0.toFinset with hZ0def
  set N1 : Finset (Fin d → ℤ) := Z0.biUnion (latticeBox 1) with hN1def
  set N2 : Finset (Fin d → ℤ) := N1.biUnion (latticeBox 1) with hN2def
  -- cells within distance four of the support
  have hnear : ∀ z0 ∈ Z0, ∀ z : Fin d → ℤ, (∀ i, |z i - z0 i| ≤ 4) → z ∈ Nc := by
    intro z0 hz0 z hz
    obtain ⟨u, hu, hus⟩ := hfin0.mem_toFinset.1 hz0
    refine hfin𝒰.mem_toFinset.2 ⟨0, fun i => by simp, ?_⟩
    rw [add_zero]
    intro i
    have h1 : elen (intVec z - (intVec z0 + u)) ≤ 5 * d := by
      have h2 : elen (intVec z - intVec z0) ≤ 4 * d := by
        have h3 : ∀ i, |(intVec z - intVec z0) i| ≤ 4 := by
          intro i
          simp only [intVec, Pi.sub_apply]
          exact_mod_cast hz i
        refine (elen_le_of_abs_le (by norm_num) h3).trans ?_
        have h4 : √(d : ℝ) ≤ d := by
          rw [Real.sqrt_le_left (Nat.cast_nonneg d)]
          exact le_self_pow₀ (by exact_mod_cast hd) two_ne_zero
        linarith only [h4]
      rw [show intVec z - (intVec z0 + u) = (intVec z - intVec z0) - u by abel]
      refine (elen_sub_le _ _).trans ?_
      have h5 := elen_le_of_mem_closedCell hu
      linarith only [h2, h5]
    have h6 := abs_coord_add_le (y₁ := y₁) (hfr.abs_coord_step_euc h1 i)
    have h7 := hsupp23 hus i
    have h8 := hga i
    linarith only [h6, h7, h8]
  have hN1Nc : N1 ⊆ Nc := by
    intro z hz
    obtain ⟨z0, hz0, h1⟩ := Finset.mem_biUnion.1 hz
    refine hnear z0 hz0 z fun i => ?_
    have h2 := Interp.mem_latticeBox.1 h1 i
    rw [abs_le]
    omega
  have hN2box : ∀ z ∈ N2, latticeBox 2 z ⊆ Nc := by
    intro z hz w hw
    obtain ⟨z1, hz1, h1⟩ := Finset.mem_biUnion.1 hz
    obtain ⟨z0, hz0, h2⟩ := Finset.mem_biUnion.1 hz1
    refine hnear z0 hz0 w fun i => ?_
    have h3 := Interp.mem_latticeBox.1 h1 i
    have h4 := Interp.mem_latticeBox.1 h2 i
    have h5 := Interp.mem_latticeBox.1 hw i
    rw [abs_le]
    omega
  have hNcW : Nc ⊆ W := by
    intro z hz
    obtain ⟨y, hy, h1⟩ := hfin𝒰.mem_toFinset.1 hz
    rw [← Finset.mem_coe, hW]
    exact ⟨y, hy, h𝒰box h1⟩
  have hN2W : N2 ⊆ W := fun z hz =>
    hNcW (hN2box z hz (Interp.self_mem_latticeBox 2 z))
  -- the smoothed cell means
  have hsmo : ∀ j ≤ N, IsSmoothing (G j).A (Sr j) v (sm j) 𝒰 h (PX * F.U * H)
      (PY * Sr j ^ 2 * F.U * H) ∧ ∑' z : {z : Fin d → ℤ | intVec z ∈ 𝒰},
        ENNReal.ofReal ((cellStep v (intVec z) - sm j (intVec z)) ^ 2) ≤
          ENNReal.ofReal (PY * Sr j ^ 2 * F.U * H) := by
    intro j hj
    refine hosc j hj 𝒰 (isOpen_openRegion _ _ _ _ _) h𝒰ball fun y hy i => ?_
    obtain ⟨u, hu, w, hw, hyu⟩ := hy
    have h1 : elen (F.A⁻¹ *ᵥ (y - u)) ≤ 1 / 12 * g := by
      have h2 : y - u = (Γj j * Sr j) • ((G j).A *ᵥ w) := by
        rw [hyu, add_sub_cancel_left, smul_mulVec]
      have h3 : elen w ≤ 1 := by
        have h4 : elen w ^ 2 < 1 := by rwa [elen_sq]
        nlinarith only [h4, elen_nonneg w]
      have h5 : 0 ≤ Γj j * Sr j := mul_nonneg (hρ14 j hj).1 (hSr j hj).le
      rw [h2, mulVec_smul, mulVec_mulVec, elen_smul, abs_of_nonneg h5]
      have h6 : elen ((F.A⁻¹ * (G j).A) *ᵥ w) ≤ PT := by
        refine (elen_mulVec_le _ _).trans ?_
        refine le_trans (mul_le_mul (hAA j hj) h3 (elen_nonneg _) hPT) (by rw [mul_one])
      refine (mul_le_mul_of_nonneg_left h6 h5).trans ((hρ14 j hj).2.trans_eq (by ring))
    have h7 := abs_coord_add_le (y₁ := y₁) (hfr.abs_coord_step h1 i)
    have h8 := hu i
    have h9 := hgeo.outer i
    linarith only [h7, h8, h9]
  set β : ℕ → Vec d → ℝ := fun j => Nat.casesOn j (sm 0) fun i y => sm (i + 1) y - sm i y with hβdef
  have hβ0 : β 0 = sm 0 := rfl
  have hβs : ∀ i, β (i + 1) = fun y => sm (i + 1) y - sm i y := fun i => rfl
  have hβsmooth : ∀ j ≤ N, ContDiff ℝ ∞ (β j) := by
    intro j hj
    cases j with
    | zero => exact hsm 0 hj
    | succ i => exact (hsm (i + 1) hj).sub (hsm i (by omega))
  have hβsum : ∀ y, ∑ j ∈ Finset.range (N + 1), β j y = sm N y := by
    intro y
    have h1 : ∀ M, ∑ j ∈ Finset.range (M + 1), β j y = sm M y := by
      intro M
      induction M with
      | zero => simp [hβ0]
      | succ M ih =>
        rw [Finset.sum_range_succ, ih, hβs]
        ring
    exact h1 N
  -- the integrals of the derivatives of `β`
  set numI : ℝ := (numIdx d h : ℝ) with hnumI
  have hnum0 : 0 ≤ numI := Nat.cast_nonneg _
  set Rr : ℝ := PM * √d with hRr
  have hsd1 : (1 : ℝ) ≤ √d := Real.one_le_sqrt.2 (by exact_mod_cast hd)
  have hRr1 : 1 ≤ Rr := one_le_mul_of_one_le_of_one_le hPM hsd1
  set Pd : ℝ := 2 * numI * (PY + PX + PS * (PY + Rr ^ (2 * h) * d ^ (2 * h) * PX)) with hPd
  have hRd0 : 0 ≤ Rr ^ (2 * h) * (d : ℝ) ^ (2 * h) :=
    mul_nonneg (pow_nonneg (zero_le_one.trans hRr1) _) (pow_nonneg (Nat.cast_nonneg _) _)
  have hPd0 : 0 ≤ Pd := by
    have h1 := mul_nonneg hRd0 hPX
    exact mul_nonneg (mul_nonneg zero_le_two hnum0)
      (add_nonneg (add_nonneg hPY hPX) (mul_nonneg hPS (add_nonneg hPY h1)))
  set Pk : ℝ := cmpN * (numI * (2 + (2 * PY + PX) * c2) + Pd * c2) with hPk
  have hPk1 : 0 ≤ numI * (2 + (2 * PY + PX) * c2) :=
    mul_nonneg hnum0 (add_nonneg zero_le_two
      (mul_nonneg (add_nonneg (mul_nonneg zero_le_two hPY) hPX) hc2))
  have hPk0 : 0 ≤ Pk := mul_nonneg hcmp (add_nonneg hPk1 (mul_nonneg hPd0 hc2))
  have hUpos : 0 < F.U := zero_lt_one.trans_le hFU
  have hQex : ∀ j ≤ N, ∃ Qj : ℝ, 0 ≤ Qj ∧
      ∫⁻ y in 𝒰, ENNReal.ofReal (derivSq (Sr j • (G j).A) h (β j) y) ≤ ENNReal.ofReal Qj ∧
      cmpN / (G j).U * Qj * (F.U / t) ≤ Pk * H := by
    intro j hj
    have hX : 0 ≤ PX * F.U * H := mul_nonneg (mul_nonneg hPX hUpos.le) hH0
    have hY : ∀ i, 0 ≤ PY * Sr i ^ 2 * F.U * H := fun i =>
      mul_nonneg (mul_nonneg (mul_nonneg hPY (sq_nonneg _)) hUpos.le) hH0
    have hUj := (hlev j hj).1
    have hUj0 : 0 < (G j).U := zero_lt_one.trans_le hUj
    have hsc := hscale j hj
    cases j with
    | zero =>
      have hstepbd : ∫⁻ y in 𝒰, ENNReal.ofReal (cellStep v y ^ 2) ≤
          ENNReal.ofReal (t * H) := by
        have hmem : ∀ y ∈ 𝒰, cellIndex y ∈ Nc := fun y hy =>
          hfin𝒰.mem_toFinset.2 ⟨_, sub_cellIndex_mem y, by rwa [add_sub_cancel]⟩
        refine (lintegral_sq_cellStep_le v 𝒰 Nc hmem).trans (ENNReal.ofReal_le_ofReal ?_)
        have h1 : ∀ z ∈ Nc, areaMean (cellVolt v z) ^ 2 ≤
            t * (cellE B z v + t⁻¹ * ∑ a, m (glue z a) * v (glue z a) ^ 2) := by
          intro z _
          have h2 := sq_areaMean_le_mass hd (cellVolt v z) (fun a => m (glue z a))
            fun a => hm _
          have h3 : 0 ≤ cellE B z v := (hBn z).energy_nonneg _
          rw [mul_add, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
          exact h2.trans (le_add_of_nonneg_left (mul_nonneg ht.le h3))
        refine (Finset.sum_le_sum h1).trans ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left (le_trans ?_ hH) ht.le
        refine Finset.sum_le_sum_of_subset_of_nonneg hNcW fun z _ _ => add_nonneg
          ((hBn z).energy_nonneg _) (mul_nonneg (inv_nonneg.2 ht.le)
          (Finset.sum_nonneg fun _ _ => mul_nonneg (hm0 _) (sq_nonneg _)))
      have htop := lintegral_derivSq_top_le (transpose_A (G 0)) hX (hY 0)
        (mul_nonneg ht.le hH0) (hsmo 0 hj).1 hstepbd
      refine ⟨numI * (2 * (t * H) + 2 * (PY * Sr 0 ^ 2 * F.U * H) +
        Sr 0 ^ 2 * (PX * F.U * H)), ?_, htop, ?_⟩
      · refine mul_nonneg hnum0 (add_nonneg (add_nonneg ?_ ?_) ?_)
        · exact mul_nonneg zero_le_two (mul_nonneg ht.le hH0)
        · exact mul_nonneg zero_le_two (hY 0)
        · exact mul_nonneg (sq_nonneg _) hX
      · have hG0U : (G 0).U = F.U := by rw [hG0]
        rw [hG0U] at hsc ⊢
        have h1 : Sr 0 ^ 2 * F.U / t ≤ c2 := by
          rw [div_le_iff₀ ht]
          refine le_of_mul_le_mul_right ?_ hUpos
          linear_combination hsc
        have h2 : cmpN / F.U * (numI * (2 * (t * H) + 2 * (PY * Sr 0 ^ 2 * F.U * H) +
            Sr 0 ^ 2 * (PX * F.U * H))) * (F.U / t) =
            cmpN * (numI * (2 + (2 * PY + PX) * (Sr 0 ^ 2 * F.U / t))) * H := by
          field_simp
          ring
        rw [h2]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hcmp) hH0
        refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hPd0 hc2))
        refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hnum0
        exact mul_le_mul_of_nonneg_left h1 (add_nonneg (mul_nonneg zero_le_two hPY) hPX)
    | succ i =>
      have hi : i ≤ N := by omega
      obtain ⟨hst1, hst2⟩ := hstep i (by omega)
      set Mm : Mat d := (Sr i • (G i).A)⁻¹ * (Sr (i + 1) • (G (i + 1)).A) with hMm
      have hunit : IsUnit (Sr i • (G i).A).det := by
        rw [det_smul]
        exact (isUnit_iff_ne_zero.2 (pow_ne_zero _ (hSr i hi).ne')).mul (hlev i hi).2.2.1
      have hfac : Sr (i + 1) • (G (i + 1)).A = (Sr i • (G i).A) * Mm := by
        rw [hMm, ← Matrix.mul_assoc, mul_nonsing_inv _ hunit, Matrix.one_mul]
      have hMn : ‖mclm Mm‖ ≤ Rr :=
        (norm_mclm_le Mm).trans (mul_le_mul_of_nonneg_right hst2 (Real.sqrt_nonneg _))
      have hdiff := lintegral_derivSq_diff_le (transpose_A (G (i + 1))) (transpose_A (G i)) hX hX
        (hY (i + 1)) (hY i) (hsmo (i + 1) hj).1 (hsmo i hi).1 hd hfac hRr1 hMn
      set Qj : ℝ := numI * (2 * (PY * Sr (i + 1) ^ 2 * F.U * H + Sr (i + 1) ^ 2 * (PX * F.U * H)) +
        2 * (PY * Sr i ^ 2 * F.U * H + Rr ^ (2 * h) * d ^ (2 * h) * (Sr i ^ 2 * (PX * F.U * H))))
        with hQj
      have hQj0 : 0 ≤ Qj := by
        have h1 := mul_nonneg hRd0 (mul_nonneg (sq_nonneg (Sr i)) hX)
        refine mul_nonneg hnum0 (add_nonneg (mul_nonneg zero_le_two (add_nonneg (hY _)
          (mul_nonneg (sq_nonneg _) hX))) (mul_nonneg zero_le_two (add_nonneg (hY _) h1)))
      have hQle : Qj ≤ Pd * (Sr (i + 1) ^ 2 * F.U * H) := by
        have hUH : 0 ≤ F.U * H := mul_nonneg hUpos.le hH0
        have h1 : 0 ≤ PY + Rr ^ (2 * h) * d ^ (2 * h) * PX :=
          add_nonneg hPY (mul_nonneg hRd0 hPX)
        have h2 : PY * Sr i ^ 2 * F.U * H +
            Rr ^ (2 * h) * d ^ (2 * h) * (Sr i ^ 2 * (PX * F.U * H)) =
            (PY + Rr ^ (2 * h) * d ^ (2 * h) * PX) * Sr i ^ 2 * (F.U * H) := by ring
        have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hst1 h1) hUH
        rw [hQj, h2]
        refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left h3 zero_le_two)) hnum0).trans_eq ?_
        rw [hPd]
        ring
      refine ⟨Qj, hQj0, hdiff, ?_⟩
      have h1 : Sr (i + 1) ^ 2 * F.U ^ 2 / ((G (i + 1)).U * t) ≤ c2 := by
        rw [div_le_iff₀ (mul_pos hUj0 ht)]
        linear_combination hsc
      have h2 : cmpN / (G (i + 1)).U * (Pd * (Sr (i + 1) ^ 2 * F.U * H)) * (F.U / t) =
          cmpN * (Pd * (Sr (i + 1) ^ 2 * F.U ^ 2 / ((G (i + 1)).U * t))) * H := by
        field_simp
      refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQle
        (div_nonneg hcmp hUj0.le)) (div_nonneg hUpos.le ht.le)) ?_
      rw [h2]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hcmp) hH0
      exact le_trans (mul_le_mul_of_nonneg_left h1 hPd0) (le_add_of_nonneg_left hPk1)
  -- the width
  set γ : ℝ := √(F.U / t) with hγ
  have hγ0 : 0 ≤ γ := Real.sqrt_nonneg _
  have hγ2 : γ ^ 2 = F.U / t := Real.sq_sqrt (div_nonneg hUpos.le ht.le)
  have hgi0 : 0 ≤ g⁻¹ := inv_nonneg.2 hg0.le
  have hgD : g⁻¹ ≤ γ := by
    refine hg.trans ?_
    exact div_le_self hγ0 hD₀
  have hg2 : (g⁻¹) ^ 2 ≤ F.U / t / D₀ ^ 2 := by
    refine (pow_le_pow_left₀ hgi0 hg 2).trans_eq ?_
    rw [div_pow, hγ2]
  -- the corrections of the smoothed loads
  set Pc : ℝ := Λz * ((16 * d + 1) ^ d : ℕ) * numI ^ 2 * d * (C * 2 ^ h) ^ 2 * Pk with hPc
  have hPc0 : 0 ≤ Pc := by positivity
  have hcorrj : ∀ j ≤ N, ∃ (y : Contact d n → ℝ) (hc : (Fin d → ℤ) → Terminal d n → ℝ),
      IsCorrection (Nc : Set (Fin d → ℤ)) y hc ∧
      ∑ z ∈ Nc, (unitPrice F.U (F.field x z)
          (cellFlatVolt (cutLoad F.Km η (β j) (intVec z)).1 + cellVolt y z)
          (flatCurrent (cutLoad F.Km η (β j) (intVec z)).2 + hc z) +
        t⁻¹ * faceSum z fun y' => m y' * y y' ^ 2) ≤ Pc * H / D₀ ^ 2 := by
    intro j hj
    obtain ⟨Qj, hQj0, hQjint, hQjb⟩ := hQex j hj
    have hUj0 : 0 < (G j).U := zero_lt_one.trans_le (hlev j hj).1
    have hLu : IsUnit (Sr j • (G j).A).det := by
      rw [det_smul]
      exact (isUnit_iff_ne_zero.2 (pow_ne_zero _ (hSr j hj).ne')).mul (hlev j hj).2.2.1
    set ρ : ℝ := Sr j * PT * √d with hρ
    have hρ0 : 0 ≤ ρ := mul_nonneg (mul_nonneg (hSr j hj).le hPT) (Real.sqrt_nonneg _)
    have hLA : ∀ w, elen (F.A⁻¹ *ᵥ ((Sr j • (G j).A) *ᵥ w)) ≤ ρ * ‖w‖ := by
      intro w
      rw [smul_mulVec, mulVec_smul, mulVec_mulVec, elen_smul, abs_of_nonneg (hSr j hj).le]
      have h1 := (elen_mulVec_le (F.A⁻¹ * (G j).A) w).trans
        (mul_le_mul (hAA j hj) (elen_le_sqrt_mul_norm w) (elen_nonneg _) hPT)
      refine (mul_le_mul_of_nonneg_left h1 (hSr j hj).le).trans_eq ?_
      rw [hρ]
      ring
    have hNcj : ∀ k, (patch (Sr j • (G j).A) k ∩ tsupport η).Nonempty →
        patchCells (Sr j • (G j).A) Γ3 k ⊆ Nc := by
      intro k ⟨q, hqp, hqs⟩ z hz
      obtain ⟨y, hy, hzy⟩ := elen_sub_le_of_patchCells hΓ3 hρ0 hLA hqp hz
      refine hfin𝒰.mem_toFinset.2 ⟨y, hy, fun i => ?_⟩
      have h1 : elen (F.A⁻¹ *ᵥ (intVec z + y - q)) ≤ 1 / 8 * g :=
        (hzy.trans (hρ3 j hj)).trans_eq (by ring)
      have h2 := abs_coord_add_le (y₁ := y₁) (hfr.abs_coord_step h1 i)
      have h3 := hsupp23 hqs i
      have h4 := hga i
      linarith only [h2, h3, h4]
    obtain ⟨y, hc, hcor, hcost⟩ := exists_load_correction hd ht hm0 hFn hFi hLu (hcorr j hj)
      (hzero j hj) (hload j hj) (η := η) (β := β j) hcut hsym hcut.compact (hβsmooth j hj) hC0 hg0
      hρ0 (hρg j hj) hLA (div_nonneg hcmp hUj0.le) (hform j hj) hΛz hQj0
      (fun k hk' => hZ j hj k (hk'.mono (Set.inter_subset_inter_right _
        (hsupp𝒰.trans h𝒰ball)))) hsupp𝒰 hQjint Nc hNcj
    refine ⟨y, hc, hcor, hcost.trans ?_⟩
    have hQk : 0 ≤ cmpN / (G j).U * Qj := mul_nonneg (div_nonneg hcmp hUj0.le) hQj0
    have h1 : cmpN / (G j).U * d * (C * 2 ^ h / g) ^ 2 * Qj ≤
        d * (C * 2 ^ h) ^ 2 * (Pk * H) / D₀ ^ 2 := by
      have h2 : cmpN / (G j).U * d * (C * 2 ^ h / g) ^ 2 * Qj =
          d * (C * 2 ^ h) ^ 2 * (cmpN / (G j).U * Qj * (g⁻¹) ^ 2) := by
        ring
      have h3 : cmpN / (G j).U * Qj * (g⁻¹) ^ 2 ≤ Pk * H / D₀ ^ 2 := by
        refine (mul_le_mul_of_nonneg_left hg2 hQk).trans ?_
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hQjb (sq_nonneg _)
      rw [h2, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    have h4 := mul_le_mul_of_nonneg_left h1
      (show 0 ≤ Λz * ((16 * d + 1) ^ d : ℕ) * numI ^ 2 by positivity)
    refine le_trans (le_of_eq ?_) (h4.trans_eq ?_)
    · rw [hnumI]
      ring
    · rw [hPc]
      ring
  choose! y hc hcor hcost using hcorrj
  -- the rest of the flat datum
  set ρz : (Fin d → ℤ) → ℝ := fun z => areaMean (cellVolt v z) - sm N (intVec z) with hρz
  set β1 : ℝ := k * √d * C * g⁻¹ with hβ1
  have hβ10 : 0 ≤ β1 := by positivity
  have hgrad : ∀ c, elen (F.A *ᵥ vecGrad η c) ≤ √d * C * g⁻¹ := by
    intro c
    have h1 : ∀ i, |(F.A *ᵥ vecGrad η c) i| ≤ C * g⁻¹ := by
      intro i
      rw [mulVec_vecGrad_apply hsym]
      refine (hcut.d1 _ _).trans ?_
      have h2 : elen (Pi.single i 1 : Vec d) = 1 := by
        have h3 : elen (Pi.single i 1 : Vec d) ^ 2 = 1 := by
          rw [elen_sq, vecNormSq, vecDot_eq_dotProduct, single_dotProduct, Pi.single_eq_same,
            one_mul]
        exact (pow_left_inj₀ (elen_nonneg _) zero_le_one two_ne_zero).1 (by rw [h3, one_pow])
      rw [mulVec_mulVec, nonsing_inv_mul _ hFA, one_mulVec, h2, mul_one, div_eq_mul_inv]
    refine (elen_le_of_abs_le (mul_nonneg hC0 hgi0) h1).trans_eq ?_
    ring
  have hKm : ∀ c, elen (F.Km *ᵥ vecGrad η c) ≤ β1 := by
    intro c
    refine (hk.skew _).trans ((mul_le_mul_of_nonneg_left (hgrad c) hk0).trans_eq ?_)
    rw [hβ1]
    ring
  have hAg : ∀ c, elen (vecGrad η c) ≤ β1 := by
    intro c
    have h1 : vecGrad η c = F.A⁻¹ *ᵥ (F.A *ᵥ vecGrad η c) := by
      rw [mulVec_mulVec, nonsing_inv_mul _ hFA, one_mulVec]
    rw [h1]
    refine (hk.inv _).trans ((mul_le_mul_of_nonneg_left (hgrad c) hk0).trans_eq ?_)
    rw [hβ1]
    ring
  set Pf : ℝ := cU * (1 + 2 * d) * k ^ 2 * d * C ^ 2 * PY * c2 with hPf
  have hPf0 : 0 ≤ Pf := by positivity
  have hflatsum : ∑ z ∈ Nc, unitPrice F.U (F.field x z)
      (cellFlatVolt (ρz z • vecGrad η (intVec z)))
      (flatCurrent (ρz z • (F.Km *ᵥ vecGrad η (intVec z)))) ≤ Pf * H / D₀ ^ 2 := by
    classical
    set T : Finset (Fin d → ℤ) := {z ∈ Nc | intVec z ∈ 𝒰} with hT
    set cf : ℝ := cU * (β1 ^ 2 + 2 * d * β1 ^ 2) with hcf
    have hcf0 : 0 ≤ cf := by positivity
    have h1 : ∀ z ∈ Nc, unitPrice F.U (F.field x z)
        (cellFlatVolt (ρz z • vecGrad η (intVec z)))
        (flatCurrent (ρz z • (F.Km *ᵥ vecGrad η (intVec z)))) ≤
        if intVec z ∈ 𝒰 then cf * ρz z ^ 2 else 0 := by
      intro z hz
      split_ifs with hzU
      · exact price_flat_le hcU (hflat z (hNcW hz)) (ρz z) (hAg _) (hKm _)
      · have h2 : intVec z ∉ tsupport η := fun h' => hzU (hsupp𝒰 h')
        have h3 : vecGrad η (intVec z) = 0 := by
          have h4 : η =ᶠ[nhds (intVec z)] 0 := notMem_tsupport_iff_eventuallyEq.1 h2
          funext i
          simp [vecGrad, h4.fderiv_eq]
        have h5 : cellFlatVolt (n := n) (0 : Vec d) = 0 := by
          funext a
          simp [cellFlatVolt, vecDot]
        have h6 : flatCurrent (n := n) (0 : Vec d) = 0 := by
          funext a
          simp [flatCurrent, vecDot]
        rw [h3, mulVec_zero, smul_zero, h5, h6, unitPrice, smul_zero, price_zero_zero (hFn z)]
    have h7 : ∑ z ∈ T, ρz z ^ 2 ≤ PY * Sr N ^ 2 * F.U * H := by
      have h8 := (hsmo N le_rfl).2
      have h9 : ENNReal.ofReal (∑ z ∈ T, ρz z ^ 2) ≤
          ENNReal.ofReal (PY * Sr N ^ 2 * F.U * H) := by
        refine le_trans ?_ h8
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
        have h10 : ∀ z : Fin d → ℤ, cellStep v (intVec z) = areaMean (cellVolt v z) := by
          intro z
          have h11 : cellIndex (intVec z) = z := by
            funext i
            simp only [cellIndex, intVec]
            rw [Int.floor_eq_iff]
            constructor <;> linarith
          rw [cellStep, h11]
        set T' : Finset {z : Fin d → ℤ | intVec z ∈ 𝒰} :=
          T.subtype fun z => intVec z ∈ 𝒰 with hT'
        refine le_trans (le_of_eq ?_) (ENNReal.sum_le_tsum T')
        symm
        refine (Finset.sum_subtype_of_mem (fun z : Fin d → ℤ =>
          ENNReal.ofReal ((cellStep v (intVec z) - sm N (intVec z)) ^ 2))
          fun z hz => (Finset.mem_filter.1 hz).2).trans ?_
        exact Finset.sum_congr rfl fun z _ => by rw [h10]
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (mul_nonneg hPY (sq_nonneg _))
        hUpos.le) hH0)).1 h9
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.sum_filter, ← hT, ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left h7 hcf0).trans ?_
    have h12 : Sr N ^ 2 * F.U ^ 2 ≤ c2 * t := by
      have h13 := hscale N le_rfl
      rwa [hGU, mul_one] at h13
    have h14 : cf * (PY * Sr N ^ 2 * F.U * H) =
        cU * (1 + 2 * d) * k ^ 2 * (√d) ^ 2 * C ^ 2 * PY * (Sr N ^ 2 * F.U) * H *
          (g⁻¹) ^ 2 := by
      rw [hcf, hβ1]
      ring
    rw [h14, Real.sq_sqrt (Nat.cast_nonneg d)]
    refine (mul_le_mul_of_nonneg_left hg2 (by positivity)).trans ?_
    have h15 : cU * (1 + 2 * d) * k ^ 2 * d * C ^ 2 * PY * (Sr N ^ 2 * F.U) * H *
        (F.U / t / D₀ ^ 2) =
        cU * (1 + 2 * d) * k ^ 2 * d * C ^ 2 * PY * (Sr N ^ 2 * F.U ^ 2 / t) * H / D₀ ^ 2 := by
      ring
    rw [h15, hPf]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ (by positivity)) hH0) (sq_nonneg _)
    rwa [div_le_iff₀ ht]
  -- the sum of the corrections
  set J : Finset ℕ := Finset.range (N + 1) with hJ
  have hJN : ∀ j ∈ J, j ≤ N := fun j hj => by
    rw [hJ, Finset.mem_range] at hj
    omega
  obtain ⟨Yt, Hc, hHc, hHc0, hfit, hbound⟩ := exists_total_correction J (B := B)
    (Fx := F.field x) (U := F.U) (t := t) (σ := σ) ht hm0 hFn hFi hσ Nc y hc
    (fun j hj => hcor j (hJN j hj))
    (fun j z => (cutLoad F.Km η (β j) (intVec z)).1)
    (fun j z => (cutLoad F.Km η (β j) (intVec z)).2)
    (fun z => ρz z • vecGrad η (intVec z))
    (fun z => ρz z • (F.Km *ᵥ vecGrad η (intVec z)))
    (fun _ => Pc * H / D₀ ^ 2) (Pf * H / D₀ ^ 2) (fun j hj => hcost j (hJN j hj)) hflatsum
  set PQ : ℝ := costFactor d h N C k cU PX PY PS PM cmpN c2 Λz with hPQ
  have hPQeq : PQ = (N + 2) * Pf + 2 * (N + 2) * ((N + 1) * Pc) := by
    rw [hPQ, costFactor, hPf, hPc, hPk, hPd, hRr, hnumI]
  have hPQ0 : 0 ≤ PQ := by
    rw [hPQeq]
    positivity
  have hcardJ : (J.card : ℝ) = N + 1 := by
    rw [hJ, Finset.card_range]
    push_cast
    ring
  have hp0 : ∀ z, ρz z • vecGrad η (intVec z) +
      ∑ j ∈ J, (cutLoad F.Km η (β j) (intVec z)).1 =
      areaMean (cellVolt v z) • vecGrad η (intVec z) := by
    intro z
    have h1 : ∑ j ∈ J, (cutLoad F.Km η (β j) (intVec z)).1 =
        (sm N (intVec z)) • vecGrad η (intVec z) := by
      simp only [cutLoad]
      rw [← Finset.sum_smul, hJ, hβsum]
    rw [h1, ← add_smul, hρz]
    dsimp only
    rw [sub_add_cancel]
  have hq0 : ∀ z, ρz z • (F.Km *ᵥ vecGrad η (intVec z)) +
      ∑ j ∈ J, (cutLoad F.Km η (β j) (intVec z)).2 =
      areaMean (cellVolt v z) • (F.Km *ᵥ vecGrad η (intVec z)) := by
    intro z
    have h1 : ∑ j ∈ J, (cutLoad F.Km η (β j) (intVec z)).2 =
        F.Km *ᵥ ∑ j ∈ J, (cutLoad F.Km η (β j) (intVec z)).1 := by
      rw [mulVec_sum]
      rfl
    have h2 := congrArg (fun u => F.Km *ᵥ u) (hp0 z)
    simp only [mulVec_add, mulVec_smul] at h2
    rw [h1, h2]
  have hQ : ∑ z ∈ Nc, (unitPrice F.U (B z)
      (cellFlatVolt (areaMean (cellVolt v z) • vecGrad η (intVec z)) + cellVolt Yt z)
      (flatCurrent (areaMean (cellVolt v z) • ((σ • F.Km) *ᵥ vecGrad η (intVec z))) +
        (σ • Hc) z) +
      t⁻¹ * ∑ a, m (glue z a) * Yt (glue z a) ^ 2) ≤ PQ * H / D₀ ^ 2 := by
    have h1 : ∀ z, flatCurrent (n := n) (areaMean (cellVolt v z) •
        ((σ • F.Km) *ᵥ vecGrad η (intVec z))) =
        σ • flatCurrent (areaMean (cellVolt v z) • (F.Km *ᵥ vecGrad η (intVec z))) := by
      intro z
      funext a
      rw [smul_mulVec, smul_comm]
      simp only [Pi.smul_apply, flatCurrent, vecDot_eq_dotProduct, smul_dotProduct, smul_eq_mul]
      ring
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_)) (hbound.trans (le_of_eq ?_))
    · rw [hp0, hq0, h1]
      rfl
    · rw [hcardJ, Finset.sum_const, nsmul_eq_mul, hcardJ, hPQeq]
      ring
  -- the estimate
  have hCg : ∀ y w, |fderiv ℝ η y w| ≤ C * k * g⁻¹ * elen w := by
    intro y' w
    refine (hcut.d1 _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left (hk.inv w) (div_nonneg hC0 hg0.le)).trans_eq ?_
    ring
  have hfderiv : ∀ w : Vec d, ContDiff ℝ ∞ fun y => fderiv ℝ η y w := fun w =>
    (hcut.smooth.fderiv_right (m := ∞) (by exact_mod_cast le_top)).clm_apply contDiff_const
  have hCg2 : ∀ y y' w, |fderiv ℝ η y w - fderiv ℝ η y' w| ≤
      C * k ^ 2 * (g⁻¹) ^ 2 * elen (y - y') * elen w := by
    intro p q w
    have h1 : ∀ y v, |fderiv ℝ (fun y => fderiv ℝ η y w) y v| ≤
        C * k ^ 2 * (g⁻¹) ^ 2 * elen w * elen v := by
      intro y' v'
      refine (hcut.d2 y' w v').trans ?_
      have h2 := mul_le_mul (hk.inv w) (hk.inv v') (elen_nonneg _)
        (mul_nonneg hk0 (elen_nonneg _))
      have h3 := mul_le_mul_of_nonneg_left h2 (div_nonneg hC0 (sq_nonneg g))
      rw [← mul_assoc] at h3
      refine h3.trans_eq ?_
      ring
    have h4 := abs_sub_le_of_fderiv (hfderiv w) h1 0 p q
    simp only [zero_add] at h4
    exact h4.trans_eq (by ring)
  have habsσ : ∀ u : Vec d, elen (σ • u) = elen u := fun u => by
    rw [elen_smul, hσ1, one_mul]
  set β2 : ℝ := k ^ 2 * √d * C * (g⁻¹) ^ 2 with hβ2
  have hβ20 : 0 ≤ β2 := by positivity
  have hG1 : ∀ y, elen ((σ • F.Km) *ᵥ vecGrad η y) ≤ β1 := by
    intro y'
    rw [smul_mulVec, habsσ]
    exact hKm _
  have hG2 : ∀ y y', elen ((σ • F.Km) *ᵥ vecGrad η y - (σ • F.Km) *ᵥ vecGrad η y') ≤
      β2 * elen (y - y') := by
    intro p q
    rw [smul_mulVec, smul_mulVec, ← smul_sub, habsσ, ← mulVec_sub]
    have h1 : ∀ i, |(F.A *ᵥ (vecGrad η p - vecGrad η q)) i| ≤
        C * k * (g⁻¹) ^ 2 * elen (p - q) := by
      intro i
      rw [mulVec_sub, Pi.sub_apply, mulVec_vecGrad_apply hsym, mulVec_vecGrad_apply hsym]
      have h2 : ∀ y v, |fderiv ℝ (fun y => fderiv ℝ η y (F.A *ᵥ Pi.single i 1)) y v| ≤
          C * k * (g⁻¹) ^ 2 * elen v := by
        intro y' v'
        refine (hcut.d2 y' _ v').trans ?_
        have h3 : elen (Pi.single i 1 : Vec d) = 1 := by
          have h4 : elen (Pi.single i 1 : Vec d) ^ 2 = 1 := by
            rw [elen_sq, vecNormSq, vecDot_eq_dotProduct, single_dotProduct, Pi.single_eq_same,
              one_mul]
          exact (pow_left_inj₀ (elen_nonneg _) zero_le_one two_ne_zero).1 (by rw [h4, one_pow])
        rw [mulVec_mulVec, nonsing_inv_mul _ hFA, one_mulVec, h3, mul_one]
        refine (mul_le_mul_of_nonneg_left (hk.inv v') (div_nonneg hC0 (sq_nonneg g))).trans_eq ?_
        ring
      have h5 := abs_sub_le_of_fderiv (hfderiv (F.A *ᵥ Pi.single i 1)) h2 0 p q
      simpa only [zero_add] using h5
    have h6 := elen_le_of_abs_le (mul_nonneg (mul_nonneg (mul_nonneg hC0 hk0) (sq_nonneg _))
      (elen_nonneg _)) h1
    refine (hk.skew _).trans ((mul_le_mul_of_nonneg_left h6 hk0).trans_eq ?_)
    rw [hβ2]
    ring
  set e : (Fin d → ℤ) → ℝ := fun z => PI * √(F.U * ∑ z' ∈ latticeBox 2 z, cellE B z' v) with he
  set bm : (Fin d → ℤ) → ℝ := fun z => boxMean (latticeBox 2 z) v with hbm
  have hPI0 : 0 ≤ PI := zero_le_one.trans hPI
  have he0 : ∀ z, 0 ≤ e z := fun z => mul_nonneg hPI0 (Real.sqrt_nonneg _)
  have hint := fun z (hz : z ∈ N2) => hinterp z ((hN2box z hz).trans hNcW)
  have hcellE : ∀ z, 0 ≤ cellE B z v := fun z => (hBn z).energy_nonneg _
  set E' : ℝ := PI ^ 2 * 5 ^ d with hE'
  have hE'0 : 0 ≤ E' := by positivity
  have hEb : ∑ z ∈ N2, e z ^ 2 ≤ E' * F.U * H := by
    have h1 : ∀ z, e z ^ 2 = PI ^ 2 * F.U * ∑ z' ∈ latticeBox 2 z, cellE B z' v := by
      intro z
      rw [he]
      dsimp only
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hUpos.le (Finset.sum_nonneg fun _ _ => hcellE _))]
      ring
    simp only [h1]
    rw [← Finset.mul_sum]
    have h2 := sum_latticeBox_two_le (fun z => cellE B z v) hcellE
      (fun z hz => (hN2box z hz).trans hNcW)
    have h3 : ∑ z ∈ W, cellE B z v ≤ H := le_trans (Finset.sum_le_sum fun z _ =>
      le_add_of_nonneg_right (mul_nonneg (inv_nonneg.2 ht.le) (Finset.sum_nonneg fun _ _ =>
        mul_nonneg (hm0 _) (sq_nonneg _)))) hH
    refine (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
      (mul_nonneg (sq_nonneg _) hUpos.le)).trans_eq ?_
    rw [hE']
    ring
  classical
  have hone : ∀ z ∈ Zin, η (intVec z) = 1 ∧ ∀ a : Terminal d n, η (intVec z + a.point) = 1 := by
    intro z hz
    obtain ⟨y0, hy0, hzr⟩ := hZin z hz
    have h1 : ∀ u ∈ closedCell d, η (intVec z + u) = 1 := by
      intro u hu
      refine boxCutoff_eq_one hga fun i => ?_
      have h2 : elen (intVec z + u - (intVec z + y0)) ≤ 5 * d := by
        rw [add_sub_add_left_eq_sub]
        have h3 := elen_le_of_mem_closedCell hu
        have h4 := elen_le_of_mem_closedCell hy0
        have h5 := (elen_sub_le u y0).trans (add_le_add h3 h4)
        have h6 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        linarith only [h5, h6]
      have h7 := abs_coord_add_le (y₁ := y₁) (hfr.abs_coord_step_euc h2 i)
      have h8 := hzr i
      have h9 := hga i
      linarith only [h7, h8, h9]
    refine ⟨?_, fun a => h1 _ (point_mem_closedCell a)⟩
    have h2 := h1 0 fun i => by simp
    rwa [add_zero] at h2
  have hZinN1 : Zin ⊆ N1 := by
    intro z hz
    have h1 := (hone z hz).1
    have h2 : intVec z ∈ tsupport η :=
      subset_tsupport _ (by rw [Function.mem_support, h1]; exact one_ne_zero)
    refine Finset.mem_biUnion.2 ⟨z, ?_, Interp.self_mem_latticeBox 1 z⟩
    exact hfin0.mem_toFinset.2 ⟨0, fun i => by simp, by rwa [add_zero]⟩
  have hcore := core_estimate hd (B := B) (m := m) (v := v) (t := t) (U := F.U) (M := M) hFU ht hM
    hBn hBi (W := W) (Z0 := Z0) (N1 := N1) (N2 := N2) hbounds hm hN1def hN2def hN2W hsol
    hcut.smooth hcut.compact hcut.nonneg
    (fun z u hu h' => hfin0.mem_toFinset.2 ⟨u, hu, h'⟩) (K := σ • F.Km)
    (by rw [transpose_smul, hFs, smul_neg])
    (γ1 := C * k * g⁻¹) (γ2 := C * k ^ 2 * (g⁻¹) ^ 2) (β1 := β1) (β2 := β2) (by positivity)
    (by positivity) hβ10 hβ20 hCg hCg2 hG1 hG2 e bm he0
    (fun z hz u hu => ((hint z hz).1 _ (by rwa [add_sub_cancel_left])).1)
    (fun z hz u hu u' hu' => ((hint z hz).1 _ (by rwa [add_sub_cancel_left])).2 _
      (by rwa [add_sub_cancel_left]))
    (fun z hz => by
      have h1 := (hint z hz).2
      rwa [Real.sqrt_le_left (he0 z)] at h1)
    hEb hH hN1Nc hNcW (y := Yt) (h := σ • Hc)
    ⟨fun z => PriceN2.isZeroTotal_smul (hHc.1 z) _, fun x' => by
      rw [show (σ • Hc) = σ • Hc from rfl]
      have h1 := CompactK2.glueSum_smul_sum (Finset.univ : Finset (Fin 1)) σ (fun _ => Hc) x'
      simp only [Finset.univ_unique, Finset.sum_singleton] at h1
      rw [h1, hHc.2 x', mul_zero]⟩
    (fun z hz => by rw [Pi.smul_apply, hHc0 z hz, smul_zero]) hfit hQ hZinN1 hone
  refine hcore.trans ?_
  -- the numbers
  have hsD : √(H * (PQ * H / D₀ ^ 2)) = √PQ * H / D₀ := by
    have h1 : H * (PQ * H / D₀ ^ 2) = PQ * (H / D₀) ^ 2 := by ring
    rw [h1, Real.sqrt_mul hPQ0, Real.sqrt_sq (div_nonneg hH0 hD0.le), mul_div_assoc]
  have hsU : 0 < √F.U := Real.sqrt_pos.2 hUpos
  have hst : 0 < √t := Real.sqrt_pos.2 ht
  have hγ' : γ = √F.U / √t := by rw [hγ, Real.sqrt_div' _ ht.le]
  have hUsq : √F.U * √F.U = F.U := Real.mul_self_sqrt hUpos.le
  have htsq : √t * √t = t := Real.mul_self_sqrt ht.le
  have hUt' : F.U / √t ≤ PA := by rwa [div_le_iff₀ hst]
  have f1 : g⁻¹ * √F.U ≤ PA / D₀ := by
    have h1 := mul_le_mul_of_nonneg_right hg hsU.le
    have h2 : γ / D₀ * √F.U = F.U / √t / D₀ := by
      rw [hγ', div_mul_eq_mul_div, div_mul_eq_mul_div, hUsq]
    rw [h2] at h1
    exact h1.trans (div_le_div_of_nonneg_right hUt' hD0.le)
  have hg2D : (g⁻¹) ^ 2 ≤ F.U / t / D₀ := by
    refine hg2.trans (div_le_div_of_nonneg_left (div_nonneg hUpos.le ht.le) hD0 ?_)
    exact le_self_pow₀ hD₀ two_ne_zero
  have f2 : (g⁻¹) ^ 2 * √t ≤ PA / D₀ := by
    have h1 := mul_le_mul_of_nonneg_right hg2D hst.le
    have h2 : F.U / t / D₀ * √t = F.U / √t / D₀ := by
      have h3 : F.U / t * √t = F.U / √t := by
        rw [div_mul_eq_mul_div, div_eq_div_iff ht.ne' hst.ne', mul_assoc, htsq]
      rw [div_mul_eq_mul_div, h3]
    rw [h2] at h1
    exact h1.trans (div_le_div_of_nonneg_right hUt' hD0.le)
  have hsUt : √F.U ≤ √t := Real.sqrt_le_sqrt hUt
  have f3 : (g⁻¹) ^ 2 * √F.U ≤ PA / D₀ :=
    (mul_le_mul_of_nonneg_left hsUt (sq_nonneg _)).trans f2
  have hHD : 0 ≤ H / D₀ := div_nonneg hH0 hD0.le
  have t1 : (d + 4) * M ^ 2 * (C * k * g⁻¹) * √F.U * H ≤
      (d + 4) * M ^ 2 * C * k * PA * (H / D₀) := by
    have h1 := mul_le_mul_of_nonneg_left f1
      (show 0 ≤ (d + 4) * M ^ 2 * C * k * H by positivity)
    refine le_trans (le_of_eq (by ring)) (h1.trans_eq (by ring))
  have t2 : √(2 * M) * (C * k ^ 2 * (g⁻¹) ^ 2 * d) * √t * H ≤
      √(2 * M) * C * k ^ 2 * PA * d * (H / D₀) := by
    have h1 := mul_le_mul_of_nonneg_left f2
      (show 0 ≤ √(2 * M) * C * k ^ 2 * d * H by positivity)
    refine le_trans (le_of_eq (by ring)) (h1.trans_eq (by ring))
  have t3 : 3 * √(H * (PQ * H / D₀ ^ 2)) = 3 * √PQ * (H / D₀) := by
    rw [hsD]
    ring
  have t4 : β1 * (E' * F.U * H) / √F.U ≤ k * √d * C * PA * E' * (H / D₀) := by
    have h1 : β1 * (E' * F.U * H) / √F.U = k * √d * C * E' * H * (g⁻¹ * √F.U) := by
      rw [div_eq_iff hsU.ne', hβ1]
      linear_combination -(k * √d * C * E' * H * g⁻¹) * hUsq
    rw [h1]
    refine (mul_le_mul_of_nonneg_left f1 (by positivity)).trans_eq ?_
    ring
  have hPA2 : (g⁻¹) ^ 2 * √F.U ≤ PA ^ 2 / D₀ := by
    have h1 : (g⁻¹) ^ 2 * √F.U ≤ (PA / D₀) ^ 2 * 1 := by
      have h2 := pow_le_pow_left₀ (mul_nonneg hgi0 hsU.le) f1 2
      rw [mul_pow, Real.sq_sqrt hUpos.le] at h2
      rw [mul_one]
      refine le_trans ?_ h2
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [Real.sqrt_le_left hUpos.le]
      exact le_self_pow₀ hFU two_ne_zero
    refine h1.trans ?_
    rw [mul_one, div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hD0 (le_self_pow₀ hD₀ two_ne_zero)
  have t5 : β2 * (E' * F.U * H) / √F.U ≤ k ^ 2 * √d * C * PA ^ 2 * E' * (H / D₀) := by
    have h1 : β2 * (E' * F.U * H) / √F.U = k ^ 2 * √d * C * E' * H * ((g⁻¹) ^ 2 * √F.U) := by
      rw [div_eq_iff hsU.ne', hβ2]
      linear_combination -(k ^ 2 * √d * C * E' * H * (g⁻¹) ^ 2) * hUsq
    rw [h1]
    refine (mul_le_mul_of_nonneg_left hPA2 (by positivity)).trans_eq ?_
    ring
  have t6 : β2 * (√(E' * F.U * H) * √(t * H)) / √F.U ≤
      k ^ 2 * √d * C * PA * √E' * (H / D₀) := by
    have h1 : √(E' * F.U * H) * √(t * H) = √E' * √F.U * √t * H := by
      rw [Real.sqrt_mul (mul_nonneg hE'0 hUpos.le), Real.sqrt_mul hE'0, Real.sqrt_mul ht.le]
      linear_combination (√E' * √F.U * √t) * Real.mul_self_sqrt hH0
    have h2 : β2 * (√E' * √F.U * √t * H) / √F.U =
        k ^ 2 * √d * C * √E' * H * ((g⁻¹) ^ 2 * √t) := by
      rw [div_eq_iff hsU.ne', hβ2]
      ring
    rw [h1, h2]
    refine (mul_le_mul_of_nonneg_left f2 (by positivity)).trans_eq ?_
    ring
  have t456 : 10 * d * (β1 * (E' * F.U * H) + β2 * (E' * F.U * H +
      √(E' * F.U * H) * √(t * H))) / √F.U ≤
      10 * d * (k * √d * C * PA * E' + k ^ 2 * √d * C * (PA ^ 2 * E' + PA * √E')) *
        (H / D₀) := by
    have h1 : 10 * d * (β1 * (E' * F.U * H) + β2 * (E' * F.U * H +
        √(E' * F.U * H) * √(t * H))) / √F.U =
        10 * d * (β1 * (E' * F.U * H) / √F.U + β2 * (E' * F.U * H) / √F.U +
          β2 * (√(E' * F.U * H) * √(t * H)) / √F.U) := by
      ring
    rw [h1]
    refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add t4 t5) t6)
      (show (0 : ℝ) ≤ 10 * d by positivity)).trans_eq ?_
    ring
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add t1 t2) t3.le) t456)
    zero_le_two).trans_eq ?_
  unfold estimateFactor
  ring

end HDHC.K11
