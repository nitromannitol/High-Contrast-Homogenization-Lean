module

public import HDHC.Proofs.Compact.LastFace
public import HDHC.Statements.Compact.ResidualVoltage

/-!
# The residual voltage at flat price

The Lipschitz constant of `ResidualVoltage` with measurable bounds of `PF` and its slope on the
cell.
-/

@[expose] public section

open MeasureTheory Matrix HDHC.CompactK2 HDHC.MeanPotential
open scoped ENNReal ContDiff

namespace HDHC

namespace TrialLoad

variable {d n : ℕ} {S : Type*}

theorem IsSmall.of_le [MeasurableSpace S] {V : CellEnv d S} [IsProbabilityMeasure V.law]
    {K U C C' δ p p' : ℝ} {X : Sample d S → ℝ≥0∞} (h : IsSmall V K U C δ p X) (hK : 1 < K)
    (hU : 1 ≤ U) (hC : C ≤ C') (hp' : 0 < p') (hp : p' ≤ p) : IsSmall V K U C' δ p' X :=
  ⟨h.measurable, h.mean.trans (lossFactor_mono hK (by linarith) hC),
    ((lqNorm_le_of_le hp' hp h.measurable.aemeasurable).trans h.moment).trans
      (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le
        (one_le_mul_of_one_le_of_one_le (by linarith) hU) hC))⟩

/-- `∇PΦ = PF`, and `PΦ` is smooth. -/
theorem meanPot_facts (hFR : FieldRegularity.Stmt) (hd : 1 ≤ d) {ρ χ : Vec d → ℝ}
    (hρ : IsBump ρ) (hχ : IsBump χ) {L : Mat d} (hL : L.PosDef) (b : BlockVec d)
    (u₁ u₂ : Sample d S → Contact d n → ℝ) (x : Sample d S) :
    ContDiff ℝ ∞ (kernelMean χ L (potential b.1 (u₁ x + u₂ x))) ∧
      vecGrad (kernelMean χ L (potential b.1 (u₁ x + u₂ x))) = meanF χ L b u₁ u₂ x := by
  have hΦ := ((hFR d n ρ hd hρ).1 b.1 (u₁ x + u₂ x)).1
  exact ⟨contDiff_kernelMean hχ hL hΦ.continuous.locallyIntegrable, vecGrad_kernelMean hχ hL hΦ⟩

/-- The bound of the Lipschitz constant of the residual voltage. -/
noncomputable def resLip (c Θ R : ℝ) (D : ℝ) (f : Vec d → Vec d) (z : Fin d → ℤ) : ℝ :=
  c * Θ * (|D| / R ^ 2 + d * (cellSup f z).toReal / R + cellLip f z)

theorem resLip_nonneg {c Θ R : ℝ} (hc : 0 ≤ c) (hΘ : 0 ≤ Θ) (hR : 0 < R) (D : ℝ)
    (f : Vec d → Vec d) (z : Fin d → ℤ) : 0 ≤ resLip c Θ R D f z := by
  have := cellLip_nonneg f z
  unfold resLip
  positivity

theorem ofReal_toReal_sq_le (t : ℝ≥0∞) : ENNReal.ofReal (t.toReal ^ 2) ≤ t ^ 2 := by
  rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg]
  exact pow_le_pow_left' ENNReal.ofReal_toReal_le 2

theorem ofReal_resLip_sq_le {c Θ R : ℝ} (hR : 0 < R) (D : ℝ) (f : Vec d → Vec d)
    (z : Fin d → ℤ) : ENNReal.ofReal (resLip c Θ R D f z ^ 2) ≤ ENNReal.ofReal (3 * (c * Θ) ^ 2) *
      (ENNReal.ofReal ((R ^ 2 * R ^ 2)⁻¹) * ENNReal.ofReal (D ^ 2) +
        (ENNReal.ofReal (d ^ 2 * (R ^ 2)⁻¹) * cellSup f z ^ 2 + ENNReal.ofReal (d ^ 3) *
          ∑ i, cellSup (fun y => fderiv ℝ f y (Pi.single i 1)) z ^ 2)) := by
  set s : Fin d → ℝ := fun i => (cellSup (fun y => fderiv ℝ f y (Pi.single i 1)) z).toReal with hs
  have h1 : resLip c Θ R D f z ^ 2 ≤ 3 * (c * Θ) ^ 2 * ((R ^ 2 * R ^ 2)⁻¹ * D ^ 2 +
      (d ^ 2 * (R ^ 2)⁻¹ * (cellSup f z).toReal ^ 2 + d ^ 3 * ∑ i, s i ^ 2)) := by
    have h2 : (∑ i, s i) ^ 2 ≤ d * ∑ i, s i ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := s)
      rwa [Finset.card_univ, Fintype.card_fin] at h
    have h3 : ∀ x y w : ℝ, (x + y + w) ^ 2 ≤ 3 * (x ^ 2 + (y ^ 2 + w ^ 2)) := fun x y w => by
      nlinarith [sq_nonneg (x - y), sq_nonneg (y - w), sq_nonneg (x - w)]
    have h4 : cellLip f z ^ 2 ≤ d ^ 3 * ∑ i, s i ^ 2 := by
      calc cellLip f z ^ 2 = d ^ 2 * (∑ i, s i) ^ 2 := by unfold cellLip; ring
        _ ≤ d ^ 2 * (d * ∑ i, s i ^ 2) := by gcongr
        _ = _ := by ring
    calc _ = (c * Θ) ^ 2 * (|D| / R ^ 2 + d * (cellSup f z).toReal / R + cellLip f z) ^ 2 := by
          unfold resLip; ring
      _ ≤ (c * Θ) ^ 2 * (3 * ((|D| / R ^ 2) ^ 2 + ((d * (cellSup f z).toReal / R) ^ 2 +
          d ^ 3 * ∑ i, s i ^ 2))) := by
          gcongr
          refine (h3 _ _ _).trans ?_
          gcongr
      _ = _ := by
          rw [div_pow, div_pow, mul_pow, sq_abs]; field_simp
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  have hsum : 0 ≤ ∑ i, s i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (p := (R ^ 2 * R ^ 2)⁻¹) (by positivity),
    ENNReal.ofReal_mul (p := d ^ 2 * (R ^ 2)⁻¹) (by positivity),
    ENNReal.ofReal_mul (p := (d : ℝ) ^ 3) (by positivity),
    ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  gcongr with i
  · exact ofReal_toReal_sq_le _
  · exact ofReal_toReal_sq_le _

/-- The moments of the Lipschitz constant. -/
theorem lqNorm_resLip_le [MeasurableSpace S] {V : CellEnv d S} {q : ℝ} (hq : 1 ≤ q)
    {c Θ R N : ℝ} (hR : 0 < R) (hN : 0 ≤ N) {D : Sample d S → ℝ} (hD : Measurable D)
    {f : Sample d S → Vec d → Vec d} (hf : ∀ x, ContDiff ℝ ∞ (f x))
    (hm : ∀ y, Measurable fun x => f x y) (z : Fin d → ℤ) {B : ℝ≥0∞}
    (h1 : ENNReal.ofReal ((R ^ 2 * R ^ 2)⁻¹) *
      lqNorm q (fun x => ENNReal.ofReal (D x ^ 2)) V.law ≤ B)
    (h2 : ENNReal.ofReal (R ^ 2)⁻¹ * lqNorm q (fun x => cellSup (f x) z ^ 2) V.law ≤
      ENNReal.ofReal N * B)
    (h3 : ∀ i, lqNorm q (fun x => cellSup (fun y => fderiv ℝ (f x) y (Pi.single i 1)) z ^ 2) V.law ≤
      ENNReal.ofReal N * B) :
    lqNorm q (fun x => ENNReal.ofReal (resLip c Θ R (D x) (f x) z ^ 2)) V.law ≤
      ENNReal.ofReal (3 * (c * Θ) ^ 2) *
        (ENNReal.ofReal (1 + d ^ 2 * N + d ^ 4 * N) * B) := by
  have hq0 : 0 < q := by linarith
  have hn : ∀ (t : ℝ) (X : Sample d S → ℝ≥0∞), lqNorm q (fun x => ENNReal.ofReal t * X x) V.law =
      ENNReal.ofReal t * lqNorm q X V.law := fun t X =>
    CompactK2.lqNorm_const_mul hq0 ENNReal.ofReal_ne_top X
  have m1 : Measurable fun x => ENNReal.ofReal ((R ^ 2 * R ^ 2)⁻¹) * ENNReal.ofReal (D x ^ 2) :=
    (hD.pow_const 2).ennreal_ofReal.const_mul _
  have m2 : Measurable fun x => ENNReal.ofReal (d ^ 2 * (R ^ 2)⁻¹) * cellSup (f x) z ^ 2 :=
    ((measurable_cellSup hf hm z).pow_const 2).const_mul _
  have m3' : ∀ i, Measurable fun x =>
      cellSup (fun y => fderiv ℝ (f x) y (Pi.single i 1)) z ^ 2 := fun i =>
    (measurable_cellSup (fun x => contDiff_partial (hf x) i)
      (fun y => measurable_partial hf hm y i) z).pow_const 2
  have m3 := (Finset.measurable_fun_sum Finset.univ fun i _ => m3' i).const_mul
    (ENNReal.ofReal ((d : ℝ) ^ 3))
  have s1 : ENNReal.ofReal (d ^ 2 * (R ^ 2)⁻¹) * lqNorm q (fun x => cellSup (f x) z ^ 2) V.law ≤
      ENNReal.ofReal (d ^ 2 * N) * B := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), mul_assoc,
      mul_assoc]
    gcongr
  have s2 : ENNReal.ofReal ((d : ℝ) ^ 3) * lqNorm q (fun x =>
      ∑ i, cellSup (fun y => fderiv ℝ (f x) y (Pi.single i 1)) z ^ 2) V.law ≤
        ENNReal.ofReal (d ^ 4 * N) * B := by
    calc _ ≤ ENNReal.ofReal ((d : ℝ) ^ 3) * (d * (ENNReal.ofReal N * B)) := by
          gcongr
          refine (CompactK2.lqNorm_sum_le hq _ fun i _ => (m3' i).aemeasurable).trans
            ((Finset.sum_le_card_nsmul _ _ _ fun i _ => h3 i).trans_eq ?_)
          rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = _ := by
          rw [← ENNReal.ofReal_natCast d, ← mul_assoc (ENNReal.ofReal (d : ℝ)),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg d), ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
  refine (CompactK2.lqNorm_mono_ae hq0.le
    (.of_forall fun x => ofReal_resLip_sq_le hR (D x) (f x) z)).trans ?_
  rw [hn]
  gcongr
  calc _ ≤ B + (ENNReal.ofReal (d ^ 2 * N) * B + ENNReal.ofReal (d ^ 4 * N) * B) := by
        refine (ENNReal.lintegral_Lp_add_le m1.aemeasurable (m2.add m3).aemeasurable hq).trans
          (add_le_add ((hn _ _).trans_le h1) ?_)
        exact (ENNReal.lintegral_Lp_add_le m2.aemeasurable m3.aemeasurable hq).trans
          (add_le_add ((hn _ _).trans_le s1) ((hn _ _).trans_le s2))
    _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
        ring

/-- The square of the constant in the Sobolev bound. -/
noncomputable def sobConst (d : ℕ) : ℝ := ((2 : ℝ) ^ d * Fintype.card (DerivIndex d)) ^ 2

theorem sobConst_nonneg (d : ℕ) : 0 ≤ sobConst d := sq_nonneg _

theorem ofReal_sobConst (d : ℕ) :
    ENNReal.ofReal (sobConst d) = ((2 : ℝ≥0∞) ^ d * Fintype.card (DerivIndex d)) ^ 2 := by
  rw [sobConst, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]

/-- The data of `listCut` are admissible in almost every sample. -/
theorem Setting.isAdmissible {𝔟 : CompactBase} {β e η Δ : ℝ} {m₀ N₁ : ℕ} {c E : ℝ} {s : WalkConst}
    {a C₀ δ₁ M : ℝ} {cw : ℝ → ℝ → ℕ → ℝ → ℝ} {S : Type} [MeasurableSpace S] [StandardBorelSpace S]
    {V : CellEnv d S} {K : ℝ} {F : Level d n S} {m : Sample d S → Contact d n → ℝ} {κ₀ T₀ : ℝ}
    {G : ℕ → Level d n S} {b : BlockVec d} {u₁ u₂ : Sample d S → Contact d n → ℝ} {x₀ : Vec d}
    {θ : Vec d → ℝ} {E₀ : ℝ → ℝ → ℝ}
    (hs : Setting 𝔟 β e η Δ m₀ N₁ c E s a C₀ δ₁ M cw V K F m κ₀ T₀ G b u₁ u₂ x₀ θ)
    (hE₀ : IsThreshold d 𝔟 E₀) (hβ : IsShape β e) (hc : 1 ≤ c) (hE : E₀ e c ≤ E)
    {ρ χ : Vec d → ℝ} (hρ : IsBump ρ) (hχ : IsBump χ) :
    (∀ i ≤ N₁, ((G i).L β e E K).PosDef) ∧
      ∀ᵐ x ∂V.law, (listCut F β e E K N₁ G ρ χ θ b u₁ u₂ x).IsAdmissible := by
  have hpos : ∀ i ≤ N₁, ((G i).L β e E K).PosDef := fun i hi => by
    have hZ := hs.list.level i hi
    have h1 := (hE₀.one_level β e c E hβ hc hE n S V K hs.one_le_n hs.one_lt_K hs.mass.cellEnv
      (G i) hZ).1
    exact (Level.posDef_A hZ).smul
      (lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hZ.one_le]) _) h1)
  refine ⟨hpos, ?_⟩
  filter_upwards [hs.minimizer.isCurrentField] with x hx
  exact ⟨hρ, hχ, hs.cutoff.contDiff, hs.cutoff.hasCompactSupport, hx,
    fun i => hpos i (Nat.lt_succ_iff.1 i.2),
    fun i _ => (hs.list.level i i.2.le).isMeanMatrix.skew⟩

/-- Item 7 of C22: the Lipschitz constant of the residual voltage. -/
theorem residual_small (hRV : ResidualVoltage.Stmt) (hDC : DifferenceCost.Stmt)
    (hPM : PotentialMoments.Stmt) (hFR : FieldRegularity.Stmt) (hFB : FieldBounds.Stmt)
    (hdec : LevelDecay.Stmt) (hcomp : MeanComparison.Stmt) (d : ℕ) (𝔟 : CompactBase)
    (E₀ : ℝ → ℝ → ℝ) (β e η g Δ : ℝ) (m₀ : ℕ) (hd : 3 ≤ d) (hκ : 2000 ≤ 𝔟.compare)
    (hE₀ : IsThreshold d 𝔟 E₀) (hβ : IsShape β e) (hm₀ : 2 ≤ m₀) (hη : 0 < η) (hη1 : η < 1)
    (h1 : 6 * Δ < (2 * β - 1) * η) (h3 : β * η ≤ β - 1 / 2) (h5 : 3 * Δ - β * η ≤ 0)
    (h2 : 1 / 2 ≤ β - 3 * Δ) (h4 : η < 2 * g) (hCB : CompactBound d 𝔟 E₀ β e m₀)
    (hG : HasGain d 𝔟 E₀ β e m₀ η g) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N₁ : ℕ, N₀ ≤ N₁ → ∀ c E : ℝ, 1 ≤ c → E₀ e c ≤ E →
    ∀ (s : WalkConst) (a C₀ δ₁ M : ℝ) (cw : ℝ → ℝ → ℕ → ℝ → ℝ), 0 < a → 0 < δ₁ →
    ∀ ρ χ : Vec d → ℝ, IsBump ρ → IsBump χ → ∀ δ : ℝ, 0 < δ → ∃ p C : ℝ, 1 < p ∧ 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ)
      (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ T₀ : ℝ) (G : ℕ → Level d n S)
      (b : BlockVec d) (u₁ u₂ : Sample d S → Contact d n → ℝ) (x₀ : Vec d) (θ : Vec d → ℝ),
      Setting 𝔟 β e η Δ m₀ N₁ c E s a C₀ δ₁ M cw V K F m κ₀ T₀ G b u₁ u₂ x₀ θ →
      ∀ z : Fin d → ℤ, ∃ L : Sample d S → ℝ,
        (∀ᵐ x ∂V.law, 0 ≤ L x ∧
          HasLipBound ((listCut F β e E K N₁ G ρ χ θ b u₁ u₂ x).residualMean z) (L x)) ∧
        IsSmall V K F.U C δ p fun x => ENNReal.ofReal (L x ^ 2) := by
  obtain ⟨cR, hcR, hRV⟩ := hRV d (by omega)
  obtain ⟨N₀, hN₀, hdiff⟩ := last_diff hDC hPM hFR hdec hcomp d 𝔟 E₀ β e η Δ m₀ hd hκ hE₀ hβ hm₀
    hη hη1 h1 h3 hCB
  refine ⟨N₀, hN₀, fun N₁ hN₁ c E hc hE s a C₀ δ₁ M cw ha hδ₁ ρ χ hρ hχ δ hδ => ?_⟩
  obtain ⟨p₁, C₁, hp₁, hC₁, hdiff⟩ := hdiff N₁ hN₁ c E hc hE s a C₀ δ₁ M cw ha hδ₁ ρ χ hρ hχ δ hδ
  obtain ⟨p₂, C₂, hp₂, hC₂, hmean⟩ := mean_fields hPM hFR hFB hdec hcomp d 𝔟 E₀ β e η g Δ m₀ hd hE₀
    hβ hη hη1 h5 h4 hG N₁ c E hc hE s a C₀ δ₁ M cw ha hδ₁ ρ χ hρ hχ
  obtain ⟨τ, hτ, hcut⟩ := cutoff_facts hdec hcomp d 𝔟 E₀ β e η Δ m₀ hd hE₀ hβ h2 N₁ c E hc hE s a
    C₀ δ₁ M cw
  set N := sobConst d with hN
  have hN0 : 0 ≤ N := sobConst_nonneg d
  set k : ℝ := 1 + 3 * cR ^ 2 * (1 + d ^ 2 * N + d ^ 4 * N) with hk
  have hk1 : 1 ≤ k := le_add_of_nonneg_right (by positivity)
  set p := min p₁ p₂ with hp
  have hp1 : 1 < p := lt_min hp₁ hp₂
  set C := max C₁ C₂ with hC
  have hC0 : 0 ≤ C := le_max_of_le_left hC₁
  refine ⟨p, C + 2 * τ + k, hp1, by positivity, ?_⟩
  intro n S _ _ V K F m κ₀ T₀ G b u₁ u₂ x₀ θ hs z
  obtain ⟨hprob, hK, hU, hR1, hUR, -, hθ1, hgrad, hsm⟩ :=
    hcut n S V K F m κ₀ T₀ G b u₁ u₂ x₀ θ hs
  obtain ⟨d1, -, d2, d3⟩ := hdiff n S V K F m κ₀ T₀ G b u₁ u₂ x₀ θ hs (intVec z)
  obtain ⟨r1, r2, r3⟩ := hmean n S V K F m κ₀ T₀ G b u₁ u₂ x₀ θ hs
    (meanF χ ((G N₁).L β e E K) b u₁ u₂) (by simp)
  obtain ⟨hpos, hadm⟩ := hs.isAdmissible hE₀ hβ hc hE hρ hχ
  have hpot := meanPot_facts (n := n) hFR (by omega : 1 ≤ d) hρ hχ (hpos N₁ le_rfl) b u₁ u₂
  set R := F.radius β e E K * F.U ^ (-(3 * Δ)) with hR
  set f := meanF χ ((G N₁).L β e E K) b u₁ u₂ with hf
  set D : Sample d S → ℝ := fun x => firstPhi χ ((G N₁).L β e E K) b u₁ u₂ x (intVec z) with hDd
  have hR0 : 0 < R := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have hU0 : 0 < F.U := by linarith
  have hB1 : 1 ≤ 2 * K * F.U := one_le_mul_of_one_le_of_one_le (by linarith) hU
  have hΘ0 : 0 ≤ (2 * K) ^ τ := by positivity
  have hLm : Measurable fun x => resLip cR ((2 * K) ^ τ) R (D x) (f x) z := by
    unfold resLip cellLip
    have m1 := (measurable_cellSup r1 r2 z).ennreal_toReal
    have m2 := Finset.measurable_fun_sum Finset.univ fun (i : Fin d) _ =>
      (measurable_cellSup (fun x => contDiff_partial (r1 x) i)
        (fun y => measurable_partial r1 r2 y i) z).ennreal_toReal
    exact ((((continuous_abs.measurable.comp d1).div_const _).add
      ((m1.const_mul _).div_const _)).add (m2.const_mul _)).const_mul _
  refine ⟨fun x => resLip cR ((2 * K) ^ τ) R (D x) (f x) z, ?_,
    (hLm.pow_const 2).ennreal_ofReal, ?_, ?_⟩
  · filter_upwards [hadm] with x hx
    refine ⟨resLip_nonneg hcR hΘ0 hR0 _ _ _, ?_⟩
    obtain ⟨p1, p2⟩ := hpot x
    have h6 := (hRV n N₁ _ hx R ((2 * K) ^ τ) z hR0 hΘ0 hsm).2 (d * (cellSup (f x) z).toReal)
      (cellLip (f x) z) (fun y hy => ?_) (fun y hy y' hy' => ?_) (cellLip_nonneg _ _)
    · exact h6
    · change √(vecNormSq (vecGrad (kernelMean χ ((G N₁).L β e E K)
        (potential b.1 (u₁ x + u₂ x))) (intVec z + y))) ≤ _
      rw [p2]
      exact sqrt_vecNormSq_le ENNReal.toReal_nonneg fun i => (norm_le_pi_norm _ i).trans
        (norm_le_cellSup (r1 x) z (add_mem_cellAt z hy))
    · change eucDist (vecGrad (kernelMean χ ((G N₁).L β e E K)
        (potential b.1 (u₁ x + u₂ x))) (intVec z + y)) (vecGrad (kernelMean χ ((G N₁).L β e E K)
        (potential b.1 (u₁ x + u₂ x))) (intVec z + y')) ≤ _
      rw [p2]
      exact eucDist_le_cellLip (r1 x) z hy hy'
  all_goals
    have hinv : ENNReal.ofReal (R ^ 2)⁻¹ * ENNReal.ofReal F.U ≤ 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_one, inv_mul_le_iff₀
        (by positivity), mul_one]
      exact hUR
  · have hB0 : ENNReal.ofReal ((2 * K) ^ C₂) ≤ lossFactor K F.U C δ :=
      (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow hU hδ.le))).trans (lossFactor_mono hK hU0.le (le_max_right _ _))
    have s0 := lqNorm_cellSup_sq_le (V := V) le_rfl r1 r2 (B := ENNReal.ofReal ((2 * K) ^ C₂) *
      ENNReal.ofReal F.U) (fun I y => (r3 I.1 (by have := I.1.2; omega) I.2 y).1.trans (by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        gcongr
        split_ifs <;> linarith)) z
    have s1 := fun i : Fin d => lqNorm_cellSup_sq_le (V := V) le_rfl
      (fun x => contDiff_partial (r1 x) i) (fun y => measurable_partial r1 r2 y i)
      (B := ENNReal.ofReal ((2 * K) ^ C₂)) (fun I y => by
        simp only [fun x => coordDeriv_partial (r1 x) I.2 i y]
        have := (r3 (I.1 + 1) (by have := I.1.2; omega) (Fin.snoc I.2 i) y).1
        rwa [ite_eq_right (Nat.succ_ne_zero _), mul_one] at this) z
    rw [← ofReal_sobConst] at s0
    simp only [← ofReal_sobConst] at s1
    have hmain := lqNorm_resLip_le (V := V) (c := cR) (Θ := (2 * K) ^ τ) (N := N) le_rfl hR0 hN0 d1
      r1 r2 z (B := lossFactor K F.U C δ) (by
        rw [lqNorm_one]
        calc _ ≤ ENNReal.ofReal (R ^ 2 * R ^ 2)⁻¹ *
              (lossFactor K F.U C₁ δ * ENNReal.ofReal (R ^ 2 * R ^ 2)) := by gcongr
          _ = lossFactor K F.U C₁ δ := by
              rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity),
                inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, mul_one]
          _ ≤ _ := lossFactor_mono hK hU0.le (le_max_left _ _))
      (by
        calc _ ≤ ENNReal.ofReal (R ^ 2)⁻¹ * (ENNReal.ofReal N * (ENNReal.ofReal ((2 * K) ^ C₂) *
              ENNReal.ofReal F.U)) := by gcongr
          _ = ENNReal.ofReal N * (ENNReal.ofReal ((2 * K) ^ C₂) *
              (ENNReal.ofReal (R ^ 2)⁻¹ * ENNReal.ofReal F.U)) := by ring
          _ ≤ ENNReal.ofReal N * (lossFactor K F.U C δ * 1) := by gcongr
          _ = _ := by rw [mul_one])
      (fun i => (s1 i).trans (by gcongr))
    rw [lqNorm_one] at hmain
    refine hmain.trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    calc _ ≤ ENNReal.ofReal k * lossFactor K F.U (C + 2 * τ) δ := by
          rw [← lossFactor_mul_rpow hK hU0.le, mul_comm (lossFactor K F.U C δ), ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity)]
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
          have h7 : ((2 * K) ^ τ) ^ 2 = (2 * K) ^ (2 * τ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul h2K0.le]; congr 1; push_cast; ring
          rw [mul_pow, h7, hk]
          have h8 : 0 ≤ (2 * K) ^ (2 * τ) := by positivity
          linarith
      _ ≤ _ := const_mul_lossFactor_le hK hU0.le hk1
  · have hC2 : ENNReal.ofReal ((2 * K * F.U) ^ C₂) ≤ ENNReal.ofReal ((2 * K * F.U) ^ C) :=
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hB1 (le_max_right _ _))
    have hC1 : ENNReal.ofReal ((2 * K * F.U) ^ C₁) ≤ ENNReal.ofReal ((2 * K * F.U) ^ C) :=
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hB1 (le_max_left _ _))
    have hp0 : 0 < p := by linarith
    have hple : ∀ {Y : Sample d S → Vec d}, Measurable Y →
        lqNorm p₂ (fun x => ENNReal.ofReal (vecNormSq (Y x))) V.law ≤
          ENNReal.ofReal ((2 * K * F.U) ^ C₂) →
        lqNorm p (fun x => ENNReal.ofReal (vecNormSq (Y x))) V.law ≤
          ENNReal.ofReal ((2 * K * F.U) ^ C) := fun hY h =>
      ((lqNorm_le_of_le hp0 (min_le_right _ _)
        (measurable_ofReal_vecNormSq.comp hY).aemeasurable).trans h).trans hC2
    have s0 := lqNorm_cellSup_sq_le (V := V) hp1.le r1 r2
      (B := ENNReal.ofReal ((2 * K * F.U) ^ C)) (fun I y =>
        hple (measurable_coordDeriv 1 r1 r2 I.2 y)
          (r3 I.1 (by have := I.1.2; omega) I.2 y).2) z
    have s1 := fun i : Fin d => lqNorm_cellSup_sq_le (V := V) hp1.le
      (fun x => contDiff_partial (r1 x) i) (fun y => measurable_partial r1 r2 y i)
      (B := ENNReal.ofReal ((2 * K * F.U) ^ C)) (fun I y => by
        simp only [fun x => coordDeriv_partial (r1 x) I.2 i y]
        exact hple (measurable_coordDeriv 1 r1 r2 _ y)
          (r3 (I.1 + 1) (by have := I.1.2; omega) (Fin.snoc I.2 i) y).2) z
    rw [← ofReal_sobConst] at s0
    simp only [← ofReal_sobConst] at s1
    have hinv1 : ENNReal.ofReal (R ^ 2)⁻¹ ≤ 1 :=
      ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ (one_le_pow₀ hR1))
    have hinv2 : ENNReal.ofReal (R ^ 2 * R ^ 2)⁻¹ ≤ 1 :=
      ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR1) (one_le_pow₀ hR1)))
    have hmain := lqNorm_resLip_le (V := V) (c := cR) (Θ := (2 * K) ^ τ) (N := N) hp1.le hR0 hN0 d1
      r1 r2 z (B := ENNReal.ofReal ((2 * K * F.U) ^ C))
      ((mul_le_of_le_one_left' hinv2).trans (((lqNorm_le_of_le hp0 (min_le_left _ _)
        (d1.pow_const 2).ennreal_ofReal.aemeasurable).trans d3).trans hC1))
      ((mul_le_of_le_one_left' hinv1).trans s0) s1
    refine hmain.trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hKB : 2 * K ≤ 2 * K * F.U := le_mul_of_one_le_right h2K0.le hU
    have h7 : ((2 * K) ^ τ) ^ 2 ≤ (2 * K * F.U) ^ (2 * τ) := by
      calc ((2 * K) ^ τ) ^ 2 = (2 * K) ^ (2 * τ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul h2K0.le]; congr 1; push_cast; ring
        _ ≤ _ := Real.rpow_le_rpow h2K0.le hKB (by positivity)
    have h8 : k ≤ (2 * K * F.U) ^ k :=
      (HDHC.le_two_mul_rpow hK hk1).trans (Real.rpow_le_rpow h2K0.le hKB (by linarith))
    calc _ = (3 * cR ^ 2 * (1 + d ^ 2 * N + d ^ 4 * N)) * ((2 * K) ^ τ) ^ 2 *
          (2 * K * F.U) ^ C := by ring
      _ ≤ (2 * K * F.U) ^ k * (2 * K * F.U) ^ (2 * τ) * (2 * K * F.U) ^ C := by
          gcongr
          exact (by linarith : _ ≤ k).trans h8
      _ = _ := by
          rw [Real.rpow_add (by linarith : 0 < 2 * K * F.U) (C + 2 * τ) k,
            Real.rpow_add (by linarith : 0 < 2 * K * F.U) C]
          ring

end TrialLoad

end HDHC
