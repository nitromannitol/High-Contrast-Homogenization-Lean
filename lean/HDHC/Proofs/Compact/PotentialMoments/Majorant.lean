module

public import HDHC.Statements.Compact.FieldBounds
public import HDHC.Proofs.Compact.RandomIntegral
public import HDHC.Proofs.Compact.PotentialMoments.Bounds
public import HDHC.Proofs.Compact.PotentialMoments.Cells

/-!
# The random variable that bounds the two fields near a point, for `PotentialMoments`

Last assertion: all ranges are at most `2P`, so Minkowski's inequality over the polynomially many
cells around `y` is enough. The variable is the sum over these cells of the essential suprema of
`|F|²` and of the suprema of the derivatives of the `J_z`, whose moments are those of `FieldBounds`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

namespace PotentialMoments

/-- Near any point, `F` and the derivatives of `J` of orders `0` and `k` are bounded in every
sample by one variable with a moment of order `p₁ / 2` that is polynomial. -/
theorem exists_majorant (hFB : FieldBounds.Stmt) (hFR : FieldRegularity.Stmt) (d : ℕ)
    (𝔟 : CompactBase) (s : WalkConst) (c a C₀ δ₁ M : ℝ) (cw : ℝ → ℝ → ℕ → ℝ → ℝ) (hd : 3 ≤ d)
    (hc : 1 ≤ c) (ha : 0 < a) (hδ : 0 < δ₁) :
    ∃ p₁ : ℝ, 2 < p₁ ∧ ∀ ρ : Vec d → ℝ, IsBump ρ → ∀ k : ℕ, ∃ B CF : ℝ, 0 ≤ B ∧ 0 ≤ CF ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → ∀ (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ T₀ : ℝ),
      IsMassLevel 𝔟 s K c V F m κ₀ → 1 ≤ T₀ → T₀ ≤ (2 * K * F.U) ^ M →
      HasDecay (F.walkEnv V m κ₀) K F.U T₀ a C₀ δ₁ cw →
      ∀ b u₁ u₂, F.form b = 1 → IsMinimizer V F b u₁ u₂ →
      ∀ (y : Vec d) (P : ℝ), 1 ≤ P → ∃ Mv : Sample d S → ℝ≥0∞,
        lqNorm (p₁ / 2) Mv V.law ≤ ENNReal.ofReal (B * P ^ d * (2 * K * F.U) ^ CF) ∧
        (∀ x, ∀ᵐ z : Vec d, Near (2 * P) y z →
          ENNReal.ofReal (vecNormSq (minGrad b u₁ u₂ x z)) ≤ Mv x) ∧
        ∀ (x : Sample d S) (m' : ℕ), m' = 0 ∨ m' = k → ∀ (l : Fin m' → Fin d) (z : Vec d),
          Near (2 * P) y z →
          ENNReal.ofReal (vecNormSq (coordDeriv 1 l (minFlux F ρ b u₁ u₂ x) z)) ≤ Mv x := by
  obtain ⟨p₁, hp₁, hB⟩ := hFB d 𝔟 s c a C₀ δ₁ M cw hd hc ha hδ
  refine ⟨p₁, hp₁, fun ρ hρ k => ?_⟩
  obtain ⟨CF0, hCF0, hB0⟩ := hB ρ hρ 0 0 0 1 le_rfl one_pos
  obtain ⟨CFk, hCFk, hBk⟩ := hB ρ hρ k 0 0 1 le_rfl one_pos
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  set N : ℕ := (2 * 2 + 1) ^ d with hN
  set c₁ : ℝ := 1 + N * (N * (1 + (d : ℝ) ^ k)) with hc₁
  set CF : ℝ := max CF0 CFk with hCF
  have hc₁0 : 0 ≤ c₁ := by positivity
  refine ⟨9 ^ d * c₁, CF, by positivity, hCF0.trans (le_max_left _ _), ?_⟩
  intro n S _ _ V K hn hK F m κ₀ T₀ hmass hT₀ hTM hdec b u₁ u₂ hb hmin y P hP
  have hU : 1 ≤ F.U := hmass.level.one_le
  have h1KU : (1 : ℝ) ≤ 2 * K * F.U := by
    have h1 : (1 : ℝ) ≤ K * F.U := one_le_mul_of_one_le_of_one_le hK.le hU
    linarith
  have hP0 : 0 ≤ P := zero_le_one.trans hP
  -- the fields
  set Fs : Sample d S → Vec d → Vec d := minGrad b u₁ u₂ with hFs
  set H : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ :=
    fun x => pairCurrent F (u₁ x) (u₂ x) x with hH
  set J : Sample d S → Vec d → Vec d := minFlux F ρ b u₁ u₂ with hJ
  have hJH : ∀ x, J x = fluxField ρ b.2 (H x) := fun _ => rfl
  have hreg := hFR d n ρ hd1 hρ
  have hJs : ∀ x, ContDiff ℝ ∞ (J x) := fun x => (hreg.2 b.2 (H x)).1
  have hFm : Measurable fun q : Sample d S × Vec d => Fs q.1 q.2 :=
    ((hB0 n S V K hn hK F m κ₀ T₀ hmass hT₀ hTM hdec b u₁ u₂ hb hmin).2.1)
  have hHm : ∀ z i, Measurable fun x => H x z i := fun z i =>
    measurable_pairCurrent F hmass.level.measurable_net
      hmin.forward.measurable_volt hmin.adjoint.measurable_volt z i
  -- the random variables of the cells
  set E : (Fin d → ℤ) → Sample d S → ℝ≥0∞ := fun w x =>
    essSup (fun z => ENNReal.ofReal (vecNormSq (Fs x z)))
      (volume.restrict {z | z - intVec w ∈ closedCell d}) with hE
  set Q : (m : ℕ) → (Fin d → ℤ) → Sample d S → ℝ≥0∞ := fun m z x =>
    ∑ l : Fin m → Fin d, ⨆ z', ENNReal.ofReal
      (vecNormSq (coordDeriv 1 l (cellFlux ρ b.2 (H x z) z) z')) with hQ
  set W : (Fin d → ℤ) → Sample d S → ℝ≥0∞ := fun w x =>
    E w x + (N : ℝ≥0∞) * ∑ z ∈ latticeBox 2 w, (Q 0 z x + Q k z x) with hW
  have hsq : Continuous fun v : Vec d => ENNReal.ofReal (vecNormSq v) := by
    refine ENNReal.continuous_ofReal.comp ?_
    unfold vecNormSq vecDot
    fun_prop
  have hEm : ∀ w, Measurable (E w) := fun w =>
    measurable_essSup_section _ (hsq.measurable.comp hFm)
  have hQm : ∀ m z, Measurable (Q m z) := by
    intro m z
    refine Finset.measurable_sum _ fun l _ => ?_
    have hs : ∀ x, ContDiff ℝ ∞ (cellFlux ρ b.2 (H x z) z) := fun x =>
      contDiff_cellFlux hFR hd1 hρ b.2 (H x z) z
    refine measurable_iSup_of_continuous
      (fun x => hsq.comp (contDiff_coordDeriv 1 l (hs x)).continuous) fun z' => ?_
    exact hsq.measurable.comp (measurable_coordDeriv 1 (f := fun x => cellFlux ρ b.2 (H x z) z) hs
      (fun y => measurable_cellFlux ρ b.2 (fun i => hHm z i) z y) l z')
  have hWm : ∀ w, Measurable (W w) := fun w =>
    (hEm w).add ((Finset.measurable_sum _ fun z _ => (hQm 0 z).add (hQm k z)).const_mul _)
  -- their moments
  have hq : 1 ≤ p₁ / 2 := by linarith
  have hq0 : 0 ≤ p₁ / 2 := zero_le_one.trans hq
  set Bd : ℝ≥0∞ := ENNReal.ofReal ((2 * K * F.U) ^ CF) with hBd
  have hmono : ∀ C' : ℝ, C' ≤ CF → ENNReal.ofReal ((2 * K * F.U) ^ C') ≤ Bd := fun C' h =>
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le h1KU h)
  have hself : ∀ z : Fin d → ℤ, z ∈ latticeBox 0 z := fun z =>
    mem_latticeBox.2 fun i => by simp
  have hEq : ∀ w, lqNorm (p₁ / 2) (E w) V.law ≤ Bd := by
    intro w
    have h := ((hB0 n S V K hn hK F m κ₀ T₀ hmass hT₀ hTM hdec b u₁ u₂ hb hmin).2.2
      Fin.elim0 w w (hself w)).2
    refine (lqNorm_mono hq0 fun x => ?_).trans (h.trans (hmono _ (le_max_left _ _)))
    exact le_add_right (le_add_right le_rfl)
  have hQq : ∀ (m : ℕ) (CFm : ℝ), CFm ≤ CF → (∀ (l : Fin m → Fin d) (z : Fin d → ℤ),
      lqNorm (p₁ / 2) (fun x => ⨆ z', ENNReal.ofReal
        (vecNormSq (coordDeriv 1 l (cellFlux ρ b.2 (H x z) z) z'))) V.law ≤
          ENNReal.ofReal ((2 * K * F.U) ^ CFm)) →
      ∀ z, lqNorm (p₁ / 2) (Q m z) V.law ≤ (d : ℝ≥0∞) ^ m * Bd := by
    intro m' CFm hCFm h z
    have hmeas : ∀ l : Fin m' → Fin d, Measurable fun x => ⨆ z', ENNReal.ofReal
        (vecNormSq (coordDeriv 1 l (cellFlux ρ b.2 (H x z) z) z')) := by
      intro l
      have hs : ∀ x, ContDiff ℝ ∞ (cellFlux ρ b.2 (H x z) z) := fun x =>
        contDiff_cellFlux hFR hd1 hρ b.2 (H x z) z
      refine measurable_iSup_of_continuous
        (fun x => hsq.comp (contDiff_coordDeriv 1 l (hs x)).continuous) fun z' => ?_
      exact hsq.measurable.comp (measurable_coordDeriv 1 (f := fun x => cellFlux ρ b.2 (H x z) z) hs
        (fun y => measurable_cellFlux ρ b.2 (fun i => hHm z i) z y) l z')
    refine (lqNorm_finset_sum_le hq Finset.univ fun l _ => (hmeas l).aemeasurable).trans ?_
    refine (Finset.sum_le_sum fun l _ => (h l z).trans (hmono _ hCFm)).trans_eq ?_
    simp
  have hQ0 : ∀ z, lqNorm (p₁ / 2) (Q 0 z) V.law ≤ Bd := by
    intro z
    refine (hQq 0 CF0 (le_max_left _ _) (fun l z => ?_) z).trans_eq (by simp)
    have h := ((hB0 n S V K hn hK F m κ₀ T₀ hmass hT₀ hTM hdec b u₁ u₂ hb hmin).2.2
      l z z (hself z)).2
    exact (lqNorm_mono hq0 fun x => le_add_left le_rfl).trans h
  have hQk : ∀ z, lqNorm (p₁ / 2) (Q k z) V.law ≤ (d : ℝ≥0∞) ^ k * Bd := by
    refine hQq k CFk (le_max_right _ _) fun l z => ?_
    have h := ((hBk n S V K hn hK F m κ₀ T₀ hmass hT₀ hTM hdec b u₁ u₂ hb hmin).2.2
      l z z (hself z)).2
    exact (lqNorm_mono hq0 fun x => le_add_left le_rfl).trans h
  have hcard : ∀ w : Fin d → ℤ, (latticeBox 2 w).card = N := fun w =>
    card_latticeBox 2 w
  have hWq : ∀ w, lqNorm (p₁ / 2) (W w) V.law ≤
      (1 + (N : ℝ≥0∞) * ((N : ℝ≥0∞) * (1 + (d : ℝ≥0∞) ^ k))) * Bd := by
    intro w
    have hsm : Measurable fun x => ∑ z ∈ latticeBox 2 w, (Q 0 z x + Q k z x) :=
      Finset.measurable_sum _ fun z _ => (hQm 0 z).add (hQm k z)
    refine (lqNorm_add_le hq (hEm w).aemeasurable (hsm.const_mul _).aemeasurable).trans ?_
    rw [add_mul, one_mul]
    refine add_le_add (hEq w) ?_
    rw [lqNorm_const_mul (by linarith) (ENNReal.natCast_ne_top N), mul_assoc]
    refine mul_le_mul' le_rfl ?_
    refine (lqNorm_finset_sum_le hq _ fun z _ => ((hQm 0 z).add (hQm k z)).aemeasurable).trans ?_
    have hz : ∀ z ∈ latticeBox 2 w, lqNorm (p₁ / 2) (fun x => Q 0 z x + Q k z x) V.law ≤
        (1 + (d : ℝ≥0∞) ^ k) * Bd := fun z _ => by
      refine (lqNorm_add_le hq (hQm 0 z).aemeasurable (hQm k z).aemeasurable).trans ?_
      rw [add_mul, one_mul]
      exact add_le_add (hQ0 z) (hQk z)
    refine (Finset.sum_le_sum hz).trans_eq ?_
    rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_assoc]
  -- the box of cells around `y`
  set w₀ : Fin d → ℤ := fun i => round (y i) with hw₀
  set R : ℕ := ⌈2 * P⌉₊ + 1 with hR
  set Mv : Sample d S → ℝ≥0∞ := fun x => ∑ w ∈ latticeBox R w₀, W w x with hMv
  have hbox : ∀ z : Vec d, Near (2 * P) y z →
      (fun i => round (z i)) ∈ latticeBox R w₀ ∧ ∀ i, |z i - round (z i)| ≤ 1 / 2 := by
    intro z hz
    refine ⟨mem_latticeBox.2 fun i => ?_, fun i => abs_sub_round _⟩
    have h1 := abs_sub_round (z i)
    have h2 := abs_sub_round (y i)
    have h3 := hz i
    have h4 := Nat.le_ceil (2 * P)
    have h5 : |(round (z i) : ℝ) - round (y i)| ≤ R := by
      have e : (round (z i) : ℝ) - round (y i) =
          -(z i - round (z i)) + (z i - y i) + (y i - round (y i)) := by ring
      rw [e, hR, Nat.cast_add, Nat.cast_one]
      refine (abs_add_le _ _).trans ?_
      have h6 := abs_add_le (-(z i - round (z i))) (z i - y i)
      rw [abs_neg] at h6
      linarith
    exact_mod_cast h5
  have hWM : ∀ x, ∀ w ∈ latticeBox R w₀, W w x ≤ Mv x := fun x w hw =>
    Finset.single_le_sum (f := fun w => W w x) (fun _ _ => zero_le) hw
  -- the two fields are bounded near `y` by the random variable `Mv`
  have hFM : ∀ x, ∀ᵐ z : Vec d, Near (2 * P) y z →
      ENNReal.ofReal (vecNormSq (Fs x z)) ≤ Mv x := by
    intro x
    have hae : ∀ᵐ z : Vec d, ∀ w : Fin d → ℤ, z - intVec w ∈ closedCell d →
        ENNReal.ofReal (vecNormSq (Fs x z)) ≤ E w x := by
      refine ae_all_iff.2 fun w => ?_
      have hm : MeasurableSet {z : Vec d | z - intVec w ∈ closedCell d} := by
        have e : {z : Vec d | z - intVec w ∈ closedCell d} =
            ⋂ i, {z : Vec d | |z i - (w i : ℝ)| ≤ 1 / 2} := by
          ext z
          simp [closedCell, intVec]
        rw [e]
        exact MeasurableSet.iInter fun i =>
          measurableSet_le ((measurable_pi_apply i).sub_const _).norm measurable_const
      exact (ae_restrict_iff' hm).1
        (ENNReal.ae_le_essSup fun z => ENNReal.ofReal (vecNormSq (Fs x z)))
    filter_upwards [hae] with z hz hn
    obtain ⟨hmem, hcell⟩ := hbox z hn
    refine (hz _ fun i => ?_).trans ((le_add_right le_rfl).trans (hWM x _ hmem))
    simpa [intVec] using hcell i
  have hJM : ∀ (x) (m : ℕ), m = 0 ∨ m = k → ∀ (l : Fin m → Fin d) (z : Vec d),
      Near (2 * P) y z →
      ENNReal.ofReal (vecNormSq (coordDeriv 1 l (J x) z)) ≤ Mv x := by
    intro x m' hm' l z hn
    obtain ⟨hmem, hcell⟩ := hbox z hn
    rw [hJH]
    refine (vecNormSq_coordDeriv_flux_le hFR hd1 hρ b.2 (H x) _ hcell l).trans ?_
    refine le_trans ?_ (hWM x _ hmem)
    rw [hcard]
    refine le_trans ?_ le_add_self
    refine mul_le_mul' le_rfl (Finset.sum_le_sum fun z' _ => ?_)
    have h1 : (⨆ u, ENNReal.ofReal (vecNormSq
        (coordDeriv 1 l (cellFlux ρ b.2 (H x z') z') u))) ≤ Q m' z' x :=
      Finset.single_le_sum (f := fun l => ⨆ u, ENNReal.ofReal (vecNormSq
        (coordDeriv 1 l (cellFlux ρ b.2 (H x z') z') u))) (fun _ _ => zero_le)
        (Finset.mem_univ l)
    rcases hm' with rfl | rfl
    · exact le_add_right h1
    · exact le_add_left h1
  refine ⟨Mv, ?_, hFM, hJM⟩
  have hMq : lqNorm (p₁ / 2) Mv V.law ≤ ((latticeBox R w₀).card : ℝ≥0∞) *
      ((1 + (N : ℝ≥0∞) * ((N : ℝ≥0∞) * (1 + (d : ℝ≥0∞) ^ k))) * Bd) := by
    refine (lqNorm_finset_sum_le hq _ fun w _ => (hWm w).aemeasurable).trans ?_
    refine (Finset.sum_le_sum fun w _ => hWq w).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  refine hMq.trans ?_
  have ec : (1 + (N : ℝ≥0∞) * ((N : ℝ≥0∞) * (1 + (d : ℝ≥0∞) ^ k))) = ENNReal.ofReal c₁ := by
    have h1 : (0 : ℝ) ≤ (d : ℝ) ^ k := by positivity
    rw [hc₁, ENNReal.ofReal_add zero_le_one (by positivity),
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_add zero_le_one h1, ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ENNReal.ofReal_one, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have hcardR : ((latticeBox R w₀).card : ℝ) ≤ (9 * P) ^ d := by
    rw [card_latticeBox, Nat.cast_pow]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ d
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 2 * P by positivity)
    rw [hR]
    push_cast
    linarith
  have hCFpos : 0 ≤ (2 * K * F.U) ^ CF := Real.rpow_nonneg (zero_le_one.trans h1KU) _
  rw [ec, ← ENNReal.ofReal_natCast (latticeBox R w₀).card, hBd,
    ← ENNReal.ofReal_mul hc₁0, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (mul_le_mul_of_nonneg_right hcardR (mul_nonneg hc₁0 hCFpos)).trans_eq ?_
  rw [mul_pow]
  ring

end PotentialMoments

end HDHC
