module

public import HDHC.Proofs.Walk.WalkProjection.Moments
public import HDHC.Proofs.Walk.Closing
public import HDHC.Proofs.Three.UnitTestVariance.Inputs
public import HDHC.Proofs.Three.UnitTestVariance.Records

/-!
# The variance of a flux observation by the pairing with the mark

Helper for node AC18d(2). All estimates of one environment are put together: the square of the
variance is at most `t⁻²` times the second moment of the mark times the sum of the projections of
the observation where the mark is not zero.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace HDHC.H5

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {W : WalkEnv d n S} {s : WalkConst} {K U t : ℝ}

/-- The square of the variance of a flux observation, from the total cost `Q`, the projections `A`
near the data, the eighth moment `N`, the second moment `M2` of the face mass and the sum `Sb` of
the masses of the paths that reach the data and leave the set. -/
theorem sq_variance_le [StandardBorelSpace S] (hE : W.IsEnvironment s K U) (hd : 1 ≤ d)
    (hK : 1 ≤ K) (hU : 1 ≤ U) (ht : 1 ≤ t) (p x₀ : Vec d) (a c : (Fin d → ℤ) → Vec d)
    (Sp : Finset (Fin d → ℤ)) (hac : ∀ z ∉ Sp, a z = 0 ∧ c z = 0)
    {Ξ : Type} [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (P : Contact d n → Procedure Ξ fun _ : Fin d → ℤ => S)
    (path : Contact d n → Record Ξ (fun _ : Fin d → ℤ => S) →
      List (List (WalkStep (Fin d → ℤ) (Contact d n))))
    (hRE : RecordsEnvWalk W.transpose t (max s.k 1) 1 ν P fun y w => [(path y w).flatten])
    (G : Sample d S → ℝ) (hGm : Measurable G) (hFL : MemLp (W.observe U p t (.flux a c)) 2 W.law)
    (hG : ∀ x, G x = W.observe U p t (.flux a c) x - ∫ x', W.observe U p t (.flux a c) x' ∂W.law)
    (L : Mat d) (box : Finset (Fin d → ℤ)) (z₀ : Fin d → ℤ) {Q A N M2 Sb Φ Ψ : ℝ}
    (hQ0 : 0 ≤ Q) (hA : 0 ≤ A) (hN : 0 ≤ N) (hM2 : 0 ≤ M2) (hSb : 0 ≤ Sb) (hΦ : 0 ≤ Φ)
    (hΨ : 0 ≤ Ψ)
    (hQ : ∫⁻ x, W.totalCost U t (Observation.flux a c) x ∂W.law ≤ ENNReal.ofReal Q)
    (hmain : ∑ z ∈ box, ∑ b : FacePlace d n, ∫⁻ q, ENNReal.ofReal (W.mass q.2 (z, b) *
      ((ν.prod W.law)[fun q => G q.2 |
        MeasurableSpace.comap (P (z, b)).recordMap inferInstance]) q ^ 2) ∂ν.prod W.law ≤
      ENNReal.ofReal A)
    (hG8 : ∫⁻ x, ‖G x‖ₑ ^ 8 ∂W.law ≤ ENNReal.ofReal N ^ 4)
    (hface : ∀ z : Fin d → ℤ,
      ∫⁻ x, ENNReal.ofReal (faceSum z (W.mass x)) ^ 2 ∂W.law ≤ ENNReal.ofReal M2)
    (hexit : ∑' z : Fin d → ℤ, ENNReal.ofReal ((1 + (latticeSize (z - z₀) : ℝ)) ^ 2) *
      cellBad W.transpose t Sp L z ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal Sb)
    (hall : ∀ y : Contact d n,
      vecDot p (y.point - x₀) ^ 2 ≤ Ψ * (1 + (latticeSize (y.1 - z₀) : ℝ)) ^ 2)
    (hin : ∀ (y : Contact d n) (w : List (WalkStep (Fin d → ℤ) (Contact d n))),
      Reaches Sp y w → ¬Leaves L y w → vecDot p (y.point - x₀) ^ 2 ≤ Φ ∧ y.1 ∈ box) :
    (∫ x, G x ^ 2 ∂W.law) ^ 2 ≤
      (t⁻¹) ^ 2 * ((2 * t * Q) * (Φ * A + Ψ * (M2 ^ (1 / 4 : ℝ) * N) * Sb)) := by
  have hprob := hE.isProbabilityMeasure
  have ht0 : 0 < t := by linarith
  have hU0 : 0 ≤ U := by linarith
  have hE' := (EnvironmentTranspose.proof d n s S W K U hE).1
  obtain ⟨mz, hPm, hpm, hmzm, hlaw, hmzeq, hsecond⟩ := exists_marks hE ht0 hd a c hRE
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hpm hlaw hmzeq hsecond
  have hGL : MemLp G 2 W.law := by
    rw [funext hG]
    exact hFL.sub (memLp_const _)
  have hGi1 : Integrable G W.law := hGL.integrable one_le_two
  have hGi4 : Integrable (fun x => G x ^ 4) W.law :=
    integrable_pow_four_of_lintegral W.law G hGm (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hG8
  obtain ⟨Vr, hVr⟩ : ∃ x : ℝ, x = ∫ x, G x ^ 2 ∂W.law := ⟨_, rfl⟩
  have hVr0 : 0 ≤ Vr := hVr ▸ integral_nonneg fun x => sq_nonneg _
  rw [← hVr]
  obtain ⟨f, hf⟩ : ∃ f : Contact d n → ℝ, f = fun y => vecDot p (y.point - x₀) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ f : Contact d n → Ξ × Sample d S → ℝ, f = fun y =>
      (ν.prod W.law)[fun q => G q.2 |
        MeasurableSpace.comap (P y).recordMap inferInstance] := ⟨_, rfl⟩
  have hcomap : ∀ y, MeasurableSpace.comap (P y).recordMap inferInstance ≤
      (Prod.instMeasurableSpace : MeasurableSpace (Ξ × Sample d S)) := fun y => (hPm y).comap_le
  have hCm : ∀ y, Measurable (C y) := fun y => by
    rw [hC]
    exact (stronglyMeasurable_condExp.mono (hcomap y)).measurable
  obtain ⟨Z, hZ⟩ : ∃ f : Contact d n → Ξ × Sample d S → ℝ, f = fun y q =>
      W.fluxMark U t a c q.2 y (path y ((P y).recordMap q)).flatten := ⟨_, rfl⟩
  have hZeq : ∀ y q, Z y q =
      W.fluxMark U t a c q.2 y (path y ((P y).recordMap q)).flatten := fun y q => by rw [hZ]
  have hZm : ∀ y, Measurable (Z y) := fun y => by
    rw [hZ]
    exact W8.measurable_of_countable_cases (fun q => (path y ((P y).recordMap q)).flatten)
      (fun l => hPm y (hpm y l)) (fun l q => W.fluxMark U t a c q.2 y l)
      (fun l => (W8.measurable_fluxMark hE t a c y l).comp measurable_snd)
  have hsnd : ∀ {p : Sample d S → Prop}, (∀ᵐ x ∂W.law, p x) → ∀ᵐ q ∂ν.prod W.law, p q.2 :=
    fun h => (measurePreserving_snd (μ := ν) (ν := W.law)).quasiMeasurePreserving.ae h
  have hmm : ∀ y, Measurable fun x => W.mass x y := (W8.isMeasurableEnv hE).mass
  have hm0 : ∀ᵐ x ∂W.law, ∀ y, 0 ≤ W.mass x y :=
    (W8.ae_goodSample hE).mono fun x hx y => hx.mass_nonneg y
  have hmass0 : ∀ y, ∀ᵐ q ∂ν.prod W.law, 0 ≤ W.mass q.2 y := fun y =>
    hsnd (hm0.mono fun x hx => hx y)
  have hmassm : ∀ y, Measurable fun q : Ξ × Sample d S => W.mass q.2 y := fun y =>
    (hmm y).comp measurable_snd
  -- the pairing
  have hpair : Vr = t⁻¹ * ∑' y, ∫ q, mz y ((P y).recordMap q) * (f y * C y q) ∂ν.prod W.law := by
    rw [hVr, hf, hC]
    exact variance_pairing hE hd hK hU ht p x₀ a c Sp hac ν P (fun y w => (path y w).flatten) mz
      hPm hpm hmzm hlaw hmzeq G hGm hFL hG
  have hCS := sq_enorm_pairing_le (μ := ν.prod W.law) t Vr ht0.le
    (fun y q => mz y ((P y).recordMap q)) (fun y q => W.mass q.2 y) Z (fun y q => f y * C y q)
    (fun y => (hmassm y).aemeasurable) (fun y => (hZm y).aemeasurable)
    (fun y => ((hCm y).const_mul _).aemeasurable) hmass0
    (fun y => by simpa only [hZ] using hmzeq y) hpair
  -- the second moment of the mark
  have hsumA : ∑' y, ∫⁻ q, ENNReal.ofReal (W.mass q.2 y * Z y q ^ 2) ∂ν.prod W.law ≤
      ENNReal.ofReal (2 * t * Q) := by
    refine sum_mark_le hE hd hU0 ht hac Z Prod.snd (fun y => ?_) hQ
    simpa only [hZ] using hsecond y
  -- the mass of the bad paths
  obtain ⟨wm, hwm, hwme⟩ := exists_mass_weight hE hd ht0 ν P _ hPm hRE
  obtain ⟨bad, hbad⟩ : ∃ A : Contact d n → Set (Ξ × Sample d S), A = fun y =>
      (fun q => (path y ((P y).recordMap q)).flatten) ⁻¹' badPaths Sp L y := ⟨_, rfl⟩
  have hbadm : ∀ y, MeasurableSet (bad y) := fun y => by
    have h1 : bad y = ⋃ l ∈ badPaths Sp L y,
        (fun q => (path y ((P y).recordMap q)).flatten) ⁻¹' {l} := by
      ext q
      simp [hbad]
    rw [h1]
    exact MeasurableSet.biUnion (Set.to_countable _) fun l _ => hPm y (hpm y l)
  have hbadmass : ∀ y, ∫⁻ q, (bad y).indicator (fun q => ENNReal.ofReal (W.mass q.2 y)) q
      ∂ν.prod W.law = badMass W.transpose t Sp L y := fun y => by
    have h := hbadm y
    rw [hbad] at h ⊢
    exact lintegral_mass_event hE hd ht0 ν P path hPm hRE Sp L y h
  have hcell : ∀ z : Fin d → ℤ, (∑ b : FacePlace d n, ∫⁻ q, (bad (z, b)).indicator
        (fun q => ENNReal.ofReal (W.mass q.2 (z, b) * C (z, b) q ^ 2)) q ∂ν.prod W.law) ≤
      cellBad W.transpose t Sp L z ^ (1 / 2 : ℝ) * ENNReal.ofReal (M2 ^ (1 / 4 : ℝ) * N) := by
    intro z
    have h := sum_cell_event_le ν W.law W.mass hmm hm0 z
      (fun b => MeasurableSpace.comap (P (z, b)).recordMap inferInstance) (fun b => hcomap _)
      (fun b => wm (z, b)) (fun b => hwm _) (fun b => hwme _) G hGm hGi1 hGi4
      (fun b => bad (z, b)) (fun b => hbadm _)
      (Finset.sum_congr rfl fun b _ => hbadmass (z, b)).le (hface z) hG8
    rw [hC]
    refine h.trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg hM2 (by norm_num),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hM2 _)]
    rfl
  -- the second factor
  have hsplit : ∀ y, ∀ᵐ q ∂ν.prod W.law, Z y q ≠ 0 →
      q ∈ bad y ∨ (f y ^ 2 ≤ Φ ∧ y.1 ∈ box) := by
    intro y
    have h1 := ae_pathWeight_ne_zero (t := t) hE' ν y
      (fun q => (path y ((P y).recordMap q)).flatten) (fun l => hPm y (hpm y l)) (hlaw y)
    change ∀ᵐ q ∂ν.prod W.law,
      (W.transpose.walk t q.2).pathWeight y (path y ((P y).recordMap q)).flatten ≠ 0 at h1
    filter_upwards [h1, hsnd (W8.ae_fluxSample hE hd hU0 ht hac)] with q h2 h3 h4
    rw [hZeq] at h4
    have hreach : Reaches Sp y (path y ((P y).recordMap q)).flatten := h3.near y _ h2 h4
    by_cases hleave : Leaves L y (path y ((P y).recordMap q)).flatten
    · refine Or.inl ?_
      rw [hbad]
      exact ⟨hreach, hleave⟩
    · refine Or.inr ?_
      rw [hf]
      exact hin y _ hreach hleave
  have hX0 : 0 ≤ M2 ^ (1 / 4 : ℝ) * N := mul_nonneg (Real.rpow_nonneg hM2 _) hN
  have hsumB : ∑' y, ∫⁻ q, (if Z y q = 0 then 0 else
        ENNReal.ofReal (W.mass q.2 y * (f y * C y q) ^ 2)) ∂ν.prod W.law ≤
      ENNReal.ofReal (Φ * A + Ψ * (M2 ^ (1 / 4 : ℝ) * N) * Sb) := by
    refine sum_second_le Z C (fun y q => W.mass q.2 y) f hCm hmassm hmass0 bad box z₀ hΦ hΨ hA
      hX0 hSb hsplit (fun y => by rw [hf]; exact hall y) (by rw [hC]; exact hmain)
      (fun z => cellBad W.transpose t Sp L z ^ (1 / 2 : ℝ)) hcell hexit
  -- the conclusion
  have hY : 0 ≤ Φ * A + Ψ * (M2 ^ (1 / 4 : ℝ) * N) * Sb :=
    add_nonneg (mul_nonneg hΦ hA) (mul_nonneg (mul_nonneg hΨ hX0) hSb)
  have hA0 : 0 ≤ 2 * t * Q := mul_nonneg (by linarith) hQ0
  have ht' : 0 ≤ t⁻¹ := inv_nonneg.2 ht0.le
  have h1 : ‖Vr‖ₑ ^ 2 ≤ ENNReal.ofReal t⁻¹ ^ 2 * (ENNReal.ofReal (2 * t * Q) *
      ENNReal.ofReal (Φ * A + Ψ * (M2 ^ (1 / 4 : ℝ) * N) * Sb)) :=
    hCS.trans (mul_le_mul_right (mul_le_mul' hsumA hsumB) _)
  rw [Real.enorm_of_nonneg hVr0, ← ENNReal.ofReal_pow hVr0, ← ENNReal.ofReal_pow ht',
    ← ENNReal.ofReal_mul hA0, ← ENNReal.ofReal_mul (pow_nonneg ht' 2)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pow_nonneg ht' 2) (mul_nonneg hA0 hY))).1 h1

end HDHC.H5
