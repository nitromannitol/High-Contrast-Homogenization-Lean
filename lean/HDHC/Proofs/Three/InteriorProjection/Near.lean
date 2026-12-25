module

public import HDHC.Proofs.Three.InteriorProjection.Sums

/-!
# The near starts

Helpers for `InteriorProjection.Stmt`: the starts of the near cells with paths that stay close are
compared with the procedures of their cells (`WalkRecordStart`), which are then replaced by
procedures on the independent interiors (`SeparatedInteriors`), to which `AdaptiveProjection`
applies. The load of an interior is controlled by the hitting bound.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace HDHC.H7

open W8

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst}
  {K U t : ℝ}

theorem measurable_hitMass (hE : E.IsEnvironment s K U) (t : ℝ) (D : Set (Fin d → ℤ)) :
    Measurable fun x => E.hitMass t D x :=
  Measurable.tsum fun y => (hE.measurable_mass y).ennreal_ofReal.mul (measurable_prob hE t y _)

theorem sum_near_le [StandardBorelSpace S] {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ}
    [IsProbabilityMeasure ν] {P : Contact d n → Procedure Ξ fun _ : Fin d → ℤ => S}
    {path : Contact d n → Record Ξ (fun _ : Fin d → ℤ => S) → List (WPath d n)}
    (hR : Records E s t ν P path) (hd : 1 ≤ d) (hE : E.IsEnvironment s K U)
    (hadm : ∀ᵐ x ∂E.law, (E.walk t x).IsAdmissible)
    (hm : ∀ᵐ x ∂E.law, ∀ y, contactArea d n ≤ E.mass x y)
    {l : ℕ} (hl : 2 ≤ l) (ph : Fin d → ℤ) {N Dc : Finset (Fin d → ℤ)} (hN : N ⊆ Dc)
    {g : (∀ j : Fin d → ℤ, gridInterior l ph j → S) → ℝ} (hg : Measurable g)
    (hg2 : MemLp (fun x => g (gridData l ph x)) 2 E.law)
    (hg4 : Integrable (fun x => g (gridData l ph x) ^ 4) E.law)
    (hg0 : ∫ x, g (gridData l ph x) ∂E.law = 0)
    {Rl R' : ℝ≥0} (hRl : 0 < Rl) (hR' : 0 < R') (k1 k2 : ℕ) {Mh Mm : ℝ≥0∞} (hMh : Mh ≠ ∞)
    (hhit : ∀ j : Fin d → ℤ, lqNorm (2 * k1 + 2 : ℕ) (fun x => E.hitMass t
      (latticeNbhd (s.k + 2) (Set.Icc (fun i => l * j i + ph i)
        fun i => l * j i + ph i + l - 1)) x) E.law ≤ Mh)
    (hmass : ∀ z, lqNorm (2 * k2 + 2 : ℕ)
      (fun x => ENNReal.ofReal (faceSum z (E.mass x))) E.law ≤ Mm) :
    let A := nearBoxes l ph (Dc.biUnion fun w => latticeBox (max s.k 1) w)
    let G := fun x => g (gridData l ph x)
    ∑ y ∈ N ×ˢ (Finset.univ : Finset (FacePlace d n)),
        ∫⁻ p, ENNReal.ofReal (E.mass p.2 y) *
          ((stays Dc y).indicator 1 (recPath P path y p) *
            ENNReal.ofReal (recProj ν E.law P G y p ^ 2)) ∂ν.prod E.law ≤
      R' * (ENNReal.ofReal (8 * ((1 + Nat.clog 2 A.card : ℕ) + 1) ^ 2) *
          (Rl * ∫⁻ x, ENNReal.ofReal (G x ^ 2) ∂E.law +
            A.card * (((Rl : ℝ≥0∞)⁻¹) ^ k1 *
              ((∫⁻ x, ENNReal.ofReal (G x ^ 4) ∂E.law) ^ (1 / 2 : ℝ) * Mh ^ (k1 + 1))))) +
        N.card * (((R' : ℝ≥0∞)⁻¹) ^ k2 *
          ((∫⁻ x, ENNReal.ofReal (G x ^ 4) ∂E.law) ^ (1 / 2 : ℝ) * Mm ^ (k2 + 1))) := by
  classical
  intro A G
  have := hE.isProbabilityMeasure
  set r0 : ℕ := max s.k 1 with hr0
  have hGi : Integrable G E.law := hg2.integrable one_le_two
  have hrec := fun z : N => exists_start_records (s := s) hd hE t z.1 Dc
  choose Ξs mΞs sΞs νs pνs Ps start paths hS using hrec
  have hstop : ∀ z : N, (Ps z).StopsAE (νs z) E.law := fun z =>
    stopsAE_of_ae _ (hadm.mono fun x hx => ((hS z).queried x hx).mono fun _ h => h.1)
  have hPm : ∀ z : N, Measurable (Ps z).recordMap := fun z =>
    (RecordLocality.proof (Fin d → ℤ) (Ξs z) (fun _ => S) (Ps z)).1
  set Ig : (z : N) → Ξs z × Sample d S → ℝ := fun z =>
    ((νs z).prod E.law)[fun q => G q.2 |
      MeasurableSpace.comap (Ps z).recordMap inferInstance] with hIg
  -- cell by cell
  set Tm : ℝ≥0∞ := ((R' : ℝ≥0∞)⁻¹) ^ k2 *
    ((∫⁻ x, ENNReal.ofReal (G x ^ 4) ∂E.law) ^ (1 / 2 : ℝ) * Mm ^ (k2 + 1)) with hTm
  have h1 : ∀ z : N, ∑ a : FacePlace d n, ∫⁻ p, ENNReal.ofReal (E.mass p.2 (z.1, a)) *
        ((stays Dc (z.1, a)).indicator 1 (recPath P path (z.1, a) p) *
          ENNReal.ofReal (recProj ν E.law P G (z.1, a) p ^ 2)) ∂ν.prod E.law ≤
      R' * (∫⁻ p, ENNReal.ofReal (Ig z p ^ 2) ∂(νs z).prod E.law) + Tm := by
    intro z
    have h2 := sum_start_le hE t z.1 Dc (hS z) hR.walk hadm hGi
    refine h2.trans ?_
    exact lintegral_faceSum_condExp_le hE z.1 (Ps z) (hPm z) hGi hg4 hR' k2 (hmass z.1)
  -- the sum of the projections on the records of the cells
  set Qs : Finset (Fin d → ℤ) := Dc.biUnion fun w => latticeBox r0 w with hQs
  have hQs' : ∀ z : N, ∀ᵐ x ∂E.law, ∀ᵐ ξ ∂νs z,
      ((Ps z).record ξ x).queried ⊆ (Qs : Set (Fin d → ℤ)) := by
    intro z
    filter_upwards [hadm] with x hx
    filter_upwards [(hS z).queried x hx] with ξ hξ
    obtain ⟨-, y, -, -, hq⟩ := hξ
    rw [hq]
    refine Set.union_subset (fun i hi => ?_) (Set.iUnion₂_subset fun y hy i hi => ?_)
    · exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨z.1, hN z.2, hi⟩)
    · exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨y.1, hy.2, hi⟩)
  set B : (Fin d → ℤ) → Set (Fin d → ℤ) := fun j =>
    latticeNbhd (s.k + 2) (Set.Icc (fun i => l * j i + ph i)
      fun i => l * j i + ph i + l - 1) with hB
  set h : (Fin d → ℤ) → Sample d S → ℝ := fun j x => (E.hitMass t (B j) x).toReal with hh
  have hhm : ∀ j, Measurable (h j) := fun j => (measurable_hitMass hE t (B j)).ennreal_toReal
  have hhM : ∀ j, eLpNorm (h j) (2 * k1 + 2 : ℕ) E.law ≤ Mh := by
    intro j
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by
        exact_mod_cast (show 2 * k1 + 2 ≠ 0 by omega)) (ENNReal.natCast_ne_top _)
      (hhm j).aestronglyMeasurable, ENNReal.toReal_natCast]
    refine le_trans (ENNReal.rpow_le_rpow (lintegral_mono fun x =>
      ENNReal.rpow_le_rpow ?_ (by positivity)) (by positivity)) (hhit j)
    rw [hh, Real.enorm_eq_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  have hfin : ∀ j, ∀ᵐ x ∂E.law, E.hitMass t (B j) x ≠ ∞ := by
    intro j
    have hq0 : (0 : ℝ) < (2 * k1 + 2 : ℕ) := by exact_mod_cast (show 0 < 2 * k1 + 2 by omega)
    have h3 : ∫⁻ x, E.hitMass t (B j) x ^ ((2 * k1 + 2 : ℕ) : ℝ) ∂E.law ≠ ∞ := by
      intro h4
      have h5 := (hhit j).trans_lt hMh.lt_top
      unfold lqNorm at h5
      rw [h4, ENNReal.top_rpow_of_pos (one_div_pos.2 hq0)] at h5
      exact lt_irrefl _ h5
    have h6 := ae_lt_top ((measurable_hitMass hE t (B j)).pow_const _) h3
    refine h6.mono fun x hx htop => ?_
    rw [htop, ENNReal.top_rpow_of_pos hq0] at hx
    exact lt_irrefl _ hx
  have hhit' : ∀ j, ∀ᵐ x ∂E.law, ∑ z : N, (νs z {ξ | ∃ i ∈ gridInterior l ph j,
      ∃ i' ∈ ((Ps z).record ξ x).queried, latticeNear d 2 i i'}).toReal ≤ h j x := by
    intro j
    filter_upwards [hadm, hm, hfin j] with x hx hxm hxf
    rw [← ENNReal.toReal_sum fun z _ => measure_ne_top _ _]
    refine ENNReal.toReal_mono hxf ?_
    refine le_trans (Finset.sum_le_sum fun z _ => near_interior_le (hS z) hx l ph j) ?_
    have h7 := sum_near_interior_le (t := t) hd (fun y => hxm y) N (B j)
    rw [← Finset.sum_coe_sort N] at h7
    exact h7
  have h8 := interior_sum (l := l) ph (Q := E.law) hd hl hE.rangeDependent (J := N) Ξs νs Ps hstop
    Qs hQs' g hg hg2 hg0 h Rl hRl k1 (M := Mh) (fun _ _ => ENNReal.toReal_nonneg)
    (fun j => (hhM j).trans_lt hMh.lt_top) hhM hhit'
  -- the conclusion
  rw [Finset.sum_product]
  rw [← Finset.sum_coe_sort N]
  refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_coe]
  exact add_le_add (mul_le_mul' le_rfl h8) le_rfl

end HDHC.H7
