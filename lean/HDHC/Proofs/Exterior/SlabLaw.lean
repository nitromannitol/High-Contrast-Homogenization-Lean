module

public import HDHC.Statements.Exterior.SlabLaw
public import HDHC.Proofs.Compact.MomentAmplification.Independence

/-!
# The slabs are independent

Target `SlabLaw.Stmt`.
-/

public section

open MeasureTheory Matrix ProbabilityTheory

namespace HDHC.X10

variable {n : ℕ} {S : Type} [MeasurableSpace S] {D : ThinData n S}

/-- `|e · x| ≤ 2 |x|_∞` in dimension four, for a unit vector. -/
theorem abs_vecDot_le {e x : Vec 4} {r : ℝ} (he : vecDot e e = 1) (hx : ∀ i, |x i| ≤ r) :
    |vecDot e x| ≤ 2 * r := by
  have hr : 0 ≤ r := (abs_nonneg _).trans (hx 0)
  have h1 := vecDot_sq_le e x
  have h2 : vecNormSq x ≤ 4 * r ^ 2 := by
    rw [vecNormSq, vecDot]
    calc ∑ i, x i * x i ≤ ∑ _i : Fin 4, r ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
      _ = 4 * r ^ 2 := by simp
  have h3 : vecNormSq e = 1 := he
  rw [h3, one_mul] at h1
  exact abs_le_of_sq_le_sq (by nlinarith) (by positivity)

theorem slab_eq_of_close (hb : 0 < D.spacing) (he : vecDot (D.e 0) (D.e 0) = 1) (C : ThinCut D)
    {z z' : D.CutIndex C.lam C.r₀} (h : latticeSize (z.1 - z'.1) ≤ C.r₀) :
    C.slab z = C.slab z' := by
  wlog hle : D.coord z.1 ≤ D.coord z'.1 generalizing z z'
  · refine (this ?_ (le_of_not_ge hle)).symm
    refine le_trans (Finset.sup_le fun i _ => ?_) h
    have := Finset.le_sup (f := fun i => ((z.1 - z'.1) i).natAbs) (Finset.mem_univ i)
    simp only [Pi.sub_apply] at this ⊢
    change _ ≤ latticeSize _ at this
    unfold latticeSize at *
    simp only [Pi.sub_apply] at *
    omega
  have hd : |D.coord z'.1 - D.coord z.1| ≤ 2 * C.r₀ := by
    have h0 : D.coord z'.1 - D.coord z.1 = vecDot (D.e 0) (intVec z'.1 - intVec z.1) := by
      simp only [ThinData.coord, vecDot, ← Finset.sum_sub_distrib, Pi.sub_apply]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h0]
    refine abs_vecDot_le he fun i => ?_
    have h1 : ((z.1 - z'.1) i).natAbs ≤ C.r₀ :=
      (Finset.le_sup (f := fun i => ((z.1 - z'.1) i).natAbs) (Finset.mem_univ i)).trans h
    have h2 : |(z.1 - z'.1) i| ≤ (C.r₀ : ℤ) := abs_le.2 ⟨by omega, by omega⟩
    have h3 : |(((z.1 - z'.1) i : ℤ) : ℝ)| ≤ (C.r₀ : ℝ) := by exact_mod_cast h2
    rw [Pi.sub_apply, abs_sub_comm]
    simpa [intVec] using h3
  set f := ⌊(D.coord z.1 - C.lam) / D.spacing⌋ with hf
  set f' := ⌊(D.coord z'.1 - C.lam) / D.spacing⌋ with hf'
  have hff : f ≤ f' := Int.floor_le_floor (by gcongr)
  have key : ∀ j : ℤ, f < j → j ≤ f' → (D.planes : ℤ) < |j| := by
    intro j h1 h2
    by_contra hj
    have hj := not_lt.1 hj
    have g1 : D.coord z.1 - C.lam < j * D.spacing := (div_lt_iff₀ hb).1 (Int.floor_lt.1 h1)
    have g2 : j * D.spacing ≤ D.coord z'.1 - C.lam := (le_div_iff₀ hb).1 (Int.le_floor.1 h2)
    have k1 : ¬|D.coord z.1 - C.lam - j * D.spacing| ≤ C.r₀ := fun hc => z.2 ⟨j, hj, hc⟩
    have k2 : ¬|D.coord z'.1 - C.lam - j * D.spacing| ≤ C.r₀ := fun hc => z'.2 ⟨j, hj, hc⟩
    rw [abs_of_neg (by linarith)] at k1
    rw [abs_of_nonneg (by linarith)] at k2
    have := (abs_le.1 hd).2
    linarith
  change Set.projIcc _ _ _ f = Set.projIcc _ _ _ f'
  rcases hff.eq_or_lt with h1 | h1
  · rw [h1]
  · have k1 := key (f + 1) (by omega) (by omega)
    have k2 := key f' h1 le_rfl
    rcases lt_abs.1 k1 with a | a
    · rw [Set.projIcc_of_right_le _ (by omega), Set.projIcc_of_right_le _ (by omega)]
    · rcases lt_abs.1 k2 with b | b
      · exfalso
        have := key (-D.planes) (by omega) (by omega)
        rw [abs_neg, Nat.abs_cast] at this
        omega
      · rw [Set.projIcc_of_le_left _ (by omega), Set.projIcc_of_le_left _ (by omega)]

end HDHC.X10

namespace HDHC

open X10

/-- Proof of `SlabLaw.Stmt`. -/
theorem SlabLaw.proof : SlabLaw.Stmt := by
  intro q _ n S _ _ D hD C hr
  have hL := hD.level.massLevel
  have hU : 0 < D.F.U := by linarith [hL.level.one_le]
  have hV := hL.cellEnv
  have hP := hV.isProbabilityMeasure
  have he : vecDot (D.e 0) (D.e 0) = 1 := by simpa using hD.orthonormal 0 0
  have hs : ∀ z z' : D.CutIndex C.lam C.r₀, latticeSize (z.1 - z'.1) ≤ C.r₀ →
      C.slab z = C.slab z' := fun z z' h =>
    slab_eq_of_close (Real.rpow_pos_of_pos hU _) he C h
  have hm : Measurable C.restrict := Measurable.of_eval fun z => measurable_pi_apply z.1
  have hlaw : IsProbabilityMeasure C.law :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hP
  have hrange : IsRangeDependent (S := fun _ => S) C.near C.law := by
    intro A B hAB
    have h := hV.rangeDependent (Subtype.val '' A) (Subtype.val '' B) (by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact hAB a ha b hb)
    have hA : ∀ A : Set (D.CutIndex C.lam C.r₀),
        Measurable (restrictTo (S := fun _ => S) A) := fun A =>
      Measurable.of_eval fun z => measurable_pi_apply _
    have hg : ∀ A : Set (D.CutIndex C.lam C.r₀), Measurable
        fun (y : ∀ _ : (Subtype.val '' A : Set (Fin 4 → ℤ)), S) (a : A) =>
          y ⟨a.1.1, a.1, a.2, rfl⟩ := fun A => Measurable.of_eval fun z => measurable_pi_apply _
    have h2 := h.comp (hg A) (hg B)
    rw [indepFun_iff_measure_inter_preimage_eq_mul] at h2 ⊢
    intro s t hs ht
    rw [ThinCut.law, Measure.map_apply hm ((hA A hs).inter (hA B ht)),
      Measure.map_apply hm (hA A hs), Measure.map_apply hm (hA B ht)]
    exact h2 s t hs ht
  refine ⟨hs, CompactK2.iIndepFun_restrictTo hrange _ fun i j hij a ha b hb hab => hij ?_, hrange⟩
  have ha : C.slab a = i := ha
  have hb : C.slab b = j := hb
  rw [← ha, ← hb]
  refine hs a b (Finset.sup_le fun k _ => ?_)
  have h5 := abs_lt.1 (hab k)
  simp only [Pi.sub_apply]
  push_cast at h5
  omega
end HDHC
