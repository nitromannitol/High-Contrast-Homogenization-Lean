module

public import HDHC.Proofs.Cell.MeshLimit.Dual
public import HDHC.Proofs.Cell.MeshLimit.Lower
public import HDHC.Proofs.Cell.MeshLimit.Upper
public import HDHC.Statements.Cell.MeshLimit

/-!
# Proof of `MeshLimit.Stmt` from Lemma 2.1

The upper bound tests with smooth approximations of the minimizer of `A(Q_L)[b]`, the lower bound
with smooth approximations of its dual pair. No weak limits, no chain between the cells and no
gluing of traces. Hypotheses: `CellPrice.Stmt` and `CellContacts.Stmt`.
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace HDHC

namespace MeshLimit

open MeshDomination

variable {d : ℕ}

theorem tendsto_mesh : Tendsto mesh atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

theorem tendsto_integral_of_eLpNorm_two {μ : Measure (Vec d)} [IsFiniteMeasure μ]
    {f : ℕ → Vec d → ℝ} {g : Vec d → ℝ} (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun n => eLpNorm (fun x => f n x - g x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
  refine tendsto_integral_of_L1' g
    (Eventually.of_forall fun n => (hf n).integrable one_le_two) ?_
  set c := μ Set.univ ^ (1 / (1 : ENNReal).toReal - 1 / (2 : ENNReal).toReal) with hc
  have hc' : c ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  have h1 := ENNReal.Tendsto.mul_const h (Or.inr hc')
  rw [zero_mul] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun n => ?_
  exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two
    ((hf n).aestronglyMeasurable.sub hg.aestronglyMeasurable)

end MeshLimit

open MeshDomination MeshLimit

/-- **Lemma 2.2 for one sample**, from Lemma 2.1 and the contact system of a cell. -/
theorem MeshLimit.proof_of (hP : CellPrice.Stmt) (hc : CellContacts.Stmt) : MeshLimit.Stmt := by
  intro d _ a L hLodd Λ hΛ b
  have hL : 0 < L := hLodd.pos
  have hLr : (0 : ℝ) < L := Nat.cast_pos.2 hL
  rw [← cubeOfCells_centeredBase hLodd]
  set o := centeredBase d L
  set Q := cubeOfCells o L with hQdef
  set F := cubeCells o L with hF
  have hside : 0 < Q.side := hLr
  set V : ℝ := (L : ℝ) ^ d with hVdef
  have hV : 0 < V := pow_pos hLr d
  have hcard : (F.card : ℝ) = V := by rw [hF, card_cubeCells, Nat.cast_pow]
  have hvol : (volume Q.toSet).toReal = V := by
    rw [Q.volume_toSet, ENNReal.toReal_pow, ENNReal.toReal_ofReal hside.le]
    rfl
  set A := responseForm Q.toSet a.field b with hA
  have hbdd : ∀ n, BddBelow (admissiblePrices (Λ n) F b) := by
    intro n
    refine ⟨0, ?_⟩
    rintro r ⟨f, h, H, rfl⟩
    exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun z hz =>
      price_nonneg hP hc a z (hΛ n z) _ _ (H.zeroTotal z hz))
  have hne : ∀ n, (admissiblePrices (Λ n) F b).Nonempty := fun n =>
    ⟨_, _, _, isAdmissiblePair_flat F b, rfl⟩
  have hfin : IsFiniteMeasure (volume.restrict Q.toSet) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact Q.volume_ne_top.lt_top⟩
  have hQnd : Q.toBox.IsNondegenerate := fun i => by
    change Q.center i - (L : ℝ) / 2 < Q.center i + (L : ℝ) / 2
    linarith
  have ha : IsEllipticOn Q.toBox.toSet a.field := by
    refine ⟨fun i j => ?_, ?_⟩
    · have h : Continuous fun A : Mat d => A i j := continuous_id.matrix_elem i j
      exact (h.comp_aestronglyMeasurable a.1.aestronglyMeasurable).restrict
    · obtain ⟨lam, Lam, -, -, h⟩ := a.exists_elliptic Q
      exact ⟨lam, Lam, h⟩
  -- the upper bound
  have hupper : ∀ η > 0, ∀ᶠ n in atTop, cubePrice (Λ n) F b < A + η := by
    intro η hη
    obtain ⟨φ, m, hφ, hm, hφ0, hm0, hmdiv, hlim⟩ := exists_competitor_approx a Q hside b
    rw [hvol, ← hA] at hlim
    obtain ⟨k, hk⟩ := (hlim.eventually (eventually_lt_nhds
      (show V * A < V * A + V * η / 2 by
        linarith [mul_pos hV hη]))).exists
    obtain ⟨C, hC⟩ := exists_upper_bound hP hc a o L b (hφ k) (hm k) (hφ0 k) (hm0 k)
      (hmdiv k) hLr
    have h1 := tendsto_mesh.const_mul C
    rw [mul_zero] at h1
    filter_upwards [h1.eventually (eventually_lt_nhds
      (show (0 : ℝ) < V * η / 2 by have := mul_pos hV hη; linarith))] with n hn
    obtain ⟨f, h, H, hs⟩ := hC n (Λ n) (hΛ n)
    refine (csInf_le (hbdd n) ⟨f, h, H, rfl⟩).trans_lt ?_
    rw [hcard, inv_mul_lt_iff₀ hV]
    nlinarith
  -- the lower bound
  have hlower : ∀ η > 0, ∀ᶠ n in atTop, A - η < cubePrice (Λ n) F b := by
    intro η hη
    obtain ⟨w, α, hα, hdiv, hpair, henergy⟩ := exists_dual_pair a Q hside b
    rw [hvol, ← hA] at hpair henergy
    obtain ⟨wn, m, hwn, hm, hmdiv, hgw, hgm⟩ := exists_compatible_approx Q hside w hα hdiv
    have hwL : ∀ k, MemLp (smoothGrad (wn k)) 2 (volume.restrict Q.toSet) := fun k =>
      (H1Function.ofSmooth hQnd (hwn k)).memLp_grad
    have hmL : ∀ k, MemLp (m k) 2 (volume.restrict Q.toSet) := fun k =>
      memLp_pi_iff.2 fun i => Q.toBox.memLp_of_continuous
        ((continuous_apply i).comp (hm k).continuous)
    -- the linear term
    have hlin : Tendsto (fun k => ∫ y in Q.toSet,
        (vecDot b.1 (m k y) + vecDot b.2 (smoothGrad (wn k) y))) atTop (𝓝 (V * A)) := by
      have hsplit : ∀ (G H : Vec d → Vec d), MemLp G 2 (volume.restrict Q.toSet) →
          MemLp H 2 (volume.restrict Q.toSet) →
          ∫ y in Q.toSet, (vecDot b.1 (G y) + vecDot b.2 (H y)) =
            ∑ i, (b.1 i * ∫ y in Q.toSet, G y i) + ∑ i, (b.2 i * ∫ y in Q.toSet, H y i) := by
        intro G H hG hH
        have i1 : ∀ i, Integrable (fun y => b.1 i * G y i) (volume.restrict Q.toSet) := fun i =>
          ((memLp_pi_iff.1 hG i).integrable one_le_two).const_mul _
        have i2 : ∀ i, Integrable (fun y => b.2 i * H y i) (volume.restrict Q.toSet) := fun i =>
          ((memLp_pi_iff.1 hH i).integrable one_le_two).const_mul _
        have j1 : Integrable (fun y => ∑ i, b.1 i * G y i) (volume.restrict Q.toSet) :=
          integrable_finsetSum _ fun i _ => i1 i
        have j2 : Integrable (fun y => ∑ i, b.2 i * H y i) (volume.restrict Q.toSet) :=
          integrable_finsetSum _ fun i _ => i2 i
        simp only [vecDot]
        rw [integral_add j1 j2, integral_finsetSum _ fun i _ => i1 i,
          integral_finsetSum _ fun i _ => i2 i]
        simp only [integral_const_mul]
      have hlimit : ∑ i, (b.1 i * ∫ y in Q.toSet, α y i) +
          ∑ i, (b.2 i * ∫ y in Q.toSet, w.grad y i) = V * A := by
        rw [← hsplit _ _ hα w.memLp_grad]
        exact hpair
      rw [← hlimit]
      refine Tendsto.congr (fun k => (hsplit _ _ (hmL k) (hwL k)).symm) (Tendsto.add ?_ ?_)
      · exact tendsto_finsetSum _ fun i _ => (tendsto_integral_of_eLpNorm_two
          (fun k => memLp_pi_iff.1 (hmL k) i) (memLp_pi_iff.1 hα i) (hgm i)).const_mul _
      · exact tendsto_finsetSum _ fun i _ => (tendsto_integral_of_eLpNorm_two
          (fun k => memLp_pi_iff.1 (hwL k) i) (w.gradMemL2 i) (hgw i)).const_mul _
    -- the energy
    have hen : Tendsto (fun k => ∫ y in Q.toSet,
        pairEnergy (a.field y) (smoothGrad (wn k) y, m k y)) atTop (𝓝 (V * A)) := by
      rw [← henergy]
      exact tendsto_setIntegral_pairEnergy hQnd ha (memLp_prodMk w.memLp_grad hα)
        (fun k => memLp_prodMk (hwL k) (hmL k)) hgw hgm
    have htot := (hlin.const_mul 2).sub hen
    obtain ⟨k, hk⟩ := (htot.eventually (eventually_gt_nhds
      (show V * A - V * η / 2 < 2 * (V * A) - V * A by
        linarith [mul_pos hV hη]))).exists
    obtain ⟨C, hC⟩ := exists_lower_bound hP hc a o L b (hwn k) (hm k) (hmdiv k) hLr
    have h1 := (tendsto_mesh.sqrt).const_mul C
    rw [Real.sqrt_zero, mul_zero] at h1
    filter_upwards [h1.eventually (eventually_lt_nhds
      (show (0 : ℝ) < V * η / 4 by have := mul_pos hV hη; linarith))] with n hn
    have h2 : A - 3 * η / 4 ≤ cubePrice (Λ n) F b := by
      refine le_csInf (hne n) ?_
      rintro r ⟨f, h, H, rfl⟩
      have h3 := hC n (Λ n) (hΛ n) f h H
      rw [← hQdef, ← hF] at h3
      rw [hcard, le_inv_mul_iff₀ hV]
      nlinarith
    linarith
  rw [Metric.tendsto_nhds]
  intro η hη
  filter_upwards [hupper η hη, hlower η hη] with n h1 h2
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith, by linarith⟩

end HDHC
