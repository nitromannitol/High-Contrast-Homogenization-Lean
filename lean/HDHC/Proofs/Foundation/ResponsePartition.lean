module

public import HDHC.Statements.Foundation.ResponsePartition
public import HDHC.Bridge.Response
public import Homogenization.CoarseGraining.SharpBlockBounds.DiagonalSandwich
public import Homogenization.Sobolev.H1.Algebra.H10Function
public import Homogenization.Sobolev.W1p.ZeroExtensionGraph

/-!
# Proof of `ResponsePartition.Stmt`

The minimizing pairs of the pieces, extended by zero and added up, are a competitor on the large
cube.
-/

public section

open MeasureTheory

namespace HDHC

variable {d : ℕ}

/-- The energy of a square integrable pair is integrable on a cube. -/
theorem ResponsePartition.integrableOn_energy (a : CoeffSpace d) (Q : Cube d) (hQ : 0 < Q.side)
    (b : BlockVec d) {g F : Vec d → Vec d} (hg : MemLp g 2 (volume.restrict Q.toSet))
    (hF : MemLp F 2 (volume.restrict Q.toSet)) :
    IntegrableOn (fun x => pairEnergy (a.field x) (b.1 + g x, b.2 + F x)) Q.toSet :=
  have h := memLp_prodMk (memLp_const_add Q.volume_ne_top hg b.1)
    (memLp_const_add Q.volume_ne_top hF b.2)
  integrableOn_pairBilin a Q hQ h h

/-- `A(Q)[b]` is at most the energy of every competitor. -/
theorem ResponsePartition.responseForm_le (a : CoeffSpace d) (Q : Cube d) (b : BlockVec d)
    (u : H10Function Q.toSet) {F : Vec d → Vec d} (hF : IsSolenoidalZeroNormalTrace Q.toSet F) :
    responseForm Q.toSet a.field b ≤
      volumeAverage Q.toSet (fun x => pairEnergy (a.field x) (b.1 + u.grad x, b.2 + F x)) := by
  refine csInf_le ⟨0, ?_⟩ ⟨u, F, hF, rfl⟩
  rintro m ⟨v, G, -, rfl⟩
  obtain ⟨lam, Lam, -, -, h⟩ := a.exists_elliptic Q
  refine mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg_of_ae ?_)
  filter_upwards [h] with x hx
  rw [Pi.zero_apply, pairEnergy_eq]
  exact Homogenization.blockMatrixOfCoeff_quadratic_nonneg hx _

/-- Zero fluxes through the boundary survive the extension by zero to a larger set. -/
theorem ResponsePartition.isSolenoidal_indicator {U V : Set (Vec d)} (hU : IsOpen U)
    (hUV : U ⊆ V) {F : Vec d → Vec d} (hF : IsSolenoidalZeroNormalTrace U F) :
    IsSolenoidalZeroNormalTrace V (U.indicator F) := by
  refine ⟨((memLp_indicator_iff_restrict hU.measurableSet).2
    (by rw [Measure.restrict_restrict_of_subset hUV]; exact hF.memL2)), fun φ => ?_⟩
  have h : (fun x => vecDot (U.indicator F x) (φ.grad x)) =
      U.indicator fun x => vecDot (F x) (φ.grad x) := by
    funext x
    by_cases hx : x ∈ U
    · simp only [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, vecDot]
  rw [h, setIntegral_indicator hU.measurableSet, Set.inter_eq_self_of_subset_right hUV]
  exact hF.orthogonal (H1Function.ofLib (φ.toLib.restrict hU hUV))

theorem ResponsePartition.isSolenoidal_sum {ι : Type*} {V : Set (Vec d)} (s : Finset ι)
    {F : ι → Vec d → Vec d} (hF : ∀ i, IsSolenoidalZeroNormalTrace V (F i)) :
    IsSolenoidalZeroNormalTrace V (fun x => ∑ i ∈ s, F i x) := by
  refine ⟨memLp_finsetSum s fun i _ => (hF i).memL2, fun φ => ?_⟩
  have hint : ∀ i, Integrable (fun x => vecDot (F i x) (φ.grad x)) (volume.restrict V) := by
    intro i
    exact integrable_finsetSum _ fun k _ =>
      ((hF i).memL2.eval k).integrable_mul (φ.gradMemL2 k)
  have h : ∀ x, vecDot (∑ i ∈ s, F i x) (φ.grad x) = ∑ i ∈ s, vecDot (F i x) (φ.grad x) :=
    fun x => sum_dotProduct s (fun i => F i x) (φ.grad x)
  simp only [h]
  rw [integral_finsetSum s fun i _ => hint i]
  exact Finset.sum_eq_zero fun i _ => (hF i).orthogonal φ

/-- The sum of the zero extensions of `H¹₀` functions of open subsets. -/
theorem ResponsePartition.exists_sum {ι : Type*} {V : Set (Vec d)} (hV : IsOpen V)
    {U : ι → Set (Vec d)} (hU : ∀ i, IsOpen (U i)) (hUV : ∀ i, U i ⊆ V)
    (u : ∀ i, H10Function (U i)) (s : Finset ι) :
    ∃ w : H10Function V, ∀ x, w.grad x = ∑ i ∈ s, (U i).indicator (u i).grad x := by
  classical
  have h : ∃ w : Homogenization.H10Function V,
      ∀ x, w.toH1Function.grad x = ∑ i ∈ s, (U i).indicator (u i).grad x := by
    induction s using Finset.induction with
    | empty => exact ⟨0, fun x => by simp only [Finset.sum_empty]; rfl⟩
    | insert i s hi ih =>
      obtain ⟨w, hw⟩ := ih
      refine ⟨(u i).toLib.extendByZeroToOpenSuperset (hU i).measurableSet hV (hUV i) + w,
        fun x => ?_⟩
      rw [Finset.sum_insert hi, ← hw]
      rfl
  obtain ⟨w, hw⟩ := h
  exact ⟨H10Function.ofLib w, hw⟩

theorem ResponsePartition.proof : ResponsePartition.Stmt := by
  intro d _ a Q hQ ι _ R hR hsub hdisj hcov b
  choose u F hF hmin _ _ using fun i => exists_responseMinimizer a (R i) (hR i) b
  obtain ⟨w, hw⟩ := ResponsePartition.exists_sum Q.isOpen (fun i => (R i).isOpen) hsub u
    Finset.univ
  set G : Vec d → Vec d := fun x => ∑ i, (R i).toSet.indicator (F i) x with hGdef
  have hG : IsSolenoidalZeroNormalTrace Q.toSet G :=
    ResponsePartition.isSolenoidal_sum _ fun i =>
      ResponsePartition.isSolenoidal_indicator (R i).isOpen (hsub i) (hF i)
  refine (ResponsePartition.responseForm_le a Q b w hG).trans (le_of_eq ?_)
  set f : Vec d → ℝ := fun x => pairEnergy (a.field x) (b.1 + w.grad x, b.2 + G x) with hf
  have hfi : IntegrableOn f Q.toSet :=
    ResponsePartition.integrableOn_energy a Q hQ b w.toH1Function.memLp_grad hG.memL2
  -- on each piece the glued pair is the minimizing pair of that piece
  have hpiece : ∀ j, ∫ x in (R j).toSet, f x = ∫ x in (R j).toSet,
      pairEnergy (a.field x) (b.1 + (u j).grad x, b.2 + F j x) := by
    intro j
    refine setIntegral_congr_fun (R j).measurableSet fun x hx => ?_
    have hzero : ∀ (H : ι → Vec d → Vec d), ∑ i, (R i).toSet.indicator (H i) x = H j x := by
      intro H
      rw [Finset.sum_eq_single j]
      · exact Set.indicator_of_mem hx _
      · exact fun i _ hij => Set.indicator_of_notMem
          (fun hi => Set.disjoint_left.1 (hdisj hij) hi hx) _
      · exact fun h => (h (Finset.mem_univ j)).elim
    simp only [hf, hGdef, hw, hzero]
  have hsplit : ∫ x in Q.toSet, f x = ∑ j, ∫ x in (R j).toSet, f x := by
    have hae : (⋃ j, (R j).toSet : Set (Vec d)) =ᵐ[volume] Q.toSet :=
      ae_eq_set.2 ⟨by rw [Set.sdiff_eq_empty.2 (Set.iUnion_subset hsub), measure_empty], hcov⟩
    rw [← setIntegral_congr_set hae]
    exact integral_iUnion_fintype (fun j => (R j).measurableSet) hdisj
      fun j => hfi.mono_set (hsub j)
  have hvol : ∀ C : Cube d, 0 < C.side → (volume C.toSet).toReal = C.side ^ d := by
    intro C hC
    rw [C.volume_toSet, ENNReal.toReal_pow, ENNReal.toReal_ofReal hC.le]
  rw [volumeAverage, hsplit, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hmin j, volumeAverage, hpiece j, hvol Q hQ, hvol (R j) (hR j), div_pow]
  have h1 : (R j).side ^ d ≠ 0 := pow_ne_zero _ (hR j).ne'
  field_simp

/-- A cube lies in `Q` if, in every direction, the offset of the centers plus its half side is
at most the half side of `Q`. -/
theorem ResponsePartition.toSet_subset {Q R : Cube d}
    (h : ∀ i, |R.center i - Q.center i| + R.side / 2 ≤ Q.side / 2) : R.toSet ⊆ Q.toSet := by
  intro x hx i
  have h1 := le_abs_self (R.center i - Q.center i)
  have h2 := neg_abs_le (R.center i - Q.center i)
  have h3 := h i
  obtain ⟨h4, h5⟩ := hx i
  exact ⟨by linarith, by linarith⟩

/-- Two cubes are disjoint if in one direction their centers are at least the two half sides
apart. -/
theorem ResponsePartition.toSet_disjoint {R S : Cube d}
    (h : ∃ i, (R.side + S.side) / 2 ≤ |R.center i - S.center i|) :
    Disjoint R.toSet S.toSet := by
  obtain ⟨i, hi⟩ := h
  refine Set.disjoint_left.2 fun x hR hS => ?_
  obtain ⟨h1, h2⟩ := hR i
  obtain ⟨h3, h4⟩ := hS i
  rcases le_abs.1 hi with h | h <;> linarith

/-- The partition bound when the disjoint cubes inside `Q` have the same total volume as `Q`. -/
theorem ResponsePartition.responseForm_le_of_tiling [NeZero d] (a : CoeffSpace d) (Q : Cube d)
    (hQ : 0 < Q.side) {ι : Type} [Fintype ι] (R : ι → Cube d) (hR : ∀ i, 0 < (R i).side)
    (hsub : ∀ i, (R i).toSet ⊆ Q.toSet)
    (hdisj : Pairwise fun i j => Disjoint (R i).toSet (R j).toSet)
    (hsum : ∑ i, (R i).side ^ d = Q.side ^ d) (b : BlockVec d) :
    responseForm Q.toSet a.field b ≤
      ∑ i, ((R i).side / Q.side) ^ d * responseForm (R i).toSet a.field b := by
  refine ResponsePartition.proof d a Q hQ ι R hR hsub hdisj ?_ b
  have h : volume (⋃ i, (R i).toSet) = volume Q.toSet := by
    rw [measure_iUnion hdisj fun i => (R i).measurableSet, tsum_fintype, Q.volume_toSet,
      ← ENNReal.ofReal_pow hQ.le, ← hsum,
      ENNReal.ofReal_sum_of_nonneg fun i _ => pow_nonneg (hR i).le _]
    exact Finset.sum_congr rfl fun i _ => by
      rw [(R i).volume_toSet, ENNReal.ofReal_pow (hR i).le]
  rw [measure_sdiff (Set.iUnion_subset hsub)
    (MeasurableSet.iUnion fun i => (R i).measurableSet).nullMeasurableSet
    (h ▸ Q.volume_ne_top), h, tsub_self]

end HDHC
