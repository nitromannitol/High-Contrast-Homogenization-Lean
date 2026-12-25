module

public import HDHC.Statements.Walk.AdjointObservation
public import HDHC.Statements.Walk.AdjointSolution
public import HDHC.Statements.Walk.GlobalNetwork
public import HDHC.Proofs.Walk.ObservationDifference.Summation
public import HDHC.Defs.Walk.Observation
import HDHC.Defs.Cube.Basic
import HDHC.Proofs.ThreeStart.AdjointFar.Reverse
import HDHC.Proofs.Walk.AdjointObservation
import HDHC.Proofs.Walk.AdjointSolution
import HDHC.Proofs.Walk.Closing
import HDHC.Proofs.Walk.GlobalNetwork
import HDHC.Proofs.Walk.MarkPairing.Source
import HDHC.Proofs.Walk.ObservationDifference
import HDHC.Proofs.Walk.EnvironmentTranspose.Field

/-!
# The observation of the solution with a bounded datum: one sample

For one sample `𝓕(R_t f) = t⁻¹ Σ m w f` for every datum `f` of finite support, where `w` is the
adjoint solution of `𝓕`. With `Σ m w = 0` this gives
`𝓕(u_t) - 𝓕(R_t f₀) = t⁻¹ Σ m w (p · (x - x₀) - f₀)`.
-/

@[expose] public section

open Matrix
open scoped ENNReal

namespace HDHC.ExtG

open HDHC.Change

variable {d n k : ℕ} {U κ₀ c t : ℝ} {A : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ}
  {m : Contact d n → ℝ}

/-- The resolvent of a datum with finite support: all moments of its mass and its equation. -/
theorem datum_facts (hd : 1 ≤ d) (ht : 1 ≤ t) (f : IsNetworkField U c κ₀ A H)
    (s : IsSpeedMass c k A H m) {f₀ : Contact d n → ℝ} (hf : f₀.support.Finite) :
    let u := (fieldWalk κ₀ A m t).resolvent f₀
    IsRapid m u ∧
      ∀ x, glueSum (fun z => A z *ᵥ cellVolt u z) x + t⁻¹ * m x * u x = t⁻¹ * m x * f₀ x := by
  have hg : (Function.support fun x => t⁻¹ * m x * f₀ x).Finite :=
    hf.subset fun x hx => fun h => hx (by simp only [h, mul_zero])
  have h := adjoint_facts (g := fun x => t⁻¹ * m x * f₀ x) GlobalNetwork.proof
    AdjointSolution.proof AdjointObservation.proof hd ht f.transpose (T4.speedMass_reverse s) hg
  have ht0 : t ≠ 0 := (zero_lt_one.trans_le ht).ne'
  have hm : ∀ x, m x ≠ 0 := fun x => ((contactArea_pos d n).trans_le (s.area_le x)).ne'
  have e : (fun y => t⁻¹ * m y * f₀ y / m y) = t⁻¹ • f₀ := by
    funext y
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp [hm y]
  intro u
  have e' : (fun x => t * (fieldWalk κ₀ A m t).resolvent
      (fun y => t⁻¹ * m y * f₀ y / m y) x) = u := by
    funext x
    have h1 : (fieldWalk κ₀ A m t).resolvent (t⁻¹ • f₀) x = t⁻¹ * u x := by
      simp only [u, KilledWalk.resolvent, KilledWalk.expect, Pi.smul_apply, smul_eq_mul,
        mul_left_comm _ t⁻¹, tsum_mul_left]
    rw [e, h1, mul_inv_cancel_left₀ ht0]
  have e'' := fun x => congrFun e' x
  simp only [transpose_transpose, e''] at h
  exact h

/-- `𝓕(R_t f₀) = t⁻¹ Σ m w f₀` for the adjoint solution `w` of `𝓕`. -/
theorem value_resolvent (hd : 1 ≤ d) (ht : 1 ≤ t) (f : IsNetworkField U c κ₀ A H)
    (s : IsSpeedMass c k A H m) {B : Finset (Fin d → ℤ)} {a a' : (Fin d → ℤ) → Vec d}
    (ha : ∀ z ∉ B, a z = 0) (ha' : ∀ z ∉ B, a' z = 0) {f₀ : Contact d n → ℝ}
    (hf : f₀.support.Finite) :
    let w := (Observation.flux a a').adjoint κ₀ U t A m
    IsRapid m w ∧ Observation.fluxValue U A a a' ((fieldWalk κ₀ A m t).resolvent f₀) =
      t⁻¹ * ∑' x, m x * w x * f₀ x := by
  intro w
  have hnet : ∀ z, IsNetwork (A z) := fun z => (f.regular z).isNetwork
  have hm : ∀ x, contactArea d n ≤ m x := s.area_le
  have hm0 : ∀ x, 0 ≤ m x := fun x => (contactArea_pos d n).le.trans (hm x)
  set F : (Fin d → ℤ) → Terminal d n → ℝ := fun z =>
    (A z)ᵀ *ᵥ cellFlatVolt (a z) + (√U)⁻¹ • flatCurrent (a' z) with hF
  have hF0 : ∀ z ∉ B, F z = 0 := fun z hz => by
    have h1 : cellFlatVolt (n := n) (a z) = 0 := by
      rw [ha z hz]
      funext b
      simp [cellFlatVolt, vecDot]
    have h2 : flatCurrent (n := n) (a' z) = 0 := by
      rw [ha' z hz]
      funext b
      simp [flatCurrent, vecDot]
    simp [hF, h1, h2]
  have hsrc := (W8.flux_source_facts hnet ha ha' U m).1
  have hw := adjoint_facts (g := (Observation.flux a a').source U A m) GlobalNetwork.proof
    AdjointSolution.proof AdjointObservation.proof hd ht f s hsrc
  obtain ⟨hwr, hweq⟩ : IsRapid m w ∧ ∀ x, glueSum (fun z => (A z)ᵀ *ᵥ cellVolt w z) x +
      t⁻¹ * m x * w x = glueSum F x := hw
  obtain ⟨hur, hueq⟩ := datum_facts hd ht f s hf
  set u := (fieldWalk κ₀ A m t).resolvent f₀ with hu
  refine ⟨hwr, ?_⟩
  have hadm := W3.isAdmissible_fieldWalk (m := m) hd f (zero_lt_one.trans_le ht) hm
  have hulin : IsLinGrowth u := by
    obtain ⟨M, hM⟩ : ∃ M, ∀ x, |f₀ x| ≤ M := by
      refine ⟨∑ y ∈ hf.toFinset, |f₀ y|, fun x => ?_⟩
      by_cases hx : x ∈ hf.toFinset
      · exact Finset.single_le_sum (f := fun y => |f₀ y|) (fun _ _ => abs_nonneg _) hx
      · have h0 : f₀ x = 0 := by simpa using hx
        rw [h0, abs_zero]
        exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    exact IsLinGrowth.of_bounded (M := M) fun x => WalkW2.abs_resolvent_le_of_bounded hadm hM x
  have hval : Observation.fluxValue U A a a' u = ∑' x, glueSum F x * u x := by
    have h1 : ∀ z, (A z *ᵥ cellVolt u z) ⬝ᵥ cellFlatVolt (a z) +
        (√U)⁻¹ * (flatCurrent (a' z) ⬝ᵥ cellVolt u z) = F z ⬝ᵥ cellVolt u z := fun z => by
      simp only [hF, add_dotProduct, smul_dotProduct, smul_eq_mul, mulVec_transpose,
        ← dotProduct_mulVec]
      rw [dotProduct_comm]
    rw [(AdjointObservation.hasSum_glueSum_mul hF0 u).tsum_eq, Observation.fluxValue]
    simp only [h1]
    exact tsum_eq_sum fun z hz => by rw [hF0 z hz, zero_dotProduct]
  have hcell := summable_cellMap (h := w) hnet f.rate_le hm hwr hulin
  have h1 := tsum_mul_glueSum (fun z => (A z)ᵀ *ᵥ cellVolt w z) u hcell.2
  have h2 := tsum_mul_glueSum (fun z => A z *ᵥ cellVolt u z) w hcell.1
  have hswap : ∀ z, ((A z)ᵀ *ᵥ cellVolt w z) ⬝ᵥ cellVolt u z =
      (A z *ᵥ cellVolt u z) ⬝ᵥ cellVolt w z := fun z => by
    rw [mulVec_transpose, ← dotProduct_mulVec, dotProduct_comm]
  have hmwu : Summable fun x => m x * u x * w x := IsRapid.summable_mul hm0 hwr hulin
  have hmwf : Summable fun x => m x * w x * f₀ x :=
    summable_of_hasFiniteSupport (hf.subset fun x hx h0 => hx (by simp only [h0, mul_zero]))
  have e1 : ∀ x, glueSum F x * u x =
      u x * glueSum (fun z => (A z)ᵀ *ᵥ cellVolt w z) x + t⁻¹ * (m x * u x * w x) := fun x => by
    rw [← hweq x]
    ring
  have e2 : ∀ x, w x * glueSum (fun z => A z *ᵥ cellVolt u z) x =
      t⁻¹ * (m x * w x * f₀ x) - t⁻¹ * (m x * u x * w x) := fun x => by
    rw [eq_sub_of_add_eq (hueq x)]
    ring
  rw [hval]
  simp only [e1]
  rw [h1.2.1.tsum_add (hmwu.mul_left _), h1.2.2, tsum_congr hswap, ← h2.2.2, tsum_congr e2,
    (hmwf.mul_left _).tsum_sub (hmwu.mul_left _)]
  simp only [tsum_mul_left]
  ring

/-- Lines 1955-1968: the difference of the observations of the affine datum and of the bounded
datum `f₀` is the pairing of the adjoint solution with `p · (x - x₀) - f₀`. -/
theorem affine_sub_resolvent (hd : 1 ≤ d) (ht : 1 ≤ t) (f : IsNetworkField U c κ₀ A H)
    (s : IsSpeedMass c k A H m) {B : Finset (Fin d → ℤ)} {a a' : (Fin d → ℤ) → Vec d}
    (ha : ∀ z ∉ B, a z = 0) (ha' : ∀ z ∉ B, a' z = 0) {f₀ : Contact d n → ℝ}
    (hf : f₀.support.Finite) (p x₀ : Vec d) :
    let w := (Observation.flux a a').adjoint κ₀ U t A m
    (Summable fun x => m x * w x * (vecDot p (x.point - x₀) - f₀ x)) ∧
      Observation.fluxValue U A a a' (affineVolt κ₀ t A m p) -
          Observation.fluxValue U A a a' ((fieldWalk κ₀ A m t).resolvent f₀) =
        t⁻¹ * ∑' x, m x * w x * (vecDot p (x.point - x₀) - f₀ x) := by
  intro w
  have hnet : ∀ z, IsNetwork (A z) := fun z => (f.regular z).isNetwork
  have hm : ∀ x, contactArea d n ≤ m x := s.area_le
  have hm0 : ∀ x, 0 ≤ m x := fun x => (contactArea_pos d n).le.trans (hm x)
  obtain ⟨hwr, hval⟩ := value_resolvent hd ht f s ha ha' hf
  have haff : Observation.fluxValue U A a a' (affineVolt κ₀ t A m p) =
      t⁻¹ * ∑' x, m x * w x * vecDot p x.point :=
    (AdjointObservation.proof d n k U κ₀ c c t A H m hd ht f s).2.1 a a' (B : Set (Fin d → ℤ)) p
      B.finite_toSet fun z hz => ⟨ha z (by simpa using hz), ha' z (by simpa using hz)⟩
  have h0 : ∑' x, m x * w x = 0 := by
    have hsrc := W8.flux_source_facts hnet ha ha' U m
    have h := (W8.tsum_mass_mul_resolvent (fieldWalk κ₀ (fun z => (A z)ᵀ) m t)
      (W3.isAdmissible_fieldWalk hd f.transpose (zero_lt_one.trans_le ht) hm) hsrc.1 hsrc.2).2
    have e : ∀ x, m x * w x = t * (m x * (fieldWalk κ₀ (fun z => (A z)ᵀ) m t).resolvent
        (fun y => (Observation.flux a a').source U A m y / m y) x) := fun x => by
      simp only [w, Observation.adjoint]
      ring
    rw [tsum_congr e, tsum_mul_left]
    exact mul_eq_zero_of_right _ h
  have h1 : Summable fun x => m x * w x * vecDot p x.point := by
    refine (IsRapid.summable_mul hm0 hwr (isLinGrowth_linear p)).congr fun x => by ring
  have h2 : Summable fun x => m x * w x := by
    have h := IsRapid.summable_mul hm0 hwr (v := fun _ => (1 : ℝ))
      (IsLinGrowth.of_bounded (M := 1) fun _ => by rw [abs_one])
    exact h.congr fun x => by ring
  have h3 : Summable fun x => m x * w x * f₀ x :=
    summable_of_hasFiniteSupport (hf.subset fun x hx h0 => hx (by simp only [h0, mul_zero]))
  have e : ∀ x, m x * w x * (vecDot p (x.point - x₀) - f₀ x) =
      m x * w x * vecDot p x.point - m x * w x * vecDot p x₀ - m x * w x * f₀ x := fun x => by
    have h : vecDot p (x.point - x₀) = vecDot p x.point - vecDot p x₀ := dotProduct_sub _ _ _
    rw [h]
    ring
  refine ⟨((h1.sub (h2.mul_right _)).sub h3).congr fun x => (e x).symm, ?_⟩
  rw [haff, hval, tsum_congr e, (h1.sub (h2.mul_right _)).tsum_sub h3,
    h1.tsum_sub (h2.mul_right _), tsum_mul_right, h0]
  ring

end HDHC.ExtG
