module

public import HDHC.Defs.Compact.Oscillation
public import HDHC.Defs.Walk.Variance
public import HDHC.Proofs.Compact.LocalMeasurement.Jet
public import HDHC.Proofs.Compact.LocalMeasurement.Level
import HDHC.Proofs.Walk.Closing
import HDHC.Proofs.Walk.GlobalNetwork
import HDHC.Proofs.Walk.ObservationDifference

/-!
# The adjoint solution away from the data

Helper of `EllipsoidStartSet.Stmt`. The equation of the adjoint solution on the cells away from the
data, the comparison of its massive energy with the total cost, and the boxes about a far cell.
-/

@[expose] public section

open Matrix MeasureTheory
open scoped ENNReal

namespace HDHC.C17b

open K11

variable {d n : ℕ}

/-! ## Contacts -/

/-- The contact `(z, s)` is the terminal `s` on the positive side of the cell `z`. -/
def topTerminal (s : FacePlace d n) : Terminal d n := ⟨s.1, true, s.2⟩

theorem glue_topTerminal (z : Fin d → ℤ) (s : FacePlace d n) : glue z (topTerminal s) = (z, s) :=
  rfl

theorem topTerminal_injective :
    Function.Injective (topTerminal : FacePlace d n → Terminal d n) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ h
  cases h
  rfl

/-- The sum over `P_z` is at most the sum over the terminals of the cell. -/
theorem faceSum_le_sum_glue (z : Fin d → ℤ) (f : Contact d n → ℝ) (hf : ∀ u, 0 ≤ f u) :
    faceSum z f ≤ ∑ a : Terminal d n, f (glue z a) := by
  classical
  unfold faceSum
  have h1 : ∑ s : FacePlace d n, f (z, s) =
      ∑ a ∈ Finset.univ.image (topTerminal : FacePlace d n → Terminal d n), f (glue z a) := by
    rw [Finset.sum_image fun s _ s' _ h => topTerminal_injective h]
    exact Finset.sum_congr rfl fun s _ => by rw [glue_topTerminal]
  rw [h1]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ => hf _

/-- The terminals of the cells of `W` count each contact at most twice. -/
theorem sum_glue_le (W : Finset (Fin d → ℤ)) (f : Contact d n → ℝ) (hf : ∀ u, 0 ≤ f u) :
    ∃ Z2 : Finset (Fin d → ℤ), ∑ z ∈ W, ∑ a : Terminal d n, f (glue z a) ≤
      2 * ∑ z ∈ Z2, faceSum z f := by
  classical
  set P : Finset ((Fin d → ℤ) × Terminal d n) := W ×ˢ Finset.univ with hP
  set I : Finset (Contact d n) := P.image fun p => glue p.1 p.2 with hI
  set Z2 : Finset (Fin d → ℤ) := I.image Prod.fst with hZ2
  refine ⟨Z2, ?_⟩
  have h1 : ∑ z ∈ W, ∑ a : Terminal d n, f (glue z a) = ∑ p ∈ P, f (glue p.1 p.2) := by
    rw [hP, Finset.sum_product]
  have hhalf : ∀ b : Bool, ∑ p ∈ P with p.2.positive = b, f (glue p.1 p.2) ≤ ∑ u ∈ I, f u := by
    intro b
    have hinj : Set.InjOn (fun p : (Fin d → ℤ) × Terminal d n => glue p.1 p.2)
        (P.filter fun p => p.2.positive = b) := by
      rintro ⟨z, a⟩ hp ⟨z', a'⟩ hp' h
      rw [Finset.coe_filter] at hp hp'
      have hb : a.positive = a'.positive := hp.2.trans hp'.2.symm
      obtain ⟨dir, pos, idx⟩ := a
      obtain ⟨dir', pos', idx'⟩ := a'
      simp only at hb
      subst hb
      simp only [glue, Prod.mk.injEq, Sigma.mk.injEq] at h
      obtain ⟨h2, h3, h4⟩ := h
      subst h3
      have h5 := eq_of_heq h4
      subst h5
      refine Prod.ext ?_ rfl
      cases pos
      · simpa using h2
      · simpa using h2
    rw [← Finset.sum_image (f := f) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) fun u _ _ => hf u
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hu
    exact Finset.mem_image.2 ⟨p, (Finset.mem_filter.1 hp).1, rfl⟩
  have h2 : ∑ p ∈ P, f (glue p.1 p.2) ≤ 2 * ∑ u ∈ I, f u := by
    have h3 := Finset.sum_filter_add_sum_filter_not P (fun p => p.2.positive = true)
      fun p => f (glue p.1 p.2)
    have h4 : (P.filter fun p => ¬ p.2.positive = true) =
        P.filter fun p => p.2.positive = false :=
      Finset.filter_congr fun p _ => by simp
    rw [← h3, h4, two_mul]
    exact add_le_add (hhalf true) (hhalf false)
  have h5 : ∑ u ∈ I, f u ≤ ∑ z ∈ Z2, faceSum z f := by
    unfold faceSum
    rw [← Finset.sum_product Z2 Finset.univ fun u : Contact d n => f u]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) fun u _ _ => hf u
    exact Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hu, Finset.mem_univ _⟩
  rw [h1]
  exact h2.trans (mul_le_mul_of_nonneg_left h5 zero_le_two)

/-! ## The total cost -/

/-- The mass term and, where the slope vanishes, the energy are parts of the local cost. -/
theorem le_cost {κ₀ U t : ℝ} {A : (Fin d → ℤ) → CellMap d n} {m : Contact d n → ℝ}
    {a c : (Fin d → ℤ) → Vec d} (hA : ∀ z, IsNetwork (A z)) (hU : 0 ≤ U) (z : Fin d → ℤ) :
    let w := (Observation.flux a c).adjoint κ₀ U t A m
    t⁻¹ * faceSum z (fun u => m u * w u ^ 2) ≤
        (Observation.flux a c).cost κ₀ U t A m z ∧
      (a z = 0 → energy (A z) (cellVolt w z) + t⁻¹ * faceSum z (fun u => m u * w u ^ 2) ≤
        (Observation.flux a c).cost κ₀ U t A m z) := by
  intro w
  have h1 : 0 ≤ (Observation.flux a c).dataCost U t z := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun e _ => ?_
    exact add_nonneg (K11.vecNormSq_nonneg _)
      (mul_nonneg (inv_nonneg.2 hU) (K11.vecNormSq_nonneg _))
  have h2 : 0 ≤ energy (A z) (cellVolt w z - cellFlatVolt ((Observation.flux a c).slope z)) :=
    (hA z).energy_nonneg _
  refine ⟨?_, fun ha => ?_⟩
  · unfold Observation.cost
    change _ ≤ energy (A z) (cellVolt w z - cellFlatVolt ((Observation.flux a c).slope z)) +
      t⁻¹ * faceSum z (fun u => m u * w u ^ 2) + (Observation.flux a c).dataCost U t z
    linarith only [h1, h2]
  · have h3 : cellVolt w z - cellFlatVolt ((Observation.flux a c).slope z) = cellVolt w z := by
      have h4 : (cellFlatVolt (n := n) (0 : Vec d)) = 0 := by
        funext x
        simp [cellFlatVolt, vecDot]
      change cellVolt w z - cellFlatVolt (a z) = cellVolt w z
      rw [ha, h4, sub_zero]
    unfold Observation.cost
    change _ ≤ energy (A z) (cellVolt w z - cellFlatVolt ((Observation.flux a c).slope z)) +
      t⁻¹ * faceSum z (fun u => m u * w u ^ 2) + (Observation.flux a c).dataCost U t z
    rw [h3]
    linarith only [h1]

/-! ## The equation -/

/-- The source of a flux observation vanishes on the terminals of a cell whose neighbours have no
data. -/
theorem source_eq_zero {U : ℝ} {A : (Fin d → ℤ) → CellMap d n} {m : Contact d n → ℝ}
    {a c : (Fin d → ℤ) → Vec d} (z : Fin d → ℤ) (y : Terminal d n)
    (h : ∀ z' : Fin d → ℤ, (∀ i, |z' i - z i| ≤ 1) → a z' = 0 ∧ c z' = 0) :
    (Observation.flux a c).source U A m (glue z y) = 0 := by
  change glueSum (fun z' => (A z')ᵀ *ᵥ cellFlatVolt (a z') + (√U)⁻¹ • flatCurrent (c z'))
    (glue z y) = 0
  unfold glueSum
  have h1 : ∀ z' : Fin d → ℤ, (∑ b : Terminal d n, if glue z' b = glue z y then
      (((A z')ᵀ *ᵥ cellFlatVolt (a z') + (√U)⁻¹ • flatCurrent (c z') :
        Terminal d n → ℝ)) b else 0) = 0 := by
    intro z'
    refine Finset.sum_eq_zero fun b _ => ?_
    split_ifs with hg
    · have h2 : ∀ i, |z' i - z i| ≤ 1 := by
        intro i
        have h3 := congrFun (congrArg Prod.fst hg) i
        have key : ∀ (w : Fin d → ℤ) (e : Terminal d n),
            w i - 1 ≤ (glue w e).1 i ∧ (glue w e).1 i ≤ w i := by
          intro w e
          simp only [glue]
          split_ifs
          · omega
          · rw [Pi.sub_apply, Pi.single_apply]
            split_ifs <;> omega
        have h4 := key z' b
        have h5 := key z y
        rw [abs_le]
        omega
      obtain ⟨ha, hc⟩ := h z' h2
      have h4 : cellFlatVolt (n := n) (0 : Vec d) = 0 := by
        funext x
        simp [cellFlatVolt, vecDot]
      have h5 : flatCurrent (n := n) (0 : Vec d) = 0 := by
        funext x
        simp [flatCurrent, vecDot]
      rw [ha, hc, h4, h5, mulVec_zero, smul_zero, add_zero, Pi.zero_apply]
    · rfl
  rw [tsum_congr h1, tsum_zero]

/-- The source of a flux observation with data in a finite set of cells has finite support. -/
theorem finite_support_source {U : ℝ} {A : (Fin d → ℤ) → CellMap d n} {m : Contact d n → ℝ}
    {a c : (Fin d → ℤ) → Vec d} (N : Finset (Fin d → ℤ))
    (h : ∀ z ∉ N, a z = 0 ∧ c z = 0) :
    ((Observation.flux a c).source U A m).support.Finite := by
  classical
  refine ((N ×ˢ (Finset.univ : Finset (Terminal d n))).image
    fun p => glue p.1 p.2).finite_toSet.subset fun u hu => ?_
  by_contra hcon
  refine hu ?_
  change glueSum (fun z' => (A z')ᵀ *ᵥ cellFlatVolt (a z') + (√U)⁻¹ • flatCurrent (c z')) u = 0
  unfold glueSum
  have h1 : ∀ z' : Fin d → ℤ, (∑ b : Terminal d n, if glue z' b = u then
      (((A z')ᵀ *ᵥ cellFlatVolt (a z') + (√U)⁻¹ • flatCurrent (c z') :
        Terminal d n → ℝ)) b else 0) = 0 := by
    intro z'
    refine Finset.sum_eq_zero fun b _ => ?_
    split_ifs with hg
    · have hz : z' ∉ N := fun hz => hcon (Finset.mem_image.2
        ⟨(z', b), Finset.mem_product.2 ⟨hz, Finset.mem_univ _⟩, hg⟩)
      obtain ⟨ha, hc⟩ := h z' hz
      have h4 : cellFlatVolt (n := n) (0 : Vec d) = 0 := by
        funext x
        simp [cellFlatVolt, vecDot]
      have h5 : flatCurrent (n := n) (0 : Vec d) = 0 := by
        funext x
        simp [flatCurrent, vecDot]
      rw [ha, hc, h4, h5, mulVec_zero, smul_zero, add_zero, Pi.zero_apply]
    · rfl
  rw [tsum_congr h1, tsum_zero]

/-- The equation of the adjoint solution, on all terminals. -/
theorem adjoint_equation (hd : 1 ≤ d) {k : ℕ} {U κ₀ c₁ t : ℝ} {A : (Fin d → ℤ) → CellMap d n}
    {H : (Fin d → ℤ) → ℝ} {m : Contact d n → ℝ} (ht : 1 ≤ t) (f : IsNetworkField U c₁ κ₀ A H)
    (s : IsSpeedMass c₁ k A H m) {a c : (Fin d → ℤ) → Vec d}
    (hg : ((Observation.flux a c).source U A m).support.Finite) (x : Contact d n) :
    (globalNet fun z => (A z)ᵀ).op ((Observation.flux a c).adjoint κ₀ U t A m) x +
        t⁻¹ * m x * (Observation.flux a c).adjoint κ₀ U t A m x =
      (Observation.flux a c).source U A m x := by
  have h := (Change.adjoint_facts GlobalNetwork.proof AdjointSolution.proof
    AdjointObservation.proof hd ht f s hg).2 x
  rw [(GlobalNetwork.proof d n hd (fun z => (A z)ᵀ)
    fun z => (f.regular z).isNetwork.transpose).2.2.1]
  exact h

/-! ## Boxes about a cell -/

theorem elen_inv_le {A O : Mat d} {a : Fin d → ℝ} (h : IsEigenbasis A O a) (ha : ∀ i, 0 < a i)
    (hA : IsUnit A.det) (u : Vec d) {X : ℝ} (hX : 0 ≤ X) (hu : ∀ i, |(Oᵀ *ᵥ u) i| ≤ a i * X) :
    elen (A⁻¹ *ᵥ u) ≤ √d * X := by
  set v := A⁻¹ *ᵥ u with hv
  have hAv : A *ᵥ v = u := by
    rw [hv, mulVec_mulVec, mul_nonsing_inv _ hA, one_mulVec]
  have h1 : Oᵀ * A = diagonal a * Oᵀ := by
    rw [h.2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.1, Matrix.one_mul]
  have h2 : ∀ i, (Oᵀ *ᵥ u) i = a i * (Oᵀ *ᵥ v) i := by
    intro i
    rw [← hAv, mulVec_mulVec, h1, ← mulVec_mulVec, mulVec_diagonal]
  have h3 : ∀ i, |(Oᵀ *ᵥ v) i| ≤ X := by
    intro i
    have h4 := hu i
    rw [h2, abs_mul, abs_of_pos (ha i)] at h4
    exact le_of_mul_le_mul_left h4 (ha i)
  have h5 : Oᵀᵀ * Oᵀ = 1 := by
    rw [transpose_transpose]
    exact mul_eq_one_comm.1 h.1
  rw [← elen_orthogonal_mulVec h5 v]
  exact elen_le_of_abs_le hX h3

/-- A symmetric positive semidefinite matrix has an orthonormal eigenbasis. -/
theorem exists_eigenbasis {A : Mat d} (hA : A.PosSemidef) :
    ∃ (O : Mat d) (a : Fin d → ℝ), IsEigenbasis A O a := by
  refine ⟨(hA.isHermitian.eigenvectorUnitary : Mat d), hA.isHermitian.eigenvalues, ?_, ?_⟩
  · have h := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  · have h := hA.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at h
    exact h

/-- The eigenvalues are at most a bound of the operator norm. -/
theorem eigenvalue_le {A O : Mat d} {av : Fin d → ℝ} (h : IsEigenbasis A O av)
    (hav : ∀ i, 0 < av i) {S : ℝ} (hA : ∀ u : Vec d, elen (A *ᵥ u) ≤ S * elen u) (ν : Fin d) :
    av ν ≤ S := by
  set ov : Vec d := O *ᵥ Pi.single ν 1 with hov
  have hsing : elen (Pi.single ν 1 : Vec d) = 1 := by
    have h2 : elen (Pi.single ν 1 : Vec d) ^ 2 = 1 := by
      rw [elen_sq, vecNormSq, vecDot_eq_dotProduct, single_dotProduct, Pi.single_eq_same,
        one_mul]
    exact (pow_left_inj₀ (elen_nonneg _) zero_le_one two_ne_zero).1 (by rw [h2, one_pow])
  have hov1 : elen ov = 1 := by rw [hov, elen_orthogonal_mulVec h.1, hsing]
  have h3 : A *ᵥ ov = av ν • ov := by
    have h4 : Oᵀ *ᵥ ov = Pi.single ν 1 := by rw [hov, mulVec_mulVec, h.1, one_mulVec]
    have h5 : A *ᵥ ov = (O * diagonal av * Oᵀ) *ᵥ ov := by rw [← h.2]
    rw [h5, ← mulVec_mulVec, ← mulVec_mulVec, h4, diagonal_mulVec_single, mul_one, hov,
      ← mulVec_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  have h6 := hA ov
  rwa [h3, elen_smul, hov1, mul_one, mul_one, abs_of_pos (hav ν)] at h6

end HDHC.C17b
