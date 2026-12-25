module

public import HDHC.Bridge.Response
public import HDHC.Statements.Foundation.CellWeightMoments
public import HDHC.Statements.Foundation.DescendantDilation
public import HDHC.Statements.Foundation.DescendantTranspose
public import HDHC.Statements.Foundation.NormalizedBound
public import HDHC.Statements.Foundation.NormalizedBoundAE
public import HDHC.Statements.Foundation.ResponseDilation

/-!
# The descendant bound (2.1) under dilation and transposition, and almost surely

`DescendantTranspose` is proved. `DescendantDilation` follows from `ResponseDilation`, and
`NormalizedBoundAE` from `NormalizedBound` and `CellWeightMoments`; these are statements without
proof so far.
-/

@[expose] public section

open MeasureTheory

namespace HDHC

variable {d : ℕ}

theorem IsTriadicDescendant.side_pos {Q Q' : Cube d} (h : IsTriadicDescendant Q Q')
    (hQ : 0 < Q.side) : 0 < Q'.side := by
  induction h with
  | refl => exact hQ
  | third _ e ih => simp only [Cube.third]; positivity

theorem Cube.affineImage_third (Q : Cube d) (c : Vec d) (r : ℝ) (e : Fin d → Fin 3) :
    (Q.third e).affineImage c r = (Q.affineImage c r).third e := by
  ext i
  · simp [Cube.third, Cube.affineImage]; ring
  · simp [Cube.third, Cube.affineImage]; ring

theorem IsTriadicDescendant.affineImage {Q Q' : Cube d} (c : Vec d) (r : ℝ)
    (h : IsTriadicDescendant Q Q') :
    IsTriadicDescendant (Q.affineImage c r) (Q'.affineImage c r) := by
  induction h with
  | refl => exact .refl
  | third _ e ih => rw [Cube.affineImage_third]; exact ih.third e

/-- The scaling of the descendant bound, from the scaling of `A(Q)`. -/
theorem DescendantDilation_of (hdil : ResponseDilation.Stmt) : DescendantDilation.Stmt := by
  intro d γ D h Q c r hr a hQ H Q' hd b
  have hs := hd.side_pos hQ
  have h1 := H _ (hd.affineImage c r) b
  rw [(hdil d a.field Q' c r hr).2,
    ← responseMatrix_congr_ae (ae_restrict_of_ae (dilateCoeff_field c r hr a))] at h1
  refine h1.trans (le_of_eq ?_)
  simp only [Cube.affineImage]
  rw [Real.mul_rpow hr.le hs.le]
  ring

/-- The descendant bound for the transposed field. -/
theorem DescendantTranspose : DescendantTranspose.Stmt := by
  rintro d γ D h Q a hQ H Q' hd ⟨p, q⟩
  have hs := hd.side_pos hQ
  rw [blockForm_responseMatrix _ Q' hs,
    responseForm_congr_ae (ae_restrict_of_ae (transposeCoeff_field a)),
    responseForm_transpose, ← blockForm_responseMatrix a Q' hs]
  refine (H Q' hd (p, -q)).trans (le_of_eq ?_)
  simp [vecNormSq, vecDot]

/-- The almost sure form of (2.1), from the form on one sample and the finiteness of the
weights. -/
theorem NormalizedBoundAE_of (hN : NormalizedBound.Stmt) (hM : CellWeightMoments.Stmt) :
    NormalizedBoundAE.Stmt := by
  intro d _ P E₀ γ K Ψ S H₀ hP hH₀ ht
  obtain ⟨C₀, hC₀⟩ := hM γ hP.coarse.γ_nonneg hP.coarse.γ_lt_one 1 one_pos
  filter_upwards [(hC₀ K hP.coarse.one_lt_K d P E₀ Ψ S hP).2] with a ha z
  have hs : 0 < (unitCell z).side := one_pos
  have h1 : (1 : ENNReal) ≤ cellWeight E₀ γ (unitCell z) a := le_max_left _ _
  have h2 := hN d E₀ γ H₀ hP.coarse.E₀_isSymm hP.coarse.E₀_posDef hH₀ ht (unitCell z) a
    (cellWeight E₀ γ (unitCell z) a).toReal hs (ENNReal.ofReal_toReal (ha z).ne).ge
  exact ⟨ha z, by simpa using ENNReal.toReal_mono (ha z).ne h1, h2,
    DescendantTranspose d _ _ _ _ _ hs h2⟩

end HDHC
