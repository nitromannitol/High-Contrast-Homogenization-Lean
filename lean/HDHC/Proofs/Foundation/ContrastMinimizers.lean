module

public import HDHC.Statements.Foundation.ContrastMinimizers
public import HDHC.Proofs.Foundation.ContrastMinimizers.Quotient

/-!
# The minima in (1.3) are attained

Proof of `ContrastMinimizers.Stmt`. The coercivity argument follows `HighContrastHomogenization`,
`HCPoly/Setup/Attainment.lean:442-510`; here the sublevel sets of the skew parameter are compact and
the minimum of a continuous function is taken on one of them.
-/

public section

namespace HDHC

open Matrix

theorem ContrastMinimizers.proof : ContrastMinimizers.Stmt := by
  intro d _ E hE hpos
  obtain ⟨H, hH, hmin⟩ := F4.exists_referenceMinimizer hE hpos
  set e : Vec d := Pi.single 0 1
  have he : vecNormSq e = 1 := by simp [e, vecNormSq, vecDot_eq_dotProduct]
  have he0 : e ≠ 0 := fun h => by
    rw [h] at he
    simp [vecNormSq, vecDot] at he
  have hΛ : 0 < referenceLambda E := by
    have h1 := hpos (e, matVecMul H e) (fun h => he0 (congrArg Prod.fst h))
    rw [F4.blockForm_skew hE hpos] at h1
    have h2 := (opNorm_le_iff (posSemidef_skewShift hE hpos H) (opNorm_nonneg _)).1 le_rfl e
    rw [he, mul_one, hmin] at h2
    exact h1.trans_le h2
  have hn : 0 < opNorm E.lowerRight := by
    have h1 := hpos (0, e) (fun h => he0 (congrArg Prod.snd h))
    rw [F4.blockForm_zero_left] at h1
    have h2 := (opNorm_le_iff (posDef_lowerRight hE hpos).posSemidef (opNorm_nonneg _)).1
      le_rfl e
    rw [he, mul_one] at h2
    exact h1.trans_le h2
  exact ⟨⟨H, hH, hmin⟩, F4.exists_skewQuot_eq hE hpos, hΛ, hn, mul_pos hΛ hn,
    Real.sqrt_pos.2 (div_pos hn hΛ)⟩

end HDHC
