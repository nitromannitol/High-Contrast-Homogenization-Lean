module

public import HDHC.Statements.Walk.IterationLimit
public import HDHC.Statements.Walk.IterationChoice
public import HDHC.Statements.Walk.LimitVoltage

/-!
# Assembly: Lemma 6.2 from the abstract iteration

The choice of the weights and the abstract iteration give Lemma 6.2; only the order of the constants
and `U ≤ T₀ ≤ (2KU)^b` are checked. -/

@[expose] public section

namespace HDHC

theorem limitVoltage_of (hlim : IterationLimit.Stmt) (hch : IterationChoice.Stmt) :
    LimitVoltage.Stmt := by
  intro d a hd ha0 ha1
  obtain ⟨N, σ, hσ, haσ, hch⟩ := hch d a hd ha0 ha1
  have h1 := hσ.lt_one
  have hσ0 : 0 < σ N := ha0.trans haσ
  refine ⟨σ N, σ N / (16 - σ N), haσ, h1, by apply div_pos <;> linarith,
    by rw [div_le_one (by linarith)]; linarith, fun s θ₀ hθ => ?_⟩
  obtain ⟨c, hlim⟩ := hlim d s (by omega)
  obtain ⟨ks, hch⟩ := hch s θ₀ hθ
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hθ1 : 1 ≤ θ₀ := by
    refine le_trans ?_ hθ.le
    rw [le_div_iff₀ (by linarith)]
    linarith
  refine ⟨c, max ks 0, fun k hk => ?_⟩
  have hk0 : 0 ≤ k := (le_max_right _ _).trans hk
  obtain ⟨cw, c₄, hlim⟩ := hlim N σ hσ (20 * k + θ₀ + 1) (by linarith)
  refine ⟨cw, c₄, fun n S _ _ E K U hK hU hE hm p T₀ hT hT' => ?_⟩
  obtain ⟨π, O, Ξ, η, hI⟩ := hch k ((le_max_left _ _).trans hk) n S E K U hK hU hE hm p T₀ hT hT'
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have hKU : (2 : ℝ) ≤ 2 * K * U := by nlinarith
  have hB : ((2 * K) ^ k) ^ (20 : ℝ) = (2 * K) ^ (20 * k) := by
    rw [← Real.rpow_mul (by linarith)]
    ring_nf
  rw [hB] at hT hT'
  have h3 : U ≤ T₀ := by
    refine le_trans ?_ hT
    have h4 : 1 ≤ (2 * K) ^ (20 * k) := Real.one_le_rpow h2K (by linarith)
    have h5 : U ≤ U ^ θ₀ := by
      simpa using Real.rpow_le_rpow_of_exponent_le hU hθ1
    nlinarith
  have h4 : T₀ ≤ (2 * K * U) ^ (20 * k + θ₀ + 1) := by
    refine hT'.trans ?_
    have h5 : (2 * K) ^ (20 * k) ≤ (2 * K * U) ^ (20 * k) :=
      Real.rpow_le_rpow (by linarith) (by nlinarith) (by linarith)
    have h6 : U ^ θ₀ ≤ (2 * K * U) ^ θ₀ :=
      Real.rpow_le_rpow (by linarith) (by nlinarith) (by linarith)
    rw [Real.rpow_add (by linarith), Real.rpow_add (by linarith), Real.rpow_one, mul_comm (2 : ℝ)]
    have h7 : 0 ≤ U ^ θ₀ := by positivity
    gcongr
  obtain ⟨u, hu, -⟩ := hlim n S E K U hK hU hE hm p T₀ h3 h4 π O Ξ η hI
  exact ⟨u, hu⟩

end HDHC
