module

public import HDHC.Statements.Walk.GlobalNetwork
public import HDHC.Proofs.Walk.GlobalNetwork.Glue
public import HDHC.Proofs.Walk.EquilibriumFunction.RegularNetwork

/-!
# The joined network of all cells

Proof of `GlobalNetwork.Stmt`: The facts by cells are in `GlobalNetwork/Glue.lean`.
-/

public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

namespace W3

variable {d n : ℕ} {A : (Fin d → ℤ) → CellMap d n}

/-- Only constants have zero energy. -/
theorem globalNet_const_of_energy (hd : 1 ≤ d) (hA : ∀ z, IsNetwork (A z))
    (hi : ∀ z, IsIrreducible (A z)) (v : Contact d n → ℝ) (hv : (globalNet A).energySum v = 0)
    (x y : Contact d n) : v x = v y := by
  have hcell : ∀ z a b, v (glue z a) = v (glue z b) := by
    intro z a b
    have h1 := ENNReal.tsum_eq_zero.1 hv z
    rw [cellEnergy_globalNet z (hA z), ENNReal.ofReal_eq_zero] at h1
    exact hi z (cellVolt v z) (le_antisymm h1 ((hA z).energy_nonneg _)) a b
  have i₀ : Fin d := ⟨0, hd⟩
  let a₀ : Terminal d n := ⟨i₀, true, fun _ => ⟨0, by positivity⟩⟩
  have hc : ∀ z i, v (glue (z + Pi.single i 1) a₀) = v (glue z a₀) := by
    intro z i
    let s : {j : Fin d // j ≠ i} → Fin (3 ^ n) := fun _ => ⟨0, by positivity⟩
    rw [hcell (z + Pi.single i 1) a₀ ⟨i, false, s⟩, ← glue_shared, hcell z a₀ ⟨i, true, s⟩]
  have hx : ∀ x : Contact d n, v x = v (glue x.1 a₀) := fun x => by
    conv_lhs => rw [← glue_posTerm x]
    exact hcell _ _ _
  rw [hx x, hx y]
  exact eq_of_forall_unit_shift (fun z => v (glue z a₀)) hc _ _

/-- The diagonal of an irreducible cell map is positive. -/
theorem diag_pos {M : CellMap d n} (hM : IsNetwork M) (hi : IsIrreducible M)
    (a : Terminal d n) : 0 < M a a := by
  have he : energy M (Pi.single a 1 : Terminal d n → ℝ) = M a a := by
    rw [energy, pairing_eq_dotProduct, mulVec_single_one, single_one_dotProduct, col_apply]
  refine he ▸ (hM.energy_nonneg _).lt_of_ne' fun h => ?_
  have h2 := hi _ h a a.opposite
  have h3 : a.opposite ≠ a := by
    intro h
    have := congrArg Terminal.positive h
    simp [Terminal.opposite] at this
  rw [Pi.single_eq_same, Pi.single_eq_of_ne h3] at h2
  exact one_ne_zero h2

theorem isAdmissible_fieldWalk (hd : 1 ≤ d) {U c κ₀ t : ℝ} {H : (Fin d → ℤ) → ℝ}
    {m : Contact d n → ℝ} (hA : IsNetworkField U c κ₀ A H) (ht : 0 < t)
    (hm : ∀ x, contactArea d n ≤ m x) : (fieldWalk κ₀ A m t).IsAdmissible := by
  have hnet : ∀ z, IsNetwork (A z) := fun z => (hA.regular z).isNetwork
  have hω := contactArea_pos d n
  have hκ : 0 < κ₀ := by
    let a : Terminal d n := ⟨⟨0, hd⟩, true, fun _ => ⟨0, by positivity⟩⟩
    have h1 := diag_pos (hnet 0) (hA.regular 0).isIrreducible a
    exact pos_of_mul_pos_left (h1.trans_le (hA.rate_le 0 a)) hω.le
  refine ⟨isRegular_globalNet hnet, fun x => hω.trans_le (hm x),
    mul_pos two_pos hκ, ht, fun x => ?_⟩
  change (globalNet A).totalRate x ≤ ENNReal.ofReal (2 * κ₀ * m x)
  have h1 : ∀ z a, A z a a ≤ κ₀ * m x := fun z a => by
    refine (hA.rate_le z a).trans (mul_le_mul_of_nonneg_left ?_ hκ.le)
    exact hm x
  have h0 : 0 ≤ κ₀ * m x := mul_nonneg hκ.le (hω.le.trans (hm x))
  rw [totalRate_globalNet hnet, show 2 * κ₀ * m x = κ₀ * m x + κ₀ * m x by ring,
    ENNReal.ofReal_add h0 h0]
  exact add_le_add (ENNReal.ofReal_le_ofReal (h1 _ _)) (ENNReal.ofReal_le_ofReal (h1 _ _))

end W3

open W3 in
theorem GlobalNetwork.proof : GlobalNetwork.Stmt := by
  intro d n hd A hA
  refine ⟨isRegular_globalNet hA, globalNet_transpose A, op_globalNet hA,
    fun v z => cellEnergy_globalNet z (hA z) v,
    fun v => tsum_ofReal_gamma (isRegular_globalNet hA) v, fun z x y h => ?_, ?_⟩
  · obtain ⟨a, b, rfl, rfl⟩ := exists_glue_of_rate_ne_zero h
    exact ⟨glue_fst_mem z a, glue_fst_mem z b⟩
  · intro U c κ₀ t H m hF ht hm
    exact ⟨isAdmissible_fieldWalk hd hF ht hm,
      globalNet_const_of_energy hd hA fun z => (hF.regular z).isIrreducible⟩

end HDHC
