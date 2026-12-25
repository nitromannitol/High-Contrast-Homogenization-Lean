module

public import HDHC.Statements.CellFour.SystemComparison
public import HDHC.Proofs.CellFour.SystemClass

/-!
# Proof of `SystemComparison.Stmt`

One component, `Ψ = 0` and `δ = 0`. The voltages are centred. In (4.5a) `zh` takes the means of
`nodeMean` at the nodes, so the deviation term vanishes.
-/

@[expose] public section

open Matrix

namespace HDHC

open CellA in
theorem SystemComparison.proof_of (hE : Elimination.Stmt) : SystemComparison.Stmt := by
  intro d n b N hd ι C₀ B ρ l li hC₀ hB _ _ hli P Mm T Tc hP hT hTc hsys ΛV hΛV
  obtain ⟨hV, hextV⟩ := SystemClass.of_elimination hE hT hΛV
  have hB0 : 0 < B := by linarith
  set e : Volt 1 := EuclideanSpace.single 0 1 with he
  have he1 : ‖e‖ = 1 := by rw [he, PiLp.norm_single, norm_one]
  -- the centred voltage with one component
  set c : (Terminal d n → ℝ) → Terminal d n → Volt 1 :=
    fun z x => (z x - areaMean z) • e with hc
  have hc0 : ∀ z, areaMean (c z) = 0 := fun z => by
    rw [hc, SystemClass.areaMean_smul_vector (fun x => z x - areaMean z), areaMean_sub,
      areaMean_const hd, sub_self, zero_smul]
  have hpair : ∀ (Λ : CellMap d n), IsNetwork Λ → ∀ z f, pairing Λ (c z) (c f) = pairing Λ z f := by
    intro Λ hΛ z f
    rw [hc, SystemClass.pairing_smul_vector he1 Λ (fun x => z x - areaMean z),
      SystemClass.pairing_sub_const_left hΛ, SystemClass.pairing_sub_const_right hΛ]
  have adm : ∀ (κ : ℝ), 0 ≤ κ → ∀ (k : ℕ) (f : RefinedVertex d n b N → Volt 1),
      areaMean (onTerminals f) = 0 →
        (⟨f, fun _ => (0 : Volt 0), fun _ _ => 0, fun α => α.elim0, 0⟩ :
          NodeTest d n b N 1 0).IsAdmissible κ k :=
    fun κ hκ k f hf => ⟨hf, le_rfl, SystemClass.isTestFunction_zero hκ (by norm_num),
      fun _ _ => rfl, fun α => α.elim0⟩
  have load : ∀ (f w : RefinedVertex d n b N → Volt 1) (S : RefinedMap d n b N),
      (⟨f, fun _ => (0 : Volt 0), fun _ _ => 0, fun α => α.elim0, 0⟩ :
        NodeTest d n b N 1 0).load B w S = energy S f + pairing S w f := by
    intro f w S
    rw [energy, ← SystemClass.pairing_add_left]
    simp [NodeTest.load, pairing]
  have defect : ∀ (f : RefinedVertex d n b N → Volt 1),
      (⟨f, fun _ => (0 : Volt 0), fun _ _ => 0, fun α => α.elim0, 0⟩ :
        NodeTest d n b N 1 0).defect B ≤ 0 := by
    intro f
    have h := mul_nonneg (inv_nonneg.2 hB0.le) (areaNormSq_nonneg (onTerminals f))
    simp only [NodeTest.defect]
    linarith
  refine ⟨fun z f => ?_, fun i ΛU hΛU z f => ?_⟩
  · obtain ⟨⟨fc, hfc⟩, hf⟩ := hextV 1 (c f)
    have hfc' : onTerminals fc = c f := funext hfc.eq_terminal
    set zh : RefinedVertex d n b N → Volt 1 := Sum.elim (c z) (nodeMean Mm (c z)) with hzh
    have hzh' : onTerminals zh = c z := rfl
    have h1 := hsys.parent 1 0 _ zh
      (adm _ (inv_nonneg.2 (mul_nonneg hB0.le (by linarith))) N fc (hfc' ▸ hc0 f))
      (hzh' ▸ hc0 z)
    have hdev : nodeDeviation Mm zh = 0 := by
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [hzh', hzh, Sum.elim_inr, sub_self, norm_zero, zero_pow two_ne_zero]
    have h2 : pairing T zh fc = pairing ΛV z f := by
      rw [(hf fc hfc).2]
      exact hpair ΛV hV z f
    have h3 : energy T fc = energy ΛV f := by
      rw [(hf fc hfc).1, energy, hpair ΛV hV, energy]
    have h4 : parentBias C₀ (l / ρ) P Mm
        (⟨fc, fun _ => (0 : Volt 0), fun _ _ => 0, fun α => α.elim0, 0⟩ :
          NodeTest d n b N 1 0) zh = C₀ * energy P z + l / ρ * pairing P f z := by
      simp only [parentBias, nodeEnergy, hdev, mul_zero, add_zero, hzh', hfc', energy,
        hpair P hP]
    rw [load, h2, h3, h4] at h1
    linarith [defect fc]
  · obtain ⟨hU, hextU⟩ := SystemClass.of_elimination hE (hTc i) hΛU
    obtain ⟨⟨fc, hfc⟩, hf⟩ := hextU 1 (c f)
    obtain ⟨⟨y, hy⟩, hz⟩ := hextV 1 (c z)
    have hfc' : onTerminals fc = c f := funext hfc.eq_terminal
    have hy' : onTerminals y = c z := funext hy.eq_terminal
    have h1 := hsys.child i 1 0 _ y
      (adm _ (inv_nonneg.2 (mul_nonneg hB0.le (by linarith [(hli i).1])))
        _ fc (hfc' ▸ hc0 f))
      (hy' ▸ hc0 z)
    have h2 : pairing (Tc i) y fc = pairing ΛU z f := by
      rw [(hf fc hfc).2, show (fun x => y (Sum.inl x)) = c z from hy', hpair ΛU hU]
    have h3 : energy (Tc i) fc = energy ΛU f := by
      rw [(hf fc hfc).1, energy, hpair ΛU hU, energy]
    have h4 : (⟨fc, fun _ => (0 : Volt 0), fun _ _ => 0, fun α => α.elim0, 0⟩ :
        NodeTest d n b N 1 0).parentLoad (li i / l) y T =
          32 * energy ΛV z + li i / l * pairing ΛV f z := by
      have h5 : energy T y = energy ΛV z := by
        rw [(hz y hy).1, energy, hpair ΛV hV, energy]
      have h6 : pairing T fc y = pairing ΛV f z := by
        rw [(hz y hy).2, show (fun x => fc (Sum.inl x)) = c f from hfc', hpair ΛV hV]
      simp only [NodeTest.parentLoad, h5, h6]
    rw [load, h2, h3, h4] at h1
    have h7 : 32 * energy ΛV z ≤ C₀ * energy ΛV z :=
      mul_le_mul_of_nonneg_right hC₀ (hV.energy_nonneg z)
    linarith [defect fc]

theorem SystemComparison.proof : SystemComparison.Stmt :=
  SystemComparison.proof_of Elimination.proof

end HDHC
