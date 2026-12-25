module

public import HDHC.Proofs.CellFour.Composition
public import HDHC.Proofs.CellFour.LayerFlux
public import HDHC.Proofs.CellFour.LayerVolume
public import HDHC.Proofs.CellFour.InteriorTestSmooth.Pairing
public import HDHC.Proofs.CellFour.InteriorTestSmooth.Sum
public import HDHC.Statements.CellFour.InteriorTestSmooth
public import HDHC.Statements.CellFour.LayerFlux
public import HDHC.Statements.CellFour.LayerVolume

/-!
# (3.10) for smooth tests

The volume terms and the current terms are `LayerVolume.Stmt` and `LayerFlux.Stmt`.
-/

@[expose] public section

open MeasureTheory Matrix

namespace HDHC

namespace CellD.InteriorTestSmooth

/-- The constants: `t₁`, `t₂` are the two sums of (3.14), `D` is the contact term. -/
theorem final_bound {c₁ c₂ K ρ H L β M S P t₁ t₂ D : ℝ} (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    (hK : 0 ≤ K) (hρ : 1 ≤ ρ) (hH : 1 ≤ H) (hL : 0 ≤ L) (hβ : 0 ≤ β) (hM : 0 ≤ M) (hS : 0 ≤ S)
    (hP : P = t₁ + t₂ + D)
    (h₁ : |t₁| ≤ c₁ * L * (ρ * S) / ρ + c₁ * H ^ c₁ * β * M * √(ρ * S))
    (h₂ : |t₂| ≤ c₂ * L * (ρ * S) / ρ + c₂ * H ^ c₂ * β * M * √(ρ * S))
    (hD : |D| ≤ L * S + β * (K * H * M) * √S) :
    |ρ * P| ≤ (c₁ + c₂ + K + 1) * L * (ρ * S) +
      (c₁ + c₂ + K + 1) * H ^ (c₁ + c₂ + K + 1) * ρ * β * M * √(ρ * S) := by
  have hρ0 : 0 < ρ := by linarith
  set c := c₁ + c₂ + K + 1 with hc
  set Y := H ^ c with hY
  have hr : ∀ r, r ≤ c → H ^ r ≤ Y := fun r hr => Real.rpow_le_rpow_of_exponent_le hH hr
  have e₁ := hr c₁ (by linarith)
  have e₂ := hr c₂ (by linarith)
  have e₃ : H ≤ Y := by simpa using hr 1 (by linarith)
  have hY0 : 0 ≤ Y := by linarith
  have hq : √S ≤ √(ρ * S) := Real.sqrt_le_sqrt (by nlinarith)
  set q := √(ρ * S) with hqd
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hz : 0 ≤ β * M * q := by positivity
  have hs : ∀ r : ℝ, r * L * (ρ * S) / ρ = r * L * S := fun r => by field_simp
  rw [hs] at h₁ h₂
  have k₁ : c₁ * H ^ c₁ * β * M * q ≤ c₁ * Y * (β * M * q) := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e₁ (by linarith : 0 ≤ c₁)) hz
    linarith
  have k₂ : c₂ * H ^ c₂ * β * M * q ≤ c₂ * Y * (β * M * q) := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e₂ (by linarith : 0 ≤ c₂)) hz
    linarith
  have k₃ : β * (K * H * M) * √S ≤ K * Y * (β * M * q) := by
    calc β * (K * H * M) * √S ≤ β * (K * H * M) * q :=
          mul_le_mul_of_nonneg_left hq (by positivity)
      _ = K * H * (β * M * q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e₃ hK) hz
  have hP' : |P| ≤ (c₁ + c₂ + 1) * (L * S) + (c₁ + c₂ + K) * Y * (β * M * q) := by
    rw [hP]
    have := abs_add_three t₁ t₂ D
    linarith
  have hLS : 0 ≤ L * S := mul_nonneg hL hS
  have hP2 : |P| ≤ c * (L * S) + c * Y * (β * M * q) := by
    refine hP'.trans (add_le_add (mul_le_mul_of_nonneg_right (by linarith) hLS) ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hY0) hz
  rw [abs_mul, abs_of_pos hρ0]
  calc ρ * |P| ≤ ρ * (c * (L * S) + c * Y * (β * M * q)) :=
        mul_le_mul_of_nonneg_left hP2 hρ0.le
    _ = _ := by ring

/-- The bound of the contact term by the energy. -/
theorem contact_bound {κ β L M H ρ S A J c₃ s D : ℝ} {d : ℕ} (hd : 2 ≤ d) (hκ : κ * s ≤ β)
    (hκ0 : 0 ≤ κ) (hs : 0 ≤ s) (hL : 0 ≤ L) (hM : 0 ≤ M) (hH : 1 ≤ H) (hc₃ : 1 ≤ c₃)
    (hJ : J ≤ S) (hA : A ≤ c₃ * H * (ρ * S)) (hS : ρ * S ≤ M ^ 2)
    (hD : |D| ≤ L * J + κ * √d * s * (√(2 * (2 * d * M ^ 2 + A)) * √J)) :
    |D| ≤ L * S + β * (√d * (4 * d + 2 * c₃) * H * M) * √S := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : √(2 * (2 * d * M ^ 2 + A)) ≤ (4 * d + 2 * c₃) * H * M := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have hcH : 0 ≤ c₃ * H := by positivity
    have h2 : A ≤ c₃ * H * M ^ 2 := hA.trans (mul_le_mul_of_nonneg_left hS hcH)
    have h3 : (1 : ℝ) ≤ (4 * d + 2 * c₃) * H := by nlinarith
    calc 2 * (2 * d * M ^ 2 + A) ≤ (4 * d + 2 * c₃ * H) * M ^ 2 := by linarith
      _ ≤ (4 * d + 2 * c₃) * H * M ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg M)
          nlinarith
      _ ≤ ((4 * d + 2 * c₃) * H) * ((4 * d + 2 * c₃) * H) * M ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg M)
          nlinarith
      _ = _ := by ring
  refine hD.trans (add_le_add (mul_le_mul_of_nonneg_left hJ hL) ?_)
  calc κ * √d * s * (√(2 * (2 * d * M ^ 2 + A)) * √J)
      ≤ κ * √d * s * ((4 * d + 2 * c₃) * H * M * √S) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul h1 (Real.sqrt_le_sqrt hJ) (Real.sqrt_nonneg _) (by positivity)
    _ = κ * s * (√d * ((4 * d + 2 * c₃) * H * M) * √S) := by ring
    _ ≤ β * (√d * ((4 * d + 2 * c₃) * H * M) * √S) :=
        mul_le_mul_of_nonneg_right hκ (by positivity)
    _ = _ := by ring

end CellD.InteriorTestSmooth

open CellD.InteriorTestSmooth in
theorem InteriorTestSmooth.proof_of (h1 : LayerVolume.Stmt) (h2 : LayerFlux.Stmt)
    (h3 : Composition.Stmt) : InteriorTestSmooth.Stmt := by
  intro d hd γ hγ0 hγ1 a₀ b hs
  have : NeZero d := ⟨by omega⟩
  obtain ⟨c₁, hc₁, h1⟩ := h1 d hd γ hγ0 hγ1 a₀ b hs
  obtain ⟨c₂, hc₂, h2⟩ := h2 d hd γ hγ0 hγ1 a₀ b hs
  obtain ⟨c₃, hc₃, hm⟩ := RobinMean.proof d hd γ hγ0 hγ1
  have hK : 0 ≤ √(d : ℝ) * (4 * d + 2 * c₃) := by positivity
  refine ⟨c₁ + c₂ + √(d : ℝ) * (4 * d + 2 * c₃) + 1, by linarith, ?_⟩
  intro ρ H hρ hH a ha n N hn hbN Λ hΛ Mm hMm m v M L β hv hM hL hβ u hu hT
  -- the extensions of the components and their means
  choose Z g hZ hmean using fun i => hMm fun x => v x i
  have hT' : IsLayeredTest (b := b) (N := N) β L M (fun p => voltAverage p.cube.toSet Z) u := by
    have e : (fun p : InnerNode d b N => voltAverage p.cube.toSet Z) = nodeMean Mm v := by
      funext p
      ext i
      simp [voltAverage, hmean, nodeMean, mulVec, dotProduct]
    rw [e]; exact hT
  have hM0 : 0 ≤ M := (Real.sqrt_nonneg _).trans hM
  have hO := PatchTestsAux.unitCell_nondegenerate (0 : Fin d → ℤ)
  have hreg : ∀ j ≤ N, IsRegularMap (unitCell (0 : Fin d → ℤ)).toBox (u j) := fun j hj =>
    isRegularMap (hu j hj) (hT.isTest j hj) (by positivity) hL hM0
  -- (3.14)
  have hid := layers_identity h3 a₀ hreg hZ
  have hsub := pairing_sub_eq hΛ hZ fun i => memLp_trace h3 hO (hreg N le_rfl)
    (fun i => (hZ i).trace) i
  -- the contact term
  have hJ0 := contactPart_nonneg v g
  have hJ := contactPart_le hΛ hZ
  have hS : 0 ≤ energy Λ v := hJ0.trans hJ
  have hE : ρ * energy Λ v ≤ M ^ 2 := by
    rw [← energy_smul]
    exact (Real.sqrt_le_left hM0).1 hM
  have hκ : β * 2 ^ N * √(mesh n) ≤ β := by
    have := mul_le_mul_of_nonneg_left (two_pow_mul_sqrt_mesh_le hd hs hbN) hβ
    linarith
  have hA := areaNormSq_le_of_mean (hm ρ H hρ hH 0 a ha n hn Λ hΛ) hv
  rw [energy_smul] at hA
  have hD := contact_bound hd hκ (by positivity) (Real.sqrt_nonneg _) hL hM0 hH hc₃ hJ hA hE
    (abs_contact_term_le (fun i => (hZ i).trace.memL2) (hT.isTest N le_rfl) (by positivity) hM0)
  have b₁ := h1 ρ H hρ hH a ha n N hn hbN Λ hΛ m v M L β hv hM hL hβ Z g hZ u hu hT'
  have b₂ := h2 ρ H hρ hH a ha n N hn hbN Λ hΛ m v M L β hv hM hL hβ Z g hZ u hu hT'
  rw [energy_smul] at b₁ b₂
  rw [pairing_smul, energy_smul]
  exact final_bound hc₁ hc₂ hK hρ hH hL hβ hM0 hS (by rw [← hsub, ← hid]; ring) b₁ b₂ hD

theorem InteriorTestSmooth.proof : InteriorTestSmooth.Stmt :=
  InteriorTestSmooth.proof_of LayerVolume.proof LayerFlux.proof Composition.proof

end HDHC
