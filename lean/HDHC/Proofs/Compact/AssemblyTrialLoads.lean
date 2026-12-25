module

public import HDHC.Proofs.Compact.LastBounds
public import HDHC.Statements.Compact.TrialLoads

/-!
# The corrected loads of the trial from the named statements
-/

@[expose] public section

open MeasureTheory Matrix HDHC.CompactK2
open scoped ENNReal ContDiff

namespace HDHC

open TrialLoad

/-- **The corrected loads of C22**, from the statements that its proof uses. -/
theorem trialLoads_of (hRL : RandomLoads.Stmt) (hDC : DifferenceCost.Stmt)
    (hPP : PotentialPrice.Stmt) (hPM : PotentialMoments.Stmt) (hFR : FieldRegularity.Stmt)
    (hFB : FieldBounds.Stmt) (hdec : LevelDecay.Stmt) (hcomp : MeanComparison.Stmt) :
    TrialLoads.Stmt := by
  intro d 𝔟 E₀ β e η g Δ m₀ hd hκ hE₀ hβ hm₀ hη hη1 hΔ h1 h3 h4 hCB hG
  have hΔ1 : 3 * Δ - β * η ≤ 0 := by nlinarith
  have hΔ2 : 1 / 2 ≤ β - 3 * Δ := by linarith
  obtain ⟨N₀, hN₀, hmean⟩ := chain_mean hDC hPP hFR hFB hdec hcomp d 𝔟 E₀ β e η Δ m₀ hd hκ hE₀ hβ
    hm₀ hη hη1 h1 h3 hCB
  refine ⟨N₀, hN₀, fun N₁ hN₁ c E hc hE => ?_⟩
  obtain ⟨A, hA, hgeo⟩ := exists_list_geometry hdec hcomp d 𝔟 E₀ β e η Δ hd hE₀ hβ hη hη1 hΔ1 N₁
    c E hc hE
  obtain ⟨G₁, hG₁, hpt⟩ := pointwiseLoads_of hRL d 𝔟 E₀ β e m₀ hd hκ hE₀ hβ hm₀ hCB c E hc hE
  refine ⟨3 + A + G₁, by positivity, ?_⟩
  intro s a C₀ δ₁ M cw ha hδ₁ ρ χ hρ hχ δ hδ
  obtain ⟨C₁, hC₁, hmean⟩ := hmean N₁ hN₁ c E hc hE s a C₀ δ₁ M cw ha hδ₁ ρ χ hρ hχ (δ / 2)
    (by linarith)
  obtain ⟨p, hp, hmom⟩ := chain_moment hPM hPP hFR hFB hdec hcomp d 𝔟 E₀ β e η Δ m₀ hd hE₀ hβ hη
    hη1 hΔ1 hΔ2 N₁ c E hc hE s a C₀ δ₁ M cw ha hδ₁
  obtain ⟨M₁, hM₁, hmom⟩ := hmom ρ χ hρ hχ
  obtain ⟨C₂, hC₂, hlast⟩ := last_mean hFR hFB hdec hcomp d 𝔟 E₀ β e η g Δ m₀ hd hE₀ hβ hη hη1 hΔ1
    h4 hG N₁ c E hc hE s a C₀ δ₁ M cw ha hδ₁ ρ χ hρ hχ
  obtain ⟨p', hp', hlastm⟩ := last_moment hPM hFR hFB hdec hcomp d 𝔟 E₀ β e η Δ m₀ hd hE₀ hβ hη
    hη1 hΔ1 N₁ c E hc hE s a C₀ δ₁ M cw ha hδ₁
  obtain ⟨M₂, hM₂, hlastm⟩ := hlastm ρ χ hρ hχ
  choose C₃ hC₃ hpt₁ using fun N => hpt s N A (p / 2 - 1) M₁ C₁ δ hA (by linarith) hM₁ hC₁ hδ
  obtain ⟨C₄, hC₄, hpt₂⟩ := hpt s (N₁ - N₁ + 1) A (p' / 2 - 1) M₂ C₂ δ hA (by linarith) hM₂ hC₂ hδ
  set C₅ : ℝ := ∑ i ∈ Finset.range (N₁ + 2), C₃ i with hC₅
  have hC₅0 : 0 ≤ C₅ := Finset.sum_nonneg fun i _ => hC₃ i
  refine ⟨C₅ + C₄, by positivity, ?_⟩
  intro n S _ _ V K hn hK F m κ₀ T₀ G hml hT1 hTM hD hL b u₁ u₂ hb hu x₀ θ R X hθ
  have hU := hml.level.one_le
  have hU0 : 0 < F.U := by linarith
  have hprob := hml.cellEnv.isProbabilityMeasure
  have hgeo' := fun (l : ℕ) (hl : l ≤ N₁) =>
    hgeo n S V K hn hK hml.cellEnv F G hml.level hL l hl
  have hR0 : 0 < R := (hgeo' N₁ le_rfl).1
  have hdet : (R • F.A).det ≠ 0 := ((Level.posDef_A hml.level).smul hR0).det_pos.ne'
  have hbD : ∀ x k, tsupport ((X x).load k) ⊆ tsupport θ := fun x k =>
    closure_minimal (fun y hy => by
      by_contra h0
      exact hy ((X x).load_eq_zero h0 k)) (isClosed_tsupport _)
  have hone : ∀ k : Option (Fin N₁ × Bool),
      ∃ (y : Sample d S → Contact d n → ℝ) (j : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ),
        (∀ᵐ x ∂V.law, IsCorrection
          (cellsMeeting (ellipsoid x₀ (((2 * K) ^ (3 + A + G₁) * R) • F.A))) (y x) (j x)) ∧
        AEMeasurable (fun x => loadCost F x (F.U * R ^ 2)⁻¹ ((X x).load k) (y x) (j x)) V.law ∧
        ∫⁻ x, loadCost F x (F.U * R ^ 2)⁻¹ ((X x).load k) (y x) (j x) ∂V.law ≤
          lossFactor K F.U (C₅ + C₄) δ * volume (ellipsoid x₀ (R • F.A)) := by
    intro k
    rcases k with _ | ⟨i, ς⟩
    · obtain ⟨r1, r2, r3⟩ := hlast n S V K hn hK F m κ₀ T₀ G hml hT1 hTM hD hL b u₁ u₂ hb hu x₀ θ hθ
      obtain ⟨-, -, t1, t2, -⟩ := hgeo' N₁ le_rfl
      obtain ⟨y, j, q1, q2, q3⟩ := hpt₂ n S V K hn hK F (G N₁) m κ₀ R x₀ hml (hL.level N₁ le_rfl)
        (hL.isChainBelow le_rfl) hR0 t1 hdet t2 (fun x => (X x).load none) (tsupport θ) r2
        hθ.hasCompactSupport r1 (fun x => hbD x none) hθ.support
        (fun y k hk J => (r3 y k hk J).trans (by
          rw [lossFactor]
          refine ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (Real.rpow_nonneg (by linarith) _)
            (Real.one_le_rpow hU (by linarith)))))
        (fun y k hk J => by
          rw [add_sub_cancel]
          exact hlastm n S V K hn hK F m κ₀ T₀ G hml hT1 hTM hD hL b u₁ u₂ hb hu x₀ θ hθ y k hk J)
      refine ⟨y, j, q1, q2, q3.trans ?_⟩
      gcongr
      exact lossFactor_mono hK hU0.le (by linarith)
    · obtain ⟨r1, r2, r3⟩ := hmean n S V K hn hK F m κ₀ T₀ G hml hT1 hTM hD hL b u₁ u₂ hb hu x₀ θ hθ
        i ς
      have hi := i.2.le
      obtain ⟨-, -, t1, t2, -⟩ := hgeo' i hi
      obtain ⟨y, j, q1, q2, q3⟩ := hpt₁ (N₁ - i + 1) n S V K hn hK F (G i) m κ₀ R x₀ hml
        (hL.level i hi) (hL.isChainBelow hi) hR0 t1 hdet t2 (fun x => (X x).load (some (i, ς)))
        (tsupport θ) r2 hθ.hasCompactSupport r1 (fun x => hbD x _) hθ.support r3
        (fun y k hk J => by
          rw [add_sub_cancel]
          exact hmom n S V K hn hK F m κ₀ T₀ G hml hT1 hTM hD hL b u₁ u₂ hb hu x₀ θ hθ i ς y k hk J)
      refine ⟨y, j, q1, q2, q3.trans ?_⟩
      gcongr
      refine lossFactor_mono hK hU0.le ?_
      have := Finset.single_le_sum (f := C₃) (fun i _ => hC₃ i)
        (Finset.mem_range.2 (by omega : N₁ - (i : ℕ) + 1 < N₁ + 2))
      linarith
  choose y j q1 q2 q3 using hone
  exact ⟨fun x k => y k x, fun x k => j k x, ae_all_iff.2 q1, fun k => ⟨q2 k, q3 k⟩⟩

end HDHC
