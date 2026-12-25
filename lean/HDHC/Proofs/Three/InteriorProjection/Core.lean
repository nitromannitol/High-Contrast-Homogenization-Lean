module

public import HDHC.Proofs.Three.InteriorProjection.Assembly
public import HDHC.Proofs.Three.InteriorProjection.Near
public import HDHC.Proofs.Three.InteriorProjection.Variance

/-!
# The inequality for the variance of the projection

Helpers for `InteriorProjection.Stmt`: the pairing with the records of the walks, the split of the
starts and the bounds of the four sums give `V² ≤ (2 / t) B (…)`, with all the moments and
probabilities as hypotheses.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal

namespace HDHC.H7

open W8 CompactK2 CompactK10

variable {d n : ℕ} {S : Type} [MeasurableSpace S]

theorem sq_le_of_bounds [StandardBorelSpace S] {W : WalkEnv d n S} {s : WalkConst} {K U t : ℝ}
    (hd : 1 ≤ d) (hK : 1 ≤ K) (hU : 1 ≤ U) (ht : 1 ≤ t) (hW : W.IsEnvironment s K U)
    (hG : W.transpose.IsEnvironment s K U)
    {av cv : (Fin d → ℤ) → Vec d} {A : Mat d} {r rt τ Rb : ℝ} (h : Frame A r rt)
    (hτ : 1 ≤ τ) (hRb : 2 ≤ Rb) (hop : 2 * opNorm (r • A) ≤ Rb) (p x₀ : Vec d)
    (hac : ∀ z ∉ cellsIn x₀ (r • A), av z = 0 ∧ cv z = 0) {z₀ : Fin d → ℤ}
    (hz₀ : ∀ i, |(z₀ i : ℝ) - x₀ i| ≤ Rb / 2) (k k1 k2 : ℕ) {l : ℕ} (hl : 2 ≤ l)
    (ph : Fin d → ℤ) {G : Sample d S → ℝ}
    (hGm : Measurable[MeasurableSpace.comap (gridData l ph) inferInstance] G)
    (hGm' : Measurable G) (hG2 : MemLp G 2 W.law) (hG4 : Integrable (fun x => G x ^ 4) W.law)
    (hG0 : ∫ x, G x ∂W.law = 0)
    (hFG : ∫ x, W.observe U p t (.flux av cv) x * G x ∂W.law = ∫ x, G x ^ 2 ∂W.law)
    {BE I4 g8 Mh Mm M2 h0 cR : ℝ} (hBE : 0 ≤ BE) (hI4 : 0 ≤ I4) (hg8 : 0 ≤ g8) (hMh : 0 ≤ Mh)
    (hMm : 0 ≤ Mm) (hM2 : 0 ≤ M2) (hh0 : 0 ≤ h0) (hcR : 0 ≤ cR)
    (hen : ∫⁻ x, energyTerm W U t av cv x ∂W.law ≤ ENNReal.ofReal BE)
    (hgood : ∀ᵐ x ∂W.law, GoodSample W s U x)
    (hadm : ∀ᵐ x ∂W.law, (W.transpose.walk t x).IsAdmissible)
    (hrange : ∀ᵐ x ∂W.law, ∀ y, (W.transpose.walk t x).lexpect y (fun l' =>
      ENNReal.ofReal (rangeSize y l' ^ (2 * d + 4 + k))) ≤
        ENNReal.ofReal (cR * t ^ (2 * d + 4 + k)))
    (hI4' : (∫⁻ x, ENNReal.ofReal (G x ^ 4) ∂W.law) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal I4)
    (hI8 : (∫⁻ x, ENNReal.ofReal (G x ^ 8) ∂W.law) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (g8 ^ 2))
    (hex : ∑ q : FacePlace d n, ∫⁻ x, ENNReal.ofReal (W.mass x (0, q)) *
      (W.transpose.walk t x).prob (0, q) (exitSet ((τ * rt) • A) (0, q)) ∂W.law ≤
        ENNReal.ofReal h0)
    (hmass2 : ∀ z, lqNorm (2 : ℕ)
      (fun x => ENNReal.ofReal (faceSum z (W.mass x))) W.law ≤ ENNReal.ofReal M2)
    (hhit : ∀ j : Fin d → ℤ, lqNorm (2 * k1 + 2 : ℕ) (fun x => W.transpose.hitMass t
      (latticeNbhd (s.k + 2) (Set.Icc (fun i => l * j i + ph i)
        fun i => l * j i + ph i + l - 1)) x) W.law ≤ ENNReal.ofReal Mh)
    (hmassm : ∀ z, lqNorm (2 * k2 + 2 : ℕ)
      (fun x => ENNReal.ofReal (faceSum z (W.mass x))) W.law ≤ ENNReal.ofReal Mm)
    {Rl R' : ℝ} (hRl : 0 < Rl) (hR' : 0 < R') :
    let X := ∫ x, G x ^ 2 ∂W.law
    let N := cellsIn x₀ ((4 * τ * rt) • A)
    let Dc := cellsIn x₀ ((6 * τ * rt) • A)
    let Qb := Finset.Icc (cellBoxLo x₀ Rb) (cellBoxHi x₀ Rb)
    let Ab := nearBoxes l ph (Dc.biUnion fun w => latticeBox (max s.k 1) w)
    N ⊆ Dc →
    X ^ 2 ≤ 2 / t * BE *
      (9 * τ ^ 2 * rt ^ 2 * vecNormSq (A *ᵥ p) *
          ((R' * (8 * ((Nat.clog 2 Ab.card : ℝ) + 2) ^ 2 *
                (Rl * X + Ab.card * (Rl⁻¹) ^ k1 * I4 * Mh ^ (k1 + 1))) +
              N.card * (R'⁻¹) ^ k2 * I4 * Mm ^ (k2 + 1)) +
            N.card * √h0 * √M2 * g8) +
        vecNormSq p * ((d : ℝ) * Rb ^ 2) * (Qb.card * √h0 * √M2 * g8) +
        vecNormSq p * (d : ℝ) * 2 ^ (2 * d + 4 + k) * (Rb ^ k)⁻¹ * (Rb ^ 2)⁻¹ * 3 ^ (2 * d) *
          (cR * t ^ (2 * d + 4 + k) * (latticeSum d).toReal * M2 * I4)) := by
  intro X N Dc Qb Ab hNsub
  have := hW.isProbabilityMeasure
  have ht0 : 0 < t := by linarith
  have eL : W.transpose.law = W.law := rfl
  have eM : W.transpose.mass = W.mass := rfl
  have hX0 : 0 ≤ X := integral_nonneg fun x => sq_nonneg _
  have hGi : Integrable G W.law := hG2.integrable one_le_two
  set LS : ℝ := (latticeSum d).toReal with hLS
  have hLS0 : 0 ≤ LS := ENNReal.toReal_nonneg
  set μ : ℝ := (Nat.clog 2 Ab.card : ℝ) + 2 with hμ
  have hm : ∀ᵐ x ∂W.transpose.law, ∀ y, contactArea d n ≤ W.transpose.mass x y :=
    hgood.mono fun x hx y => hx.mass.area_le y
  have hm0 : ∀ᵐ x ∂W.transpose.law, ∀ y, 0 ≤ W.transpose.mass x y :=
    hgood.mono fun x hx y => hx.mass_nonneg y
  -- the pairing
  obtain ⟨Ξ, _, ν, _, P, path, hR, hlawP, hsq⟩ := sq_variance_le (W := W) (s := s)
    (K := K) (U := U) (t := t) hd hK hU ht hW (a := av) (c := cv)
    (B := cellsIn x₀ (r • A)) hac p x₀ hGm' hG2
  rw [hFG] at hsq
  have hlawP' : ∀ y, ∀ᵐ x ∂W.transpose.law, ∀ l', ν {ξ | (path y ((P y).record ξ x)).flatten =
      l'} = (W.transpose.walk t x).pathWeight y l' := hlawP
  have hsplit := sum_split_le (E := W.transpose) (s := s) (K := K) (U := U) (t := t) hR hG
    h hd hτ hRb hop p x₀ hz₀ k G
  simp only [eL, eM] at hsplit
  -- the exits
  have hexN : ∀ A' : Finset (Fin d → ℤ), ∑ y ∈ A' ×ˢ (Finset.univ : Finset (FacePlace d n)),
        ∫⁻ q, ENNReal.ofReal (W.mass q.2 y) *
          ((exitSet ((τ * rt) • A) y).indicator 1 (recPath P path y q) *
            ENNReal.ofReal (recProj ν W.law P G y q ^ 2)) ∂ν.prod W.law ≤
      ENNReal.ofReal (A'.card * √h0 * √M2 * g8) := fun A' =>
    sum_exit_le (E := W.transpose) (s := s) (K := K) (U := U) (t := t) hR hG hadm
      hlawP' hm0 hGm' hGi hG4 A' ((τ * rt) • A) hh0 hM2 hg8 hex hmass2 hI8
  -- the far starts
  have hfar := tsum_far_le (E := W.transpose) (s := s) (K := K) (U := U) (t := t) hR hG hadm
    hlawP' hm0 hGm' hGi hG2.integrable_sq (j := 2 * d + 4 + k)
    (c := ENNReal.ofReal (cR * t ^ (2 * d + 4 + k))) hrange z₀ (M := ENNReal.ofReal M2) hmass2
  simp only [eL, eM] at hfar
  have hfar' : ∑' y : Contact d n, farCellWeight z₀ y.1 *
        ∫⁻ q, ENNReal.ofReal (W.mass q.2 y) *
          (ENNReal.ofReal (rangeSize y (recPath P path y q) ^ (2 * d + 4 + k)) *
            ENNReal.ofReal (recProj ν W.law P G y q ^ 2)) ∂ν.prod W.law ≤
      ENNReal.ofReal (cR * t ^ (2 * d + 4 + k) * LS * M2 * I4) := by
    refine hfar.trans ?_
    have h1 : latticeSum d = ENNReal.ofReal LS :=
      (ENNReal.ofReal_toReal (latticeSum_ne_top d)).symm
    have h2 : 0 ≤ cR * t ^ (2 * d + 4 + k) := mul_nonneg hcR (pow_nonneg ht0.le _)
    rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg h2 hLS0) hM2),
      ENNReal.ofReal_mul (mul_nonneg h2 hLS0), ENNReal.ofReal_mul h2, h1]
    refine le_of_le_of_eq (mul_le_mul' le_rfl (mul_le_mul' le_rfl
      (mul_le_mul' le_rfl hI4'))) ?_
    ring
  -- the near starts
  obtain ⟨g, hg, hgeq⟩ := Measurable.exists_eq_measurable_comp (f := gridData l ph) hGm
  have hgY : (fun x => g (gridData l ph x)) = G := hgeq.symm
  have hgx : ∀ x, g (gridData l ph x) = G x := fun x => congrFun hgY x
  have hRl' : 0 < Rl.toNNReal := Real.toNNReal_pos.2 hRl
  have hR'' : 0 < R'.toNNReal := Real.toNNReal_pos.2 hR'
  have hnear := sum_near_le (E := W.transpose) (s := s) (K := K) (U := U) (t := t) hR hd hG
    hadm hm hl ph hNsub hg (by rw [hgY]; exact hG2) (by simp only [hgx]; exact hG4)
    (by rw [hgY]; exact hG0) hRl' hR'' k1 k2 (Mh := ENNReal.ofReal Mh)
    (Mm := ENNReal.ofReal Mm) ENNReal.ofReal_ne_top hhit hmassm
  simp only [hgx, eL, eM] at hnear
  set T1 : ℝ := R' * (8 * μ ^ 2 * (Rl * X + Ab.card * (Rl⁻¹) ^ k1 * I4 * Mh ^ (k1 + 1))) +
      N.card * (R'⁻¹) ^ k2 * I4 * Mm ^ (k2 + 1) with hT1d
  have hA1 : 0 ≤ (Ab.card : ℝ) * (Rl⁻¹) ^ k1 * I4 * Mh ^ (k1 + 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (inv_nonneg.2 hRl.le) _)) hI4) (pow_nonneg hMh _)
  have hN1 : 0 ≤ (N.card : ℝ) * (R'⁻¹) ^ k2 * I4 * Mm ^ (k2 + 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (inv_nonneg.2 hR'.le) _)) hI4) (pow_nonneg hMm _)
  have hHX : 0 ≤ Rl * X := mul_nonneg hRl.le hX0
  have h8μ : 0 ≤ 8 * μ ^ 2 := by positivity
  have hT10 : 0 ≤ T1 := add_nonneg (mul_nonneg hR'.le (mul_nonneg h8μ (add_nonneg hHX hA1))) hN1
  have hnear' : ∑ y ∈ N ×ˢ (Finset.univ : Finset (FacePlace d n)),
        ∫⁻ q, ENNReal.ofReal (W.mass q.2 y) *
          ((stays Dc y).indicator 1 (recPath P path y q) *
            ENNReal.ofReal (recProj ν W.law P G y q ^ 2)) ∂ν.prod W.law ≤
      ENNReal.ofReal T1 := by
    refine hnear.trans ?_
    have hsqX : ∫⁻ x, ENNReal.ofReal (G x ^ 2) ∂W.law = ENNReal.ofReal X :=
      (ofReal_integral_eq_lintegral_ofReal hG2.integrable_sq
        (Filter.Eventually.of_forall fun x => sq_nonneg _)).symm
    have hμ' : (((1 + Nat.clog 2 Ab.card : ℕ)) : ℝ) + 1 = μ := by
      rw [hμ]
      push_cast
      ring
    rw [show nearBoxes l ph (Dc.biUnion fun w => latticeBox (max s.k 1) w) = Ab from rfl,
      hμ', hsqX]
    refine le_trans (add_le_add (mul_le_mul' le_rfl (mul_le_mul' le_rfl (add_le_add le_rfl
      (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' hI4' le_rfl))))))
      (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' hI4' le_rfl)))) (le_of_eq ?_)
    have e1' : ((R'.toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal R' := rfl
    have e2' : ((Rl.toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal Rl := rfl
    have q1 : 0 ≤ I4 * Mh ^ (k1 + 1) := mul_nonneg hI4 (pow_nonneg hMh _)
    have q2 : 0 ≤ I4 * Mm ^ (k2 + 1) := mul_nonneg hI4 (pow_nonneg hMm _)
    have q3 : 0 ≤ (Rl⁻¹) ^ k1 * (I4 * Mh ^ (k1 + 1)) :=
      mul_nonneg (pow_nonneg (inv_nonneg.2 hRl.le) _) q1
    have q4 : 0 ≤ (R'⁻¹) ^ k2 * (I4 * Mm ^ (k2 + 1)) :=
      mul_nonneg (pow_nonneg (inv_nonneg.2 hR'.le) _) q2
    have q5 : 0 ≤ (Ab.card : ℝ) * ((Rl⁻¹) ^ k1 * (I4 * Mh ^ (k1 + 1))) :=
      mul_nonneg (Nat.cast_nonneg _) q3
    have q6 : 0 ≤ Rl * X + Ab.card * ((Rl⁻¹) ^ k1 * (I4 * Mh ^ (k1 + 1))) := add_nonneg hHX q5
    rw [e1', e2', ← ENNReal.ofReal_inv_of_pos hRl, ← ENNReal.ofReal_inv_of_pos hR',
      ← ENNReal.ofReal_natCast Ab.card, ← ENNReal.ofReal_natCast N.card,
      ← ENNReal.ofReal_pow (inv_nonneg.2 hRl.le), ← ENNReal.ofReal_pow (inv_nonneg.2 hR'.le),
      ← ENNReal.ofReal_pow hMh, ← ENNReal.ofReal_pow hMm,
      ← ENNReal.ofReal_mul hI4, ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.2 hRl.le) _),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul hRl.le,
      ← ENNReal.ofReal_add hHX q5, ← ENNReal.ofReal_mul h8μ, ← ENNReal.ofReal_mul hR'.le,
      ← ENNReal.ofReal_mul hI4, ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.2 hR'.le) _),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_add (mul_nonneg hR'.le (mul_nonneg h8μ q6))
        (mul_nonneg (Nat.cast_nonneg _) q4), hT1d]
    congr 1
    ring
  -- the sum over the starts
  set T2 : ℝ := N.card * √h0 * √M2 * g8 with hT2d
  set T3 : ℝ := Qb.card * √h0 * √M2 * g8 with hT3d
  set T4 : ℝ := cR * t ^ (2 * d + 4 + k) * LS * M2 * I4 with hT4d
  have hT20 : 0 ≤ T2 := mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) hg8
  have hT30 : 0 ≤ T3 := mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) hg8
  have hT40 : 0 ≤ T4 := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hcR
    (pow_nonneg ht0.le _)) hLS0) hM2) hI4
  set c1' : ℝ := 9 * τ ^ 2 * rt ^ 2 * vecNormSq (A *ᵥ p) with hc1'
  set c2' : ℝ := vecNormSq p * ((d : ℝ) * Rb ^ 2) with hc2'
  set c3' : ℝ := vecNormSq p * (d : ℝ) * 2 ^ (2 * d + 4 + k) * (Rb ^ k)⁻¹ * (Rb ^ 2)⁻¹ *
    3 ^ (2 * d) with hc3'
  have hRb0 : 0 < Rb := by linarith
  have hpn0 := vecNormSq_nonneg p
  have hc10 : 0 ≤ c1' := by
    have := vecNormSq_nonneg (A *ᵥ p)
    positivity
  have hc20 : 0 ≤ c2' := by positivity
  have hc30 : 0 ≤ c3' := by positivity
  have hsum := hsplit.trans (add_le_add (add_le_add (mul_le_mul' le_rfl
    (add_le_add hnear' (hexN N))) (mul_le_mul' le_rfl (hexN Qb))) (mul_le_mul' le_rfl hfar'))
  have a1 : 0 ≤ c1' * (T1 + T2) := mul_nonneg hc10 (add_nonneg hT10 hT20)
  have a2 : 0 ≤ c2' * T3 := mul_nonneg hc20 hT30
  have a3 : 0 ≤ c3' * T4 := mul_nonneg hc30 hT40
  rw [← ENNReal.ofReal_add hT10 hT20, ← ENNReal.ofReal_mul hc10, ← ENNReal.ofReal_mul hc20,
    ← ENNReal.ofReal_mul hc30, ← ENNReal.ofReal_add a1 a2,
    ← ENNReal.ofReal_add (add_nonneg a1 a2) a3] at hsum
  have h1 := hsq.trans (mul_le_mul' le_rfl (mul_le_mul' hen hsum))
  rw [Real.enorm_eq_ofReal hX0, ← ENNReal.ofReal_pow hX0, ← ENNReal.ofReal_mul hBE,
    ← ENNReal.ofReal_mul (by positivity)] at h1
  have h3 : 0 ≤ 2 / t * BE * (c1' * (T1 + T2) + c2' * T3 + c3' * T4) :=
    mul_nonneg (mul_nonneg (by positivity) hBE) (add_nonneg (add_nonneg a1 a2) a3)
  refine (ENNReal.ofReal_le_ofReal_iff h3).1 (h1.trans_eq ?_)
  congr 1
  rw [div_eq_mul_inv 2 t]
  ring

end HDHC.H7
