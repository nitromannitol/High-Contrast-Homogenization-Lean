module

public import HDHC.Proofs.Compact.LocalMeasurement.Deterministic
public import HDHC.Proofs.Compact.LocalMeasurement.Poly

/-!
# The factor of the estimate is polynomial

Helper of `LocalMeasurement.Stmt` (node C17a). With the constants of one cell, of the cut-off, of
the chain and of C14, C15 and the good patches, the factor of the estimate for one sample is at most
`Λ^C t^δ`.
-/

public section

namespace HDHC.K11

theorem isPoly_estimate {d h N : ℕ} {Cc κ CS cS A δ C14S C15S CgS cs cI cP cmp δ' : ℝ}
    (hCc0 : 0 ≤ Cc) (hκ0 : 0 ≤ κ) (hCS0 : 0 ≤ CS) (hcS0 : 0 ≤ cS) (hA : 0 ≤ A) (hδ : 0 < δ)
    (hC14S0 : 0 ≤ C14S) (hC15S0 : 0 ≤ C15S) (hCgS0 : 0 ≤ CgS) (hcs0 : 0 ≤ cs) (hcI0 : 0 ≤ cI)
    (hcP0 : 0 ≤ cP) (hcmp : 0 ≤ cmp)
    (hsm : δ' * cP ≤ δ / 8 ∧ δ' * cs ≤ δ / 4 ∧ δ' * cI ≤ δ / 4 ∧ δ' ≤ δ / 8) :
    IsPoly δ fun Λ t => estimateFactor d (cs * (Λ ^ CgS * t ^ δ') ^ cs) (Λ ^ (κ / 2)) Cc
      (Λ ^ (A / 2)) ((cI * (Λ ^ CgS * t ^ δ') ^ cI) ^ 2 * 5 ^ d)
      (costFactor d h N Cc (Λ ^ (κ / 2)) (cP * (Λ ^ CgS * t ^ δ') ^ cP)
        (Λ ^ C14S * t ^ (δ / 8)) (Λ ^ C15S * t ^ (δ / 8)) (Λ ^ (2 * CS) * t ^ (δ / 4))
        (Λ ^ (2 * CS)) (cmp ^ N) (Λ ^ (2 * cS)) (Λ ^ CgS * t ^ δ')) := by
  set Λz : ℝ → ℝ → ℝ := fun Λ t => Λ ^ CgS * t ^ δ' with hΛz
  set Mf : ℝ → ℝ → ℝ := fun Λ t => cs * Λz Λ t ^ cs with hMf
  set PIf : ℝ → ℝ → ℝ := fun Λ t => cI * Λz Λ t ^ cI with hPIf
  set cUf : ℝ → ℝ → ℝ := fun Λ t => cP * Λz Λ t ^ cP with hcUf
  set kf : ℝ → ℝ → ℝ := fun Λ _ => Λ ^ (κ / 2) with hkf
  set PXf : ℝ → ℝ → ℝ := fun Λ t => Λ ^ C14S * t ^ (δ / 8) with hPXf
  set PYf : ℝ → ℝ → ℝ := fun Λ t => Λ ^ C15S * t ^ (δ / 8) with hPYf
  set PSf : ℝ → ℝ → ℝ := fun Λ t => Λ ^ (2 * CS) * t ^ (δ / 4) with hPSf
  set PMf : ℝ → ℝ → ℝ := fun Λ _ => Λ ^ (2 * CS) with hPMf
  set c2f : ℝ → ℝ → ℝ := fun Λ _ => Λ ^ (2 * cS) with hc2f
  set PAf : ℝ → ℝ → ℝ := fun Λ _ => Λ ^ (A / 2) with hPAf
  set PQf : ℝ → ℝ → ℝ := fun Λ t => costFactor d h N Cc (kf Λ t) (cUf Λ t) (PXf Λ t)
    (PYf Λ t) (PSf Λ t) (PMf Λ t) (cmp ^ N) (c2f Λ t) (Λz Λ t) with hPQf
  change IsPoly δ fun Λ t => estimateFactor d (Mf Λ t) (kf Λ t) Cc (PAf Λ t)
    (PIf Λ t ^ 2 * 5 ^ d) (PQf Λ t)
  have hdr : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have pz : IsPoly δ' Λz := (IsPoly.lam hCgS0).zmul (IsPoly.tpow δ')
  have pzr : ∀ p : ℝ, 0 ≤ p → IsPoly (δ' * p) fun Λ t => Λz Λ t ^ p := fun p hp => pz.rpow hp
  have pM : IsPoly (δ' * cs) Mf := (IsPoly.const hcs0).zmul (pzr cs hcs0)
  have pPI : IsPoly (δ' * cI) PIf := (IsPoly.const hcI0).zmul (pzr cI hcI0)
  have pcU : IsPoly (δ' * cP) cUf := (IsPoly.const hcP0).zmul (pzr cP hcP0)
  have pk : IsPoly 0 kf := IsPoly.lam (by positivity)
  have pPX : IsPoly (δ / 8) PXf := (IsPoly.lam hC14S0).zmul (IsPoly.tpow _)
  have pPY : IsPoly (δ / 8) PYf := (IsPoly.lam hC15S0).zmul (IsPoly.tpow _)
  have pPS : IsPoly (δ / 4) PSf := (IsPoly.lam (by positivity)).zmul (IsPoly.tpow _)
  have pPM : IsPoly 0 PMf := IsPoly.lam (by positivity)
  have pc2 : IsPoly 0 c2f := IsPoly.lam (by positivity)
  have pPA : IsPoly 0 PAf := IsPoly.lam (by positivity)
  have hδ0 := hδ.le
  have cst : ∀ x : ℝ, 0 ≤ x → IsPoly 0 fun _ _ => x := fun x hx => IsPoly.const hx
  -- the factor of the cost
  have pPQ : IsPoly (δ / 2) PQf := by
    have pflat : IsPoly (δ / 2) fun Λ t => cUf Λ t * (1 + 2 * d) * kf Λ t ^ 2 * d * Cc ^ 2 *
        PYf Λ t * c2f Λ t := by
      have h1 := ((((((pcU.mul0 (cst (1 + 2 * d) (by positivity))).mul0
        ((pk.pow 2).mono (by simp))).mul0 (cst d hdr)).mul0 (cst (Cc ^ 2) (sq_nonneg _))).mul
        pPY).mul0 pc2)
      exact h1.mono (by linarith only [hsm.1, hδ0])
    have pR : IsPoly 0 fun Λ t => (PMf Λ t * √d) ^ (2 * (h)) *
        (d : ℝ) ^ (2 * (h)) := by
      have h1 := ((pPM.mul0 (cst (√d) (Real.sqrt_nonneg _))).pow (2 * (h))).mul0
        (cst ((d : ℝ) ^ (2 * (h))) (by positivity))
      exact h1.mono (by simp)
    have pnum := cst (numIdx d (h) : ℝ) (Nat.cast_nonneg _)
    have pa : IsPoly (δ / 8) fun Λ t => (numIdx d (h) : ℝ) *
        (2 + (2 * PYf Λ t + PXf Λ t) * c2f Λ t) :=
      pnum.zmul ((cst 2 zero_le_two).add0
        ((((cst 2 zero_le_two).zmul pPY).add pPX).mul0 pc2) (by positivity))
    have pb : IsPoly (δ / 8 * 3) fun Λ t => 2 * (numIdx d (h) : ℝ) *
        (PYf Λ t + PXf Λ t + PSf Λ t * (PYf Λ t + (PMf Λ t * √d) ^ (2 * (h)) *
          (d : ℝ) ^ (2 * (h)) * PXf Λ t)) * c2f Λ t := by
      have h1 : IsPoly (δ / 8) fun Λ t => PYf Λ t + (PMf Λ t * √d) ^ (2 * (h)) *
          (d : ℝ) ^ (2 * (h)) * PXf Λ t := pPY.add (pR.zmul pPX)
      have h2 : IsPoly (δ / 8 * 3) fun Λ t => PSf Λ t * (PYf Λ t +
          (PMf Λ t * √d) ^ (2 * (h)) * (d : ℝ) ^ (2 * (h)) * PXf Λ t) :=
        (pPS.mul h1).mono (by linarith only)
      have h3 := ((pPY.add pPX).mono (by linarith only [hδ0] : δ / 8 ≤ δ / 8 * 3)).add h2
      have h4 := (((cst 2 zero_le_two).mul0
        (cst (numIdx d (h) : ℝ) (Nat.cast_nonneg _))).zmul h3).mul0 pc2
      exact h4
    have pk' : IsPoly (δ / 8 * 3) fun Λ t => cmp ^ N *
        ((numIdx d (h) : ℝ) * (2 + (2 * PYf Λ t + PXf Λ t) * c2f Λ t) +
          2 * (numIdx d (h) : ℝ) * (PYf Λ t + PXf Λ t + PSf Λ t * (PYf Λ t +
            (PMf Λ t * √d) ^ (2 * (h)) * (d : ℝ) ^ (2 * (h)) * PXf Λ t)) *
            c2f Λ t) :=
      (cst (cmp ^ N) (pow_nonneg hcmp _)).zmul
        ((pa.mono (by linarith only [hδ0])).add pb)
    have psum : IsPoly (δ / 2) fun Λ t => ((N : ℝ) + 1) *
        (Λz Λ t * ((16 * d + 1) ^ d : ℕ) * (numIdx d (h) : ℝ) ^ 2 * d *
          (Cc * 2 ^ (h)) ^ 2 * (cmp ^ N *
        ((numIdx d (h) : ℝ) * (2 + (2 * PYf Λ t + PXf Λ t) * c2f Λ t) +
          2 * (numIdx d (h) : ℝ) * (PYf Λ t + PXf Λ t + PSf Λ t * (PYf Λ t +
            (PMf Λ t * √d) ^ (2 * (h)) * (d : ℝ) ^ (2 * (h)) * PXf Λ t)) *
            c2f Λ t))) := by
      have h1 := (((pz.mul0 (cst ((16 * d + 1) ^ d : ℕ) (Nat.cast_nonneg _))).mul0
        (cst ((numIdx d (h) : ℝ) ^ 2) (sq_nonneg _))).mul0 (cst d hdr)).mul0
        (cst ((Cc * 2 ^ (h)) ^ 2) (sq_nonneg _))
      have h2 := (cst ((N : ℝ) + 1) (by positivity)).zmul (h1.mul pk')
      exact h2.mono (by linarith only [hsm.2.2.2])
    have h1 := ((cst ((N : ℝ) + 2) (by positivity)).zmul pflat).add
      ((cst (2 * ((N : ℝ) + 2)) (by positivity)).zmul psum)
    exact h1
  -- the factor of the estimate
  have ple : ∀ {a : ℝ} {f : ℝ → ℝ → ℝ}, IsPoly a f → a ≤ δ → IsPoly δ f := fun h ha => h.mono ha
  have pM2 : IsPoly (δ / 2) fun Λ t => Mf Λ t ^ 2 :=
    (pM.pow 2).mono (by push_cast; linarith only [hsm.2.1])
  have pk2 : IsPoly 0 fun Λ t => kf Λ t ^ 2 := (pk.pow 2).mono (by simp)
  have pPA2 : IsPoly 0 fun Λ t => PAf Λ t ^ 2 := (pPA.pow 2).mono (by simp)
  have pE : IsPoly (δ / 2) fun Λ t => PIf Λ t ^ 2 * 5 ^ d :=
    ((pPI.pow 2).mul0 (cst ((5 : ℝ) ^ d) (by positivity))).mono
      (by push_cast; linarith only [hsm.2.2.1])
  have pCc := cst Cc hCc0
  have pdd := cst (d : ℝ) hdr
  have psd := cst (√d) (Real.sqrt_nonneg _)
  have t1 : IsPoly δ fun Λ t => ((d : ℝ) + 4) * Mf Λ t ^ 2 * Cc * kf Λ t * PAf Λ t := by
    have h1 := ((((cst ((d : ℝ) + 4) (by positivity)).zmul pM2).mul0 pCc).mul0 pk).mul0 pPA
    exact ple h1 (by linarith only [hδ0])
  have t2 : IsPoly δ fun Λ t => √(2 * Mf Λ t) * Cc * kf Λ t ^ 2 * PAf Λ t * d := by
    have h1 := ((((((cst 2 zero_le_two).zmul pM).sqrt).mul0 pCc).mul0 pk2).mul0 pPA).mul0 pdd
    exact ple h1 (by linarith only [hsm.2.1, hδ0])
  have t3 : IsPoly δ fun Λ t => 3 * √(PQf Λ t) := by
    have h1 := (cst 3 (by norm_num)).zmul pPQ.sqrt
    exact ple h1 (by linarith only [hδ0])
  have t4 : IsPoly δ fun Λ t => kf Λ t * √d * Cc * PAf Λ t * (PIf Λ t ^ 2 * 5 ^ d) := by
    have h1 := (((pk.mul0 psd).mul0 pCc).mul0 pPA).zmul pE
    exact ple h1 (by linarith only [hδ0])
  have t5 : IsPoly δ fun Λ t => kf Λ t ^ 2 * √d * Cc *
      (PAf Λ t ^ 2 * (PIf Λ t ^ 2 * 5 ^ d) + PAf Λ t * √(PIf Λ t ^ 2 * 5 ^ d)) := by
    have h1 := ((pk2.mul0 psd).mul0 pCc).zmul
      ((pPA2.zmul pE).add (pPA.zmul (pE.sqrt.mono (by linarith only [hδ0]))))
    exact ple h1 (by linarith only [hδ0])
  have h1 := (cst 2 zero_le_two).zmul (((t1.add t2).add t3).add
    ((cst (10 * (d : ℝ)) (by positivity)).zmul (t4.add t5)))
  exact h1

end HDHC.K11
