module

public import HDHC.Statements.CellFour.RecoveredChild
import HDHC.Proofs.CellFour.NodeCubes.Points
import HDHC.Proofs.CellFour.RecoveredChild.Blocks
import HDHC.Proofs.Network.CyclicPotential
import HDHC.Proofs.Network.PerturbedMinimizer

/-!
# Proof of `RecoveredChild.Stmt`

Target: `RecoveredChild.Stmt` ((4.8), (4.9); Proposition `c:p4.1i`, Steps 3 and 4 for one child).
The blocks `(c, h)` of a voltage are joined to one voltage; then `CyclicPotential.proof` gives `𝓗`
and `PerturbedMinimizer.proof` the minimizers, with the parameter `(x, k)` or `(x, 0)`.
-/

public section

open Matrix

namespace HDHC

open RecoveredChild in
theorem RecoveredChild.proof : RecoveredChild.Stmt := by
  classical
  intro d n b N mc mh k B l hB hl hk D y hD hload
  have hB0 : 0 < B := by linarith
  have hBi : 0 < B⁻¹ := inv_pos.2 hB0
  have hB4 : B⁻¹ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) hB
  have hpt := NodeCubes.vertexPoint_mem (d := d) (n := n) (b := b) (N := N)
  obtain ⟨Φ, hΦ⟩ := hD.isTest.isGradient
  let g : closedCell d × ℕ → Volt (mc + mh) → Volt (mc + mh) := fun y a =>
    join (D.G y.1 (fst a)) (if k ≤ y.2 then B⁻¹ • mulV (fun α => D.ℓ α y.1) (snd a) else 0)
  let Ψ : closedCell d × ℕ → Volt (mc + mh) → ℝ := fun y a =>
    Φ y.1 (fst a) + if k ≤ y.2 then B⁻¹ * (1 / 2 * ∑ i, D.ℓ i y.1 * (snd a) i ^ 2) else 0
  have hg : ∀ y a, HasGradientAt (Ψ y) (g y a) a := by
    intro y a
    have h1 := hΦ y.1 y.1.2 (fst a)
    rw [hasGradientAt_iff_hasFDerivAt] at h1 ⊢
    have h1' := h1.comp a (fstL (p := mc) (q := mh)).hasFDerivAt
    by_cases h : k ≤ y.2
    · have h2 := hasGradientAt_mulV (fun α => D.ℓ α y.1) (snd a)
      rw [hasGradientAt_iff_hasFDerivAt] at h2
      have h2' := (h2.comp a (sndL (p := mc) (q := mh)).hasFDerivAt).const_mul B⁻¹
      have := h1'.add h2'
      simp only [Ψ, g, h, ite_true]
      refine this.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
      simp only [InnerProductSpace.toDual_apply_apply, _root_.add_apply,
        ContinuousLinearMap.comp_apply, _root_.smul_apply, inner_split, fst_join,
        snd_join, inner_smul_left, smul_eq_mul]
      rfl
    · simp only [Ψ, g, h, ite_false, add_zero]
      refine h1'.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
      simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply, inner_split,
        fst_join, snd_join, inner_zero_left, add_zero]
      rfl
  have mabs : ∀ x : closedCell d, ∀ α, |D.ℓ α x| ≤ 1 := fun x α => (hD.isMultiplier α).abs_le x x.2
  have hlip : ∀ y a b, ‖g y a - g y b‖ ≤ 1 / 4 * ‖a - b‖ := by
    intro y a b
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [norm_split, mul_pow, norm_split (a - b), mul_add]
    refine add_le_add ?_ ?_
    · have := hD.isTest.lipschitz y.1 y.1.2 (fst a) (fst b)
      rw [← mul_pow]
      simpa only [g, fst_sub, fst_join] using pow_le_pow_left₀ (norm_nonneg _) this 2
    · rw [← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      by_cases h : k ≤ y.2
      · simp only [g, h, ite_true, snd_sub, snd_join, ← smul_sub, mulV_sub, norm_smul,
          Real.norm_of_nonneg hBi.le]
        have := norm_mulV_le zero_le_one (mabs y.1) (snd a - snd b)
        rw [one_mul] at this
        exact mul_le_mul hB4 this (norm_nonneg _) (by norm_num)
      · simp only [g, h, ite_false, snd_sub, snd_join, sub_self, norm_zero]; positivity
  -- the potential
  let f : RefinedVertex d n b N → Volt (mc + mh) := fun v => join (D.fc v) (D.fh v)
  let θ : RefinedVertex d n b N → Volt (mc + mh) := fun v =>
    join (y v + D.G v.point (D.fc v)) (B⁻¹ • D.product v)
  obtain ⟨H, hH, hsub⟩ := CyclicPotential.proof (RefinedVertex d n b N) (mc + mh) f θ (by
    intro σ
    refine le_of_eq_of_le ?_ (hload σ)
    simp only [NodeTest.load, pairing, ← Finset.sum_add_distrib, ← mul_add, inner_split, f, θ,
      fst_add, snd_add, fst_join, snd_join, add_assoc])
  obtain ⟨u, φ, -, -, h1, h2, h3, h4⟩ :=
    PerturbedMinimizer.proof (mc + mh) H hH (closedCell d × ℕ) Ψ g hg hlip
  let w : ℕ → Vec d → Volt mc → Volt (mc + mh) := fun j x q =>
    if hx : x ∈ closedCell d then u (⟨x, hx⟩, if k ≤ j then k else 0) (join q 0) else 0
  have hw : ∀ j x (hx : x ∈ closedCell d) q,
      w j x q = u (⟨x, hx⟩, if k ≤ j then k else 0) (join q 0) := fun j x hx q => by simp [w, hx]
  have idx : ∀ j, (k ≤ if k ≤ j then k else 0) ↔ k ≤ j := by
    intro j; split_ifs with h <;> simp [h]; omega
  -- the value at a terminal or node
  have val : ∀ j v, (k ≤ j ∨ D.fh v = 0) → w j v.point (y v) = f v := by
    intro j v hj
    rw [hw j _ (hpt v)]
    refine h4 _ _ _ fun z => ?_
    have : join (y v) 0 + g (⟨v.point, hpt v⟩, if k ≤ j then k else 0) (f v) = θ v := by
      refine ext_split (by simp only [g, θ, f, fst_add, fst_join]) ?_
      by_cases h : k ≤ j
      · have e : B⁻¹ • mulV (fun α => D.ℓ α v.point) (D.fh v) = B⁻¹ • D.product v := rfl
        simp only [g, θ, f, h, ite_true, le_refl, snd_add, snd_join, zero_add, e]
      · have h0 := hj.resolve_left h
        have e : B⁻¹ • D.product v = 0 := by
          ext α; simp [NodeTest.product, h0]
        have hk0 : ¬ k ≤ 0 := fun h' => h (h'.trans (Nat.zero_le _))
        simp only [g, θ, f, h, hk0, ite_false, snd_add, snd_join, add_zero, e]
    rw [this]; exact hsub v z
  have nrm : ∀ v : Volt (mc + mh), √(‖fst v‖ ^ 2 + ‖snd v‖ ^ 2) = ‖v‖ := fun v => by
    rw [← norm_split, Real.sqrt_sq (norm_nonneg _)]
  have njoin : ∀ q q' : Volt mc, ‖(join q 0 : Volt (mc + mh)) - join q' 0‖ = ‖q - q'‖ := by
    intro q q'
    rw [← nrm]; simp
  refine ⟨fun j x q => fst (w j x q), fun j x q => snd (w j x q), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j x hx q q'
    rw [← fst_sub, ← snd_sub, ← norm_split, hw j x hx, hw j x hx, ← njoin]
    exact pow_le_pow_left₀ (norm_nonneg _) (h1 _ _ _) 2
  · intro j
    refine ⟨fun x q => if hx : x ∈ closedCell d then
      φ (⟨x, hx⟩, if k ≤ j then k else 0) (join q 0) else 0, fun x hx q => ?_⟩
    simp only [hx, dite_true, hw j x hx]
    have := h2 (⟨x, hx⟩, if k ≤ j then k else 0) (join q 0)
    rw [hasGradientAt_iff_hasFDerivAt] at this ⊢
    have := HasFDerivAt.comp q (g := φ (⟨x, hx⟩, if k ≤ j then k else 0))
      (f := (inlL (p := mc) (q := mh))) this inlL.hasFDerivAt
    refine this.congr_fderiv (ContinuousLinearMap.ext fun z => ?_)
    simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply]
    change inner ℝ _ (join z 0) = _
    simp [inner_split]
  · intro j hj v
    simp only [val j v (Or.inl hj), f, fst_join, snd_join, and_self]
  · intro j p hp
    have := val j (Sum.inr p) (by
      by_cases h : k ≤ j
      · exact Or.inl h
      · exact Or.inr (hD.eq_zero p (by omega)))
    change w j p.point _ = _ at this
    simp only [this, f, fst_join, snd_join, and_self]
  · intro j x hx x' hx' q
    simp only [← fst_sub, ← snd_sub, nrm]
    have hdist := eucDist_nonneg x x'
    have h5 := h3 (⟨x, hx⟩, if k ≤ j then k else 0) (⟨x', hx'⟩, if k ≤ j then k else 0) (join q 0)
    rw [← hw j x hx, ← hw j x' hx'] at h5
    obtain ⟨v, hv⟩ : ∃ v, v = w j x' q := ⟨_, rfl⟩
    rw [← hv] at h5 ⊢
    refine h5.trans ?_
    rw [mul_assoc, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hδ := hD.nonneg
    have p1 := hD.isTest.spatial x hx x' hx' (fst v)
    have p1' : ‖D.G x (fst v) - D.G x' (fst v)‖ ≤ eucDist x x' * (B⁻¹ * (l⁻¹ * (D.δ + ‖v‖))) := by
      refine p1.trans ?_
      have : (B * l)⁻¹ * eucDist x x' * (D.δ + ‖fst v‖) =
        eucDist x x' * (B⁻¹ * (l⁻¹ * (D.δ + ‖fst v‖))) := by rw [mul_inv]; ring
      rw [this]
      have : 0 ≤ l⁻¹ := inv_nonneg.2 (by linarith)
      have := norm_fst_le v
      gcongr
    refine (norm_le_add _).trans ?_
    simp only [fst_sub, snd_sub, g, fst_join, snd_join, idx]
    by_cases h : k ≤ j
    · simp only [h, ite_true]
      have p2 : ‖B⁻¹ • mulV (fun α => D.ℓ α x) (snd v) - B⁻¹ • mulV (fun α => D.ℓ α x') (snd v)‖ ≤
          eucDist x x' * (B⁻¹ * (1 * (D.δ + ‖v‖))) := by
        rw [← smul_sub, mulV_sub_left, norm_smul, Real.norm_of_nonneg hBi.le]
        have := norm_mulV_le hdist (fun α => (hD.isMultiplier α).lipschitz x hx x' hx') (snd v)
        have := norm_snd_le v
        calc _ ≤ B⁻¹ * (eucDist x x' * ‖snd v‖) := by gcongr
          _ = eucDist x x' * (B⁻¹ * (1 * ‖snd v‖)) := by ring
          _ ≤ _ := by gcongr; linarith
      calc _ ≤ _ := add_le_add p1' p2
        _ = _ := by ring
    · simp only [h, ite_false, sub_self, norm_zero, add_zero]
      calc _ ≤ _ := p1'
        _ = _ := by ring
  · intro i j hij x hx q
    have : w i x q = w j x q := by rw [hw i x hx, hw j x hx]; simp only [hij]
    simp only [this, and_self]
  · intro i j hi hj x hx q
    simp only [← fst_sub, ← snd_sub, nrm]
    have h5 := h3 (⟨x, hx⟩, if k ≤ i then k else 0) (⟨x, hx⟩, if k ≤ j then k else 0) (join q 0)
    rw [← hw i x hx, ← hw j x hx] at h5
    refine h5.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hk0 : ¬ k ≤ 0 := by omega
    have e : g (⟨x, hx⟩, if k ≤ i then k else 0) (w j x q) -
        g (⟨x, hx⟩, if k ≤ j then k else 0) (w j x q) =
        join 0 (-(B⁻¹ • mulV (fun α => D.ℓ α x) (snd (w j x q)))) := by
      refine ext_split ?_ ?_
      · simp only [g, fst_sub, fst_join, sub_self]
      · simp only [g, snd_sub, snd_join, hj, not_le.2 hi, hk0, le_refl, ite_true, ite_false,
          zero_sub]
    rw [e, ← nrm, fst_join, snd_join, norm_zero, norm_neg, zero_pow two_ne_zero, zero_add,
      Real.sqrt_sq (norm_nonneg _), norm_smul, Real.norm_of_nonneg hBi.le]
    have := norm_mulV_le zero_le_one (mabs ⟨x, hx⟩) (snd (w j x q))
    rw [one_mul] at this
    exact mul_le_mul_of_nonneg_left this hBi.le

end HDHC
