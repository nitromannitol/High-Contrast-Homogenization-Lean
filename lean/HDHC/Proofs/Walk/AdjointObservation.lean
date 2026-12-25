module

public import HDHC.Statements.Walk.AdjointObservation
public import HDHC.Defs.Network.Facts
public import HDHC.Statements.Walk.AffineResolvent
public import HDHC.Statements.Walk.WalkResolvent
public import HDHC.Statements.Walk.WalkInvariance
public import HDHC.Proofs.Walk.AdjointSolution
public import HDHC.Proofs.Walk.AdjointObservation.Duality
public import HDHC.Proofs.Walk.AdjointObservation.Points

/-!
# The adjoint solution of an observation

Target `AdjointObservation.Stmt`. The polynomial moments follow from the duality of the resolvents.
From other packets the statements `WalkResolvent`, `WalkInvariance`, `GlobalNetwork` and
`AffineResolvent` are used.
-/

public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

namespace AdjointObservation

variable {d n k : ℕ} {U κ₀ c₁ c₂ t : ℝ} {A : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ}
  {m : Contact d n → ℝ}

/-- All polynomial moments of the adjoint solution in `ℓ¹(m)` are finite. -/
theorem moments_lt_top (hI : WalkInvariance.Stmt) (hG : GlobalNetwork.Stmt)
    (hAR : AffineResolvent.Stmt) (hd : 1 ≤ d) (ht : 1 ≤ t) (hA : IsNetworkField U c₁ κ₀ A H)
    (hm : IsSpeedMass c₂ k A H m) (g : Contact d n → ℝ) (q : ℕ) (hg : g.support.Finite) :
    ∑' x, ENNReal.ofReal (m x * (1 + ‖x.point‖) ^ q *
      |t * (fieldWalk κ₀ (fun z => (A z)ᵀ) m t).resolvent (fun y => g y / m y) x|) < ∞ := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  set W := fieldWalk κ₀ A m t with hWdef
  set W' := fieldWalk κ₀ (fun z => (A z)ᵀ) m t with hW'def
  have hW' : W'.IsAdmissible := isAdmissible_fieldWalk_transpose hG hd hA ht0 hm.area_le
  have hback : W'.transpose = W := by
    rw [hW'def, fieldWalk_transpose hG hd hA]
    rfl
  set f : Contact d n → ℝ := fun y => g y / m y with hf
  have hfsupp : f.support.Finite := hg.subset fun y hy => by
    simp only [Function.mem_support, hf, ne_eq, div_eq_zero_iff, not_or] at hy ⊢
    exact hy.1
  obtain ⟨M, hM⟩ : ∃ M, ∀ y, |f y| ≤ M := by
    refine ⟨∑ y ∈ hfsupp.toFinset, |f y|, fun y => ?_⟩
    by_cases hy : f y = 0
    · rw [hy, abs_zero]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    · exact Finset.single_le_sum (f := fun y => |f y|) (fun _ _ => abs_nonneg _)
        (hfsupp.mem_toFinset.2 hy)
  have hfin : ∀ x, W'.lresolvent (fun y => ENNReal.ofReal |f y|) x < ∞ := fun x =>
    (AdjointSolution.lresolvent_le_of_le hW'
      (fun y => ENNReal.ofReal_le_ofReal (hM y)) x).trans_lt ENNReal.ofReal_lt_top
  obtain ⟨c, hc⟩ := (hAR d hd).1 q
  have hpoly := (hc n k U κ₀ c₁ c₂ A H m hA hm t ht).1
  set P : Contact d n → ℝ≥0∞ := fun y => ENNReal.ofReal ((1 + ‖y.point‖) ^ q) with hP
  have hm0 : ∀ x, 0 ≤ m x := fun x => (hW'.mass_pos x).le
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum (g := fun x => ENNReal.ofReal t *
    (ENNReal.ofReal (W'.mass x) *
      (W'.lresolvent (fun y => ENNReal.ofReal |f y|) x * P x))) fun x => ?_) ?_
  · have h1 : ENNReal.ofReal |W'.resolvent f x| ≤
        W'.lresolvent (fun y => ENNReal.ofReal |f y|) x :=
      ENNReal.ofReal_le_of_le_toReal (AdjointSolution.abs_resolvent_le hW' (hfin x))
    have hp : 0 ≤ (1 + ‖x.point‖) ^ q := by positivity
    rw [abs_mul, abs_of_pos ht0, ENNReal.ofReal_mul (mul_nonneg (hm0 x) hp),
      ENNReal.ofReal_mul (hm0 x), ENNReal.ofReal_mul ht0.le]
    refine le_of_eq_of_le (b := ENNReal.ofReal t * (ENNReal.ofReal (m x) *
      (ENNReal.ofReal |W'.resolvent f x| * P x))) (by simp only [hP]; ring) ?_
    exact mul_le_mul_right (mul_le_mul_right (mul_le_mul_left h1 _) _) _
  · rw [ENNReal.tsum_mul_left, (hI _ _ W' hW').2.2.2.2.1, hback]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    rw [tsum_eq_sum (s := hfsupp.toFinset) fun y hy => ?_]
    · refine ENNReal.sum_lt_top.2 fun x _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
      exact (hpoly x).trans_lt ENNReal.ofReal_lt_top
    · have : f y = 0 := by simpa using hy
      rw [this, abs_zero, ENNReal.ofReal_zero, zero_mul, mul_zero]

/-- A sum `Σ_{q} j(q) φ(x)` over the jumps converges if `Σ_x m_x φ(x)` does. -/
theorem summable_rate_mul {ι V : Type*} {W : KilledWalk ι V} (hW : W.IsAdmissible) {φ : V → ℝ}
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ : Summable fun x => W.mass x * φ x) :
    Summable fun q : V × (ι × V) => (W.net.rate q.2.1 q.1 q.2.2 : ℝ) * φ q.1 := by
  refine (summable_prod_of_nonneg fun q => mul_nonneg (NNReal.coe_nonneg _) (hφ0 _)).2
    ⟨fun x => ((hasSum_rate hW.regular x).mul_right (φ x)).summable, ?_⟩
  refine Summable.of_nonneg_of_le (fun x => tsum_nonneg fun e =>
    mul_nonneg (NNReal.coe_nonneg _) (hφ0 _)) (fun x => ?_) (hφ.mul_left W.clock)
  change ∑' e : ι × V, (W.net.rate e.1 x e.2 : ℝ) * φ x ≤ _
  rw [((hasSum_rate hW.regular x).mul_right (φ x)).tsum_eq, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (hφ0 x)
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hW.clock_pos.le (hW.mass_pos x).le)
    (hW.rate_le x)

/-- `⟨g, u_t⟩ = μ ⟨w, f⟩_m` for a source `g` of finite support. -/
theorem pairing_affineVolt (hR : WalkResolvent.Stmt) (hI : WalkInvariance.Stmt)
    (hG : GlobalNetwork.Stmt) (hAR : AffineResolvent.Stmt) (hd : 1 ≤ d) (ht : 1 ≤ t)
    (hA : IsNetworkField U c₁ κ₀ A H) (hm : IsSpeedMass c₂ k A H m) (g : Contact d n → ℝ)
    (hg : g.support.Finite) (p : Vec d) {w : Contact d n → ℝ}
    (hw : w = fun x =>
      t * (fieldWalk κ₀ (fun z => (A z)ᵀ) m t).resolvent (fun y => g y / m y) x) :
    (Summable fun x => m x * w x * vecDot p x.point) ∧
      ∑' x, g x * affineVolt κ₀ t A m p x = t⁻¹ * ∑' x, m x * w x * vecDot p x.point := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hnet := isNetwork_field hA
  set W := fieldWalk κ₀ A m t with hWdef
  set W' := fieldWalk κ₀ (fun z => (A z)ᵀ) m t with hW'def
  have hW : W.IsAdmissible := isAdmissible_fieldWalk hG hd hA ht0 hm.area_le
  have hW' : W'.IsAdmissible := isAdmissible_fieldWalk_transpose hG hd hA ht0 hm.area_le
  have hm0 : ∀ x, 0 ≤ m x := fun x => (hW.mass_pos x).le
  set u := affineVolt κ₀ t A m p with hu
  set f : Contact d n → ℝ := fun x => vecDot p x.point with hf
  -- the two equations
  obtain ⟨c, hc⟩ := (hAR d hd).1 1
  have haff := (hc n k U κ₀ c₁ c₂ A H m hA hm t ht).2 p
  have huop : ∀ x, (globalNet A).op u x = -(t⁻¹ * m x * (u x - f x)) := fun x => (haff x).1
  have hweq : ∀ x, W'.net.op w x + t⁻¹ * m x * w x = g x := fun x => by
    have h := (AdjointSolution.proof_of hR hI _ _ W' hW' g hg).1 x
    change W'.net.op (fun x => t * W'.resolvent (fun y => g y / m y) x) x +
      1 / t * m x * (t * W'.resolvent (fun y => g y / m y) x) = g x at h
    rw [one_div] at h
    rw [hw]
    exact h
  -- growth
  set P := ∑ i, |p i| with hP
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hfb : ∀ x : Contact d n, |f x| ≤ P * ‖x.point‖ := fun x => by
    rw [hf, hP, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x.point i) (abs_nonneg _)
  set C := P + |c * t * √(vecNormSq p)| with hC
  have hC0 : 0 ≤ C := add_nonneg hP0 (abs_nonneg _)
  have hub : ∀ x : Contact d n, |u x| ≤ C * (1 + ‖x.point‖) := fun x => by
    have h1 : |u x - f x| ≤ |c * t * √(vecNormSq p)| :=
      ((haff x).2 rfl).trans (le_abs_self _)
    have h2 : |u x| ≤ |f x| + |u x - f x| := by
      have := abs_add_le (f x) (u x - f x)
      rwa [add_sub_cancel] at this
    have h3 := hfb x
    have h4 : 0 ≤ |c * t * √(vecNormSq p)| * ‖x.point‖ :=
      mul_nonneg (abs_nonneg _) (norm_nonneg _)
    rw [hC]
    linarith only [h1, h2, h3, h4, hP0]
  -- the moments of `w`
  set φ : Contact d n → ℝ := fun x => (1 + ‖x.point‖) * |w x| with hφ
  have hφ0 : ∀ x, 0 ≤ φ x := fun x => mul_nonneg (by positivity) (abs_nonneg _)
  have hφs : Summable fun x => m x * φ x := by
    have h := moments_lt_top hI hG hAR hd ht hA hm g 1 hg
    refine (ENNReal.summable_toReal h.ne).congr fun x => ?_
    rw [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (hm0 x) (by positivity)) (abs_nonneg _))]
    simp only [hφ, hw, pow_one, mul_assoc, ← hW'def]
  have hdom : ∀ {a : Contact d n → ℝ} {K : ℝ}, 0 ≤ K → (∀ x, |a x| ≤ K * (1 + ‖x.point‖)) →
      Summable fun x => m x * w x * a x := by
    intro a K hK ha
    refine Summable.of_norm_bounded (hφs.mul_left K) fun x => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hm0 x)]
    refine (mul_le_mul_of_nonneg_left (ha x) (mul_nonneg (hm0 x) (abs_nonneg _))).trans_eq ?_
    simp only [hφ]; ring
  have hmwf : Summable fun x => m x * w x * f x :=
    hdom hP0 fun x => (hfb x).trans (mul_le_mul_of_nonneg_left (by linarith only) hP0)
  have hmwu : Summable fun x => m x * w x * u x := hdom hC0 hub
  refine ⟨hmwf, ?_⟩
  have hgu : Summable fun x => g x * u x :=
    summable_of_hasFiniteSupport (hg.subset fun x hx h => hx (by simp [h]))
  -- duality
  have hdual : ∑' x, w x * (globalNet A).op u x =
      ∑' x, u x * (globalNet A).transpose.op w x := by
    have h4C : 0 ≤ 4 * C := by linarith only [hC0]
    have hfar : ∀ q : Contact d n × ((Fin d → ℤ) × Contact d n),
        (globalNet A).rate q.2.1 q.1 q.2.2 ≠ 0 → |u q.2.2| ≤ 4 * C * (1 + ‖q.1.point‖) := by
      intro q hq
      have h1 := norm_point_le hG hd hnet hq
      have h2 := mul_le_mul_of_nonneg_left h1 hC0
      have h3 := mul_nonneg hC0 (norm_nonneg q.1.point)
      have h4 := hub q.2.2
      nlinarith only [h2, h3, h4]
    have hbnd : ∀ (j : ℝ≥0) (a b : ℝ) (x : Contact d n), (j ≠ 0 → |a| ≤ 4 * C * (1 + ‖x.point‖)) →
        b = w x → ‖(j : ℝ) * (a * b)‖ ≤ 4 * C * ((j : ℝ) * φ x) := by
      intro j a b x ha hb
      rcases eq_or_ne j 0 with rfl | hj
      · simp
      rw [hb, Real.norm_eq_abs, abs_mul, abs_mul, NNReal.abs_eq]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ha hj) (abs_nonneg _))
        (NNReal.coe_nonneg _)).trans_eq ?_
      simp only [hφ]; ring
    have hnear : ∀ x : Contact d n, |u x| ≤ 4 * C * (1 + ‖x.point‖) := fun x =>
      (hub x).trans (mul_le_mul_of_nonneg_right (by linarith only [hC0]) (by positivity))
    have hs := (summable_rate_mul hW hφ0 hφs).mul_left (4 * C)
    have hsT := (summable_rate_mul (isAdmissible_transpose hW) hφ0 hφs).mul_left (4 * C)
    refine sum_mul_op hW.regular u w ?_ ?_ ?_
    · exact Summable.of_norm_bounded hs fun q => hbnd _ _ _ _ (fun _ => hnear _) rfl
    · exact Summable.of_norm_bounded hs fun q => hbnd _ _ _ _ (hfar q) rfl
    · exact Summable.of_norm_bounded hsT fun q => hbnd _ _ _ _ (fun _ => hnear _) rfl
  have htr : (globalNet A).transpose = W'.net := (hG d n hd A hnet).2.1
  have h1 : (fun x => w x * (globalNet A).op u x) =
      fun x => t⁻¹ * (m x * w x * f x) - t⁻¹ * (m x * w x * u x) := by
    funext x; rw [huop]; ring
  have h2 : (fun x => u x * (globalNet A).transpose.op w x) =
      fun x => g x * u x - t⁻¹ * (m x * w x * u x) := by
    funext x; rw [htr, ← hweq x]; ring
  rw [h1, h2, (hmwf.mul_left _).tsum_sub (hmwu.mul_left _), hgu.tsum_sub (hmwu.mul_left _),
    tsum_mul_left, tsum_mul_left] at hdual
  change ∑' x, g x * u x = t⁻¹ * ∑' x, m x * w x * f x
  linarith only [hdual]

/-- A sum over the terminals with a factor that depends on the first cell only. -/
theorem hasSum_face {r : (Fin d → ℤ) → ℝ} {s : Finset (Fin d → ℤ)} (hr : ∀ z ∉ s, r z = 0)
    (h : Contact d n → ℝ) :
    HasSum (fun x => r x.1 * h x) (∑ z ∈ s, r z * faceSum z h) := by
  have e : ∑ z ∈ s, r z * faceSum z h = ∑ x ∈ s ×ˢ Finset.univ, r x.1 * h x := by
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun z _ => Finset.mul_sum _ _ _
  rw [e]
  refine hasSum_sum_of_ne_finset_zero fun x hx => ?_
  rw [hr x.1 fun h => hx (Finset.mem_product.2 ⟨h, Finset.mem_univ _⟩), zero_mul]

/-- **(6.1)-w, moments and parts (b), (c).** -/
theorem proof_of (hR : WalkResolvent.Stmt) (hI : WalkInvariance.Stmt) (hG : GlobalNetwork.Stmt)
    (hAR : AffineResolvent.Stmt) : AdjointObservation.Stmt := by
  intro d n k U κ₀ c₁ c₂ t A H m hd ht hA hm
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hti : 0 ≤ t⁻¹ := inv_nonneg.2 ht0.le
  refine ⟨fun g q hg => moments_lt_top hI hG hAR hd ht hA hm g q hg,
    fun a c B p hB hsupp => ?_, fun r hr => ?_⟩
  · -- the flux observation
    set F : (Fin d → ℤ) → Terminal d n → ℝ := fun z =>
      (A z)ᵀ *ᵥ cellFlatVolt (a z) + (√U)⁻¹ • flatCurrent (c z) with hF
    have hF0 : ∀ z ∉ hB.toFinset, F z = 0 := fun z hz => by
      obtain ⟨ha, hc⟩ := hsupp z (by simpa using hz)
      have h1 : (cellFlatVolt (0 : Vec d) : Terminal d n → ℝ) = 0 := by
        funext x; simp [cellFlatVolt, vecDot]
      have h2 : (flatCurrent (0 : Vec d) : Terminal d n → ℝ) = 0 := by
        funext x; simp [flatCurrent, vecDot]
      simp [hF, ha, hc, h1, h2]
    have hgfin : (glueSum F).support.Finite := finite_support_glueSum hF0
    have hsrc : (Observation.flux a c).source U A m = glueSum F := rfl
    have hval : ∀ u φ : Contact d n → ℝ,
        (Observation.flux a c).value U A m u φ = ∑' x, glueSum F x * u x := fun u φ => by
      have h : ∀ z, (A z *ᵥ cellVolt u z) ⬝ᵥ cellFlatVolt (a z) +
          (√U)⁻¹ * (flatCurrent (c z) ⬝ᵥ cellVolt u z) = F z ⬝ᵥ cellVolt u z := fun z => by
        rw [hF, add_dotProduct, smul_dotProduct, smul_eq_mul, mulVec_transpose,
          ← dotProduct_mulVec, dotProduct_comm]
      change ∑' z, _ = _
      rw [tsum_congr h, tsum_dotProduct_eq hF0, (hasSum_glueSum_mul hF0 u).tsum_eq]
    have hkey := pairing_affineVolt hR hI hG hAR hd ht hA hm (glueSum F) hgfin p
      (w := (Observation.flux a c).adjoint κ₀ U t A m) (by
        funext x
        rw [Observation.adjoint, hsrc])
    rw [hval]
    exact hkey.2
  · -- the mass observation
    set g : Contact d n → ℝ := fun x => m x * r x.1 with hg
    have hr0 : ∀ z ∉ hr.toFinset, r z = 0 := fun z hz => by simpa using hz
    have hgfin : g.support.Finite := by
      refine (hr.toFinset ×ˢ (Finset.univ : Finset (FacePlace d n))).finite_toSet.subset
        fun x hx => ?_
      refine Finset.mem_product.2 ⟨hr.mem_toFinset.2 fun h => hx ?_, Finset.mem_univ _⟩
      simp [hg, h]
    set w := (Observation.mass r).adjoint κ₀ U t A m with hwdef
    have hw : w = fun x =>
        t * (fieldWalk κ₀ (fun z => (A z)ᵀ) m t).resolvent (fun y => g y / m y) x := rfl
    have hsum : ∀ h : Contact d n → ℝ,
        ∑' z, r z * faceSum z h = ∑' x, r x.1 * h x := fun h => by
      rw [(hasSum_face hr0 h).tsum_eq]
      exact tsum_eq_sum fun z hz => by rw [hr0 z hz, zero_mul]
    refine ⟨fun p => ?_, ?_⟩
    · have hkey := pairing_affineVolt hR hI hG hAR hd ht hA hm g hgfin p hw
      have hgs : ∀ h : Contact d n → ℝ, Summable fun x => g x * h x := fun h =>
        summable_of_hasFiniteSupport (hgfin.subset fun x hx h => hx (by simp [h]))
      change ∑' z, r z * faceSum z (fun x => m x * affineCorr κ₀ t A m p x) = _
      rw [← hkey.2, hsum, hsum, ← Summable.tsum_sub (hgs _)]
      · refine tsum_congr fun x => ?_
        simp only [hg, affineCorr]; ring
      · exact (hgs fun x => vecDot p x.point).congr fun x => by simp only [hg]; ring
    · have hW' : (fieldWalk κ₀ (fun z => (A z)ᵀ) m t).IsAdmissible :=
        isAdmissible_fieldWalk_transpose hG hd hA ht0 hm.area_le
      have hnet := isNetwork_field hA
      have hnetT : ∀ z, IsNetwork (A z)ᵀ := fun z => (hnet z).transpose
      have hm0 : ∀ x, 0 ≤ m x := fun x => (hW'.mass_pos x).le
      set W' := fieldWalk κ₀ (fun z => (A z)ᵀ) m t with hW'def
      have hAS := AdjointSolution.proof_of hR hI _ _ W' hW' g hgfin
      have hid : W'.net.energySum w + ENNReal.ofReal (1 / t) * massNormSq m w =
          ENNReal.ofReal (∑' x, g x * w x) := hAS.2.2.2.2.2
      have hw2 : massNormSq m w < ∞ := hAS.2.2.2.1
      rw [one_div] at hid
      -- the energy and the mass norm as sums over the cells
      have hE : W'.net.energySum w =
          ∑' z, ENNReal.ofReal (energy (A z) (cellVolt w z)) := by
        refine tsum_congr fun z => ?_
        refine ((hG d n hd _ hnetT).2.2.2.1 w z).trans (congrArg ENNReal.ofReal ?_)
        exact energy_transpose (A z) (cellVolt w z)
      have hfs : ∀ z, 0 ≤ faceSum z fun x => m x * w x ^ 2 := fun z =>
        Finset.sum_nonneg fun s _ => mul_nonneg (hm0 _) (sq_nonneg _)
      have hN : massNormSq m w = ∑' z, ENNReal.ofReal (faceSum z fun x => m x * w x ^ 2) := by
        rw [massNormSq, ENNReal.tsum_prod']
        refine tsum_congr fun z => ?_
        rw [tsum_fintype, faceSum, ENNReal.ofReal_sum_of_nonneg
          fun s _ => mul_nonneg (hm0 _) (sq_nonneg _)]
      have hcost : ∀ z, ENNReal.ofReal ((Observation.mass r).cost κ₀ U t A m z) =
          ENNReal.ofReal (energy (A z) (cellVolt w z)) +
            ENNReal.ofReal t⁻¹ * ENNReal.ofReal (faceSum z fun x => m x * w x ^ 2) +
            ENNReal.ofReal (t * r z ^ 2) := fun z => by
        have h0 : (cellFlatVolt (0 : Vec d) : Terminal d n → ℝ) = 0 := by
          funext x; simp [cellFlatVolt, vecDot]
        have hE0 := (hnet z).energy_nonneg (cellVolt w z)
        have h1 := mul_nonneg hti (hfs z)
        have h2 : 0 ≤ t * r z ^ 2 := mul_nonneg ht0.le (sq_nonneg _)
        have h : (Observation.mass r).cost κ₀ U t A m z =
            energy (A z) (cellVolt w z) + t⁻¹ * (faceSum z fun x => m x * w x ^ 2) +
              t * r z ^ 2 := by
          change energy (A z) (cellVolt w z - cellFlatVolt 0) + _ + _ = _
          rw [h0, sub_zero]
          rfl
        rw [h, ENNReal.ofReal_add (add_nonneg hE0 h1) h2, ENNReal.ofReal_add hE0 h1,
          ENNReal.ofReal_mul hti]
      -- the bound of the pairing
      have hR0 : ∀ z, 0 ≤ (1 + faceSum z m) * r z ^ 2 := fun z =>
        mul_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun s _ => hm0 _)) (sq_nonneg _)
      have hRs : ∀ h : (Fin d → ℤ) → ℝ, Summable fun z => h z * r z ^ 2 := fun h =>
        summable_of_hasFiniteSupport (hr.subset fun z hz h => hz (by simp [h]))
      have hmr : HasSum (fun x => m x * r x.1 ^ 2) (∑' z, faceSum z m * r z ^ 2) := by
        have h := hasSum_face (r := fun z => r z ^ 2) (s := hr.toFinset)
          (fun z hz => by simp [hr0 z hz]) m
        have e : ∑' z, faceSum z m * r z ^ 2 = ∑ z ∈ hr.toFinset, r z ^ 2 * faceSum z m := by
          rw [tsum_eq_sum (s := hr.toFinset) fun z hz => by simp [hr0 z hz]]
          exact Finset.sum_congr rfl fun z _ => mul_comm _ _
        rw [e]
        exact h.congr_fun fun x => mul_comm _ _
      set Rr := ∑' z, faceSum z m * r z ^ 2 with hRr
      have hws := (AdjointSolution.massNormSq_eq_ofReal hm0 hw2)
      set N := ∑' x, m x * w x ^ 2 with hNdef
      have hN0 : 0 ≤ N := tsum_nonneg fun x => mul_nonneg (hm0 x) (sq_nonneg _)
      have hRr0 : 0 ≤ Rr := tsum_nonneg fun z =>
        mul_nonneg (Finset.sum_nonneg fun s _ => hm0 _) (sq_nonneg _)
      have hgw : ∑' x, g x * w x ≤ t * Rr := by
        have hsgw : Summable fun x => g x * w x :=
          summable_of_hasFiniteSupport (hgfin.subset fun x hx h => hx (by simp [h]))
        have hle : ∑' x, g x * w x ≤ t / 2 * Rr + t⁻¹ / 2 * N := by
          refine hasSum_le (fun x => ?_) hsgw.hasSum
            ((hmr.mul_left (t / 2)).add (hws.1.hasSum.mul_left (t⁻¹ / 2)))
          have h : r x.1 * w x ≤ t / 2 * r x.1 ^ 2 + t⁻¹ / 2 * w x ^ 2 := by
            have h0 : 0 ≤ t⁻¹ / 2 * (t * r x.1 - w x) ^ 2 :=
              mul_nonneg (div_nonneg hti zero_le_two) (sq_nonneg _)
            have e : t⁻¹ / 2 * (t * r x.1 - w x) ^ 2 =
                t / 2 * r x.1 ^ 2 + t⁻¹ / 2 * w x ^ 2 - r x.1 * w x := by
              field_simp
              ring
            linarith only [h0, e]
          have h' := mul_le_mul_of_nonneg_left h (hm0 x)
          simp only [hg]
          linear_combination h'
        have hE0 : ∑' x, g x * w x = (W'.net.energySum w).toReal + t⁻¹ * N := by
          have hfin : W'.net.energySum w < ∞ :=
            (AdjointSolution.energy_of_massNormSq hW' hw2).1
          have hpos : 0 ≤ ∑' x, g x * w x := by
            have h := (AdjointSolution.energy_of_massNormSq hW' (v := w) hw2).2
            have h' := h.add (hws.1.hasSum.mul_left t⁻¹)
            have e : ∑' x, g x * w x = (W'.net.energySum w).toReal + t⁻¹ * N := by
              rw [← h'.tsum_eq]
              refine tsum_congr fun x => ?_
              have heq := hAS.1 x
              change W'.net.op w x + 1 / t * m x * w x = g x at heq
              rw [← heq, one_div]; ring
            rw [e]
            exact add_nonneg ENNReal.toReal_nonneg (mul_nonneg hti hN0)
          have h := congrArg ENNReal.toReal hid
          rw [ENNReal.toReal_ofReal hpos, ENNReal.toReal_add hfin.ne
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw2.ne), ENNReal.toReal_mul,
            ENNReal.toReal_ofReal hti, hws.2, ENNReal.toReal_ofReal hN0] at h
          exact h.symm
        have h3 : 0 ≤ (W'.net.energySum w).toReal := ENNReal.toReal_nonneg
        linarith only [hle, hE0, h3]
      have hsplit : ∑' z, (1 + faceSum z m) * r z ^ 2 = ∑' z, r z ^ 2 + Rr := by
        have h1 : Summable fun z => r z ^ 2 := (hRs fun _ => 1).congr fun z => one_mul _
        rw [hRr, ← h1.tsum_add (hRs _)]
        exact tsum_congr fun z => by ring
      rw [tsum_congr hcost, ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_left, ← hE, ← hN,
        hid, hsplit]
      have h1 : Summable fun z => t * r z ^ 2 := hRs fun _ => t
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun z => mul_nonneg ht0.le (sq_nonneg (r z))) h1, tsum_mul_left]
      have h2 : 0 ≤ t * ∑' z, r z ^ 2 := mul_nonneg ht0.le (tsum_nonneg fun z => sq_nonneg _)
      refine (add_le_add (ENNReal.ofReal_le_ofReal hgw) le_rfl).trans_eq ?_
      rw [← ENNReal.ofReal_add (mul_nonneg ht0.le hRr0) h2]
      exact congrArg ENNReal.ofReal (by ring)

end AdjointObservation

end HDHC
