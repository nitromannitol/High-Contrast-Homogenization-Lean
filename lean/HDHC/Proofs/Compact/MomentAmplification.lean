module

public import HDHC.Proofs.Compact.RadiusCovering
public import HDHC.Proofs.Compact.MomentAmplification.Independence
public import HDHC.Proofs.Compact.MomentAmplification.Moments
public import HDHC.Statements.Compact.LocalMinimum
public import HDHC.Statements.Compact.MomentAmplification
public import Mathlib.Data.ZMod.Basic

/-!
# From the first moment to all moments

Target `MomentAmplification.Stmt`, section 4.

With `s = U^{b₀}` the minimum at the radius `r` is covered by `O(s^d)` minima at the radius `r / s`
(`RadiusCovering`). Their centres fall into boundedly many residue classes of the lattice, and the
minima of one class depend on distant cells, so they are independent. The `k`-th moment of the sum
of a class is bounded with the first moment and a high moment.

`LocalMinimum.Stmt` is a hypothesis. It gives the measurability of the minima and their dependence
on the cells of their regions only.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace HDHC

open CompactK2

namespace CompactK2

variable {d : ℕ}

/-- Two cells near to each other cannot meet the regions of two centres of the same residue
class modulo a large `N`. -/
theorem not_latticeNear_of_residue {L : Mat d} (hL : HasRadiusGE L 1) {Γ : ℝ} (hΓ : 0 < Γ)
    {x₀ : Vec d} (hd : 1 ≤ d) {N : ℕ} (hN : 4 * √d * (2 * Γ + 2 * √d) < N) {k k' : Fin d → ℤ}
    (hkk : k ≠ k') (hres : ∀ l, (k l : ZMod N) = (k' l : ZMod N)) {a b : Fin d → ℤ}
    (ha : a ∈ cellsMeeting (ellipsoid (x₀ + L *ᵥ latPoint k) (Γ • L)))
    (hb : b ∈ cellsMeeting (ellipsoid (x₀ + L *ᵥ latPoint k') (Γ • L))) :
    ¬latticeNear d 2 a b := by
  intro hnear
  have hdet := det_ne_zero_of_hasRadiusGE hL
  have hϱ := latMesh_pos hd
  have hsd : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  set ξ : (Fin d → ℤ) → Vec d := fun z => L⁻¹ *ᵥ (intVec z - x₀) with hξ
  have hshift : ∀ (z : Fin d → ℤ) (j : Fin d → ℤ),
      L⁻¹ *ᵥ (intVec z - (x₀ + L *ᵥ latPoint j)) = ξ z - latPoint j := by
    intro z j
    rw [hξ, ← sub_sub, mulVec_sub, inv_mulVec_mulVec hdet]
  have h1 := eLen_lt_of_mem_cellsMeeting hL hΓ ha
  have h2 := eLen_lt_of_mem_cellsMeeting hL hΓ hb
  rw [hshift] at h1 h2
  have h3 : eLen (ξ a - ξ b) ≤ √d := by
    have h4 : ξ a - ξ b = L⁻¹ *ᵥ (intVec a - intVec b) := by
      simp only [hξ, ← mulVec_sub, sub_sub_sub_cancel_right]
    have h5 : eLen (intVec a - intVec b) ≤ √d := by
      rw [eLen_le_iff hsd, Real.sq_sqrt (Nat.cast_nonneg d)]
      have h6 : ∀ i, (intVec a - intVec b) i * (intVec a - intVec b) i ≤ 1 := by
        intro i
        have h7 := hnear i
        have h8 : |a i - b i| ≤ 1 := by
          push_cast at h7
          omega
        have h9 : |((a i : ℝ) - b i)| ≤ 1 := by exact_mod_cast h8
        have h10 := abs_le.1 h9
        simp only [intVec, Pi.sub_apply]
        nlinarith [h10.1, h10.2]
      refine (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h6 i).trans (le_of_eq ?_)
      simp
    rw [h4]
    exact (eLen_inv_mulVec_le hL _).trans h5
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hkk
  have h6 : (N : ℤ) ∣ k' l - k l := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (hres l)
  have h7 : (N : ℤ) ≤ |k' l - k l| :=
    Int.le_of_dvd (abs_pos.2 (sub_ne_zero.2 (Ne.symm hl))) ((dvd_abs _ _).2 h6)
  have h8 : (N : ℝ) ≤ |(k' l : ℝ) - k l| := by exact_mod_cast h7
  have h9 : (4 * √d)⁻¹ * N ≤ eLen (latPoint k' - latPoint k) := by
    refine le_trans ?_ (abs_apply_le_eLen _ l)
    have h10 : (latPoint k' - latPoint k) l = (4 * √d)⁻¹ * ((k' l : ℝ) - k l) := by
      simp [latPoint, intVec, mul_sub]
    rw [h10, abs_mul, abs_of_pos hϱ]
    exact mul_le_mul_of_nonneg_left h8 hϱ.le
  have h11 : 2 * Γ + 2 * √d < (4 * √d)⁻¹ * N := by
    have h12 : 0 < 4 * √(d : ℝ) := inv_pos.1 hϱ
    rw [inv_mul_eq_div, lt_div_iff₀ h12, mul_comm]
    exact hN
  have h13 := eLen_sub_le (latPoint k') (ξ b) (latPoint k)
  have h14 := eLen_sub_le (ξ b) (ξ a) (latPoint k)
  rw [eLen_sub_comm (latPoint k') (ξ b)] at h13
  rw [eLen_sub_comm (ξ b) (ξ a)] at h14
  linarith

/-- The algebra of the interpolation: the first moment and a high norm with a loss `u` give all
moments `a` below the high exponent in the form `p M^a`. -/
theorem interpolate_bound {a q ξ U : ℝ} (ha : 1 ≤ a) (haq : a ≤ q) (hq : 1 < q)
    (hU : 0 < U) (A : ℝ≥0∞) :
    A ^ ((q - a) / (q - 1)) * (ENNReal.ofReal (U ^ ξ) * A) ^ (q * ((a - 1) / (q - 1))) =
      ENNReal.ofReal (U ^ (-(ξ * q / (q - 1)))) *
        (ENNReal.ofReal (U ^ (ξ * q / (q - 1))) * A) ^ a := by
  have hq1 : 0 < q - 1 := by linarith
  have hs0 : 0 ≤ (q - a) / (q - 1) := div_nonneg (by linarith) hq1.le
  have ht0 : 0 ≤ q * ((a - 1) / (q - 1)) :=
    mul_nonneg (by linarith) (div_nonneg (by linarith) hq1.le)
  have hsum : (q - a) / (q - 1) + q * ((a - 1) / (q - 1)) = a := by
    field_simp
    ring
  have ha0 : 0 ≤ a := by linarith
  rw [ENNReal.mul_rpow_of_nonneg _ _ ht0, ENNReal.mul_rpow_of_nonneg _ _ ha0, mul_left_comm,
    ← ENNReal.rpow_add_of_nonneg _ _ hs0 ht0, hsum, ← mul_assoc,
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hU _),
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hU _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hU.le _), ← Real.rpow_mul hU.le, ← Real.rpow_mul hU.le,
    ← Real.rpow_add hU]
  congr 3
  field_simp
  ring

end CompactK2

theorem MomentAmplification.proof_of (hmin : LocalMinimum.Stmt) : MomentAmplification.Stmt := by
  intro d 𝔟 c b₀ ξ G m prof₁ prof₂ hd hc hb₀ hξ hξd hG q δ hq hδ
  obtain ⟨CR, hCR, hcov⟩ := RadiusCovering.proof d m hd
  set k : ℕ := ⌈q⌉₊ with hkdef
  have hqk : q ≤ k := Nat.le_ceil q
  have hk : 1 ≤ k := Nat.one_le_ceil_iff.2 (by linarith)
  set D : ℝ := d * b₀ with hD
  have hDξ : 0 < D - ξ := by linarith
  have hD0 : 0 < D := by linarith
  set q' : ℝ := D / (D - ξ) + k + 1 with hq'
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hfrac : 0 ≤ D / (D - ξ) := div_nonneg hD0.le hDξ.le
  have hq'1 : 1 < q' := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  set ξ' : ℝ := ξ * q' / (q' - 1) with hξ'
  have hξ'D : ξ' ≤ D := by
    rw [hξ', div_le_iff₀ (by linarith)]
    have h1 : D / (D - ξ) ≤ q' := by linarith
    rw [div_le_iff₀ hDξ] at h1
    nlinarith
  set P : ℝ := max (max (prof₁ δ) (prof₂ q' δ)) 0 with hP
  have hP0 : 0 ≤ P := le_max_right _ _
  set w : ℝ := 8 * √d + 8 * d + 2 with hw
  have hw0 : 0 ≤ w := by positivity
  set a : ℝ := CR * 2 ^ d * w ^ d * ((k + 1 : ℕ) * (1 + CR)) with ha
  have ha0 : 0 ≤ a := by positivity
  refine ⟨P + (a + 2 * G * d), by positivity, ?_⟩
  intro n S _ _ V K hn hK hV F hF r hr hrad hfirst hall x₀ θ b hθ
  have hU : 1 ≤ F.U := hF.one_le
  have hU0 : 0 < F.U := lt_of_lt_of_le one_pos hU
  have hK0 : 0 < K := by linarith
  have h2K : 0 < 2 * K := by positivity
  have h1K : (1 : ℝ) ≤ 2 * K := by linarith
  have := hV.isProbabilityMeasure
  have : Nonempty (Sample d S) := nonempty_of_isProbabilityMeasure V.law
  set s : ℝ := F.U ^ b₀ with hsdef
  have hs : 1 ≤ s := Real.one_le_rpow hU hb₀.le
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs
  set r₁ : ℝ := r * F.U ^ (-b₀) with hr₁
  have hr₁0 : 0 < r₁ := mul_pos hr (Real.rpow_pos_of_pos hU0 _)
  have hsr : s * r₁ = r := by
    rw [hsdef, hr₁, mul_left_comm, ← Real.rpow_add hU0, add_neg_cancel, Real.rpow_zero, mul_one]
  set Γ : ℝ := (2 * K) ^ G with hΓdef
  have hΓ : 1 ≤ Γ := Real.one_le_rpow h1K hG
  have hΓ0 : 0 < Γ := lt_of_lt_of_le one_pos hΓ
  rw [← hsr] at hθ
  obtain ⟨N, kk, θs, hinj, hN, hθs, hcost⟩ :=
    (hcov n S F r₁ Γ x₀ θ hU hr₁0 hrad hΓ).1 s hs hθ
  set L : Mat d := r₁ • F.A with hL
  have hxs : ∀ i, x₀ + ((4 * √d)⁻¹ * r₁) • (F.A *ᵥ intVec (kk i)) =
      x₀ + L *ᵥ latPoint (kk i) := by
    intro i
    simp only [hL, latPoint, smul_mulVec, mulVec_smul, smul_smul]
  simp only [hxs] at hθs hcost
  set xs : Fin N → Vec d := fun i => x₀ + L *ᵥ latPoint (kk i)
  set X : Fin N → Sample d S → ℝ≥0∞ := fun i x => localMin F x r₁ (xs i) (θs i) b Γ with hX
  have hA := posDef_of_hasRadiusGE F hrad
  have hD7 := fun i => hmin d 𝔟 hd n S V K hn hK hV c F hc hF r₁ Γ (xs i) (θs i) b hr₁0 hΓ hA
    fun y hy => image_eq_zero_of_notMem_tsupport fun h => hy ((hθs i).support h)
  have hXm : ∀ i, AEMeasurable (X i) V.law := fun i => (hD7 i).1
  set Z : Fin N → Set (Fin d → ℤ) := fun i => cellsMeeting (ellipsoid (xs i) (Γ • L)) with hZ
  have hZ' : ∀ i, cellsMeeting (ellipsoid (xs i) ((Γ * r₁) • F.A)) = Z i := fun i => by
    rw [← smul_smul]
  -- a measurable function of the cells of the region
  have hg : ∀ i, ∃ g : (∀ _ : Z i, S) → ℝ≥0∞, Measurable g ∧
      X i =ᵐ[V.law] fun x => g (restrictTo (S := fun _ => S) (Z i) x) := by
    intro i
    refine exists_measurable_comp_ae V.law ?_ (hXm i) (ae_isNetwork_isIrreducible hF)
      fun x x' hx hx' h => ?_
    · exact Measurable.of_eval fun z => measurable_pi_apply _
    · refine (hD7 i).2.1 x x' (fun z => ⟨(hx z).1, (hx' z).1⟩) fun z hz => ?_
      rw [hZ'] at hz
      exact congrFun h ⟨z, hz⟩
  choose g hgm hXg using hg
  set Y : Fin N → Sample d S → ℝ≥0∞ :=
    fun i x => g i (restrictTo (S := fun _ => S) (Z i) x) with hY
  have hYm : ∀ i, Measurable (Y i) := fun i =>
    (hgm i).comp (Measurable.of_eval fun z => measurable_pi_apply _)
  -- the residue classes
  set n₀ : ℕ := ⌈4 * √d * (2 * Γ + 2 * √d)⌉₊ + 1 with hn₀
  have : NeZero n₀ := ⟨by omega⟩
  have hn₀gt : 4 * √d * (2 * Γ + 2 * √d) < n₀ := by
    rw [hn₀]
    push_cast
    exact (Nat.le_ceil _).trans_lt (lt_add_one _)
  have hn₀le : (n₀ : ℝ) ≤ w * Γ := by
    have h1 := Nat.ceil_lt_add_one
      (show 0 ≤ 4 * √d * (2 * Γ + 2 * √d) by positivity)
    have h2 : √(d : ℝ) * √d = d := Real.mul_self_sqrt (Nat.cast_nonneg d)
    have h3 : (d : ℝ) ≤ d * Γ := le_mul_of_one_le_right (Nat.cast_nonneg d) hΓ
    have h4 : 4 * √d * (2 * Γ + 2 * √d) = 8 * √d * Γ + 8 * d := by
      linear_combination 8 * h2
    rw [hn₀, hw]
    push_cast
    have h5 : 8 * (d : ℝ) ≤ 8 * d * Γ := by linarith
    have h6 : (8 * √d + 8 * d + 2) * Γ = 8 * √d * Γ + 8 * d * Γ + 2 * Γ := by ring
    linarith
  set col : Fin N → Fin d → ZMod n₀ := fun i l => (kk i l : ZMod n₀) with hcol
  set f : ℝ≥0∞ := ENNReal.ofReal (F.form b)
  set Λ : ℝ≥0∞ := lossFactor K F.U P δ with hΛ
  have hΛmono : ∀ t : ℝ, t ≤ P → lossFactor K F.U t δ ≤ Λ := fun t ht =>
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h1K ht)
      (Real.rpow_nonneg hU0.le _))
  set p : ℝ≥0∞ := ENNReal.ofReal (F.U ^ (-ξ')) with hp
  set M : ℝ≥0∞ := ENNReal.ofReal (F.U ^ ξ') * (Λ * f) with hM
  have hmom : ∀ i, ∀ j : ℕ, 1 ≤ j → j ≤ k → ∫⁻ x, Y i x ^ j ∂V.law ≤ p * M ^ j := by
    intro i j hj hjk
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hjq : (j : ℝ) ≤ q' := by
      have : (j : ℝ) ≤ k := by exact_mod_cast hjk
      linarith
    have h1 : ∫⁻ x, X i x ∂V.law ≤ Λ * f :=
      (hfirst δ hδ (xs i) (θs i) b (hθs i)).trans
        (mul_le_mul_left (hΛmono _ ((le_max_left _ _).trans (le_max_left _ _))) _)
    have h2 : lqNorm q' (X i) V.law ≤ ENNReal.ofReal (F.U ^ ξ) * (Λ * f) := by
      refine (hall q' δ hq'1.le hδ (xs i) (θs i) b (hθs i)).trans ?_
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hU0.le _), mul_left_comm]
      exact mul_le_mul_right (mul_le_mul_left
        (hΛmono _ ((le_max_right _ _).trans (le_max_left _ _))) _) _
    have h3 := lintegral_rpow_le_interpolate hj1 hjq hq'1 (hXm i) h1 h2
    rw [interpolate_bound hj1 hjq hq'1 hU0, ← hξ', ← hp, ← hM] at h3
    simp only [ENNReal.rpow_natCast] at h3
    refine le_of_eq_of_le (lintegral_congr_ae ?_) h3
    filter_upwards [hXg i] with x hx
    rw [hx]
  -- one class
  have hclass : ∀ cl : Fin d → ZMod n₀,
      lqNorm q (fun x => ∑ i ∈ Finset.univ.filter (fun i => col i = cl), Y i x) V.law ≤
        ENNReal.ofReal ((k + 1 : ℕ) * (1 + CR) * s ^ d) * (Λ * f) := by
    intro cl
    have hind : iIndepFun (fun i : {i // col i = cl} => Y i.1) V.law := by
      have h := iIndepFun_restrictTo (S := fun _ : Fin d → ℤ => S) hV.rangeDependent
        (fun i : {i // col i = cl} => Z i.1) fun i j hij a ha b' hb' => by
          refine not_latticeNear_of_residue hrad hΓ0 hd hn₀gt (x₀ := x₀) (k := kk i.1)
            (k' := kk j.1) (fun h => hij (Subtype.ext (hinj h))) (fun l => ?_) ha hb'
          exact congrFun (i.2.trans j.2.symm) l
      exact h.comp (fun i => g i.1) fun i => hgm i.1
    have h1 := lqNorm_sum_indep_le (fun i : {i // col i = cl} => hYm i.1) hind hk
      fun i => hmom i.1
    have h2 : (fun x => ∑ i ∈ Finset.univ.filter (fun i => col i = cl), Y i x) =
        fun x => ∑ i : {i // col i = cl}, Y i.1 x := by
      funext x
      exact Finset.sum_subtype _ (fun i => by simp) fun i => Y i x
    rw [h2]
    refine (lqNorm_le_of_le (by linarith) hqk
      (Finset.aemeasurable_fun_sum _ fun i _ => (hYm i.1).aemeasurable)).trans (h1.trans ?_)
    set J : ℕ := Fintype.card {i // col i = cl} with hJ
    have hJN : (J : ℝ) ≤ CR * s ^ d := by
      refine le_trans ?_ hN
      exact_mod_cast (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin N)
    have hsD : s ^ d = F.U ^ D := by
      rw [hsdef, ← Real.rpow_mul_natCast hU0.le, hD, mul_comm]
    have hUξ : F.U ^ ξ' ≤ s ^ d := by
      rw [hsD]
      exact Real.rpow_le_rpow_of_exponent_le hU hξ'D
    have h3 : (1 + (J : ℝ≥0∞) * p) * M =
        ENNReal.ofReal (F.U ^ ξ' + J) * (Λ * f) := by
      have h4 : p * ENNReal.ofReal (F.U ^ ξ') = 1 := by
        rw [hp, ← ENNReal.ofReal_mul (Real.rpow_nonneg hU0.le _), ← Real.rpow_add hU0,
          neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
      rw [ENNReal.ofReal_add (Real.rpow_nonneg hU0.le _) (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast, add_mul, one_mul, add_mul, hM]
      congr 1
      rw [mul_assoc, ← mul_assoc p, h4, one_mul]
    have h5 : F.U ^ ξ' + J ≤ (1 + CR) * s ^ d := by
      rw [add_mul, one_mul]
      exact add_le_add hUξ hJN
    rw [h3, mul_assoc ((k + 1 : ℕ) : ℝ), ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, mul_assoc]
    exact mul_le_mul_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal h5) _) _
  -- all classes
  set B : ℝ≥0∞ := ENNReal.ofReal ((k + 1 : ℕ) * (1 + CR) * s ^ d) * (Λ * f) with hB
  have hsum : lqNorm q (fun x => ∑ i, Y i x) V.law ≤ ENNReal.ofReal ((w * Γ) ^ d) * B := by
    have h1 : (fun x => ∑ i, Y i x) =
        fun x => ∑ cl, ∑ i ∈ Finset.univ.filter (fun i => col i = cl), Y i x := by
      funext x
      exact (Finset.sum_fiberwise _ col fun i => Y i x).symm
    rw [h1]
    refine (lqNorm_sum_le hq _ fun cl _ =>
      Finset.aemeasurable_fun_sum _ fun i _ => (hYm i).aemeasurable).trans ?_
    refine (Finset.sum_le_sum fun cl _ => hclass cl).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]
    refine mul_le_mul_left ?_ _
    rw [← ENNReal.ofReal_natCast, Nat.cast_pow]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Nat.cast_nonneg _) hn₀le d)
  set v : ℝ := CR * (Γ + 1) ^ d * (s ^ d)⁻¹ with hv
  have hv0 : 0 ≤ v := by positivity
  have h1 : lqNorm q (fun x => localMin F x r x₀ θ b (Γ + 2)) V.law ≤
      lqNorm q (fun x => ENNReal.ofReal v * ∑ i, Y i x) V.law := by
    refine lqNorm_mono_ae (by linarith) ?_
    filter_upwards [ae_isNetwork_isIrreducible hF, ae_all_iff.2 hXg] with x hx hxY
    have h := hcost x hx b
    rw [hsr] at h
    refine h.trans (le_of_eq ?_)
    exact congrArg _ (Finset.sum_congr rfl fun i _ => hxY i)
  refine h1.trans ?_
  rw [lqNorm_const_mul (by linarith) ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right hsum _).trans ?_
  have h2 : ENNReal.ofReal v * (ENNReal.ofReal ((w * Γ) ^ d) * B) =
      ENNReal.ofReal (v * (w * Γ) ^ d * ((k + 1 : ℕ) * (1 + CR) * s ^ d)) * Λ * f := by
    rw [hB, ENNReal.ofReal_mul (mul_nonneg hv0 (by positivity)), ENNReal.ofReal_mul hv0]
    ring
  rw [h2]
  refine mul_le_mul_left (ofReal_mul_lossFactor_le hK0 hU0.le ?_) _
  have h3 : v * (w * Γ) ^ d * ((k + 1 : ℕ) * (1 + CR) * s ^ d) =
      CR * (Γ + 1) ^ d * (w * Γ) ^ d * ((k + 1 : ℕ) * (1 + CR)) := by
    have hsd : s ^ d ≠ 0 := by positivity
    rw [hv]
    field_simp
  have h4 : (Γ + 1) ^ d ≤ (2 * Γ) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d
  have h5 : Γ ^ d * Γ ^ d = (2 * K) ^ (2 * G * d) := by
    rw [hΓdef, ← Real.rpow_mul_natCast h2K.le, ← Real.rpow_add h2K]
    ring_nf
  have h6 : CR * (2 * Γ) ^ d * (w * Γ) ^ d * ((k + 1 : ℕ) * (1 + CR)) =
      a * (2 * K) ^ (2 * G * d) := by
    rw [← h5, ha, mul_pow, mul_pow]
    ring
  rw [h3, Real.rpow_add h2K]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_two_mul_rpow hK.le ha0)
    (Real.rpow_nonneg h2K.le _))
  rw [← h6]
  gcongr

end HDHC
