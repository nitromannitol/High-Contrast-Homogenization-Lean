module

public import HDHC.Defs.Compact.FirstList
public import HDHC.Defs.Cube.Sanity
public import HDHC.Defs.SanityField
public import HDHC.Proofs.Cube.Admissible
public import HDHC.Proofs.Network.PriceDuality
public import HDHC.Statements.Compact.CutCorrection
public import HDHC.Statements.Compact.LocalPrices

/-!
# The price of the trial on one cell
-/

@[expose] public section

open Matrix HDHC.CubeQ1

namespace HDHC

variable {d n m : ℕ}

theorem centeredPrice_of_isZeroTotal (U : ℝ) (A : CellMap d n) (ℓ : Terminal d n → ℝ)
    {r : Terminal d n → ℝ} (h : IsZeroTotal r) : centeredPrice U A ℓ r = unitPrice U A ℓ r := by
  have : centerCurrent r = r := by
    funext a
    rw [centerCurrent, show ∑ b, r b = 0 from h]
    simp
  rw [centeredPrice, this]

theorem unitPrice_nonneg {A : CellMap d n} (hn : IsNetwork A) (hi : IsIrreducible A) (U : ℝ)
    (v : Terminal d n → ℝ) {h : Terminal d n → ℝ} (hh : IsZeroTotal h) :
    0 ≤ unitPrice U A v h :=
  PriceN2.price_nonneg hn hi v (PriceN2.isZeroTotal_smul hh _)

theorem isZeroTotal_centerCurrent (hd : 1 ≤ d) (r : Terminal d n → ℝ) :
    IsZeroTotal (centerCurrent r) := by
  have h := sum_contactArea d n
  have hd0 : (2 * (d : ℝ)) ≠ 0 := by positivity
  simp only [IsZeroTotal, centerCurrent, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.sum_mul, h]
  field_simp
  ring

theorem hasLipBound_cellFlatVolt (a : Vec d) :
    HasLipBound (cellFlatVolt a : Terminal d n → ℝ) √(vecNormSq a) := by
  intro x y
  have h : cellFlatVolt a x - cellFlatVolt a y = vecDot a (x.point - y.point) := by
    simp only [cellFlatVolt, vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [h, eucDist, ← Real.sqrt_mul (vecNormSq_nonneg a)]
  exact Real.abs_le_sqrt (vecDot_sq_le _ _)

/-- The square of the triangle inequality for centered prices. -/
theorem unitPrice_sum_le (hd : 1 ≤ d) {c U H : ℝ} (hLP : ∀ A : CellMap d n,
      IsRegularCellMap U c H A →
      ∀ (ι : Type) [Fintype ι] (ℓ r : ι → Terminal d n → ℝ), IsZeroTotal (∑ i, r i) →
        √(unitPrice U A (∑ i, ℓ i) (∑ i, r i)) ≤ ∑ i, √(centeredPrice U A (ℓ i) (r i)))
    {A : CellMap d n} (hA : IsRegularCellMap U c H A) {ι : Type} [Fintype ι]
    (ℓ r : ι → Terminal d n → ℝ) (hr : IsZeroTotal (∑ i, r i)) :
    unitPrice U A (∑ i, ℓ i) (∑ i, r i) ≤
      Fintype.card ι * ∑ i, centeredPrice U A (ℓ i) (r i) := by
  have h0 := unitPrice_nonneg hA.isNetwork hA.isIrreducible U (∑ i, ℓ i) hr
  have h1 := hLP A hA ι ℓ r hr
  have hi : ∀ i, 0 ≤ centeredPrice U A (ℓ i) (r i) := fun i =>
    unitPrice_nonneg hA.isNetwork hA.isIrreducible U _ (isZeroTotal_centerCurrent hd _)
  calc unitPrice U A (∑ i, ℓ i) (∑ i, r i) = √(unitPrice U A (∑ i, ℓ i) (∑ i, r i)) ^ 2 :=
        (Real.sq_sqrt h0).symm
    _ ≤ (∑ i, √(centeredPrice U A (ℓ i) (r i))) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    _ ≤ Fintype.card ι * ∑ i, √(centeredPrice U A (ℓ i) (r i)) ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
          (f := fun i => √(centeredPrice U A (ℓ i) (r i)))
    _ = _ := by simp only [Real.sq_sqrt (hi _)]

/-- The terms of the trial on one cell: `Fin 5` for the first pair, the local terms, the term
`I - P_0`, the error of `θ PJ` and the residual voltage; then the loads with their corrections; then
the errors of the face integrals of the terms of the chain. -/
theorem trial_price_le (hLP : LocalPrices.Stmt) (hCC : CutCorrection.Stmt) (hd : 2 ≤ d) (m : ℕ)
    (c₁ : ℝ) (hc₁ : 1 ≤ c₁) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ (n : ℕ) (U H : ℝ), 1 ≤ U → 1 ≤ H → ∀ A : CellMap d n, IsRegularCellMap U c₁ H A →
    ∀ X : CutData d n m, X.IsAdmissible → ∀ (z : Fin d → ℤ) (R : ℝ), 0 ≤ R →
      HasLipBound (X.residualMean z) R →
      ∀ (y : Option (Fin m × Bool) → Contact d n → ℝ)
        (j : Option (Fin m × Bool) → (Fin d → ℤ) → Terminal d n → ℝ), (∀ k, IsZeroTotal (j k z)) →
        unitPrice U A
          (cellFlatVolt (X.θ (intVec z) • X.a) + cellVolt (X.voltage X.meanPot + ∑ k, y k) z)
          (flatCurrent (X.θ (intVec z) • X.c) + (X.current + ∑ k, j k) z) ≤
        c * (X.firstPrice U A z + X.localPrice U A z + ∑ k, unitPrice U A
            (cellFlatVolt (X.load k (intVec z)).1 + cellVolt (y k) z)
            (flatCurrent (X.load k (intVec z)).2 + j k z) + H ^ c * X.cellError z R) := by
  obtain ⟨c, hc, hLP⟩ := hLP d c₁ (by omega) hc₁
  obtain ⟨k₀, hCC⟩ := hCC d hd
  refine ⟨(5 + ((m * 2 + 1 : ℕ) + (m * 2 : ℕ)) : ℝ) * c, ?_,
    fun n U H hU hH A hA X hX z R hR hres y j hj => ?_⟩
  · have h0 : (0 : ℝ) ≤ ((m * 2 + 1 : ℕ) + (m * 2 : ℕ)) := by positivity
    nlinarith
  obtain ⟨-, hlip, -⟩ := hLP n U H hU hH A hA
  obtain ⟨hcor, hdec⟩ := hCC n m X hX
  obtain ⟨-, κ, hκ⟩ := hdec z
  set zz : Vec d := intVec z with hzz
  let sg : Fin m × Bool → ℝ := fun p => (chainTerm X.L X.K (some p)).sign
  have hsg : ∀ p, sg p ^ 2 = 1 := by
    rintro ⟨i, _ | _⟩ <;> norm_num [sg, chainTerm]
  let eP : Fin m × Bool → Terminal d n → ℝ := fun p a =>
    faceFlux (X.termField (some p)) z a - flatCurrent (X.termField (some p) zz) a
  let eJ : Terminal d n → ℝ := fun a => faceFlux (fun y => X.θ y • X.meanFlux y) z a -
    flatCurrent (X.θ zz • X.meanFlux zz) a
  let ℓ₀ : Fin 5 → Terminal d n → ℝ := ![
    fun a => X.θbar (zz + a.point) * (X.v (glue z a) - X.cellValue z),
    fun a => (X.θ zz - X.θbar (zz + a.point)) * cellFlatVolt X.a a,
    fun a => X.termPot none zz * cellFlatVolt (vecGrad X.θ zz) a, 0,
    fun a => X.residualMean z a + κ]
  let r₀ : Fin 5 → Terminal d n → ℝ := ![
    fun a => X.θbar (zz + a.point) * X.H z a,
    fun a => (X.θ zz - X.θbar (zz + a.point)) * flatCurrent X.c a + X.shift z a,
    fun a => faceFlux (X.termField none) z a, -eJ, 0]
  let ℓ : Fin 5 ⊕ Option (Fin m × Bool) ⊕ (Fin m × Bool) → Terminal d n → ℝ :=
    Sum.elim ℓ₀ (Sum.elim (fun k => cellFlatVolt (X.load k zz).1 + cellVolt (y k) z) 0)
  let r : Fin 5 ⊕ Option (Fin m × Bool) ⊕ (Fin m × Bool) → Terminal d n → ℝ :=
    Sum.elim r₀ (Sum.elim (fun k => flatCurrent (X.load k zz).2 + j k z) fun p => sg p • eP p)
  have hℓ : cellFlatVolt (X.θ zz • X.a) + cellVolt (X.voltage X.meanPot + ∑ k, y k) z =
      ∑ i, ℓ i := by
    funext a
    have h := hκ a
    have hs : ∀ (t : ℝ) (p : Vec d), cellFlatVolt (t • p) a = t * cellFlatVolt p a := fun t p => by
      simp only [cellFlatVolt, vecDot, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_assoc]
    simp only [Pi.add_apply, hs, cellVolt, Finset.sum_apply]
    simp only [cellVolt] at h
    rw [← add_assoc, h]
    simp only [ℓ, ℓ₀, Fintype.sum_sum_type, Fin.sum_univ_five, Fintype.sum_option, Sum.elim_inl,
      Sum.elim_inr, Matrix.cons_val, Pi.add_apply, Pi.zero_apply, CutData.load,
      Prod.smul_fst, hs, cellVolt, Finset.sum_add_distrib, Finset.sum_const_zero, chainTerm,
      mul_assoc]
    ring
  have hr : flatCurrent (X.θ zz • X.c) + (X.current + ∑ k, j k) z = ∑ i, r i := by
    funext a
    simp only [Pi.add_apply, flatCurrent_smul, Finset.sum_apply, CutData.current]
    simp only [r, r₀, eJ, eP, sg, Fintype.sum_sum_type, Fin.sum_univ_five, Fintype.sum_option,
      Sum.elim_inl, Sum.elim_inr, Matrix.cons_val, Pi.add_apply, Pi.zero_apply, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul, CutData.load, Prod.smul_snd, flatCurrent_smul,
      Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib, chainTerm]
    ring
  have hz : IsZeroTotal (flatCurrent (X.θ zz • X.c) + (X.current + ∑ k, j k) z) := by
    refine PriceN2.isZeroTotal_add (isZeroTotal_flatCurrent _) ?_
    refine PriceN2.isZeroTotal_add ((hcor X.meanPot).isCurrentField.1 z) ?_
    simp only [IsZeroTotal, Finset.sum_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun k _ => hj k
  rw [hr] at hz
  have hmain := unitPrice_sum_le (by omega) (fun A hA => (hLP n U H hU hH A hA).1) hA ℓ r hz
  rw [← hℓ, ← hr] at hmain
  refine hmain.trans ?_
  have hcard : (Fintype.card (Fin 5 ⊕ Option (Fin m × Bool) ⊕ (Fin m × Bool)) : ℝ) =
      5 + ((m * 2 + 1 : ℕ) + (m * 2 : ℕ)) := by
    simp [Fintype.card_sum, Fintype.card_option, Fintype.card_prod]
  have hcns : ∀ e : Terminal d n → ℝ, 0 ≤ currentNormSq e := fun e =>
    Finset.sum_nonneg fun a _ => div_nonneg (sq_nonneg _) (contactArea_pos d n).le
  have herr : 0 ≤ X.cellError z R := by
    have h1 := vecNormSq_nonneg (vecGrad X.θ (intVec z))
    have h2 : 0 ≤ ∑ p, currentNormSq (eP p) := Finset.sum_nonneg fun p _ => hcns _
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) h1)
      (hcns _)) h2) (hcns _)) (sq_nonneg _)
  have hpow : H ^ c ≤ H ^ ((5 + ((m * 2 + 1 : ℕ) + (m * 2 : ℕ)) : ℝ) * c) := by
    refine Real.rpow_le_rpow_of_exponent_le hH ?_
    have h0 : (0 : ℝ) ≤ ((m * 2 + 1 : ℕ) + (m * 2 : ℕ)) := by positivity
    nlinarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_right hpow herr) _) (by positivity))
  rw [hcard, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hP : ∀ v q : Terminal d n → ℝ, 0 ≤ centeredPrice U A v q := fun v q =>
    unitPrice_nonneg hA.isNetwork hA.isIrreducible U _ (isZeroTotal_centerCurrent (by omega) _)
  have hzero : HasLipBound (0 : Terminal d n → ℝ) 0 := fun a b => by simp
  have hneg : currentNormSq (-eJ) = currentNormSq eJ := by simp [currentNormSq]
  have hsm : ∀ p, currentNormSq (sg p • eP p) = currentNormSq (eP p) := fun p => by
    simp only [currentNormSq, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs, mul_pow, hsg,
      one_mul]
  have hc0 : currentNormSq (0 : Terminal d n → ℝ) = 0 := by simp [currentNormSq]
  have h2 := hlip (ℓ₀ 2) (r₀ 2) (|X.termPot none zz| * √(vecNormSq (vecGrad X.θ zz)))
    (by positivity) fun a b => by
      have h := hasLipBound_cellFlatVolt (n := n) (vecGrad X.θ zz) a b
      simp only [ℓ₀, Matrix.cons_val]
      rw [← mul_sub, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  have h3 := hlip 0 (-eJ) 0 le_rfl hzero
  have h4 := hlip (ℓ₀ 4) 0 R hR fun a b => by
    simpa only [ℓ₀, Matrix.cons_val, add_sub_add_right_eq_sub] using hres a b
  have h5 : ∀ p, centeredPrice U A 0 (sg p • eP p) ≤ c * H ^ c * currentNormSq (eP p) := fun p => by
    simpa [hsm] using hlip 0 (sg p • eP p) 0 le_rfl hzero
  have h6 := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => h5 p
  rw [← Finset.mul_sum] at h6
  have h7 : ∀ k, centeredPrice U A (cellFlatVolt (X.load k zz).1 + cellVolt (y k) z)
      (flatCurrent (X.load k zz).2 + j k z) = unitPrice U A
      (cellFlatVolt (X.load k zz).1 + cellVolt (y k) z)
      (flatCurrent (X.load k zz).2 + j k z) := fun k =>
    centeredPrice_of_isZeroTotal _ _ _
      (PriceN2.isZeroTotal_add (isZeroTotal_flatCurrent _) (hj k))
  have h8 : 0 ≤ ∑ k, unitPrice U A (cellFlatVolt (X.load k zz).1 + cellVolt (y k) z)
      (flatCurrent (X.load k zz).2 + j k z) := Finset.sum_nonneg fun k _ => by
    rw [← h7]; exact hP _ _
  have h9 : ∑ i, centeredPrice U A (ℓ i) (r i) = X.firstPrice U A z + X.localPrice U A z +
      centeredPrice U A (ℓ₀ 2) (r₀ 2) + centeredPrice U A 0 (-eJ) + centeredPrice U A (ℓ₀ 4) 0 +
      ∑ k, unitPrice U A (cellFlatVolt (X.load k zz).1 + cellVolt (y k) z)
        (flatCurrent (X.load k zz).2 + j k z) +
      ∑ p, centeredPrice U A 0 (sg p • eP p) := by
    simp only [Fintype.sum_sum_type, Fin.sum_univ_five, ℓ, r, Sum.elim_inl, Sum.elim_inr, h7]
    simp only [ℓ₀, r₀, Matrix.cons_val, Pi.zero_apply, CutData.firstPrice, CutData.localPrice]
    ring
  rw [h9]
  rw [mul_pow, sq_abs, Real.sq_sqrt (vecNormSq_nonneg _)] at h2
  rw [hneg] at h3
  rw [hc0] at h4
  have h10 := hP (fun a => X.θbar (zz + a.point) * (X.v (glue z a) - X.cellValue z))
    fun a => X.θbar (zz + a.point) * X.H z a
  have h11 := hP (fun a => (X.θ zz - X.θbar (zz + a.point)) * cellFlatVolt X.a a)
    fun a => (X.θ zz - X.θbar (zz + a.point)) * flatCurrent X.c a + X.shift z a
  have h12 : X.cellError z R = X.termPot none zz ^ 2 * vecNormSq (vecGrad X.θ zz) +
    currentNormSq (r₀ 2) + ∑ p, currentNormSq (eP p) + currentNormSq eJ + R ^ 2 := rfl
  rw [h12]
  change 0 ≤ X.firstPrice U A z at h10
  change 0 ≤ X.localPrice U A z at h11
  have e1 := mul_le_mul_of_nonneg_right hc h10
  have e2 := mul_le_mul_of_nonneg_right hc h11
  have e3 := mul_le_mul_of_nonneg_right hc h8
  rw [one_mul] at e1 e2 e3
  refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add e1 e2) h2) h3)
    h4) e3) h6).trans (le_of_eq ?_)
  ring

end HDHC
