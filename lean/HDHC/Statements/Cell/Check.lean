module

public import HDHC.Statements.Cell.CellContacts
public import HDHC.Statements.Cell.CellPrice
public import HDHC.Statements.Cell.CheckTools
public import HDHC.Statements.Cell.NormalTraceGreen
public import HDHC.Statements.Cell.RobinEnergy
public import HDHC.Statements.Cell.RobinNetwork
public import HDHC.Statements.Foundation.PairMatrixSwap
public import HDHC.Statements.Network.PriceAttained
public import HDHC.Statements.Network.PriceExchange

/-!
# The statements fit together: Lemma 2.1

`CellPrice_of` proves Lemma 2.1 from the statements on the Robin map, on Green's formula and on the
algebra of prices. `CellPrice.at_unitCell` is the case of Lemma 2.1.
-/

@[expose] public section

open MeasureTheory Matrix

namespace HDHC

noncomputable section

variable {d : ℕ}

section

variable {X : Type} [Fintype X] {𝒦 : ContactSystem d X} {O : Box d} {a : CoeffField d}

/-- The energy of the pair made of a forward extension for `𝐚` and one for `𝐚ᵀ`, `θ = ± 1`. It does
not depend on `θ`. -/
theorem contactEnergy_exchange (ha : IsEllipticOn O.toSet a)
    (h𝒦 : 𝒦.IsValid O) {fp fm : X → ℝ} {up um : H1Function O.toSet} {gp gm : Vec d → ℝ}
    (hp : IsTrace O up gp) (hm : IsTrace O um gm) {θ : ℝ} (hθ : θ ^ 2 = 1) :
    contactEnergy O 𝒦 a (fun y => ((up.comb um θ).grad y,
        matVecMul (a y) (up.grad y) + (-θ) • matVecMul (a y)ᵀ (um.grad y)))
      (fun x => fp x + θ * fm x) (fun y => gp y + θ * gm y)
      (fun y => 𝒦.density fp gp y + (-θ) * 𝒦.density fm gm y) =
    2 * ((∫ y in O.toSet, vecDot (up.grad y) (matVecMul (a y) (up.grad y))) +
        ∑ x, 𝒦.cond x * ∫ y in 𝒦.patch x, (fp x - gp y) ^ 2 ∂O.surface) +
      2 * ((∫ y in O.toSet, vecDot (um.grad y) (matVecMul (a y) (um.grad y))) +
        ∑ x, 𝒦.cond x * ∫ y in 𝒦.patch x, (fm x - gm y) ^ 2 ∂O.surface) := by
  obtain ⟨-, lam, Lam, hell⟩ := id ha
  have hvol : ∫ y in O.toSet, pairEnergy (a y) ((up.comb um θ).grad y,
        matVecMul (a y) (up.grad y) + (-θ) • matVecMul (a y)ᵀ (um.grad y)) =
      2 * (∫ y in O.toSet, vecDot (up.grad y) (matVecMul (a y) (up.grad y))) +
        2 * (∫ y in O.toSet, vecDot (um.grad y) (matVecMul (a y) (um.grad y))) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrable_vecDot up.memLp_grad (ha.memLp_flux up.memLp_grad).1).const_mul 2)
        ((integrable_vecDot um.memLp_grad (ha.memLp_flux um.memLp_grad).1).const_mul 2)]
    refine integral_congr_ae ?_
    filter_upwards [hell] with y hy
    rw [neg_smul, ← sub_eq_add_neg, H1Function.comb_grad]
    exact pairEnergy_exchange hy hθ _ _
  have hD : ∀ (f : X → ℝ) (g : Vec d → ℝ), MemLp g 2 O.surface → ∀ x,
      Integrable (fun y => (f x - g y) ^ 2) (O.surface.restrict (𝒦.patch x)) := fun f g hg x =>
    ((memLp_const (f x)).sub (hg.restrict _)).integrable_sq
  have hsum : ∀ x,
      𝒦.cond x * ∫ y in 𝒦.patch x, (fp x + θ * fm x - (gp y + θ * gm y)) ^ 2 ∂O.surface +
      (𝒦.cond x)⁻¹ * ∫ y in 𝒦.patch x,
        (𝒦.density fp gp y + (-θ) * 𝒦.density fm gm y) ^ 2 ∂O.surface =
      2 * (𝒦.cond x * ∫ y in 𝒦.patch x, (fp x - gp y) ^ 2 ∂O.surface) +
        2 * (𝒦.cond x * ∫ y in 𝒦.patch x, (fm x - gm y) ^ 2 ∂O.surface) := by
    intro x
    have hσ := (h𝒦.cond_pos x).ne'
    have e1 : ∫ y in 𝒦.patch x, (𝒦.density fp gp y + (-θ) * 𝒦.density fm gm y) ^ 2 ∂O.surface =
        𝒦.cond x ^ 2 * ∫ y in 𝒦.patch x, ((fp x - gp y) - θ * (fm x - gm y)) ^ 2 ∂O.surface := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (h𝒦.measurable x) fun y hy => ?_
      simp only [h𝒦.density_eq fp gp hy, h𝒦.density_eq fm gm hy]
      ring
    have hDp : MemLp (fun y => fp x - gp y) 2 (O.surface.restrict (𝒦.patch x)) :=
      (memLp_const (fp x)).sub (hp.memL2.restrict _)
    have hDm : MemLp (fun y => fm x - gm y) 2 (O.surface.restrict (𝒦.patch x)) :=
      (memLp_const (fm x)).sub (hm.memL2.restrict _)
    have e2 : ∫ y in 𝒦.patch x, (fp x + θ * fm x - (gp y + θ * gm y)) ^ 2 ∂O.surface +
        ∫ y in 𝒦.patch x, ((fp x - gp y) - θ * (fm x - gm y)) ^ 2 ∂O.surface =
        2 * ∫ y in 𝒦.patch x, (fp x - gp y) ^ 2 ∂O.surface +
          2 * ∫ y in 𝒦.patch x, (fm x - gm y) ^ 2 ∂O.surface := by
      have i1 : Integrable (fun y => (fp x + θ * fm x - (gp y + θ * gm y)) ^ 2)
          (O.surface.restrict (𝒦.patch x)) := by
        refine (hDp.add (hDm.const_mul θ)).integrable_sq.congr (Filter.Eventually.of_forall
          fun y => ?_)
        simp only [Pi.add_apply]
        ring
      have i2 : Integrable (fun y => ((fp x - gp y) - θ * (fm x - gm y)) ^ 2)
          (O.surface.restrict (𝒦.patch x)) := (hDp.sub (hDm.const_mul θ)).integrable_sq
      rw [← integral_add i1 i2, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (hDp.integrable_sq.const_mul 2) (hDm.integrable_sq.const_mul 2)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      linear_combination (2 * (fm x - gm y) ^ 2) * hθ
    rw [e1, sq (𝒦.cond x), mul_assoc, inv_mul_cancel_left₀ hσ, ← mul_add, e2]
    ring
  rw [contactEnergy, hvol, Finset.sum_congr rfl fun x _ => hsum x, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- Two pairs with contacts: the pairing of the terminal data is at most the half sum of the two
energies. The second pair is integrated against the first by parts. -/
theorem pairPairing_le (hO : O.IsNondegenerate) (ha : IsEllipticOn O.toSet a) (h𝒦 : 𝒦.IsValid O)
    (hG : NormalTraceGreen.Stmt) (hM : PairMatrixSwap.Stmt) {f h v k : X → ℝ}
    {u w : H1Function O.toSet} {g e : Vec d → ℝ} {j m : Vec d → Vec d} {b c : Vec d → ℝ}
    (hu : IsTrace O u g) (hw : IsTrace O w e) (hj : IsNormalTrace O j b)
    (hm : IsNormalTrace O m c) (hh : ∀ x, ∫ y in 𝒦.patch x, b y ∂O.surface = h x)
    (hk : ∀ x, ∫ y in 𝒦.patch x, c y ∂O.surface = k x) :
    pairPairing f h v k ≤ (contactEnergy O 𝒦 a (fun y => (u.grad y, j y)) f g b +
      contactEnergy O 𝒦 a (fun y => (w.grad y, m y)) v e c) / 2 := by
  obtain ⟨-, lam, Lam, hell⟩ := id ha
  have hug := (hG d O hO).1 m c hm u g hu
  have hwe := (hG d O hO).1 j b hj w e hw
  -- the volume integral
  have hvol : (∫ x in O.toSet, vecDot (m x) (u.grad x)) + ∫ x in O.toSet, vecDot (j x) (w.grad x) ≤
      ((∫ y in O.toSet, pairEnergy (a y) (u.grad y, j y)) +
        ∫ y in O.toSet, pairEnergy (a y) (w.grad y, m y)) / 2 := by
    have hpair : ∀ (F G : Vec d → Vec d), MemLp F 2 (volume.restrict O.toSet) →
        MemLp G 2 (volume.restrict O.toSet) →
          IntegrableOn (fun y => pairEnergy (a y) (F y, G y)) O.toSet := fun F G hF hG =>
      integrableOn_pairBilin_box hO ha (memLp_prodMk hF hG) (memLp_prodMk hF hG)
    have i1 := hpair _ _ u.memLp_grad hj.field_memL2
    have i2 := hpair _ _ w.memLp_grad hm.field_memL2
    have i3 := integrable_vecDot hm.field_memL2 u.memLp_grad
    have i4 := integrable_vecDot hj.field_memL2 w.memLp_grad
    rw [← integral_add i3 i4, ← integral_add i1 i2, ← integral_div]
    refine integral_mono_ae (i3.add i4) ((i1.add i2).div_const 2) ?_
    filter_upwards [hell] with y hy
    have hpos : ∀ ξ : Vec d, ξ ≠ 0 → 0 < vecDot ξ (matVecMul (a y) ξ) := fun ξ hξ =>
      (mul_pos hy.1 (lt_of_le_of_ne (vecNormSq_nonneg ξ)
        fun h0 => hξ (vecNormSq_eq_zero.1 h0.symm))).trans_le (hy.2.2.1 ξ)
    have h1 := (hM d (a y) hpos (u.grad y, j y) (w.grad y, m y)).2.2.2.2.2
    have h2 := pairEnergy_nonneg hy (u.grad y, j y)
    have h3 := pairEnergy_nonneg hy (w.grad y, m y)
    have h4 : blockVecDot (u.grad y, j y) (swapPair (w.grad y, m y)) =
        vecDot (m y) (u.grad y) + vecDot (j y) (w.grad y) := by
      simp only [blockVecDot, swapPair, vecDot_eq_dotProduct]
      rw [dotProduct_comm]
    rw [h4] at h1
    change vecDot (m y) (u.grad y) + vecDot (j y) (w.grad y) ≤ _ / 2
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith [sq_nonneg (pairEnergy (a y) (u.grad y, j y) - pairEnergy (a y) (w.grad y, m y))]
  -- the contacts
  have hcon : ∀ x, f x * k x + h x * v x - ((∫ y in 𝒦.patch x, c y * g y ∂O.surface) +
      ∫ y in 𝒦.patch x, b y * e y ∂O.surface) ≤
      ((𝒦.cond x * ∫ y in 𝒦.patch x, (f x - g y) ^ 2 ∂O.surface +
        (𝒦.cond x)⁻¹ * ∫ y in 𝒦.patch x, b y ^ 2 ∂O.surface) +
      (𝒦.cond x * ∫ y in 𝒦.patch x, (v x - e y) ^ 2 ∂O.surface +
        (𝒦.cond x)⁻¹ * ∫ y in 𝒦.patch x, c y ^ 2 ∂O.surface)) / 2 := by
    intro x
    have hσ := h𝒦.cond_pos x
    have mg := hu.memL2.restrict (𝒦.patch x)
    have me := hw.memL2.restrict (𝒦.patch x)
    have mb := hj.memL2.restrict (𝒦.patch x)
    have mc := hm.memL2.restrict (𝒦.patch x)
    have mf : MemLp (fun y => f x - g y) 2 (O.surface.restrict (𝒦.patch x)) :=
      (memLp_const (f x)).sub mg
    have mv : MemLp (fun y => v x - e y) 2 (O.surface.restrict (𝒦.patch x)) :=
      (memLp_const (v x)).sub me
    have ib : Integrable b (O.surface.restrict (𝒦.patch x)) := mb.integrable one_le_two
    have ic : Integrable c (O.surface.restrict (𝒦.patch x)) := mc.integrable one_le_two
    have e1 : f x * k x + h x * v x - ((∫ y in 𝒦.patch x, c y * g y ∂O.surface) +
        ∫ y in 𝒦.patch x, b y * e y ∂O.surface) =
        ∫ y in 𝒦.patch x, ((f x - g y) * c y + (v x - e y) * b y) ∂O.surface := by
      have i1 := integrable_mul_of_memLp mc mg
      have i2 := integrable_mul_of_memLp mb me
      have i3 : Integrable (fun y => f x * c y + b y * v x) (O.surface.restrict (𝒦.patch x)) :=
        (ic.const_mul _).add (ib.mul_const _)
      have i4 : Integrable (fun y => c y * g y + b y * e y) (O.surface.restrict (𝒦.patch x)) :=
        i1.add i2
      rw [← hh x, ← hk x, ← integral_const_mul, ← integral_mul_const,
        ← integral_add (ic.const_mul _) (ib.mul_const _), ← integral_add i1 i2,
        ← integral_sub i3 i4]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      ring
    have j1 := mf.integrable_sq.const_mul (𝒦.cond x)
    have j2 := mb.integrable_sq.const_mul (𝒦.cond x)⁻¹
    have j3 := mv.integrable_sq.const_mul (𝒦.cond x)
    have j4 := mc.integrable_sq.const_mul (𝒦.cond x)⁻¹
    have j12 : Integrable (fun y => 𝒦.cond x * (f x - g y) ^ 2 + (𝒦.cond x)⁻¹ * b y ^ 2)
      (O.surface.restrict (𝒦.patch x)) := j1.add j2
    have j34 : Integrable (fun y => 𝒦.cond x * (v x - e y) ^ 2 + (𝒦.cond x)⁻¹ * c y ^ 2)
      (O.surface.restrict (𝒦.patch x)) := j3.add j4
    have i1 := integrable_mul_of_memLp mf mc
    have i2 := integrable_mul_of_memLp mv mb
    rw [e1, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_const_mul, ← integral_add j1 j2, ← integral_add j3 j4,
      ← integral_add j12 j34, ← integral_div]
    refine integral_mono (i1.add i2) ((j12.add j34).div_const 2) fun y => ?_
    dsimp only
    have key : ∀ s t : ℝ, s * t ≤ (𝒦.cond x * s ^ 2 + (𝒦.cond x)⁻¹ * t ^ 2) / 2 := by
      intro s t
      have h0 : 0 ≤ (𝒦.cond x)⁻¹ * (𝒦.cond x * s - t) ^ 2 := by positivity
      have h1 : (𝒦.cond x)⁻¹ * (𝒦.cond x * s - t) ^ 2 =
          𝒦.cond x * s ^ 2 + (𝒦.cond x)⁻¹ * t ^ 2 - 2 * (s * t) := by
        field_simp
        ring
      linarith
    linarith [key (f x - g y) (c y), key (v x - e y) (b y)]
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hcon x
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← h𝒦.integral_eq_sum (integrable_mul_of_memLp hm.memL2 hu.memL2),
    ← h𝒦.integral_eq_sum (integrable_mul_of_memLp hj.memL2 hw.memL2), ← hug, ← hwe,
    ← Finset.sum_div, Finset.sum_add_distrib] at hsum
  simp only [pairPairing, dotProduct, contactEnergy]
  linarith

end

/-- **Lemma 2.1** from the Robin map (`RobinNetwork`, `RobinEnergy`), Green's formula
(`NormalTraceGreen`), the algebra of prices (`PriceAttained`, `PriceExchange`) and `𝓜 𝕁 𝓜 = 𝕁`. -/
theorem CellPrice_of (h1 : RobinNetwork.Stmt) (h2 : RobinEnergy.Stmt) (h3 : NormalTraceGreen.Stmt)
    (h4 : PriceAttained.Stmt) (h5 : PriceExchange.Stmt) (h6 : PairMatrixSwap.Stmt) :
    CellPrice.Stmt := by
  intro d _ O hO a ha X _ 𝒦 h𝒦 Λ hΛ f h hh
  obtain ⟨hnet, hirr, hΛT⟩ := (h1 d O hO a ha X 𝒦 h𝒦).2 Λ hΛ
  have haT : IsEllipticOn O.toSet fun x => (a x)ᵀ := by
    obtain ⟨hm, lam, Lam, hell⟩ := ha
    refine ⟨fun i j => hm j i, lam, Lam, hell.mono fun x hx => ⟨hx.1, hx.2.1, fun ξ => ?_,
      fun ξ => ?_⟩⟩
    · rw [vecDot_eq_dotProduct, matVecMul_eq_mulVec, ← vecDot_mulVec_left, dotProduct_comm]
      exact hx.2.2.1 ξ
    · rw [vecDot_eq_dotProduct, matVecMul_eq_mulVec, ← Matrix.transpose_nonsing_inv,
        ← vecDot_mulVec_left, dotProduct_comm]
      exact hx.2.2.2 ξ
  -- the exchange of the pair `(f, h)`
  have hzero : IsZeroTotal (h - antiPart Λ *ᵥ f) := by
    have h0 : ∑ x, (antiPart Λ *ᵥ f) x = 0 := by
      simp only [mulVec, dotProduct]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [← Finset.sum_mul]
      have : ∑ x, antiPart Λ x y = 0 := by
        simp only [antiPart, Matrix.smul_apply, Matrix.sub_apply, transpose_apply, smul_eq_mul,
          ← Finset.mul_sum, Finset.sum_sub_distrib, hnet.col_sum, hnet.row_sum, sub_zero, mul_zero]
      rw [this, zero_mul]
    simp only [IsZeroTotal, Pi.sub_apply, Finset.sum_sub_distrib, h0, sub_zero]
    exact hh
  obtain ⟨s, hs⟩ := (h4 X Λ hnet hirr _ hzero).2.1
  obtain ⟨hf, hh', -, hJ, hQ, hS⟩ := h5 X Λ hnet hirr f h s _ _ hh hs rfl rfl
  set fp : X → ℝ := (1 / 2 : ℝ) • (f + s)
  set fm : X → ℝ := (1 / 2 : ℝ) • (f - s)
  -- the two extensions
  obtain ⟨up, gp, hup, -⟩ := hΛ fp
  obtain ⟨um, gm, hum, -⟩ := hΛT fm
  obtain ⟨cp, ep, -⟩ := h2 d O hO a ha X 𝒦 h𝒦 Λ hΛ fp up gp hup
  obtain ⟨cm, em, -⟩ := h2 d O hO _ haT X 𝒦 h𝒦 _ hΛT fm um gm hum
  have em' : energy Λ fm = (∫ y in O.toSet, vecDot (um.grad y) (matVecMul (a y) (um.grad y))) +
      ∑ x, 𝒦.cond x * ∫ y in 𝒦.patch x, (fm x - gm y) ^ 2 ∂O.surface := by
    have e1 : energy Λᵀ fm = energy Λ fm := pairing_transpose Λ fm fm
    rw [← e1, em]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [vecDot_eq_dotProduct, matVecMul_eq_mulVec]
    rw [← vecDot_mulVec_left, dotProduct_comm]
  have np := hup.isNormalTrace hO h𝒦 fun G hG => (ha.memLp_flux hG).1
  have nm := hum.isNormalTrace hO h𝒦 fun G hG => (ha.memLp_flux hG).2
  have henergy : ∀ θ : ℝ, θ ^ 2 = 1 →
      contactEnergy O 𝒦 a (fun y => ((up.comb um θ).grad y,
          matVecMul (a y) (up.grad y) + (-θ) • matVecMul (a y)ᵀ (um.grad y)))
        (fun x => fp x + θ * fm x) (fun y => gp y + θ * gm y)
        (fun y => 𝒦.density fp gp y + (-θ) * 𝒦.density fm gm y) = price Λ f h := fun θ hθ => by
    rw [contactEnergy_exchange ha h𝒦 hup.trace hum.trace hθ, ← ep, ← em', hS]
  have hcur : ∀ (θ : ℝ) (x : X), ∫ y in 𝒦.patch x,
      (𝒦.density fp gp y + (-θ) * 𝒦.density fm gm y) ∂O.surface =
        (Λ *ᵥ fp) x + (-θ) * (Λᵀ *ᵥ fm) x := by
    intro θ x
    have hd : ∀ (F : X → ℝ) (G : Vec d → ℝ), MemLp G 2 O.surface →
        Integrable (𝒦.density F G) (O.surface.restrict (𝒦.patch x)) ∧
        ∫ y in 𝒦.patch x, 𝒦.density F G y ∂O.surface =
          𝒦.cond x * ∫ y in 𝒦.patch x, (F x - G y) ∂O.surface := fun F G hG => by
      refine ⟨((h𝒦.memLp_density F hG).restrict _).integrable one_le_two, ?_⟩
      rw [← integral_const_mul]
      exact setIntegral_congr_fun (h𝒦.measurable x) fun y hy => h𝒦.density_eq F G hy
    obtain ⟨i1, e1⟩ := hd fp gp hup.trace.memL2
    obtain ⟨i2, e2⟩ := hd fm gm hum.trace.memL2
    rw [integral_add i1 (i2.const_mul _), integral_const_mul, e1, e2, cp, cm]
  constructor
  · -- the sum of the two extensions attains the price
    refine ⟨up.comb um 1, _, _, _, hup.trace.comb hO hum.trace 1, np.comb hO nm (-1),
      fun x => ?_, ?_⟩
    · rw [hcur 1 x]
      conv_rhs => rw [hh']
      simp only [Pi.sub_apply]
      ring
    · rw [← henergy 1 (by norm_num)]
      congr 1
      funext x
      conv_rhs => rw [hf]
      simp only [Pi.add_apply]
      ring
  · -- every competitor is paired with the difference of the two extensions
    rintro r ⟨u, g, j, b, hu, hj, hb, rfl⟩
    have hc : ∀ x, ∫ y in 𝒦.patch x,
        (𝒦.density fp gp y + (-(-1)) * 𝒦.density fm gm y) ∂O.surface =
          (Λ *ᵥ fp + Λᵀ *ᵥ fm) x := fun x => by
      rw [hcur (-1) x, Pi.add_apply]; ring
    have hp := pairPairing_le (f := f) (h := h) (v := fp - fm) hO ha h𝒦 h3 h6 hu
      (hup.trace.comb hO hum.trace (-1)) hj (np.comb hO nm (-(-1))) hb hc
    have he := henergy (-1) (by norm_num)
    have hv : (fun x => fp x + (-1) * fm x) = fp - fm := by
      funext x; simp only [Pi.sub_apply]; ring
    rw [hv] at he
    rw [he, hJ] at hp
    linarith

/-- Lemma 2.1, for the cell `C_z` with the squares of side `ε = 3^{-n}` and the
conductance `ε⁻¹`. -/
theorem CellPrice.at_unitCell (h : CellPrice.Stmt) (hc : CellContacts.Stmt) [NeZero d]
    (a : CoeffField d) (z : Fin d → ℤ) (ha : IsEllipticOn (unitCell z).toSet a) {n : ℕ}
    (Λ : CellMap d n) (hΛ : IsCellRobinMap a z Λ) (f k : Terminal d n → ℝ) (hk : IsZeroTotal k) :
    IsLeast {r : ℝ | ∃ (u : H1Function (unitCell z).toSet) (g : Vec d → ℝ) (j : Vec d → Vec d)
      (b : Vec d → ℝ), IsTrace (unitCell z).toBox u g ∧ IsNormalTrace (unitCell z).toBox j b ∧
        (∀ x, ∫ y in (unitCell z).square x, b y ∂(unitCell z).toBox.surface = k x) ∧
        r = contactEnergy (unitCell z).toBox ((unitCell z).contacts n (mesh n)⁻¹) a
          (fun y => (u.grad y, j y)) f g b} (price Λ f k) := by
  have hs : 0 < (unitCell z).side := one_pos
  exact h d (unitCell z).toBox (fun i => by
    change (unitCell z).center i - (unitCell z).side / 2 < (unitCell z).center i +
      (unitCell z).side / 2
    linarith) a ha _ _
    (hc d (unitCell z) hs n (mesh n)⁻¹ (inv_pos.2 (by unfold mesh; positivity))).1 Λ hΛ f k hk

end

end HDHC
