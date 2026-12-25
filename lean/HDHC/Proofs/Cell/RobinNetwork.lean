module

public import HDHC.Defs.FoundationMaps
public import HDHC.Proofs.Cell.ForwardExtension.Form
public import HDHC.Proofs.Cell.RobinNetwork.Map
public import HDHC.Statements.Cell.RobinNetwork
public import HDHC.Statements.Cell.TraceUnique

/-!
# `HDHC.RobinNetwork.Stmt`: the Robin map is a network

The forward problem, `ForwardExtension.Stmt`, is a hypothesis; the uniqueness of traces is used for
irreducibility only.
-/

public section

open MeasureTheory Matrix

namespace HDHC

namespace C3

variable {d : ℕ} {O : Box d} {a : CoeffField d}

theorem isEllipticOn_transpose {U : Set (Vec d)} (ha : IsEllipticOn U a) :
    IsEllipticOn U fun x => (a x).transpose := by
  obtain ⟨hm, lam, Lam, hell⟩ := ha
  exact ⟨fun i j => hm j i, lam, Lam, hell.mono fun x hx => hx.transpose⟩

variable {X : Type} [Fintype X] {𝒦 : ContactSystem d X} {Λ Λ' : Matrix X X ℝ}

/-- `⟨f', Λ f⟩ = ⟨f, Λ' f'⟩` if `Λ'` is a Robin map of the transposed field, so `Λ' = Λᵀ`. -/
theorem robin_transpose (hF : ForwardExtension.Stmt) [NeZero d] (hO : O.IsNondegenerate)
    (ha : IsEllipticOn O.toSet a) (h𝒦 : 𝒦.IsValid O) (hΛ : IsRobinMap O 𝒦 a Λ)
    (hΛ' : IsRobinMap O 𝒦 (fun x => (a x).transpose) Λ') : Λ' = Λᵀ := by
  classical
  have ha' := isEllipticOn_transpose ha
  have key : ∀ f f' : X → ℝ, f' ⬝ᵥ (Λ *ᵥ f) = f ⬝ᵥ (Λ' *ᵥ f') := by
    intro f f'
    obtain ⟨u, g, h⟩ := (hF d O hO a ha X 𝒦 h𝒦 f).1
    obtain ⟨w, k, h'⟩ := (hF d O hO _ ha' X 𝒦 h𝒦 f').1
    have e1 := h.weak w k h'.trace
    have e2 := h'.weak u g h.trace
    have hsym : ∫ x in O.toSet, vecDot (u.grad x) (matVecMul (a x).transpose (w.grad x)) =
        ∫ x in O.toSet, vecDot (w.grad x) (matVecMul (a x) (u.grad x)) := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [vecDot_eq_dotProduct, matVecMul_eq_mulVec, mulVec_transpose]
      rw [dotProduct_comm, dotProduct_mulVec]
    rw [hsym, e1] at e2
    have hg : ∀ x, Integrable g (O.surface.restrict (𝒦.patch x)) := fun x =>
      (h.trace.memL2.restrict _).integrable one_le_two
    have hk : ∀ x, Integrable k (O.surface.restrict (𝒦.patch x)) := fun x =>
      (h'.trace.memL2.restrict _).integrable one_le_two
    have hgk : ∀ x, Integrable (fun y => g y * k y) (O.surface.restrict (𝒦.patch x)) :=
      fun x => (h.trace.memL2.restrict _).integrable_mul (h'.trace.memL2.restrict _)
    have i1 : ∀ x, ∫ y in 𝒦.patch x, k y * (f x - g y) ∂O.surface =
        f x * (∫ y in 𝒦.patch x, k y ∂O.surface) -
          ∫ y in 𝒦.patch x, g y * k y ∂O.surface := by
      intro x
      rw [← integral_const_mul, ← integral_sub ((hk x).const_mul _) (hgk x)]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      ring
    have i2 : ∀ x, ∫ y in 𝒦.patch x, g y * (f' x - k y) ∂O.surface =
        f' x * (∫ y in 𝒦.patch x, g y ∂O.surface) -
          ∫ y in 𝒦.patch x, g y * k y ∂O.surface := by
      intro x
      rw [← integral_const_mul, ← integral_sub ((hg x).const_mul _) (hgk x)]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      ring
    rw [Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) =>
        congrArg (𝒦.cond x * ·) (i1 x),
      Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) =>
        congrArg (𝒦.cond x * ·) (i2 x)] at e2
    simp only [mul_sub, Finset.sum_sub_distrib, sub_left_inj] at e2
    have expand : ∀ (M : Matrix X X ℝ) (b : CoeffField d) (p q : X → ℝ)
        (v : H1Function O.toSet) (m : Vec d → ℝ),
        (∀ x, (M *ᵥ p) x = 𝒦.cond x * ∫ y in 𝒦.patch x, (p x - m y) ∂O.surface) →
        (∀ x, Integrable m (O.surface.restrict (𝒦.patch x))) →
        q ⬝ᵥ (M *ᵥ p) = (∑ x, 𝒦.cond x * O.surface.real (𝒦.patch x) * (p x * q x)) -
          ∑ x, 𝒦.cond x * (q x * ∫ y in 𝒦.patch x, m y ∂O.surface) := by
      intro M _ p q _ m hM hm
      rw [dotProduct, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hM x, integral_sub (integrable_const _) (hm x), setIntegral_const, smul_eq_mul]
      ring
    rw [expand Λ a f f' u g (robin_apply hF hO ha h𝒦 hΛ h) hg,
      expand Λ' a f' f u k (robin_apply hF hO ha' h𝒦 hΛ' h') hk, e2]
    simp only [mul_comm (f' _)]
  ext i j
  have h := key (Pi.single i 1) (Pi.single j 1)
  simp only [mulVec_single_one, single_one_dotProduct, col_apply] at h
  exact h.symm

end C3

open C3

theorem RobinNetwork.proof_of (hF : ForwardExtension.Stmt) (hU : TraceUnique.Stmt) :
    RobinNetwork.Stmt := by
  intro d _ O hO a ha X _ 𝒦 h𝒦
  classical
  have ha' := isEllipticOn_transpose ha
  obtain ⟨Λ₀, hΛ₀⟩ := exists_isRobinMap hF hO ha h𝒦
  refine ⟨⟨Λ₀, hΛ₀, fun M hM => ?_⟩, fun Λ hΛ => ?_⟩
  · refine Matrix.ext fun i j => ?_
    obtain ⟨u, g, h⟩ := (hF d O hO a ha X 𝒦 h𝒦 (Pi.single j 1)).1
    have h1 := robin_apply hF hO ha h𝒦 hM h i
    rw [← robin_apply hF hO ha h𝒦 hΛ₀ h i] at h1
    simpa only [mulVec_single_one, col_apply] using h1
  obtain ⟨Λ', hΛ'⟩ := exists_isRobinMap hF hO ha' h𝒦
  have hT : Λ' = Λᵀ := robin_transpose hF hO ha h𝒦 hΛ hΛ'
  rw [hT] at hΛ'
  have hrow : ∀ (M : Matrix X X ℝ) (b : CoeffField d), IsEllipticOn O.toSet b →
      IsRobinMap O 𝒦 b M → ∀ x, ∑ y, M x y = 0 := by
    intro M b hb hM x
    have h := robin_apply hF hO hb h𝒦 hM (isForwardExtension_const (a := b) (𝒦 := 𝒦) hO 1) x
    simpa [mulVec, dotProduct] using h
  refine ⟨⟨fun x y hxy => ?_, hrow Λ a ha hΛ, fun y => hrow Λᵀ _ ha' hΛ' y⟩, ?_, hΛ'⟩
  · obtain ⟨u, g, h⟩ := (hF d O hO a ha X 𝒦 h𝒦 (Pi.single y 1)).1
    have hpos := (((hF d O hO a ha X 𝒦 h𝒦 (Pi.single y 1)).2 u g h).2.1
      (fun z => by rw [Pi.single_apply]; split_ifs <;> norm_num)).2
    have h1 := robin_apply hF hO ha h𝒦 hΛ h x
    simp only [mulVec_single_one, col_apply, Pi.single_eq_of_ne hxy, zero_sub,
      integral_neg] at h1
    rw [h1]
    exact mul_nonpos_of_nonneg_of_nonpos (h𝒦.cond_pos x).le
      (neg_nonpos.2 (integral_nonneg_of_ae (ae_restrict_of_ae hpos)))
  intro f hf x y
  obtain ⟨u, g, h⟩ := (hF d O hO a ha X 𝒦 h𝒦 f).1
  have hen := (robin_energy hF hO ha h𝒦 hΛ h).1
  rw [hf] at hen
  obtain ⟨-, lam, Lam, hell⟩ := id ha
  have hne : NeZero (volume.restrict O.toSet) := by
    refine ⟨fun h0 => ?_⟩
    have h1 : volume O.toSet = 0 := by rw [← Measure.restrict_apply_self, h0]; rfl
    have h2 : O.toSet.Nonempty :=
      ⟨fun i => (O.lo i + O.hi i) / 2, fun i => ⟨by linarith [hO i], by linarith [hO i]⟩⟩
    exact (O.isOpen_toSet.measure_pos volume h2).ne' h1
  have hlam : 0 < lam := by
    obtain ⟨z, hz⟩ := hell.exists
    exact hz.1
  have hG : Integrable (fun z => vecNormSq (u.grad z)) (volume.restrict O.toSet) :=
    integrable_vecNormSq u.gradMemL2
  have h1 : lam * ∫ z in O.toSet, vecNormSq (u.grad z) ≤
      ∫ z in O.toSet, vecDot (u.grad z) (matVecMul (a z) (u.grad z)) := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hG.const_mul lam) (integrable_flux ha u.gradMemL2 u.gradMemL2) ?_
    filter_upwards [hell] with z hz
    exact hz.2.2.1 _
  have h2 : ∀ z, 0 ≤ 𝒦.cond z * ∫ w in 𝒦.patch z, (f z - g w) ^ 2 ∂O.surface := fun z =>
    mul_nonneg (h𝒦.cond_pos z).le (integral_nonneg fun w => sq_nonneg _)
  have h3 : 0 ≤ ∫ z in O.toSet, vecNormSq (u.grad z) :=
    integral_nonneg fun z => vecNormSq_nonneg _
  have h4 := mul_nonneg hlam.le h3
  have h5 := Finset.sum_nonneg fun z (_ : z ∈ Finset.univ) => h2 z
  have hgrad : ∫ z in O.toSet, vecNormSq (u.grad z) = 0 := by
    have : lam * ∫ z in O.toSet, vecNormSq (u.grad z) = 0 := by linarith only [hen, h1, h4, h5]
    exact (mul_eq_zero.1 this).resolve_left hlam.ne'
  have hbd : ∀ z, g =ᵐ[O.surface.restrict (𝒦.patch z)] fun _ => f z := by
    have h0 : ∑ z, 𝒦.cond z * ∫ w in 𝒦.patch z, (f z - g w) ^ 2 ∂O.surface = 0 := by
      linarith only [hen, h1, h4, h5]
    intro z
    have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => h2 w).1 h0 z (Finset.mem_univ _)
    have h7 := (mul_eq_zero.1 h6).resolve_left (h𝒦.cond_pos z).ne'
    have hint : Integrable (fun w => (f z - g w) ^ 2) (O.surface.restrict (𝒦.patch z)) :=
      ((memLp_const (f z)).sub (h.trace.memL2.restrict _)).integrable_sq
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun w => sq_nonneg _) hint).1 h7] with w hw
    have h8 : (f z - g w) ^ 2 = 0 := hw
    exact (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h8)).symm
  -- `∇u = 0`, so `u` is constant, and so is its trace
  obtain ⟨CP, hP⟩ := exists_poincare O
  obtain ⟨m, hm⟩ := hP u
  rw [hgrad, mul_zero] at hm
  have hu : u.toFun =ᵐ[volume.restrict O.toSet] fun _ => m := by
    have hint : Integrable (fun z => (u.toFun z - m) ^ 2) (volume.restrict O.toSet) :=
      (u.memL2.sub (memLp_box O continuous_const)).integrable_sq
    have h0 := le_antisymm hm (integral_nonneg fun z => sq_nonneg (u.toFun z - m))
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun w => sq_nonneg _) hint).1 h0] with z hz
    have h8 : (u.toFun z - m) ^ 2 = 0 := hz
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h8)
  have hgm : g =ᵐ[O.surface] fun _ => m :=
    (hU d O hO).1 u (const O m) g _ h.trace (isTrace_const O hO m)
      (hu.trans (ae_of_all _ fun _ => by simp [const]))
  have hfm : ∀ z, f z = m := by
    intro z
    have h6 : (fun _ => f z) =ᵐ[O.surface.restrict (𝒦.patch z)] fun _ => m :=
      (hbd z).symm.trans (ae_restrict_of_ae hgm)
    have hne' : NeZero (O.surface.restrict (𝒦.patch z)) :=
      ⟨fun h0 => (h𝒦.area_pos z).ne' (by rw [← Measure.restrict_apply_self, h0]; rfl)⟩
    obtain ⟨w, hw⟩ := h6.exists
    exact hw
  rw [hfm x, hfm y]

end HDHC
