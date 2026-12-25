module

public import HDHC.Proofs.Cell.CutLimit.Functional
public import HDHC.Proofs.Cell.CutLimit.Patches
public import HDHC.Proofs.Cell.PatchSum.Currents
public import HDHC.Statements.Cell.NormalTraceGreen
public import HDHC.Statements.Cell.RobinEnergy

/-!
# The limit of the cut patches The end of the proof of Proposition (3.7): the difference of the extension on the cut patch
and the extension on the cell tends to zero, with the conductance `s + 1` on the new contacts.
-/

public section

open MeasureTheory Set Filter Topology Matrix

namespace HDHC.C6

variable {d : ℕ} {z : Fin d → ℤ} {k n N : ℕ} {O : Box d}

theorem exists_h1_sub (hO : O.IsNondegenerate) (u v : H1Function O.toSet) :
    ∃ w : H1Function O.toSet, (w.toFun = fun y => u.toFun y - v.toFun y) ∧
      (w.grad = fun y => u.grad y - v.grad y) ∧
      ∀ g h : Vec d → ℝ, IsTrace O u g → IsTrace O v h → IsTrace O w fun y => g y - h y := by
  obtain ⟨w, w1, w2⟩ := exists_h1_sum (Finset.univ : Finset Bool) (fun b => cond b 1 (-1))
    (fun b => cond b u v)
  refine ⟨w, ?_, ?_, fun g h hg hh => ?_⟩
  · rw [w1]
    funext y
    simp [sub_eq_add_neg]
  · rw [w2]
    funext y
    simp [sub_eq_add_neg]
  · have htr := isTrace_sum hO Finset.univ (fun b => cond b (1 : ℝ) (-1))
      (u := fun b => cond b u v) (g := fun b => cond b g h)
      (fun b _ => by cases b <;> assumption) w1 w2
    have e : (fun y => ∑ b : Bool, cond b (1 : ℝ) (-1) * cond b g h y) =
        fun y => g y - h y := by
      funext y
      simp [sub_eq_add_neg]
    rwa [e] at htr

/-- The boundary integral is the sum over the contacts. -/
theorem integral_eq_sum_patch {X : Type*} [Fintype X] {𝒦 : ContactSystem d X}
    (h𝒦 : 𝒦.IsValid O) {f : Vec d → ℝ} (hf : Integrable f O.surface) :
    ∫ y, f y ∂O.surface = ∑ x, ∫ y in 𝒦.patch x, f y ∂O.surface := by
  have hae : ∀ᵐ y ∂O.surface, y ∈ ⋃ x, 𝒦.patch x := mem_ae_iff.2 h𝒦.cover
  rw [← integral_iUnion_fintype h𝒦.measurable h𝒦.disjoint fun _ => hf.integrableOn,
    Measure.restrict_eq_self_of_ae_mem hae]

theorem cut_limit [NeZero d] (hRE : RobinEnergy.Stmt) (hTE : TraceExists.Stmt)
    (hNTG : NormalTraceGreen.Stmt) (hTS : TraceSubBox.Stmt) (hCC : CellContacts.Stmt)
    (hcu : IsCellUnion (unitCell z) (mesh k) N O) (hO : O.IsNondegenerate) (hkn : k ≤ n)
    {a : CoeffField d} (ha : IsEllipticOn O.toSet a)
    (hsub : O.toSet ⊆ (unitCell z).toBox.toSet) (F : H1Function (unitCell z).toBox.toSet)
    {gO : Vec d → ℝ} (hgO : IsTrace O (restrictH1 hsub F) gO) {f : Terminal d n → ℝ}
    (hbn : IsNormalTraceOff O (O.boundary \ (unitCell z).toBox.boundary)
      (fun x => matVecMul (a x) (F.grad x))
      (squareSum (unitCell z).square fun x y => (mesh n)⁻¹ * (f x - gO y)))
    {J : ℕ → ℕ} {P : ∀ s, Fin (J s) → Set (Vec d)}
    (hval : ∀ s, (cutContacts (unitCell z) n O (P s) fun _ => (s : ℝ) + 1).IsValid O)
    (hPΓ : ∀ s j, P s j ⊆ O.boundary \ (unitCell z).toBox.boundary)
    (hPd : ∀ s, Pairwise fun j j' => Disjoint (P s j) (P s j'))
    (hPc : ∀ s, O.surface ((O.boundary \ (unitCell z).toBox.boundary) \ ⋃ j, P s j) = 0)
    {Λ' : ∀ s, Matrix (cutTerminals (unitCell z) n O ⊕ Fin (J s))
      (cutTerminals (unitCell z) n O ⊕ Fin (J s)) ℝ}
    (hΛ' : ∀ s, IsRobinMap O (cutContacts (unitCell z) n O (P s) fun _ => (s : ℝ) + 1) a (Λ' s))
    (w : ∀ s, cutTerminals (unitCell z) n O ⊕ Fin (J s) → ℝ)
    (hwl : ∀ s x, w s (Sum.inl x) = f x.1) {K : ℝ}
    (hwr : ∀ s j, ∀ᵐ y ∂O.surface.restrict (P s j),
      |w s (Sum.inr j) - gO y| ≤ K / ((s : ℝ) + 1)) :
    (∀ x : cutTerminals (unitCell z) n O,
      Tendsto (fun s => (Λ' s *ᵥ w s) (Sum.inl x)) atTop
        (𝓝 ((mesh n)⁻¹ * ∫ y in (unitCell z).square x.1, (f x.1 - gO y) ∂O.surface))) ∧
    Tendsto (fun s => energy (Λ' s) (w s)) atTop
      (𝓝 ((∫ y in O.toSet, vecDot (F.grad y) (matVecMul (a y) (F.grad y))) +
        ∑ x : cutTerminals (unitCell z) n O, (mesh n)⁻¹ *
          ∫ y in (unitCell z).square x.1, (f x.1 - gO y) ^ 2 ∂O.surface)) := by
  have hfin := isFiniteMeasure_surface O
  have hfinO := isFiniteMeasure_box O
  set Qb := (unitCell z).toBox.boundary with hQb
  set Γ := O.boundary \ Qb with hΓ
  set ε := mesh n with hε
  have hε0 : 0 < ε := mesh_pos n
  have hεi : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).2 (mesh_le_one n)
  have hεi0 : 0 ≤ ε⁻¹ := le_trans zero_le_one hεi
  have hQbm : MeasurableSet Qb := measurableSet_boundary _
  have hsqm : ∀ x : cutTerminals (unitCell z) n O, MeasurableSet ((unitCell z).square x.1) :=
    fun x => square_measurableSet hCC z x.1
  have hsqQ : ∀ x : cutTerminals (unitCell z) n O, (unitCell z).square x.1 ⊆ Qb := fun x =>
    square_subset_cell_boundary z x.1
  have hPm : ∀ s j, MeasurableSet (P s j) := fun s j => (hval s).measurable (Sum.inr j)
  set FO := restrictH1 hsub F with hFO
  have hcur := fun s => hΛ' s (w s)
  choose U gU hU hcurU using hcur
  choose W W1 W2 W3 using fun s => exists_h1_sub hO (U s) FO
  set gW : ℕ → Vec d → ℝ := fun s y => gU s y - gO y with hgW
  have hWtr : ∀ s, IsTrace O (W s) (gW s) := fun s => W3 s _ _ (hU s).trace hgO
  have hUg : ∀ s y, (U s).grad y = F.grad y + (W s).grad y := by
    intro s y
    rw [W2 s]
    change (U s).grad y = F.grad y + ((U s).grad y - F.grad y)
    abel
  -- the current of the extension on the cell
  set jF : Vec d → Vec d := fun x => matVecMul (a x) (F.grad x) with hjF
  have hFg : ∀ i, MemLp (fun x => F.grad x i) 2 (volume.restrict O.toSet) := FO.gradMemL2
  have hjm : ∀ i, MemLp (fun x => jF x i) 2 (volume.restrict O.toSet) := memLp_flux ha hFg
  have hjT : ∀ i, MemLp (fun x => matVecMul (a x)ᵀ (F.grad x) i) 2 (volume.restrict O.toSet) :=
    memLp_flux (isEllipticOn_transpose ha) hFg
  have hfg : ∀ c : ℝ, MemLp (fun y => c - gO y) 2 O.surface := fun c =>
    (memLp_const c).sub hgO.memL2
  set bF : Vec d → ℝ := squareSum (unitCell z).square fun x y => ε⁻¹ * (f x - gO y) with hbF
  have hbm : MemLp bF 2 O.surface :=
    memLp_squareSum (fun x => square_measurableSet hCC z x) fun x => (hfg (f x)).const_mul _
  set r : Vec d → ℝ := Qb.indicator bF with hr
  have hrm : MemLp r 2 O.surface := hbm.indicator hQbm
  have hrg : ∀ g : Vec d → ℝ, ∫ y, r y * g y ∂O.surface = ∫ y in Qb, bF y * g y ∂O.surface := by
    intro g
    rw [← integral_indicator hQbm]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    exact (indicator_mul_left Qb bF g).symm
  have vanish : ∀ (u : H1Function O.toSet) (g : Vec d → ℝ), IsTrace O u g →
      g =ᵐ[O.surface.restrict Γ] 0 →
        ∫ y, r y * g y ∂O.surface = ∫ x in O.toSet, vecDot (jF x) (u.grad x) := by
    intro u g hu h0
    have h := (hNTG d O hO).2 (unitCell z).toBox hsub jF bF hbn u g hu h0
    rw [surface_restrict_compl_cut hO] at h
    rw [hrg, h]
  have hℓ : ∀ g : Vec d → ℝ, MemLp g 2 O.surface → ∫ y, r y * g y ∂O.surface =
      ∑ x : cutTerminals (unitCell z) n O, ε⁻¹ *
        ∫ y in (unitCell z).square x.1, g y * (f x.1 - gO y) ∂O.surface := by
    intro g hg
    have hi : Integrable (fun y => bF y * g y) (O.surface.restrict Qb) :=
      (hbm.restrict _).integrable_mul (hg.restrict _)
    rw [hrg, integral_cell_boundary hTS hCC hcu hO hkn hi]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (hsqm x) fun y hy => ?_
    change bF y * g y = ε⁻¹ * (g y * (f x.1 - gO y))
    rw [hbF, squareSum_of_mem (square_disjoint hCC z n) _ hy]
    ring
  -- ellipticity
  have hne : (ae (volume.restrict O.toSet)).NeBot := by
    refine ae_neBot.2 fun h => ?_
    have h1 : volume O.toSet ≠ 0 := by
      have h2 : O.toSet.Nonempty := by
        refine ⟨fun i => (O.lo i + O.hi i) / 2, fun i => ?_⟩
        have := hO i
        constructor <;> linarith
      exact (O.isOpen_toSet.measure_pos volume h2).ne'
    exact h1 (Measure.restrict_eq_zero.1 h)
  obtain ⟨lam, hlam, hcoe⟩ : ∃ lam : ℝ, 0 < lam ∧ ∀ᵐ x ∂volume.restrict O.toSet,
      ∀ ξ : Vec d, lam * vecNormSq ξ ≤ vecDot ξ (matVecMul (a x) ξ) := by
    obtain ⟨_, lam, Lam, h⟩ := ha
    obtain ⟨x, hx⟩ := h.exists
    exact ⟨lam, hx.1, h.mono fun y hy => hy.2.2.1⟩
  -- the quantities
  set D : ℕ → ℝ := fun s => ∫ x in O.toSet, vecNormSq ((W s).grad x) with hD
  set E : ℕ → ℝ := fun s =>
    ∫ x in O.toSet, vecDot ((W s).grad x) (matVecMul (a x) ((W s).grad x)) with hE
  set Sq : ℕ → ℝ := fun s => ∑ x : cutTerminals (unitCell z) n O, ε⁻¹ *
    ∫ y in (unitCell z).square x.1, gW s y ^ 2 ∂O.surface with hSq
  set Nw : ℕ → ℝ := fun s => ((s : ℝ) + 1) * ∑ j, ∫ y in P s j, gW s y ^ 2 ∂O.surface with hNw
  set Dl : ℕ → ℝ := fun s => ((s : ℝ) + 1) * ∑ j,
    ∫ y in P s j, (w s (Sum.inr j) - gO y) ^ 2 ∂O.surface with hDl
  set L : ℕ → ℝ := fun s => E s + Sq s + Nw s with hL
  have hs1 : ∀ s : ℕ, (0 : ℝ) < (s : ℝ) + 1 := fun s => by positivity
  have hDi : ∀ s, Integrable (fun x => vecNormSq ((W s).grad x)) (volume.restrict O.toSet) :=
    fun s => integrable_vecDot (W s).gradMemL2 (W s).gradMemL2
  have hEi : ∀ s, Integrable (fun x => vecDot ((W s).grad x) (matVecMul (a x) ((W s).grad x)))
      (volume.restrict O.toSet) := fun s =>
    integrable_vecDot (W s).gradMemL2 (memLp_flux ha (W s).gradMemL2)
  have hD0 : ∀ s, 0 ≤ D s := fun s => integral_nonneg fun _ => vecNormSq_nonneg _
  have hDE : ∀ s, lam * D s ≤ E s := by
    intro s
    rw [hD, hE]
    change lam * ∫ x in O.toSet, vecNormSq ((W s).grad x) ≤ _
    rw [← integral_const_mul]
    exact integral_mono_ae ((hDi s).const_mul _) (hEi s) (hcoe.mono fun x hx => hx _)
  have hE0 : ∀ s, 0 ≤ E s := fun s => le_trans (mul_nonneg hlam.le (hD0 s)) (hDE s)
  have hsq0 : ∀ (s : ℕ) (S : Set (Vec d)), 0 ≤ ∫ y in S, gW s y ^ 2 ∂O.surface := fun s S =>
    integral_nonneg fun _ => sq_nonneg _
  have hSq0 : ∀ s, 0 ≤ Sq s := fun s =>
    Finset.sum_nonneg fun _ _ => mul_nonneg hεi0 (hsq0 s _)
  have hNw0 : ∀ s, 0 ≤ Nw s := fun s =>
    mul_nonneg (hs1 s).le (Finset.sum_nonneg fun _ _ => hsq0 s _)
  have hDl0 : ∀ s, 0 ≤ Dl s := fun s => mul_nonneg (hs1 s).le
    (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
  have hL0 : ∀ s, 0 ≤ L s := fun s => add_nonneg (add_nonneg (hE0 s) (hSq0 s)) (hNw0 s)
  have hgWm : ∀ s, MemLp (gW s) 2 O.surface := fun s => (hWtr s).memL2
  -- integrals over the contacts of the cut patch
  have hpatch : ∀ (s : ℕ) (g : Vec d → ℝ), Integrable g O.surface → ∫ y, g y ∂O.surface =
      (∑ x : cutTerminals (unitCell z) n O, ∫ y in (unitCell z).square x.1, g y ∂O.surface) +
        ∑ j, ∫ y in P s j, g y ∂O.surface := by
    intro s g hg
    rw [integral_eq_sum_patch (hval s) hg, Fintype.sum_sum_type]
    rfl
  -- the equation of the difference
  have hid : ∀ s, L s = ((∫ y, r y * gW s y ∂O.surface) -
        ∫ x in O.toSet, vecDot (jF x) ((W s).grad x)) +
      ((s : ℝ) + 1) * ∑ j, ∫ y in P s j, gW s y * (w s (Sum.inr j) - gO y) ∂O.surface := by
    intro s
    have hweak := (hU s).weak (W s) (gW s) (hWtr s)
    have eL : ∫ x in O.toSet, vecDot ((W s).grad x) (matVecMul (a x) ((U s).grad x)) =
        (∫ x in O.toSet, vecDot (jF x) ((W s).grad x)) + E s := by
      have i1 : Integrable (fun x => vecDot (jF x) ((W s).grad x)) (volume.restrict O.toSet) :=
        integrable_vecDot hjm (W s).gradMemL2
      rw [hE, ← integral_add i1 (hEi s)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change (W s).grad x ⬝ᵥ (a x *ᵥ (U s).grad x) =
        (a x *ᵥ F.grad x) ⬝ᵥ (W s).grad x + (W s).grad x ⬝ᵥ (a x *ᵥ (W s).grad x)
      rw [hUg, mulVec_add, dotProduct_add, dotProduct_comm (a x *ᵥ F.grad x)]
    have hsplit : ∀ (S : Set (Vec d)) (c : ℝ),
        ∫ y in S, gW s y * (c - gU s y) ∂O.surface =
          (∫ y in S, gW s y * (c - gO y) ∂O.surface) - ∫ y in S, gW s y ^ 2 ∂O.surface := by
      intro S c
      have i1 : Integrable (fun y => gW s y * (c - gO y)) (O.surface.restrict S) :=
        ((hgWm s).restrict _).integrable_mul ((hfg c).restrict _)
      have i2 : Integrable (fun y => gW s y ^ 2) (O.surface.restrict S) :=
        ((hgWm s).restrict _).integrable_sq
      rw [← integral_sub i1 i2]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      change gW s y * (c - gU s y) = gW s y * (c - gO y) - (gU s y - gO y) ^ 2
      simp only [hgW]
      ring
    have eR : ∑ ξ, (cutContacts (unitCell z) n O (P s) fun _ => (s : ℝ) + 1).cond ξ *
          ∫ y in (cutContacts (unitCell z) n O (P s) fun _ => (s : ℝ) + 1).patch ξ,
            gW s y * (w s ξ - gU s y) ∂O.surface =
        ((∫ y, r y * gW s y ∂O.surface) - Sq s) +
          (((s : ℝ) + 1) * (∑ j, ∫ y in P s j, gW s y * (w s (Sum.inr j) - gO y) ∂O.surface) -
            Nw s) := by
      rw [Fintype.sum_sum_type, hℓ _ (hgWm s)]
      congr 1
      · rw [hSq]
        change _ = _ - ∑ x : cutTerminals (unitCell z) n O, ε⁻¹ *
          ∫ y in (unitCell z).square x.1, gW s y ^ 2 ∂O.surface
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        change ε⁻¹ * ∫ y in (unitCell z).square x.1,
          gW s y * (w s (Sum.inl x) - gU s y) ∂O.surface = _
        rw [hsplit, hwl, mul_sub]
      · rw [hNw]
        change ∑ j, ((s : ℝ) + 1) * ∫ y in P s j,
          gW s y * (w s (Sum.inr j) - gU s y) ∂O.surface = _
        rw [← Finset.mul_sum, Finset.sum_congr rfl fun j _ => hsplit (P s j) _,
          Finset.sum_sub_distrib, mul_sub]
    rw [eL, eR] at hweak
    change E s + Sq s + Nw s = _
    linarith only [hweak]
  -- Cauchy-Schwarz for the new contacts
  have hcs : ∀ s : ℕ, ((s : ℝ) + 1) *
      ∑ j, ∫ y in P s j, gW s y * (w s (Sum.inr j) - gO y) ∂O.surface ≤ √(Nw s) * √(Dl s) := by
    intro s
    have h1 : ∀ j, ∫ y in P s j, gW s y * (w s (Sum.inr j) - gO y) ∂O.surface ≤
        √(∫ y in P s j, gW s y ^ 2 ∂O.surface) *
          √(∫ y in P s j, (w s (Sum.inr j) - gO y) ^ 2 ∂O.surface) := by
      intro j
      have i1 : Integrable (fun y => gW s y * (w s (Sum.inr j) - gO y))
          (O.surface.restrict (P s j)) :=
        ((hgWm s).restrict _).integrable_mul ((hfg _).restrict _)
      exact (le_abs_self _).trans (abs_integral_le_integral_abs.trans
        (abs_integral_mul_le ((hgWm s).restrict _) ((hfg _).restrict _)))
    refine (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun j _ => h1 j).trans
      (Real.sum_sqrt_mul_sqrt_le _ (fun j => hsq0 s _)
        fun j => integral_nonneg fun _ => sq_nonneg _)) (hs1 s).le).trans_eq ?_
    rw [hNw, hDl]
    change _ = √(((s : ℝ) + 1) * _) * √(((s : ℝ) + 1) * _)
    rw [Real.sqrt_mul (hs1 s).le, Real.sqrt_mul (hs1 s).le, mul_mul_mul_comm,
      Real.mul_self_sqrt (hs1 s).le]
  -- the averaging error
  have hDlt : Tendsto Dl atTop (𝓝 0) := by
    have hb : ∀ s, Dl s ≤ K ^ 2 * O.surface.real univ * (1 / ((s : ℝ) + 1)) := by
      intro s
      have h1 : ∀ j, ∫ y in P s j, (w s (Sum.inr j) - gO y) ^ 2 ∂O.surface ≤
          (K / ((s : ℝ) + 1)) ^ 2 * O.surface.real (P s j) := by
        intro j
        have i1 : Integrable (fun y => (w s (Sum.inr j) - gO y) ^ 2)
            (O.surface.restrict (P s j)) := ((hfg _).restrict _).integrable_sq
        have i2 : Integrable (fun _ : Vec d => (K / ((s : ℝ) + 1)) ^ 2)
            (O.surface.restrict (P s j)) := integrable_const _
        refine (integral_mono_ae i1 i2 ((hwr s j).mono fun y hy => ?_)).trans_eq ?_
        · refine sq_le_sq.2 (hy.trans (le_abs_self _))
        · rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_comm]
      have h2 : ∑ j, O.surface.real (P s j) ≤ O.surface.real univ := by
        rw [← measureReal_iUnion_fintype (hPd s) (hPm s)]
        exact measureReal_mono (subset_univ _)
      refine (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun j _ => h1 j).trans_eq
        (Finset.mul_sum _ _ _).symm) (hs1 s).le).trans ?_
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
        (hs1 s).le).trans_eq ?_
      have := (hs1 s).ne'
      field_simp
    have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      (K ^ 2 * O.surface.real univ)
    rw [mul_zero] at h0
    exact squeeze_zero hDl0 hb h0
  -- coercivity
  obtain ⟨C, hC0, hC⟩ := exists_coercive hO
  set K2 : ℝ := √((C + 1) * (1 + lam⁻¹)) with hK2
  have hK20 : 0 ≤ K2 := Real.sqrt_nonneg _
  have hgWsq : ∀ s, ∫ y, gW s y ^ 2 ∂O.surface ≤ Sq s + Nw s := by
    intro s
    rw [hpatch s _ (hgWm s).integrable_sq]
    refine add_le_add (Finset.sum_le_sum fun x _ => ?_) ?_
    · exact le_mul_of_one_le_left (hsq0 s _) hεi
    · exact le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => hsq0 s _)
        (le_add_of_nonneg_left (Nat.cast_nonneg s))
  have hnormW : ∀ s, √((∫ x in O.toSet, (W s).toFun x ^ 2) + D s) ≤ K2 * √(L s) := by
    intro s
    rw [hK2, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have h1 := hC (W s) (gW s) (hWtr s)
    have h2 : D s ≤ lam⁻¹ * E s := by
      rw [inv_mul_eq_div, le_div_iff₀ hlam, mul_comm]
      exact hDE s
    have h3 : (∫ y, gW s y ^ 2 ∂O.surface) + D s ≤ (1 + lam⁻¹) * L s := by
      have h4 := hgWsq s
      have h5 : lam⁻¹ * E s ≤ lam⁻¹ * L s := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hlam.le)
        change E s ≤ E s + Sq s + Nw s
        linarith only [hSq0 s, hNw0 s]
      have h6 : Sq s + Nw s ≤ L s := by
        change Sq s + Nw s ≤ E s + Sq s + Nw s
        linarith only [hE0 s]
      rw [add_mul, one_mul]
      linarith only [h2, h4, h5, h6]
    have h7 : 0 ≤ ∫ y, gW s y ^ 2 ∂O.surface := integral_nonneg fun _ => sq_nonneg _
    change (∫ x in O.toSet, (W s).toFun x ^ 2) + D s ≤ _
    refine le_trans ?_ (le_of_eq (mul_assoc (C + 1) (1 + lam⁻¹) (L s)).symm)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (by positivity))
    have h8 : (∫ x in O.toSet, (W s).toFun x ^ 2) ≤
        C * ((∫ y, gW s y ^ 2 ∂O.surface) + D s) := h1
    rw [add_mul, one_mul]
    linarith only [h7, h8]
  have hΓsq : ∀ s, √(∫ y, gW s y ^ 2 ∂O.surface.restrict Γ) ≤ √(L s) / √((s : ℝ) + 1) := by
    intro s
    rw [← Real.sqrt_div (hL0 s)]
    refine Real.sqrt_le_sqrt ((le_div_iff₀ (hs1 s)).2 ?_)
    have hUs : (⋃ j, P s j) ⊆ Γ := iUnion_subset (hPΓ s)
    have h1 : O.surface.restrict Γ = O.surface.restrict (⋃ j, P s j) := by
      refine Measure.restrict_congr_set (ae_eq_set.2 ⟨hPc s, ?_⟩)
      rw [sdiff_eq_empty.2 hUs, measure_empty]
    rw [h1, integral_iUnion_fintype (hPm s) (hPd s) fun _ => (hgWm s).integrable_sq.integrableOn,
      mul_comm]
    change Nw s ≤ E s + Sq s + Nw s
    linarith only [hE0 s, hSq0 s]
  -- the energy of the difference tends to zero
  have hsqL : Tendsto (fun s => √(L s)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun δ hδ => ?_
    set η : ℝ := δ / (2 * (K2 + 1)) with hη
    have hη0 : 0 < η := div_pos hδ (by positivity)
    obtain ⟨Ξ, hΞ0, hΞ⟩ := exists_approx hTE hO Γ hrm hjm vanish hη0
    have h1 : Tendsto (fun s : ℕ => Ξ / √((s : ℝ) + 1) + √(Dl s)) atTop (𝓝 0) := by
      have h2 := (Real.continuous_sqrt.tendsto 0).comp hDlt
      have h3 := (Real.continuous_sqrt.tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [Real.sqrt_zero] at h2 h3
      have h4 := (h3.const_mul Ξ).add h2
      rw [mul_zero, add_zero] at h4
      refine h4.congr fun s => ?_
      simp only [Function.comp_apply, one_mul, Real.sqrt_inv, div_eq_mul_inv]
    filter_upwards [(tendsto_order.1 h1).2 (δ / 2) (half_pos hδ)] with s hs
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h5 : L s ≤ √(L s) * (η * K2 + (Ξ / √((s : ℝ) + 1) + √(Dl s))) := by
      have h6 := hΞ (W s) (gW s) (hWtr s)
      have h7 := (le_abs_self _).trans h6
      have h8 := hcs s
      have h9 : √(Nw s) ≤ √(L s) := by
        refine Real.sqrt_le_sqrt ?_
        change Nw s ≤ E s + Sq s + Nw s
        linarith only [hE0 s, hSq0 s]
      have h10 := mul_le_mul_of_nonneg_left (hnormW s) hη0.le
      have h11 := mul_le_mul_of_nonneg_left (hΓsq s) hΞ0
      have h12 := mul_le_mul_of_nonneg_right h9 (Real.sqrt_nonneg (Dl s))
      have e : √(L s) * (η * K2 + (Ξ / √((s : ℝ) + 1) + √(Dl s))) =
          η * (K2 * √(L s)) + Ξ * (√(L s) / √((s : ℝ) + 1)) + √(L s) * √(Dl s) := by ring
      rw [e]
      conv_lhs => rw [hid s]
      exact add_le_add (h7.trans (add_le_add h10 h11)) (h8.trans h12)
    have h13 : √(L s) ≤ η * K2 + (Ξ / √((s : ℝ) + 1) + √(Dl s)) := by
      rcases (Real.sqrt_nonneg (L s)).eq_or_lt with h | h
      · rw [← h]
        positivity
      · refine le_of_mul_le_mul_left ?_ h
        rw [Real.mul_self_sqrt (hL0 s)]
        exact h5
    have h14 : η * K2 < δ / 2 := by
      have h15 : η * (K2 + 1) = δ / 2 := by
        rw [hη]
        field_simp
      linarith only [h15, hη0, mul_add η K2 1, mul_one η]
    linarith only [h13, h14, hs]
  have hLt : Tendsto L atTop (𝓝 0) := by
    have h := hsqL.pow 2
    rw [zero_pow two_ne_zero] at h
    exact h.congr fun s => Real.sq_sqrt (hL0 s)
  have hEt : Tendsto E atTop (𝓝 0) := squeeze_zero hE0 (fun s => by
    change E s ≤ E s + Sq s + Nw s
    linarith only [hSq0 s, hNw0 s]) hLt
  have hSqt : Tendsto Sq atTop (𝓝 0) := squeeze_zero hSq0 (fun s => by
    change Sq s ≤ E s + Sq s + Nw s
    linarith only [hE0 s, hNw0 s]) hLt
  have hNwt : Tendsto Nw atTop (𝓝 0) := squeeze_zero hNw0 (fun s => by
    change Nw s ≤ E s + Sq s + Nw s
    linarith only [hE0 s, hSq0 s]) hLt
  have hDt : Tendsto D atTop (𝓝 0) := by
    have h := hEt.const_mul lam⁻¹
    rw [mul_zero] at h
    refine squeeze_zero hD0 (fun s => ?_) h
    rw [inv_mul_eq_div, le_div_iff₀ hlam, mul_comm]
    exact hDE s
  have hsqt : ∀ x : cutTerminals (unitCell z) n O,
      Tendsto (fun s => ∫ y in (unitCell z).square x.1, gW s y ^ 2 ∂O.surface) atTop (𝓝 0) := by
    intro x
    refine squeeze_zero (fun s => hsq0 s _) (fun s => ?_) hSqt
    refine (le_mul_of_one_le_left (hsq0 s _) hεi).trans ?_
    exact Finset.single_le_sum (f := fun x : cutTerminals (unitCell z) n O => ε⁻¹ *
      ∫ y in (unitCell z).square x.1, gW s y ^ 2 ∂O.surface)
      (fun _ _ => mul_nonneg hεi0 (hsq0 s _)) (Finset.mem_univ x)
  have hgrad : ∀ q : Vec d → Vec d, (∀ i, MemLp (fun x => q x i) 2 (volume.restrict O.toSet)) →
      Tendsto (fun s => ∫ x in O.toSet, vecDot (q x) ((W s).grad x)) atTop (𝓝 0) := by
    intro q hq
    have h1 : ∀ i, Tendsto (fun s => ∫ x in O.toSet, q x i * (W s).grad x i) atTop (𝓝 0) := by
      intro i
      refine tendsto_integral_mul_zero (hq i) (fun s => (W s).gradMemL2 i) ?_
      refine squeeze_zero (fun s => integral_nonneg fun _ => sq_nonneg _) (fun s => ?_) hDt
      refine integral_mono ((W s).gradMemL2 i).integrable_sq (hDi s) fun x => ?_
      change (W s).grad x i ^ 2 ≤ ∑ j, (W s).grad x j * (W s).grad x j
      rw [sq]
      exact Finset.single_le_sum (f := fun j => (W s).grad x j * (W s).grad x j)
        (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
    have h2 := tendsto_finsetSum Finset.univ fun i _ => h1 i
    rw [Finset.sum_const_zero] at h2
    refine h2.congr fun s => ?_
    exact (integral_finsetSum _ fun i _ => (hq i).integrable_mul ((W s).gradMemL2 i)).symm
  refine ⟨fun x => ?_, ?_⟩
  · have h1 : Tendsto (fun s => ∫ y in (unitCell z).square x.1, (1 : ℝ) * gW s y ∂O.surface)
        atTop (𝓝 0) :=
      tendsto_integral_mul_zero (memLp_const 1) (fun s => (hgWm s).restrict _) (hsqt x)
    have h2 := (h1.const_mul ε⁻¹).const_sub
      (ε⁻¹ * ∫ y in (unitCell z).square x.1, (f x.1 - gO y) ∂O.surface)
    rw [mul_zero, sub_zero] at h2
    refine h2.congr fun s => ?_
    have h3 : (Λ' s *ᵥ w s) (Sum.inl x) = ε⁻¹ *
        ∫ y in (unitCell z).square x.1, (w s (Sum.inl x) - gU s y) ∂O.surface :=
      hcurU s (Sum.inl x)
    have i1 : Integrable (fun y => f x.1 - gO y)
        (O.surface.restrict ((unitCell z).square x.1)) :=
      ((hfg _).restrict _).integrable one_le_two
    have i2 : Integrable (fun y => (1 : ℝ) * gW s y)
        (O.surface.restrict ((unitCell z).square x.1)) :=
      (((hgWm s).restrict _).integrable one_le_two).const_mul _
    rw [h3, hwl, ← mul_sub, ← integral_sub i1 i2]
    refine congrArg _ (integral_congr_ae (ae_of_all _ fun y => ?_))
    simp only [hgW]
    ring
  · set A0 := ∫ y in O.toSet, vecDot (F.grad y) (matVecMul (a y) (F.grad y)) with hA0
    have hA : Tendsto (fun s => ∫ x in O.toSet,
        vecDot ((U s).grad x) (matVecMul (a x) ((U s).grad x))) atTop (𝓝 A0) := by
      have h1 := ((hgrad jF hjm).const_add A0).add
        ((hgrad (fun x => matVecMul (a x)ᵀ (F.grad x)) hjT).add hEt)
      rw [add_zero, add_zero, add_zero] at h1
      refine h1.congr fun s => ?_
      have i0 : Integrable (fun x => vecDot (F.grad x) (matVecMul (a x) (F.grad x)))
          (volume.restrict O.toSet) := integrable_vecDot hFg hjm
      have i1 : Integrable (fun x => vecDot (jF x) ((W s).grad x)) (volume.restrict O.toSet) :=
        integrable_vecDot hjm (W s).gradMemL2
      have i2 : Integrable (fun x => vecDot (matVecMul (a x)ᵀ (F.grad x)) ((W s).grad x))
          (volume.restrict O.toSet) := integrable_vecDot hjT (W s).gradMemL2
      have i01 : Integrable (fun x => vecDot (F.grad x) (matVecMul (a x) (F.grad x)) +
          vecDot (jF x) ((W s).grad x)) (volume.restrict O.toSet) := i0.add i1
      have i2E : Integrable (fun x => vecDot (matVecMul (a x)ᵀ (F.grad x)) ((W s).grad x) +
          vecDot ((W s).grad x) (matVecMul (a x) ((W s).grad x))) (volume.restrict O.toSet) :=
        i2.add (hEi s)
      rw [hA0, hE, ← integral_add i0 i1, ← integral_add i2 (hEi s), ← integral_add i01 i2E]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change F.grad x ⬝ᵥ (a x *ᵥ F.grad x) + (a x *ᵥ F.grad x) ⬝ᵥ (W s).grad x +
          (((a x)ᵀ *ᵥ F.grad x) ⬝ᵥ (W s).grad x +
            (W s).grad x ⬝ᵥ (a x *ᵥ (W s).grad x)) =
        (U s).grad x ⬝ᵥ (a x *ᵥ (U s).grad x)
      have e : ((a x)ᵀ *ᵥ F.grad x) ⬝ᵥ (W s).grad x = F.grad x ⬝ᵥ (a x *ᵥ (W s).grad x) := by
        rw [mulVec_transpose, ← dotProduct_mulVec]
      rw [e, hUg, mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
        dotProduct_comm (a x *ᵥ F.grad x)]
    have hB : Tendsto (fun s => ∑ x : cutTerminals (unitCell z) n O, ε⁻¹ *
          ∫ y in (unitCell z).square x.1, (f x.1 - gU s y) ^ 2 ∂O.surface) atTop
        (𝓝 (∑ x : cutTerminals (unitCell z) n O, ε⁻¹ *
          ∫ y in (unitCell z).square x.1, (f x.1 - gO y) ^ 2 ∂O.surface)) := by
      refine tendsto_finsetSum _ fun x _ => Tendsto.const_mul _ ?_
      have h1 := tendsto_integral_sub_sq (p := fun y => f x.1 - gO y) (h := gW)
        ((hfg _).restrict ((unitCell z).square x.1)) (fun s => (hgWm s).restrict _) (hsqt x)
      refine h1.congr fun s => integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [hgW]
      ring
    have hCt : Tendsto (fun s : ℕ => ∑ j, ((s : ℝ) + 1) *
        ∫ y in P s j, (w s (Sum.inr j) - gU s y) ^ 2 ∂O.surface) atTop (𝓝 0) := by
      have h1 := (hDlt.const_mul 2).add (hNwt.const_mul 2)
      rw [mul_zero, add_zero] at h1
      refine squeeze_zero (fun s => Finset.sum_nonneg fun j _ =>
        mul_nonneg (hs1 s).le (integral_nonneg fun _ => sq_nonneg _)) (fun s => ?_) h1
      have h2 : ∀ j, ∫ y in P s j, (w s (Sum.inr j) - gU s y) ^ 2 ∂O.surface ≤
          2 * (∫ y in P s j, (w s (Sum.inr j) - gO y) ^ 2 ∂O.surface) +
            2 * ∫ y in P s j, gW s y ^ 2 ∂O.surface := by
        intro j
        have i1 : Integrable (fun y => 2 * (w s (Sum.inr j) - gO y) ^ 2)
            (O.surface.restrict (P s j)) := ((hfg _).restrict _).integrable_sq.const_mul _
        have i2 : Integrable (fun y => 2 * gW s y ^ 2) (O.surface.restrict (P s j)) :=
          ((hgWm s).restrict _).integrable_sq.const_mul _
        have i3 : Integrable (fun y => 2 * (w s (Sum.inr j) - gO y) ^ 2 + 2 * gW s y ^ 2)
            (O.surface.restrict (P s j)) := i1.add i2
        have i4 : Integrable (fun y => (w s (Sum.inr j) - gU s y) ^ 2)
            (O.surface.restrict (P s j)) :=
          (((memLp_const (w s (Sum.inr j))).sub (hU s).trace.memL2).restrict _).integrable_sq
        rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
        refine integral_mono i4 i3 fun y => ?_
        have e : w s (Sum.inr j) - gU s y = (w s (Sum.inr j) - gO y) - gW s y := by
          simp only [hgW]
          ring
        change (w s (Sum.inr j) - gU s y) ^ 2 ≤ _
        rw [e]
        nlinarith only [sq_nonneg ((w s (Sum.inr j) - gO y) + gW s y)]
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => h2 j)
        (hs1 s).le).trans_eq ?_
      rw [hDl, hNw, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    have h := (hA.add hB).add hCt
    rw [add_zero] at h
    refine h.congr fun s => ?_
    have hen := (hRE d O hO a ha _ _ (hval s) (Λ' s) (hΛ' s) (w s) (U s) (gU s) (hU s)).2.1
    rw [hen, Fintype.sum_sum_type, add_assoc]
    refine congrArg _ (congrArg₂ (· + ·) (Finset.sum_congr rfl fun x _ => ?_) rfl)
    change ε⁻¹ * ∫ y in (unitCell z).square x.1, (f x.1 - gU s y) ^ 2 ∂O.surface =
      ε⁻¹ * ∫ y in (unitCell z).square x.1, (w s (Sum.inl x) - gU s y) ^ 2 ∂O.surface
    rw [hwl]

end HDHC.C6
