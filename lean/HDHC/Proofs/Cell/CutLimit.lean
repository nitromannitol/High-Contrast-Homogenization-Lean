module

public import HDHC.Proofs.Cell.CutLimit.Limit
public import HDHC.Statements.Cell.CutLimit
public import HDHC.Statements.Cell.ForwardExtension
public import HDHC.Statements.Cell.RobinNetwork

/-!
# (3.7): the limit of the cut

Target `HDHC.CutLimit.Stmt`. The proof is that of Proposition (3.7): the new contacts are
fine enough that the averages of the traces of the extensions converge to them, and a functional
that vanishes on the functions with zero trace on the cut replaces the weak limits.
-/

public section

open MeasureTheory Set Filter Topology Matrix

namespace HDHC

open C6 in
theorem CutLimit.proof_of (hRN : RobinNetwork.Stmt) (hRE : RobinEnergy.Stmt)
    (hFE : ForwardExtension.Stmt) (hTE : TraceExists.Stmt) (hTO : TraceOperations.Stmt)
    (hTS : TraceSubBox.Stmt) (hCC : CellContacts.Stmt) (hNTG : NormalTraceGreen.Stmt) :
    CutLimit.Stmt := by
  intro d _ z a n k N hkn Λ hΛ O hO hcu
  have hQ : (unitCell z).toBox.IsNondegenerate := cell_nondeg z
  have hsub : O.toSet ⊆ (unitCell z).toBox.toSet := toSet_subset_cell hcu
  have haQ : IsEllipticOn (unitCell z).toBox.toSet a.field := isEllipticOn_coeff a _
  have haO : IsEllipticOn O.toSet a.field := isEllipticOn_coeff a _
  have h𝒬 := cell_valid hCC z n
  have hfin := isFiniteMeasure_surface O
  -- the extensions of the basis voltages
  choose F gF hF _ using fun x : Terminal d n => hΛ (Pi.single x 1)
  have hlin : ∀ f : Terminal d n → ℝ, ∃ Ff : H1Function (unitCell z).toBox.toSet,
      (Ff.toFun = fun y => ∑ x, f x * (F x).toFun y) ∧
      (Ff.grad = fun y => ∑ x, f x • (F x).grad y) ∧
      IsForwardExtension (unitCell z).toBox ((unitCell z).contacts n (mesh n)⁻¹) a.field f Ff
        fun y => ∑ x, f x * gF x y := by
    intro f
    obtain ⟨Ff, h1, h2⟩ := exists_h1_sum Finset.univ f F
    have h := forward_sum hQ haQ Finset.univ f (φ := fun x => Pi.single x 1)
      (fun x _ => hF x) h1 h2
    have e : (fun y => ∑ x, f x * (Pi.single x 1 : Terminal d n → ℝ) y) = f := by
      funext y
      simp [Pi.single_apply]
    rw [e] at h
    exact ⟨Ff, h1, h2, h⟩
  -- their traces on the patch
  choose h hh using fun x => (hTE d O hO).1 (restrictH1 hsub (F x))
  have hpos : ∀ x, ∀ᵐ y ∂O.surface, 0 ≤ h x y := by
    intro x
    have h1 := ((hFE d _ hQ a.field haQ _ _ h𝒬 (Pi.single x 1)).2 (F x) (gF x) (hF x)).2.1
      (fun y => by
        rw [Pi.single_apply]
        split_ifs <;> norm_num)
    exact trace_nonneg hTE hTO hO (hh x) (ae_restrict_of_ae_restrict_of_subset hsub h1.1)
  have hsum : ∀ᵐ y ∂O.surface, ∑ x, h x y = 1 := by
    obtain ⟨F1, F1f, F1g, hF1⟩ := hlin fun _ => 1
    obtain ⟨u1, u1f, u1g, u1tr⟩ := exists_smooth_trace hQ (fun _ => 1) contDiff_const
    have u1g0 : u1.grad = fun _ => 0 := by
      rw [u1g]
      funext x i
      simp
    have hc : IsForwardExtension (unitCell z).toBox ((unitCell z).contacts n (mesh n)⁻¹)
        a.field (fun _ => 1) u1 fun _ => 1 := by
      refine ⟨u1tr, fun v k _ => ?_⟩
      have e1 : ∀ x, vecDot (v.grad x) (matVecMul (a.field x) (u1.grad x)) = 0 := by
        intro x
        rw [u1g0]
        change v.grad x ⬝ᵥ (a.field x *ᵥ 0) = 0
        rw [mulVec_zero, dotProduct_zero]
      simp only [e1, integral_zero, sub_self, mul_zero, Finset.sum_const_zero]
    have huniq := ((hFE d _ hQ a.field haQ _ _ h𝒬 (fun _ => 1)).2 F1 _ hF1).1 u1 _ hc
    obtain ⟨v1, v1f, v1g, v1tr⟩ := exists_smooth_trace hO (fun _ => 1) contDiff_const
    have htr : IsTrace O (restrictH1 hsub F1) fun y => ∑ x, 1 * h x y :=
      isTrace_sum hO Finset.univ (fun _ => 1) (u := fun x => restrictH1 hsub (F x))
        (fun x _ => hh x) F1f F1g
    have h1 := trace_ae_eq hTE hO htr v1tr
      (by
        rw [v1f, ← u1f]
        exact ae_restrict_of_ae_restrict_of_subset hsub huniq.1)
      (by
        have e : v1.grad = u1.grad := by
          rw [v1g, u1g]
        rw [e]
        exact ae_restrict_of_ae_restrict_of_subset hsub huniq.2.1)
    filter_upwards [h1] with y hy
    simpa using hy
  -- measurable versions with values in `[0, 1]`
  set G : Terminal d n → Vec d → ℝ := fun x y =>
    min (max ((hh x).memL2.aestronglyMeasurable.mk (h x) y) 0) 1 with hG
  have hGm : ∀ x, Measurable (G x) := fun x =>
    (((hh x).memL2.aestronglyMeasurable.stronglyMeasurable_mk.measurable).max
      measurable_const).min measurable_const
  have hG0 : ∀ x y, 0 ≤ G x y := fun x y => le_min (le_max_right _ _) zero_le_one
  have hG1 : ∀ x y, G x y ≤ 1 := fun x y => min_le_right _ _
  have hGh : ∀ᵐ y ∂O.surface, ∀ x, G x y = h x y := by
    have h1 : ∀ᵐ y ∂O.surface, ∀ x, h x y = (hh x).memL2.aestronglyMeasurable.mk (h x) y :=
      ae_all_iff.2 fun x => (hh x).memL2.aestronglyMeasurable.ae_eq_mk
    filter_upwards [h1, hsum, ae_all_iff.2 hpos] with y hy hs hp x
    have h2 : h x y ≤ 1 :=
      hs ▸ Finset.single_le_sum (f := fun x => h x y) (fun x _ => hp x) (Finset.mem_univ x)
    change min (max ((hh x).memL2.aestronglyMeasurable.mk (h x) y) 0) 1 = h x y
    rw [← hy x, max_eq_left (hp x), min_eq_left h2]
  have hGsum : ∀ᵐ y ∂O.surface, ∑ x, G x y = 1 := by
    filter_upwards [hGh, hsum] with y h1 h2
    simp only [h1, h2]
  have hGi : ∀ (x : Terminal d n) (S : Set (Vec d)), Integrable (G x) (O.surface.restrict S) := by
    intro x S
    refine Integrable.of_bound (hGm x).aestronglyMeasurable 1 (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hG0 x y)]
    exact hG1 x y
  -- the new contacts
  set Γ := O.boundary \ (unitCell z).toBox.boundary with hΓ
  have hΓm : MeasurableSet Γ := (measurableSet_boundary O).diff (measurableSet_boundary _)
  choose J P hPm hPpos hPΓ hPd hPc hPo using fun s : ℕ =>
    exists_level_partition O.surface hΓm G hGm hG0 hG1 (s + 1) (Nat.succ_pos s)
  have hsqQ : ∀ x : Terminal d n, (unitCell z).square x ⊆ (unitCell z).toBox.boundary :=
    fun x => square_subset_cell_boundary z x
  have hval : ∀ s, (cutContacts (unitCell z) n O (P s) fun _ => (s : ℝ) + 1).IsValid O := by
    intro s
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro (x | j)
      · exact square_measurableSet hCC z x.1
      · exact hPm s j
    · rintro (x | j)
      · change 0 < O.surface ((unitCell z).square x.1)
        have h1 := surface_real_square hTS hCC hcu hO x
        have h2 : 0 < contactArea d n := pow_pos (mesh_pos n) _
        rw [← h1] at h2
        exact (ENNReal.toReal_pos_iff.1 h2).1
      · exact hPpos s j
    · have hmix : ∀ (x : cutTerminals (unitCell z) n O) (j : Fin (J s)),
          Disjoint ((unitCell z).square x.1) (P s j) := fun x j =>
        Set.disjoint_left.2 fun y hy hy' => (hPΓ s j hy').2 (hsqQ x.1 hy)
      rintro (x | j) (x' | j') hne
      · exact square_disjoint hCC z n fun e => hne (congrArg Sum.inl (Subtype.ext e))
      · exact hmix x j'
      · exact (hmix x' j).symm
      · exact hPd s fun e => hne (congrArg Sum.inr e)
    · change ∀ᵐ y ∂O.surface, y ∈ ⋃ ξ, (cutContacts (unitCell z) n O (P s)
        fun _ => (s : ℝ) + 1).patch ξ
      have h1 := (ae_restrict_iff' (measurableSet_boundary (unitCell z).toBox)).1
        (ae_mem_square hTS hCC hcu hO hkn)
      have h2 : ∀ᵐ y ∂O.surface, y ∉ Γ \ ⋃ j, P s j := measure_eq_zero_iff_ae_notMem.1 (hPc s)
      filter_upwards [h1, h2, Box.ae_surface_mem_boundary hO] with y hy hy2 hyO
      rw [mem_iUnion]
      by_cases hyQ : y ∈ (unitCell z).toBox.boundary
      · obtain ⟨x, hx⟩ := hy hyQ
        exact ⟨Sum.inl x, hx⟩
      · have h3 : y ∈ ⋃ j, P s j := by
          by_contra h3
          exact hy2 ⟨⟨hyO, hyQ⟩, h3⟩
        obtain ⟨j, hj⟩ := mem_iUnion.1 h3
        exact ⟨Sum.inr j, hj⟩
    · rintro (x | j)
      · exact inv_pos.2 (mesh_pos n)
      · change (0 : ℝ) < (s : ℝ) + 1
        positivity
  -- the maps of the cut patches and the averages
  choose Λ' hΛ' _ using fun s => (hRN d O hO a.field haO _ _ (hval s)).1
  set R : ∀ s, Matrix (cutTerminals (unitCell z) n O ⊕ Fin (J s)) (Terminal d n) ℝ :=
    fun s => Matrix.of fun ξ x => Sum.elim (fun y => (Pi.single y.1 1 : Terminal d n → ℝ) x)
      (fun j => (O.surface.real (P s j))⁻¹ * ∫ y in P s j, G x y ∂O.surface) ξ with hR
  have hPreal : ∀ s j, 0 < O.surface.real (P s j) := fun s j =>
    ENNReal.toReal_pos (hPpos s j).ne' (measure_ne_top _ _)
  have hRl : ∀ (s : ℕ) (f : Terminal d n → ℝ) (x : cutTerminals (unitCell z) n O),
      (R s *ᵥ f) (Sum.inl x) = f x.1 := by
    intro s f x
    change (Pi.single x.1 1 : Terminal d n → ℝ) ⬝ᵥ f = f x.1
    rw [single_dotProduct, one_mul]
  have hRr : ∀ (s : ℕ) (f : Terminal d n → ℝ) (j : Fin (J s)), (R s *ᵥ f) (Sum.inr j) =
      (O.surface.real (P s j))⁻¹ * ∫ y in P s j, ∑ x, f x * G x y ∂O.surface := by
    intro s f j
    change ∑ x, ((O.surface.real (P s j))⁻¹ * ∫ y in P s j, G x y ∂O.surface) * f x = _
    rw [integral_finsetSum _ fun x _ => (hGi x (P s j)).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_const_mul]
    ring
  refine ⟨J, P, fun s _ => (s : ℝ) + 1, Λ', R, fun s => ⟨hval s, hΛ' s, ?_, ?_, fun f x =>
    hRl s f x⟩, fun f => ?_⟩
  · rintro (y | j) x
    · change 0 ≤ (Pi.single y.1 1 : Terminal d n → ℝ) x
      rw [Pi.single_apply]
      split_ifs <;> norm_num
    · exact mul_nonneg (inv_nonneg.2 (hPreal s j).le) (integral_nonneg fun y => hG0 x y)
  · rintro (y | j)
    · change ∑ x, (Pi.single y.1 1 : Terminal d n → ℝ) x = 1
      simp
    · change ∑ x, (O.surface.real (P s j))⁻¹ * ∫ y in P s j, G x y ∂O.surface = 1
      rw [← Finset.mul_sum, ← integral_finsetSum _ fun x _ => hGi x (P s j),
        integral_congr_ae (ae_restrict_of_ae hGsum), integral_const,
        measureReal_restrict_apply_univ, smul_eq_mul, mul_one,
        inv_mul_cancel₀ (hPreal s j).ne']
  -- the limits
  obtain ⟨Ff, Fff, Ffg, hFf⟩ := hlin f
  obtain ⟨gO, hgO, hgOF, hbn⟩ := cell_current hTE hTS hCC hO haQ hFf hsub
  have hgOG : ∀ᵐ y ∂O.surface, gO y = ∑ x, f x * G x y := by
    have htr : IsTrace O (restrictH1 hsub Ff) fun y => ∑ x, f x * h x y :=
      isTrace_sum hO Finset.univ f (u := fun x => restrictH1 hsub (F x)) (fun x _ => hh x)
        Fff Ffg
    have h1 := trace_ae_eq hTE hO hgO htr EventuallyEq.rfl EventuallyEq.rfl
    filter_upwards [h1, hGh] with y h2 h3
    rw [h2]
    exact Finset.sum_congr rfl fun x _ => by rw [h3]
  have hwr : ∀ (s : ℕ) (j : Fin (J s)), ∀ᵐ y ∂O.surface.restrict (P s j),
      |(R s *ᵥ f) (Sum.inr j) - gO y| ≤ (∑ x, |f x|) / ((s : ℝ) + 1) := by
    intro s j
    have : IsFiniteMeasure (O.surface.restrict (P s j)) := inferInstance
    filter_upwards [ae_restrict_of_ae hgOG, ae_restrict_mem (hPm s j)] with y hy hmem
    set φ : Vec d → ℝ := fun y => ∑ x, f x * G x y with hφ
    have hφi : Integrable φ (O.surface.restrict (P s j)) :=
      integrable_finsetSum _ fun x _ => (hGi x (P s j)).const_mul _
    have hosc : ∀ y' ∈ P s j, |φ y' - φ y| ≤ (∑ x, |f x|) / ((s : ℝ) + 1) := by
      intro y' hy'
      rw [hφ, div_eq_mul_inv, Finset.sum_mul]
      change |(∑ x, f x * G x y') - ∑ x, f x * G x y| ≤ _
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [← mul_sub, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h1 := hPo s j x y' hy' y hmem
      rwa [Nat.cast_add_one] at h1
    have hm := hPreal s j
    have e : (R s *ᵥ f) (Sum.inr j) - gO y =
        (O.surface.real (P s j))⁻¹ * ∫ y' in P s j, (φ y' - φ y) ∂O.surface := by
      have i1 : Integrable (fun _ : Vec d => φ y) (O.surface.restrict (P s j)) :=
        integrable_const _
      rw [hRr, hy, integral_sub hφi i1, integral_const, measureReal_restrict_apply_univ,
        smul_eq_mul, mul_sub, inv_mul_cancel_left₀ hm.ne']
    have hb : |∫ y' in P s j, (φ y' - φ y) ∂O.surface| ≤
        (∑ x, |f x|) / ((s : ℝ) + 1) * O.surface.real (P s j) := by
      have h1 := norm_setIntegral_le_of_norm_le_const (μ := O.surface) (s := P s j)
        (f := fun y' => φ y' - φ y) (C := (∑ x, |f x|) / ((s : ℝ) + 1)) (measure_lt_top _ _)
        fun y' hy' => (Real.norm_eq_abs _).trans_le (hosc y' hy')
      rwa [Real.norm_eq_abs] at h1
    rw [e, abs_mul, abs_of_pos (inv_pos.2 hm), inv_mul_le_iff₀ hm, mul_comm (O.surface.real _)]
    exact hb
  have hlim := cut_limit hRE hTE hNTG hTS hCC hcu hO hkn haO hsub Ff hgO hbn hval hPΓ hPd hPc
    hΛ' (fun s => R s *ᵥ f) (fun s x => hRl s f x) hwr
  -- the values of the limits
  have hsq : ∀ (x : cutTerminals (unitCell z) n O) (φ ψ : Vec d → ℝ),
      φ =ᵐ[(unitCell z).toBox.surface.restrict ((unitCell z).square x.1)] ψ →
      φ =ᵐ[O.surface.restrict ((unitCell z).square x.1)] ψ := by
    intro x φ ψ hae
    rwa [surface_restrict_square hTS hcu hO x]
  have hgOsq : ∀ x : cutTerminals (unitCell z) n O,
      gO =ᵐ[O.surface.restrict ((unitCell z).square x.1)] fun y => ∑ x, f x * gF x y :=
    fun x => ae_mono (square_le_cell z x.1 _) hgOF
  -- every forward extension of `f` agrees with `Ff`
  have huniq : ∀ (u : H1Function (unitCell z).toBox.toSet) (g : Vec d → ℝ),
      IsForwardExtension (unitCell z).toBox ((unitCell z).contacts n (mesh n)⁻¹) a.field f u g →
      u.grad =ᵐ[volume.restrict (unitCell z).toBox.toSet] Ff.grad ∧
      ∀ x : cutTerminals (unitCell z) n O,
        g =ᵐ[(unitCell z).toBox.surface.restrict ((unitCell z).square x.1)]
          fun y => ∑ x, f x * gF x y := by
    intro u g hu
    have h1 := ((hFE d _ hQ a.field haQ _ _ h𝒬 f).2 u g hu).1 Ff _ hFf
    exact ⟨h1.2.1, fun x => ae_restrict_of_ae h1.2.2⟩
  constructor
  · intro x
    obtain ⟨u, g, hu, hc⟩ := hΛ f
    have e : (Λ *ᵥ f) x.1 = (mesh n)⁻¹ *
        ∫ y in (unitCell z).square x.1, (f x.1 - gO y) ∂O.surface := by
      refine (hc x.1).trans ?_
      change (mesh n)⁻¹ * ∫ y in (unitCell z).square x.1, (f x.1 - g y)
        ∂(unitCell z).toBox.surface = _
      rw [← surface_restrict_square hTS hcu hO x]
      refine congrArg _ (integral_congr_ae ?_)
      filter_upwards [hsq x _ _ ((huniq u g hu).2 x), hgOsq x] with y h1 h2
      rw [h1, h2]
    rw [e]
    exact hlim.1 x
  · intro u g hu
    have h1 : ∫ y in O.toSet, vecDot (u.grad y) (matVecMul (a.field y) (u.grad y)) =
        ∫ y in O.toSet, vecDot (Ff.grad y) (matVecMul (a.field y) (Ff.grad y)) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (huniq u g hu).1] with y hy
      rw [hy]
    have h2 : ∀ x : cutTerminals (unitCell z) n O,
        ∫ y in (unitCell z).square x.1, (f x.1 - g y) ^ 2 ∂(unitCell z).toBox.surface =
          ∫ y in (unitCell z).square x.1, (f x.1 - gO y) ^ 2 ∂O.surface := by
      intro x
      rw [← surface_restrict_square hTS hcu hO x]
      refine integral_congr_ae ?_
      filter_upwards [hsq x _ _ ((huniq u g hu).2 x), hgOsq x] with y h3 h4
      rw [h3, h4]
    rw [h1, Finset.sum_congr rfl fun x _ => by rw [h2 x]]
    exact hlim.2

end HDHC
