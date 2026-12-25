module

public import HDHC.Defs.Exterior.ThinBox
public import HDHC.Proofs.Cell.Closing

/-!
# The gain on one cell

If the extension of a terminal voltage `f` of one cell has mean zero on all descendants of side
`r = 3⁻ᵏ`, then for a cutoff `χ ≥ 0` with bounded and Lipschitz derivative
`⟨χ f, Λ f⟩ ≥ -c ρ H r^{1-γ} ⟨f, Λ f⟩`.
The proof tests the equation of the extension with `χ u`. The two terms with a sign are dropped; the
term with `∇χ` is small by the mean zero and (3.1), and the term with the difference of `χ` between
a contact and its square is small by the trace on the faces of the small cubes.
-/

@[expose] public section

open MeasureTheory Matrix

namespace HDHC.ExtF

open HDHC.C6

/-- The small cubes lie in the cell. -/
private theorem sub_subset_cell (k : ℕ) (m : Fin 4 → Fin (3 ^ k)) :
    (sub (0 : Fin 4 → ℤ) k m).toBox.toSet ⊆ (unitCell (0 : Fin 4 → ℤ)).toBox.toSet := by
  intro x hx i
  have h := mem_sub_toSet.1 hx i
  have hm := mesh_pos k
  have h1 : ((m i : ℕ) : ℝ) + 1 ≤ (3 : ℝ) ^ k := by exact_mod_cast (m i).2
  have h2 := mul_le_mul_of_nonneg_right h1 hm.le
  rw [three_pow_mul_mesh] at h2
  rw [cell_lo, cell_hi]
  have h3 : (0 : ℝ) ≤ ((m i : ℕ) : ℝ) * mesh k := mul_nonneg (Nat.cast_nonneg _) hm.le
  exact ⟨by linarith only [h.1, h3], by linarith only [h.2, h2]⟩

/-- A node of depth `k` is a descendant of side `3⁻ᵏ`. -/
private theorem exists_node (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (m : Fin 4 → Fin (3 ^ k)) :
    ∃ p : InnerNode 4 1 n, p.depth = k ∧ p.cube = sub 0 k m := by
  have e : 1 * (k - 1 + 1) = k := by omega
  have e' : 3 ^ k = 3 ^ (1 * (k - 1 + 1)) := by rw [e]
  refine ⟨⟨⟨k - 1, by omega⟩, fun i => Fin.cast e' (m i)⟩, ?_, ?_⟩
  · change k - 1 + 1 = k
    omega
  · change (⟨fun i => -(1 / 2) + (((m i : ℕ) : ℝ) + 1 / 2) * mesh (1 * (k - 1 + 1)),
      mesh (1 * (k - 1 + 1))⟩ : Cube 4) = _
    rw [e]
    unfold C6.sub
    congr 1
    funext i
    simp only [base, Pi.zero_apply, Int.cast_zero, zero_sub]

/-- The cell is not degenerate. -/
private theorem cell_nondeg : (unitCell (0 : Fin 4 → ℤ)).toBox.IsNondegenerate := by
  have h := sub_nondeg (0 : Fin 4 → ℤ) 0 (fun _ => 0)
  rwa [sub_level_zero] at h

/-- The cell is the union of its small cubes. -/
private theorem cell_union (k : ℕ) :
    IsCellUnion (unitCell (0 : Fin 4 → ℤ)) (mesh k) (Fintype.card (Fin 4 → Fin (3 ^ k)))
      (unitCell (0 : Fin 4 → ℤ)).toBox := by
  classical
  refine ⟨Finset.univ.image (sub (0 : Fin 4 → ℤ) k), Finset.card_image_le, fun R hR => ?_, ?_⟩
  · obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hR
    exact ⟨descendant_sub 0 k m, rfl⟩
  · refine Set.Subset.antisymm (fun x hx => ?_) (Set.iUnion₂_subset fun R hR => ?_)
    · obtain ⟨m, hm⟩ := exists_mem_closed_sub (z := 0) k hx
      exact Set.mem_biUnion (Finset.mem_image_of_mem _ (Finset.mem_univ m)) hm
    · obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hR
      exact cube_closedSet_subset_cell m

/-- The trace of the extension on the faces of the small cubes. -/
private theorem trace_faces {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ c' : ℝ, 1 ≤ c' ∧ ∀ (ρ H : ℝ), 1 ≤ ρ → 1 ≤ H → ∀ a : CoeffSpace 4,
      HasDescendantBound γ ρ H (unitCell 0) a → ∀ (k : ℕ) (O : Box 4),
      O = (unitCell (0 : Fin 4 → ℤ)).toBox → ∀ (u : H1Function O.toSet) (g : Vec 4 → ℝ),
      IsTrace O u g →
      (∀ m : Fin 4 → Fin (3 ^ k),
        volumeAverage (sub (0 : Fin 4 → ℤ) k m).toSet u.toFun = 0) →
      (∀ (l : ℕ) (m : Fin 4 → Fin (3 ^ l)),
        IsCompatiblePair (sub (0 : Fin 4 → ℤ) l m).toSet
          (fun x => (u.grad x, matVecMul (a.field x) (u.grad x)))) →
      ∫ y, g y ^ 2 ∂O.surface ≤
        c' * ρ * H * mesh k ^ (1 - γ) *
          ∫ x in O.toSet,
            pairEnergy (a.field x) (u.grad x, matVecMul (a.field x) (u.grad x)) := by
  obtain ⟨c', hc'1, hB⟩ := BoxPoincare.proof 4 (by norm_num) γ hγ0 hγ1 1 le_rfl
  refine ⟨c', hc'1, fun ρ H hρ hH a hdesc k O hOdef u g htr hmean0 hcompat => ?_⟩
  have hsub : ∀ m : Fin 4 → Fin (3 ^ k), (sub (0 : Fin 4 → ℤ) k m).toBox.toSet ⊆ O.toSet :=
    fun m => by rw [hOdef]; exact sub_subset_cell k m
  have hO : O.IsNondegenerate := by rw [hOdef]; exact cell_nondeg
  have hcu : IsCellUnion (unitCell (0 : Fin 4 → ℤ)) (mesh k)
      (Fintype.card (Fin 4 → Fin (3 ^ k))) O := by rw [hOdef]; exact cell_union k
  set r : ℝ := mesh k with hr
  have hr0 : 0 < r := mesh_pos k
  set J : Vec 4 → Vec 4 := fun x => matVecMul (a.field x) (u.grad x) with hJ
  have hJm : ∀ i, MemLp (fun x => J x i) 2 (volume.restrict O.toSet) := fun i =>
    C6.memLp_flux (isEllipticOn_coeff a O) u.gradMemL2 i
  set e : Vec 4 → ℝ := fun x => pairEnergy (a.field x) (u.grad x, J x) with he
  have hei : IntegrableOn e O.toSet :=
    integrableOn_pairEnergy a (unitCell 0) one_pos O.measurableSet_toSet (by rw [hOdef]; exact subset_rfl)
      u.gradMemL2 hJm
  have hg2 : Integrable (fun y => g y ^ 2) O.surface := htr.memL2.integrable_sq
  have hface : ∀ m : Fin 4 → Fin (3 ^ k),
      ∫ y, g y ^ 2 ∂O.surface.restrict (sub (0 : Fin 4 → ℤ) k m).toBox.boundary ≤
        c' * ρ * H * r ^ (1 - γ) * ∫ x in (sub (0 : Fin 4 → ℤ) k m).toSet, e x := by
    intro m
    set D : Box 4 := (sub (0 : Fin 4 → ℤ) k m).toBox with hDdef
    have hD : D.IsNondegenerate := sub_nondeg 0 k m
    have hDO : D.toSet ⊆ O.toSet := hsub m
    set ug := restrictH1 hDO u with hug
    obtain ⟨h, hh⟩ := (TraceExists.proof 4 D hD).1 ug
    have hcuD : IsCellUnion (unitCell (0 : Fin 4 → ℤ)) r 1 D :=
      ⟨{sub 0 k m}, by simp, fun R hR => by
        rw [Finset.mem_singleton.1 hR]; exact ⟨descendant_sub 0 k m, rfl⟩, by simp [hDdef]⟩
    have hb := hB ρ H hρ hH 0 a hdesc k D hD hcuD ug h J hh (hcompat k m) 0
      (Or.inl (hmean0 m).symm)
    simp only [sub_zero] at hb
    have hb' : r * ∫ y, h y ^ 2 ∂D.surface ≤
        r * (c' * ρ * H * r ^ (1 - γ) * ∫ x in D.toSet, e x) := by
      have h1 : r ^ (2 - γ) = r * r ^ (1 - γ) := by
        rw [show (2 : ℝ) - γ = 1 + (1 - γ) by ring, Real.rpow_add hr0, Real.rpow_one]
      refine (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)).trans
        (hb.trans_eq ?_)
      rw [← hr, h1]
      change c' * ρ * H * (r * r ^ (1 - γ)) * (∫ x in D.toSet, e x) = _
      ring
    obtain ⟨hs, htrace, -⟩ := TraceSubBox.proof 4 D O hD hO hDO
    have hae : h =ᵐ[D.surface.restrict O.boundary] g :=
      htrace u g htr ug h hh Filter.EventuallyEq.rfl
    calc ∫ y, g y ^ 2 ∂O.surface.restrict D.boundary
        = ∫ y, h y ^ 2 ∂D.surface.restrict O.boundary := by
          rw [← hs]
          exact integral_congr_ae (hae.mono fun y hy => by simp only [hy])
      _ ≤ ∫ y, h y ^ 2 ∂D.surface :=
          setIntegral_le_integral hh.memL2.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)
      _ ≤ _ := le_of_mul_le_mul_left hb' hr0
  have hgS : ∫ y, g y ^ 2 ∂O.surface ≤ c' * ρ * H * r ^ (1 - γ) * ∫ x in O.toSet, e x := by
    have hle : O.surface ≤ Measure.sum fun m : Fin 4 → Fin (3 ^ k) =>
        O.surface.restrict (sub (0 : Fin 4 → ℤ) k m).toBox.boundary := by
      have h : ∀ᵐ x ∂O.surface,
          x ∈ ⋃ m : Fin 4 → Fin (3 ^ k), (sub (0 : Fin 4 → ℤ) k m).toBox.boundary := by
        filter_upwards [Box.ae_surface_mem_boundary hO] with x hx
        have hxc := hx.1
        rw [hOdef] at hxc
        obtain ⟨m, hm⟩ := exists_mem_closed_sub (z := 0) k hxc
        exact Set.mem_iUnion.2 ⟨m, hm, fun h' => hx.2 (hsub m h')⟩
      conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem h]
      exact Measure.restrict_iUnion_le
    rw [Measure.sum_fintype] at hle
    have hint : Integrable (fun y => g y ^ 2) (∑ m : Fin 4 → Fin (3 ^ k),
        O.surface.restrict (sub (0 : Fin 4 → ℤ) k m).toBox.boundary) :=
      integrable_finsetSum_measure.2 fun m _ => hg2.restrict
    refine (integral_mono_measure hle (ae_of_all _ fun _ => sq_nonneg _) hint).trans ?_
    rw [integral_finsetSum_measure fun m _ => hg2.restrict,
      setIntegral_eq_sum hcu le_rfl hei, Finset.mul_sum]
    have hin : inside (0 : Fin 4 → ℤ) O k = Finset.univ :=
      Finset.eq_univ_iff_forall.2 fun m => mem_inside.2 (hsub m)
    rw [hin]
    exact Finset.sum_le_sum fun m _ => hface m
  exact hgS

/-- One contact: the value `p` of `χ` at the contact against the values of `χ` on its square. -/
private theorem contact_term {ν : Measure (Vec 4)} [IsFiniteMeasure ν] {s : Set (Vec 4)}
    (hs : MeasurableSet s) {χ g : Vec 4 → ℝ} (hχ : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hχc : Continuous χ)
    (hg : MemLp g 2 ν) (t : ℝ) {p δ : ℝ} (hp : 0 ≤ p ∧ p ≤ 1)
    (hclose : ∀ y ∈ s, |p - χ y| ≤ δ) :
    p * t * ∫ y in s, (t - g y) ∂ν =
        (∫ y in s, χ y * (t - g y) ^ 2 ∂ν) + (∫ y in s, χ y * g y * (t - g y) ∂ν) +
          ∫ y in s, (p - χ y) * (t * (t - g y)) ∂ν ∧
      |∫ y in s, (p - χ y) * (t * (t - g y)) ∂ν| ≤
        δ / 2 * (3 * (∫ y in s, (t - g y) ^ 2 ∂ν) + ∫ y in s, g y ^ 2 ∂ν) := by
  have hfg : MemLp (fun y => t - g y) 2 (ν.restrict s) := (memLp_const _).sub (hg.restrict _)
  have hχs : MemLp (fun y => χ y * g y) 2 ν := by
    refine hg.of_le_mul (c := 1) (hχc.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hχ y).1]
    exact mul_le_mul_of_nonneg_right (hχ y).2 (norm_nonneg _)
  have i0 : Integrable (fun y => (t - g y) ^ 2) (ν.restrict s) := hfg.integrable_sq
  have ig : Integrable (fun y => g y ^ 2) (ν.restrict s) := hg.integrable_sq.restrict
  have i1 : Integrable (fun y => χ y * (t - g y) ^ 2) (ν.restrict s) :=
    i0.bdd_mul (c := 1) hχc.aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hχ y).1]
      exact (hχ y).2)
  have i2 : Integrable (fun y => χ y * g y * (t - g y)) (ν.restrict s) :=
    (hχs.restrict _).integrable_mul hfg
  have i3 : Integrable (fun y => (p - χ y) * (t * (t - g y))) (ν.restrict s) :=
    ((hfg.integrable one_le_two).const_mul t).bdd_mul (c := 1)
      (continuous_const.sub hχc).aestronglyMeasurable (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith only [hp.1, hp.2, (hχ y).1, (hχ y).2])
  constructor
  · rw [← integral_add i1 i2, ← integral_add (by exact i1.add i2) i3, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y => by ring)
  · have hpt : ∀ᵐ y ∂ν.restrict s,
        ‖(p - χ y) * (t * (t - g y))‖ ≤ δ / 2 * (3 * (t - g y) ^ 2 + g y ^ 2) := by
      refine ae_restrict_of_forall_mem hs fun y hy => ?_
      rw [Real.norm_eq_abs, abs_mul]
      have h : |t * (t - g y)| ≤ (3 * (t - g y) ^ 2 + g y ^ 2) / 2 := by
        have e1 : t * (t - g y) = (t - g y) ^ 2 + g y * (t - g y) := by ring
        have h2 : |g y * (t - g y)| ≤ ((t - g y) ^ 2 + g y ^ 2) / 2 := by
          rw [abs_le]
          constructor
          · nlinarith only [sq_nonneg (g y + (t - g y))]
          · nlinarith only [sq_nonneg (g y - (t - g y))]
        rw [e1]
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (sq_nonneg (t - g y))]
        linarith only [h2]
      refine (mul_le_mul (hclose y hy) h (abs_nonneg _)
        ((abs_nonneg _).trans (hclose y hy))).trans_eq ?_
      ring
    refine (Real.norm_eq_abs _).symm.trans_le ?_
    refine (norm_integral_le_of_norm_le (by exact ((i0.const_mul 3).add ig).const_mul _)
      hpt).trans_eq ?_
    rw [integral_const_mul, integral_add (by exact i0.const_mul 3) ig, integral_const_mul]

/-- The gain on one cell. -/
theorem cell_gain {γ K : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hK : 0 ≤ K) :
    ∃ c₀ : ℝ, 0 ≤ c₀ ∧ ∀ (ρ H : ℝ), 1 ≤ ρ → 1 ≤ H → ∀ a : CoeffSpace 4,
      HasDescendantBound γ ρ H (unitCell 0) a → ∀ (n : ℕ) (Λ : CellMap 4 n),
      IsCellRobinMap a.field 0 Λ → ∀ Mm : Matrix (InnerNode 4 1 n) (Terminal 4 n) ℝ,
      IsInnerMean a.field Mm → ∀ (f : Terminal 4 n → ℝ) (k : ℕ), 1 ≤ k → k ≤ n →
      (∀ p : InnerNode 4 1 n, p.depth = k → (Mm *ᵥ f) p = 0) →
      ∀ χ : Vec 4 → ℝ, (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) → LipschitzWith K.toNNReal χ →
      LipschitzWith K.toNNReal (fderiv ℝ χ) →
        -(c₀ * (ρ * H) * mesh k ^ (1 - γ)) * energy Λ f ≤ ∑ x, χ x.point * f x * (Λ *ᵥ f) x := by
  obtain ⟨c, hc1, hP⟩ := C6.poincare_of BoxPoincare.proof TraceExists.proof (d := 4)
    (by norm_num) hγ0 hγ1 1
  obtain ⟨c', hc'1, hB⟩ := trace_faces hγ0 hγ1
  have hvc := volumeConst_nonneg 4 hγ1
  refine ⟨2 * volumeConst 4 γ * K * √(2 * c) + K * (3 + 2 * c') / 4, by positivity, ?_⟩
  intro ρ H hρ hH a hdesc n Λ hΛ Mm hMm f k hk hkn hmz χ hχ hlip hlip'
  set O : Box 4 := (unitCell (0 : Fin 4 → ℤ)).toBox with hOdef
  have hO : O.IsNondegenerate := cell_nondeg
  obtain ⟨u, g, hext, hmean⟩ := hMm f
  have htr : IsTrace O u g := hext.trace
  set ε : ℝ := mesh n with hε
  have hε0 : 0 < ε := mesh_pos n
  set r : ℝ := mesh k with hr
  have hr0 : 0 < r := mesh_pos k
  have hr1 : r ≤ 1 := by
    rw [hr, mesh]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hεr : ε ≤ r := by
    rw [hε, hr, mesh, mesh]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hkn)
  have hρH : 1 ≤ ρ * H := one_le_mul_of_one_le_of_one_le hρ hH
  have hρH0 : 0 ≤ ρ * H := zero_le_one.trans hρH
  set J : Vec 4 → Vec 4 := fun x => matVecMul (a.field x) (u.grad x) with hJ
  have hell0 : IsEllipticOn O.toSet a.field := isEllipticOn_coeff a O
  have hell : ∀ᵐ x ∂volume.restrict O.toSet,
      ∀ ξ : Vec 4, ξ ≠ 0 → 0 < vecDot ξ (matVecMul (a.field x) ξ) := by
    obtain ⟨_, lam, Lam, h⟩ := hell0
    exact h.mono fun x hx ξ hξ => pos_of_elliptic hx hξ
  have hJm : ∀ i, MemLp (fun x => J x i) 2 (volume.restrict O.toSet) := fun i =>
    C6.memLp_flux hell0 u.gradMemL2 i
  set e : Vec 4 → ℝ := fun x => pairEnergy (a.field x) (u.grad x, J x) with he
  have hei : IntegrableOn e O.toSet :=
    integrableOn_pairEnergy a (unitCell 0) one_pos O.measurableSet_toSet subset_rfl
      u.gradMemL2 hJm
  have he0 : ∀ᵐ x ∂volume.restrict O.toSet, 0 ≤ e x :=
    hell.mono fun x hx => C6.pairEnergy_nonneg hx _
  have heq : ∀ᵐ x ∂volume.restrict O.toSet, e x = 2 * vecDot (u.grad x) (J x) :=
    hell.mono fun x hx => pairEnergy_flux hx (u.grad x)
  set E : ℝ := ∫ x in O.toSet, e x with hE
  have hE0 : 0 ≤ E := integral_nonneg_of_ae he0
  set D₀ : ℝ := ∫ x in O.toSet, vecDot (u.grad x) (J x) with hD₀
  have hED : E = 2 * D₀ := by
    rw [hE, hD₀, ← integral_const_mul]
    exact integral_congr_ae heq
  have hD0 : 0 ≤ D₀ := by linarith only [hED, hE0]
  -- the flux has no divergence
  have hnt : IsNormalTraceOff O O.boundary J (fun _ => 0) := by
    refine ⟨memLp_pi_iff.2 hJm, MemLp.zero, fun φ hφ hφ0 => ?_⟩
    have hv := CellC2.isTrace_smooth hO φ hφ
    have h := hext.weak _ _ hv
    simp only [CellC2.smoothH1_grad] at h
    simp only [zero_mul, integral_zero]
    calc ∫ x in O.toSet, vecDot (J x) (fun i => (fderiv ℝ φ x) (Pi.single i 1))
        = ∫ x in O.toSet, vecDot (fun i => (fderiv ℝ φ x) (Pi.single i 1))
            (matVecMul (a.field x) (u.grad x)) := by
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = _ := h
      _ = 0 := by
          refine Finset.sum_eq_zero fun x _ => mul_eq_zero_of_right _ ?_
          refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
          rw [hφ0 y (square_subset_cell_boundary 0 x hy), zero_mul]
  have hcompat : ∀ (l : ℕ) (m : Fin 4 → Fin (3 ^ l)),
      IsCompatiblePair (sub (0 : Fin 4 → ℤ) l m).toSet (fun x => (u.grad x, J x)) := fun l m =>
    compatible_of_normalTraceOff hO subset_rfl hnt u (sub_subset_cell l m)
  -- the energy of the Robin map
  obtain ⟨hΛx, hΛE, -⟩ := RobinEnergy.proof 4 O hO a.field hell0 (Terminal 4 n)
    ((unitCell 0).contacts n (mesh n)⁻¹) (cell_valid CellContacts.proof 0 n) Λ hΛ f u g hext
  have hΛx' : ∀ x : Terminal 4 n, (Λ *ᵥ f) x =
      ε⁻¹ * ∫ y in (unitCell 0).square x, (f x - g y) ∂O.surface := hΛx
  set P2 : ℝ := ∑ x : Terminal 4 n, ∫ y in (unitCell 0).square x, (f x - g y) ^ 2 ∂O.surface
    with hP2
  have hS : energy Λ f = D₀ + ε⁻¹ * P2 := by
    rw [hΛE, hP2, Finset.mul_sum]
    rfl
  have hP20 : 0 ≤ P2 := Finset.sum_nonneg fun x _ => integral_nonneg fun y => sq_nonneg _
  have hS0 : 0 ≤ energy Λ f := by
    rw [hS]
    exact add_nonneg hD0 (mul_nonneg (inv_nonneg.2 hε0.le) hP20)
  have hDS : D₀ ≤ energy Λ f := by
    rw [hS]
    exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.2 hε0.le) hP20)
  have hES : E ≤ 2 * energy Λ f := by
    rw [hED]
    linarith only [hDS]
  have hP2S : P2 ≤ ε * energy Λ f := by
    have h : ε⁻¹ * P2 ≤ energy Λ f := by
      rw [hS]
      exact le_add_of_nonneg_left hD0
    calc P2 = ε * (ε⁻¹ * P2) := by rw [mul_inv_cancel_left₀ hε0.ne']
      _ ≤ ε * energy Λ f := mul_le_mul_of_nonneg_left h hε0.le
  -- the test function
  obtain ⟨v, hv1, hv2, hv3⟩ := (TraceOperations.proof 4 O hO u g htr).1 χ K.toNNReal hlip
  have hweak := hext.weak v _ hv3
  have hχm : AEStronglyMeasurable χ (volume.restrict O.toSet) :=
    hlip.continuous.aestronglyMeasurable
  have hdχ : ∀ x, ‖fderiv ℝ χ x‖ ≤ K := fun x =>
    (norm_fderiv_le_of_lipschitz ℝ hlip).trans (Real.coe_toNNReal K hK).le
  have hvg : ∀ i, MemLp (vgrad u.toFun χ i) 2 (volume.restrict O.toSet) := by
    intro i
    refine u.memL2.of_le_mul (c := K) (u.memL2.aestronglyMeasurable.mul
      (measurable_fderiv_apply_const ℝ χ _).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [vgrad, norm_mul, mul_comm K]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [norm_single_one, mul_one]
    exact hdχ x
  have hgJ : Integrable (fun x => vecDot (u.grad x) (J x)) (volume.restrict O.toSet) :=
    integrable_finsetSum _ fun i _ => (u.gradMemL2 i).integrable_mul (hJm i)
  have hχgJ : Integrable (fun x => χ x * vecDot (u.grad x) (J x)) (volume.restrict O.toSet) :=
    hgJ.bdd_mul (c := 1) hχm (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hχ x).1]
      exact (hχ x).2)
  have hvJ : ∀ i, Integrable (fun x => vgrad u.toFun χ i x * J x i) (volume.restrict O.toSet) :=
    fun i => (hvg i).integrable_mul (hJm i)
  set V : ℝ := ∑ i, ∫ x in O.toSet, vgrad u.toFun χ i x * J x i with hVdef
  have hLHS : ∫ x in O.toSet, vecDot (v.grad x) (matVecMul (a.field x) (u.grad x)) =
      V + ∫ x in O.toSet, χ x * vecDot (u.grad x) (J x) := by
    have h : ∀ x, vecDot (v.grad x) (matVecMul (a.field x) (u.grad x)) =
        (∑ i, vgrad u.toFun χ i x * J x i) + χ x * vecDot (u.grad x) (J x) := by
      intro x
      simp only [vecDot, hv2, vgrad, hJ, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [integral_congr_ae (ae_of_all _ h),
      integral_add (integrable_finsetSum _ fun i _ => hvJ i) hχgJ,
      integral_finsetSum _ fun i _ => hvJ i]
  have hχg0 : 0 ≤ ∫ x in O.toSet, χ x * vecDot (u.grad x) (J x) := by
    refine integral_nonneg_of_ae (heq.mp (he0.mono fun x h0 h2 => ?_))
    exact mul_nonneg (hχ x).1 (by linarith only [h0, h2])
  -- the term with the gradient of the cutoff
  have hcu := cell_union k
  have hmean0 : ∀ m : Fin 4 → Fin (3 ^ k),
      volumeAverage (sub (0 : Fin 4 → ℤ) k m).toSet u.toFun = 0 := by
    intro m
    obtain ⟨p, hp, hpc⟩ := exists_node n k hk hkn m
    rw [← hpc, hmean p, hmz p hp]
  have hcube0 : ∀ m : Fin 4 → Fin (3 ^ k), cubeAvg 0 k m u.toFun = 0 := by
    intro m
    have h : cubeAvg 0 k m u.toFun =
        volumeAverage (sub (0 : Fin 4 → ℤ) k m).toSet u.toFun := by
      change _ = (volume.real (sub (0 : Fin 4 → ℤ) k m).toSet)⁻¹ * _
      rw [volume_real_sub, cubeAvg]
    rw [h, hmean0]
  have hpoin : ∀ l, k ≤ l → ∀ m ∈ inside (0 : Fin 4 → ℤ) O l,
      ∫ x in (sub (0 : Fin 4 → ℤ) l m).toSet, (u.toFun x - cubeAvg 0 l m u.toFun) ^ 2 ≤
        c * ρ * H * mesh l ^ (2 - γ) * ∫ x in (sub (0 : Fin 4 → ℤ) l m).toSet, e x :=
    fun l _ m _ => (hP ρ H hρ hH 0 a hdesc).1 l m
      (restrictH1 (sub_subset_cell l m) u) J (hcompat l m)
  have hpair : ∀ l, k ≤ l → ∀ m ∈ inside (0 : Fin 4 → ℤ) O l,
      ∑ i, (∫ x in (sub (0 : Fin 4 → ℤ) l m).toSet, J x i) ^ 2 ≤
        ρ * H * mesh l ^ (-γ) * mesh l ^ 4 *
          ∫ x in (sub (0 : Fin 4 → ℤ) l m).toSet, e x :=
    fun l _ m _ => C6.pairMean_of PairMeanBound.proof hdesc l m u.grad J (hcompat l m)
  have hu2 : ∫ x in O.toSet, u.toFun x ^ 2 ≤ c * ρ * H * r ^ (2 - γ) * E := by
    rw [hE, setIntegral_eq_sum hcu le_rfl u.memL2.integrable_sq,
      setIntegral_eq_sum hcu le_rfl hei, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    have h := hpoin k le_rfl m hm
    simp only [hcube0, sub_zero] at h
    exact h
  have hKr : K * r / r = K := mul_div_cancel_right₀ K hr0.ne'
  have hV : |V| ≤ volumeConst 4 γ * (K * r) * √(ρ * H) * r ^ (-(γ / 2)) * r⁻¹ *
      √(c * ρ * H * r ^ (2 - γ) * E + ∫ x in O.toSet, u.toFun x ^ 2) * √E := by
    refine abs_volume_le_of_pieces (z := 0) (k := k) hcu hγ0 hγ1 (mul_nonneg hK hr0.le)
      (χ := χ) (by rw [← hr, hKr]; exact hlip) (fun m => ⟨χ, fun _ _ => rfl, ?_, ?_⟩)
      u.memL2 (M := fun i x => J x i) hJm (eX := e) (eY := e) (P := c * ρ * H) (Q := ρ * H)
      (by have := zero_le_one.trans hc1; have := zero_le_one.trans hρ; positivity) hρH0
      hei he0 hei he0 hpoin hpair
    · intro x _
      rw [← hr, hKr]
      exact hdχ x
    · intro x _ y _
      rw [← hr]
      have h := hlip'.dist_le_mul x y
      rw [Real.coe_toNNReal K hK, dist_eq_norm, dist_eq_norm] at h
      refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hr0.le hr1 two_ne_zero) hK
  have hVS : |V| ≤ 2 * volumeConst 4 γ * K * √(2 * c) * (ρ * H) * r ^ (1 - γ) * energy Λ f := by
    have hc0 : 0 ≤ c := zero_le_one.trans hc1
    have hsq : √(r ^ (2 - γ)) = r ^ (1 - γ / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr0.le]
      congr 1
      ring
    have hpow : r ^ (-(γ / 2)) * r ^ (1 - γ / 2) = r ^ (1 - γ) := by
      rw [← Real.rpow_add hr0]
      congr 1
      ring
    have h1 : √(c * ρ * H * r ^ (2 - γ) * E + ∫ x in O.toSet, u.toFun x ^ 2) ≤
        √(2 * c) * √(ρ * H) * r ^ (1 - γ / 2) * √E := by
      refine (Real.sqrt_le_sqrt (add_le_add_right hu2 _)).trans_eq ?_
      have h : c * ρ * H * r ^ (2 - γ) * E + c * ρ * H * r ^ (2 - γ) * E =
          2 * c * (ρ * H) * r ^ (2 - γ) * E := by ring
      rw [h, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity), hsq]
    refine hV.trans ?_
    have h2 : volumeConst 4 γ * (K * r) * √(ρ * H) * r ^ (-(γ / 2)) * r⁻¹ *
        (√(2 * c) * √(ρ * H) * r ^ (1 - γ / 2) * √E) * √E =
        volumeConst 4 γ * K * √(2 * c) * (√(ρ * H) * √(ρ * H)) *
          (r ^ (-(γ / 2)) * r ^ (1 - γ / 2)) * (√E * √E) := by
      field_simp
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity))
      (Real.sqrt_nonneg _)).trans ?_
    rw [h2, Real.mul_self_sqrt hρH0, Real.mul_self_sqrt hE0, hpow]
    have h3 : 0 ≤ volumeConst 4 γ * K * √(2 * c) * (ρ * H) * r ^ (1 - γ) := by positivity
    exact (mul_le_mul_of_nonneg_left hES h3).trans_eq (by ring)
  -- the trace on the faces of the small cubes
  -- the trace on the faces of the small cubes
  have hg2 : Integrable (fun y => g y ^ 2) O.surface := htr.memL2.integrable_sq
  have hgS : ∫ y, g y ^ 2 ∂O.surface ≤ c' * ρ * H * r ^ (1 - γ) * E :=
    hB ρ H hρ hH a hdesc k O hOdef u g htr hmean0 hcompat
  -- the contacts
  set sq : Terminal 4 n → Set (Vec 4) := fun x => (unitCell (0 : Fin 4 → ℤ)).square x with hsq
  have hpos : ∀ x : Terminal 4 n, (unitCell (0 : Fin 4 → ℤ)).position x = x.point := by
    intro x
    funext i
    change (((0 : Fin 4 → ℤ) i : ℤ) : ℝ) + 1 * x.point i = x.point i
    simp
  have hsqm : ∀ x, MeasurableSet (sq x) := fun x => square_measurableSet CellContacts.proof 0 x
  set T1 : Terminal 4 n → ℝ := fun x => ∫ y in sq x, χ y * (f x - g y) ^ 2 ∂O.surface with hT1
  set T2 : Terminal 4 n → ℝ := fun x => ∫ y in sq x, χ y * g y * (f x - g y) ∂O.surface with hT2
  set T3 : Terminal 4 n → ℝ := fun x =>
    ∫ y in sq x, (χ x.point - χ y) * (f x * (f x - g y)) ∂O.surface with hT3
  have hT1' : ∀ x, 0 ≤ T1 x := fun x => integral_nonneg fun y => mul_nonneg (hχ y).1 (sq_nonneg _)
  have hT : ∀ x, χ x.point * f x * (Λ *ᵥ f) x = ε⁻¹ * (T1 x + T2 x) + ε⁻¹ * T3 x ∧
      |T3 x| ≤ K * ε / 4 * (3 * (∫ y in sq x, (f x - g y) ^ 2 ∂O.surface) +
        ∫ y in sq x, g y ^ 2 ∂O.surface) := by
    intro x
    have hclose : ∀ y ∈ sq x, |χ x.point - χ y| ≤ K * ε / 2 := by
      intro y hy
      have h := hlip.dist_le_mul x.point y
      rw [Real.coe_toNNReal K hK, Real.dist_eq, dist_eq_norm, norm_sub_rev] at h
      have h' := abs_sub_position_le hy
      rw [hpos] at h'
      exact h.trans ((mul_le_mul_of_nonneg_left h' hK).trans_eq (by rw [hε]; ring))
    obtain ⟨h1, h2⟩ := contact_term (hsqm x) hχ hlip.continuous htr.memL2 (f x) (hχ x.point)
      hclose
    have h1' : χ x.point * f x * ∫ y in sq x, (f x - g y) ∂O.surface = T1 x + T2 x + T3 x := h1
    refine ⟨?_, h2.trans_eq (by ring)⟩
    rw [hΛx', ← mul_add, ← h1']
    ring
  -- the sum of the contacts
  have hdisj : Pairwise (Function.onFun Disjoint sq) := square_disjoint CellContacts.proof 0 n
  have hgsq : ∑ x : Terminal 4 n, ∫ y in sq x, g y ^ 2 ∂O.surface ≤ ∫ y, g y ^ 2 ∂O.surface := by
    rw [← integral_iUnion_fintype hsqm hdisj fun x => hg2.integrableOn]
    exact setIntegral_le_integral hg2 (ae_of_all _ fun _ => sq_nonneg _)
  have hwk : ∫ x in O.toSet, vecDot (v.grad x) (matVecMul (a.field x) (u.grad x)) =
      ∑ x, ε⁻¹ * T2 x := hweak
  have hsum : ∑ x, χ x.point * f x * (Λ *ᵥ f) x =
      ε⁻¹ * (∑ x, T1 x) + (V + ∫ x in O.toSet, χ x * vecDot (u.grad x) (J x)) +
        ε⁻¹ * ∑ x, T3 x := by
    rw [← hLHS, hwk, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [(hT x).1]; ring
  have hB3 : |ε⁻¹ * ∑ x, T3 x| ≤ K * (3 + 2 * c') / 4 * (ρ * H) * r ^ (1 - γ) * energy Λ f := by
    have hc'0 : 0 ≤ c' := zero_le_one.trans hc'1
    have hrr : r ≤ r ^ (1 - γ) := by
      conv_lhs => rw [← Real.rpow_one r]
      exact Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by linarith only [hγ0])
    have h1 : |∑ x, T3 x| ≤ K * ε / 4 * (3 * P2 + c' * ρ * H * r ^ (1 - γ) * E) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun x _ => (hT x).2).trans ?_)
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hgsq.trans hgS)) (by positivity)
    have h2 : 3 * P2 + c' * ρ * H * r ^ (1 - γ) * E ≤
        ε * 0 + (3 + 2 * c') * (ρ * H) * r ^ (1 - γ) * energy Λ f * 1 := by
      have h3 : P2 ≤ (ρ * H) * r ^ (1 - γ) * energy Λ f := by
        refine hP2S.trans (mul_le_mul_of_nonneg_right ?_ hS0)
        exact (hεr.trans hrr).trans
          (le_mul_of_one_le_left (Real.rpow_nonneg hr0.le _) hρH)
      have h4 : c' * ρ * H * r ^ (1 - γ) * E ≤
          c' * ρ * H * r ^ (1 - γ) * (2 * energy Λ f) :=
        mul_le_mul_of_nonneg_left hES (by
          have := zero_le_one.trans hρ
          have := zero_le_one.trans hH
          positivity)
      nlinarith only [h3, h4]
    have h5 : |∑ x, T3 x| ≤
        K * ε / 4 * ((3 + 2 * c') * (ρ * H) * r ^ (1 - γ) * energy Λ f) := by
      refine h1.trans (mul_le_mul_of_nonneg_left (h2.trans_eq (by ring)) (by positivity))
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hε0.le)]
    refine (mul_le_mul_of_nonneg_left h5 (inv_nonneg.2 hε0.le)).trans_eq ?_
    field_simp
  -- the conclusion
  have hT10 : 0 ≤ ε⁻¹ * ∑ x, T1 x :=
    mul_nonneg (inv_nonneg.2 hε0.le) (Finset.sum_nonneg fun x _ => hT1' x)
  have h1 := neg_le_of_abs_le hVS
  have h2 := neg_le_of_abs_le hB3
  rw [hsum]
  linarith only [hT10, hχg0, h1, h2]

end HDHC.ExtF
