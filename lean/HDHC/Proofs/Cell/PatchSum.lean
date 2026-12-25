module

public import HDHC.Proofs.Cell.PatchSum.Currents
public import HDHC.Proofs.Cell.PatchSum.Sums
public import HDHC.Statements.Cell.PatchSum
public import HDHC.Statements.Cell.RobinEnergy
public import HDHC.Statements.Cell.RobinNetwork

/-!
# (3.6): the sum over the patches

Target `HDHC.PatchSum.Stmt`. The proof is that of Proposition (3.6): (3.5) on every patch,
for every component, with the current of the extension on the cell and the current of the extension
on the cut patch, and Cauchy-Schwarz over the patches and the components.
-/

public section

open MeasureTheory Set Matrix

namespace HDHC

namespace C6

variable {d : ℕ} {z : Fin d → ℤ} {k n N : ℕ} {O : Box d}

/-- What the extension on a cut patch gives: a function with trace, a current with a normal trace
off `Γ` whose integrals on the old squares are `h`, and the energy bound. -/
def HasPatchCurrent (z : Fin d → ℤ) (n : ℕ) (O : Box d) (a : CoeffField d)
    (w h : cutTerminals (unitCell z) n O → ℝ) (S : ℝ) : Prop :=
  ∃ (W : H1Function O.toSet) (e : Vec d → ℝ) (m : Vec d → Vec d) (q : Vec d → ℝ),
    IsTrace O W e ∧
    IsNormalTraceOff O (O.boundary \ (unitCell z).toBox.boundary) m q ∧
    (∀ x : cutTerminals (unitCell z) n O, ∫ y in (unitCell z).square x.1, q y ∂O.surface = h x) ∧
    contactEnergy O (oldContacts (unitCell z) n O) a (fun x => (W.grad x, m x)) w e q ≤ 2 * S

/-- The integral on an old square of the normal trace of an extension on the cut patch. -/
theorem integral_squareSum_square (hCC : CellContacts.Stmt)
    (f : cutTerminals (unitCell z) n O → Vec d → ℝ) (x : cutTerminals (unitCell z) n O)
    (μ : Measure (Vec d)) :
    ∫ y in (unitCell z).square x.1,
        squareSum (fun x : cutTerminals (unitCell z) n O => (unitCell z).square x.1) f y ∂μ =
      ∫ y in (unitCell z).square x.1, f x y ∂μ := by
  refine setIntegral_congr_fun (square_measurableSet hCC z x.1) fun y hy => ?_
  refine squareSum_of_mem ?_ f hy
  exact fun x x' h => square_disjoint hCC z n fun e => h (Subtype.ext e)

/-- The two choices `k = Λ' w` and `k = -Λ'ᵀ w` on one patch and one component. -/
theorem patch_currents [NeZero d] (hRN : RobinNetwork.Stmt) (hRE : RobinEnergy.Stmt)
    (hTS : TraceSubBox.Stmt) (hCC : CellContacts.Stmt)
    (hcu : IsCellUnion (unitCell z) (mesh k) N O) (hO : O.IsNondegenerate) (hkn : k ≤ n)
    {J : Type} [Fintype J] {P : J → Set (Vec d)} {τ : J → ℝ}
    (hval : (cutContacts (unitCell z) n O P τ).IsValid O) {a : CoeffField d}
    (ha : IsEllipticOn O.toSet a)
    {Λ' : Matrix (cutTerminals (unitCell z) n O ⊕ J) (cutTerminals (unitCell z) n O ⊕ J) ℝ}
    (hΛ : IsRobinMap O (cutContacts (unitCell z) n O P τ) a Λ')
    (w : cutTerminals (unitCell z) n O ⊕ J → ℝ) :
    HasPatchCurrent z n O a (fun x => w (Sum.inl x)) (fun x => (Λ' *ᵥ w) (Sum.inl x))
        (energy Λ' w) ∧
      HasPatchCurrent z n O a (fun x => w (Sum.inl x)) (fun x => -(Λ'ᵀ *ᵥ w) (Sum.inl x))
        (energy Λ' w) := by
  set 𝒦 := cutContacts (unitCell z) n O P τ with h𝒦
  have hat : IsEllipticOn O.toSet fun x => (a x)ᵀ := isEllipticOn_transpose ha
  have hΛt : IsRobinMap O 𝒦 (fun x => (a x)ᵀ) Λ'ᵀ := ((hRN d O hO a ha _ 𝒦 hval).2 Λ' hΛ).2.2
  have hell : ∀ᵐ x ∂volume.restrict O.toSet,
      ∀ ξ : Vec d, ξ ≠ 0 → 0 < vecDot ξ (matVecMul (a x) ξ) := by
    obtain ⟨_, lam, Lam, h⟩ := ha
    exact h.mono fun x hx ξ hξ => pos_of_elliptic hx hξ
  -- the energy of the old contacts is at most the energy of the cut patch
  have key : ∀ (A : CoeffField d), IsEllipticOn O.toSet A → ∀ Λ₁, IsRobinMap O 𝒦 A Λ₁ →
      ∃ (W : H1Function O.toSet) (gW : Vec d → ℝ), IsForwardExtension O 𝒦 A w W gW ∧
        (∀ x : cutTerminals (unitCell z) n O, (mesh n)⁻¹ *
          ∫ y in (unitCell z).square x.1, (w (Sum.inl x) - gW y) ∂O.surface =
            (Λ₁ *ᵥ w) (Sum.inl x)) ∧
        ((∀ᵐ x ∂volume.restrict O.toSet, 0 ≤ vecDot (W.grad x) (matVecMul (A x) (W.grad x))) →
          (∫ x in O.toSet, vecDot (W.grad x) (matVecMul (A x) (W.grad x))) +
            ∑ x : cutTerminals (unitCell z) n O, (mesh n)⁻¹ *
              ∫ y in (unitCell z).square x.1, (w (Sum.inl x) - gW y) ^ 2 ∂O.surface ≤
            energy Λ₁ w) := by
    intro A hA Λ₁ h₁
    obtain ⟨W, gW, hW, hcur⟩ := h₁ w
    refine ⟨W, gW, hW, fun x => (hcur (Sum.inl x)).symm, fun _ => ?_⟩
    have h := (hRE d O hO A hA _ 𝒦 hval Λ₁ h₁ w W gW hW).2.1
    rw [h, Fintype.sum_sum_type]
    refine add_le_add le_rfl (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => ?_))
    exact mul_nonneg (hval.cond_pos _).le (integral_nonneg fun _ => sq_nonneg _)
  have hsq : ∀ (b : cutTerminals (unitCell z) n O → Vec d → ℝ)
      (x : cutTerminals (unitCell z) n O), ∀ y ∈ (unitCell z).square x.1,
      squareSum (fun x : cutTerminals (unitCell z) n O => (unitCell z).square x.1) b y = b x y :=
    fun b x y hy => squareSum_of_mem
      (fun x x' h => square_disjoint hCC z n fun e => h (Subtype.ext e)) b hy
  have hpos : ∀ g : Vec d → Vec d, ∀ᵐ x ∂volume.restrict O.toSet,
      0 ≤ vecDot (g x) (matVecMul (a x) (g x)) := by
    intro g
    filter_upwards [hell] with x hx
    by_cases h : g x = 0
    · simp [h, vecDot]
    · exact (hx _ h).le
  constructor
  · obtain ⟨W, gW, hW, hcur, hen⟩ := key a ha Λ' hΛ
    refine ⟨W, gW, _, _, hW.trace, patch_current hTS hCC hcu hO hkn hval ha hW, fun x => ?_, ?_⟩
    · rw [integral_squareSum_square hCC, integral_const_mul]
      exact hcur x
    · rw [contactEnergy_current z n O (A := a) hCC
        (hell.mono fun x hx => pairEnergy_flux hx _)
        (fun x y hy => by rw [hsq _ x y hy])]
      exact mul_le_mul_of_nonneg_left (hen (hpos _)) zero_le_two
  · obtain ⟨W, gW, hW, hcur, hen⟩ := key _ hat Λ'ᵀ hΛt
    refine ⟨W, gW, _, _, hW.trace,
      isNormalTraceOff_neg (patch_current hTS hCC hcu hO hkn hval hat hW), fun x => ?_, ?_⟩
    · rw [integral_neg, integral_squareSum_square hCC, integral_const_mul]
      exact congrArg Neg.neg (hcur x)
    · have hT : ∀ x, vecDot (W.grad x) (matVecMul (a x)ᵀ (W.grad x)) =
          vecDot (W.grad x) (matVecMul (a x) (W.grad x)) := fun x => by
        change W.grad x ⬝ᵥ ((a x)ᵀ *ᵥ W.grad x) = W.grad x ⬝ᵥ (a x *ᵥ W.grad x)
        rw [mulVec_transpose, dotProduct_comm, dotProduct_mulVec]
      have e : energy Λ'ᵀ w = energy Λ' w := pairing_transpose _ _ _
      rw [contactEnergy_current z n O (A := a) hCC
        (hell.mono fun x hx => pairEnergy_coflux hx _)
        (fun x y hy => by rw [neg_sq, hsq _ x y hy])]
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      have h := hen (by simpa only [hT] using hpos fun x => W.grad x)
      simpa only [hT, e] using h

end C6

open C6 in
theorem PatchSum.proof_of (hBP : BoxPoincare.Stmt) (hPM : PairMeanBound.Stmt)
    (hNTG : NormalTraceGreen.Stmt) (hTO : TraceOperations.Stmt) (hTE : TraceExists.Stmt)
    (hTS : TraceSubBox.Stmt) (hCC : CellContacts.Stmt) (hRN : RobinNetwork.Stmt)
    (hRE : RobinEnergy.Stmt) : PatchSum.Stmt := by
  intro d hd γ hγ0 hγ1 κ A hκ hA N N'
  have : NeZero d := ⟨by omega⟩
  obtain ⟨c0, hc0, hpp⟩ :=
    PatchPairing.proof_of hBP hPM hNTG hTO hTE hTS hCC d hd γ hγ0 hγ1 κ hκ N'
  have hκ0 : 0 ≤ κ := le_trans zero_le_one hκ
  have hA0 : 0 ≤ A := le_trans zero_le_one hA
  set C1 : ℝ := c0 * (2 * √N + √(2 * N * A) + √(2 * N)) with hC1
  have hC10 : 0 ≤ C1 := mul_nonneg (le_trans zero_le_one hc0) (by positivity)
  set e : ℝ := c0 + 1 with he
  set c : ℝ := max (2 * e) (max C1 (C1 ^ 2 + 2 * C1 * κ * √(N * A))) with hc
  have h2e : 2 * e ≤ c := le_max_left _ _
  have hec : e ≤ c := le_trans (by rw [he]; linarith) h2e
  have hC1c : C1 ≤ c := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC2c : C1 ^ 2 + 2 * C1 * κ * √(N * A) ≤ c := le_trans (le_max_right _ _) (le_max_right _ _)
  have hc1 : 1 ≤ c := le_trans (by rw [he]; linarith) h2e
  refine ⟨c, hc1, ?_⟩
  intro ρ H hρ hH z a hdesc n k hn hkn Λ hΛ ι _ ψ O hψ hcover J _ P τ Λ' hval hΛ' m v hEv hv y
  have hρ0 : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ
  have hH0 : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have hr0 : 0 < mesh k := mesh_pos k
  have hr1 : mesh k ≤ 1 := mesh_le_one k
  have hO := hcover.nondegenerate
  have hcu := hcover.isCellUnion
  have hsub : ∀ i, (O i).toSet ⊆ (unitCell z).toBox.toSet := fun i => toSet_subset_cell (hcu i)
  have haQ : IsEllipticOn (unitCell z).toBox.toSet a.field := isEllipticOn_coeff a _
  have haO : ∀ i, IsEllipticOn (O i).toSet a.field := fun i => isEllipticOn_coeff a _
  -- the extension on the cell
  choose F gF hF hcur using fun c : Fin m => hΛ fun x => v x c
  choose h hh hgF hbn using fun (i : ι) (c : Fin m) =>
    cell_current hTE hTS hCC (hO i) haQ (hF c) (hsub i)
  set V : ∀ i, Fin m → H1Function (O i).toSet := fun i c => restrictH1 (hsub i) (F c) with hV
  set b : ∀ i, Fin m → Vec d → ℝ := fun i c =>
    squareSum (unitCell z).square fun x y => (mesh n)⁻¹ * (v x c - h i c y) with hb
  set X : ι → Fin m → ℝ := fun i c => contactEnergy (O i) (oldContacts (unitCell z) n (O i))
    a.field (fun x => ((V i c).grad x, matVecMul (a.field x) ((F c).grad x)))
    (fun x => v x.1 c) (h i c) (b i c) with hX
  set Nv : ι → Fin m → ℝ := fun i c =>
    ∑ x : cutTerminals (unitCell z) n (O i), contactArea d n * v x.1 c ^ 2 with hNv
  have harea : 0 ≤ contactArea d n := pow_nonneg (mesh_pos n).le _
  have hNv0 : ∀ i c, 0 ≤ Nv i c := fun i c =>
    Finset.sum_nonneg fun _ _ => mul_nonneg harea (sq_nonneg _)
  -- ellipticity
  have hell : ∀ᵐ x ∂volume.restrict (unitCell z).toBox.toSet,
      ∀ ξ : Vec d, ξ ≠ 0 → 0 < vecDot ξ (matVecMul (a.field x) ξ) := by
    obtain ⟨_, lam, Lam, h⟩ := haQ
    exact h.mono fun x hx ξ hξ => pos_of_elliptic hx hξ
  have hellO : ∀ i, ∀ᵐ x ∂volume.restrict (O i).toSet,
      ∀ ξ : Vec d, ξ ≠ 0 → 0 < vecDot ξ (matVecMul (a.field x) ξ) := fun i =>
    ae_restrict_of_ae_restrict_of_subset (hsub i) hell
  -- the energies of the extension on the cell
  have hXb : (∀ i c, 0 ≤ X i c) ∧ ∑ i, ∑ c, X i c ≤ 2 * N / ρ := by
    have hXeq : ∀ i c, X i c = 2 * ((∫ x in (O i).toSet,
        vecDot ((F c).grad x) (matVecMul (a.field x) ((F c).grad x))) +
        ∑ x : cutTerminals (unitCell z) n (O i), (mesh n)⁻¹ *
          ∫ y in (unitCell z).square x.1, (v x.1 c - gF c y) ^ 2
            ∂(unitCell z).toBox.surface) := by
      intro i c
      have hbsq : ∀ x : cutTerminals (unitCell z) n (O i), ∀ y ∈ (unitCell z).square x.1,
          b i c y ^ 2 = ((mesh n)⁻¹ * (v x.1 c - h i c y)) ^ 2 := by
        intro x y hy
        rw [hb]
        exact congrArg (· ^ 2) (squareSum_of_mem (square_disjoint hCC z n) _ hy)
      rw [hX]
      refine (contactEnergy_current z n (O i) (A := a.field) (U := V i c) hCC
        ((hellO i).mono fun x hx => pairEnergy_flux hx _) hbsq).trans ?_
      refine congrArg (2 * ·) (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun x _ => ?_))
      refine congrArg ((mesh n)⁻¹ * ·) ?_
      rw [← surface_restrict_square hTS (hcu i) (hO i) x]
      refine integral_congr_ae ?_
      have hae : h i c =ᵐ[(O i).surface.restrict ((unitCell z).square x.1)] gF c :=
        ae_mono (square_le_cell z x.1 _) (hgF i c)
      filter_upwards [hae] with y hy
      rw [hy]
    set f : Fin m → Vec d → ℝ := fun c x =>
      vecDot ((F c).grad x) (matVecMul (a.field x) ((F c).grad x)) with hf
    have hfi : ∀ c, Integrable (f c) (volume.restrict (unitCell z).toBox.toSet) := fun c =>
      integrable_vecDot (F c).gradMemL2 fun i => memLp_flux haQ (F c).gradMemL2 i
    have hf0 : ∀ c, ∀ᵐ x ∂volume.restrict (unitCell z).toBox.toSet, 0 ≤ f c x := by
      intro c
      filter_upwards [hell] with x hx
      by_cases h0 : (F c).grad x = 0
      · simp [hf, h0, vecDot]
      · exact (hx _ h0).le
    set g : Fin m → Terminal d n → ℝ := fun c x => (mesh n)⁻¹ *
      ∫ y in (unitCell z).square x, (v x c - gF c y) ^ 2 ∂(unitCell z).toBox.surface with hg
    have hg0 : ∀ c x, 0 ≤ g c x := fun c x =>
      mul_nonneg (inv_nonneg.2 (mesh_pos n).le) (integral_nonneg fun _ => sq_nonneg _)
    have hXeq' : ∀ i c, X i c = 2 * ((∫ x in (O i).toSet, f c x) +
        ∑ x ∈ cutTerminals (unitCell z) n (O i), g c x) := fun i c => by
      rw [hXeq i c, ← Finset.sum_coe_sort (cutTerminals (unitCell z) n (O i))]
    refine ⟨fun i c => ?_, ?_⟩
    · rw [hXeq' i c]
      refine mul_nonneg zero_le_two (add_nonneg ?_ (Finset.sum_nonneg fun x _ => hg0 c x))
      exact integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset (hsub i) (hf0 c))
    have hE : ∀ c, (∫ x in (unitCell z).toBox.toSet, f c x) + ∑ x, g c x =
        energy Λ fun x => v x c := fun c => by
      have h := (hRE d (unitCell z).toBox (cell_nondeg z) a.field haQ _ _ (cell_valid hCC z n)
        Λ hΛ _ (F c) (gF c) (hF c)).2.1
      exact h.symm
    have hsum : ∀ c, ∑ i, X i c ≤ 2 * N * energy Λ fun x => v x c := by
      intro c
      rw [Finset.sum_congr rfl fun i _ => hXeq' i c, ← Finset.mul_sum, Finset.sum_add_distrib,
        ← hE c, mul_assoc, mul_add (N : ℝ)]
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) zero_le_two
      · exact sum_integral_le hcover hsub (hfi c) (hf0 c)
      · exact sum_cutTerminals_le hcover (g c) (hg0 c)
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun c _ => hsum c).trans ?_
    rw [← Finset.mul_sum, ← energy_eq_sum_components, le_div_iff₀ hρ0, mul_assoc, mul_comm _ ρ,
      ← energy_smul]
    exact mul_le_of_le_one_right (by positivity) hEv
  -- the area norms
  have hNvb : ∑ i, ∑ c, Nv i c ≤ N * A * H := by
    have h1 : ∀ i, ∑ c, Nv i c =
        ∑ x ∈ cutTerminals (unitCell z) n (O i), contactArea d n * ‖v x‖ ^ 2 := by
      intro i
      rw [← Finset.sum_coe_sort (cutTerminals (unitCell z) n (O i)), Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i _ => h1 i, mul_assoc]
    refine (sum_cutTerminals_le hcover (fun x => contactArea d n * ‖v x‖ ^ 2)
      fun x => mul_nonneg harea (sq_nonneg _)).trans ?_
    exact mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)
  -- the estimate for one choice of the currents
  set B : ℝ := c * H ^ c * mesh k ^ (-((1 + γ) / 2)) with hB
  have hest : ∀ (w : ∀ i, cutTerminals (unitCell z) n (O i) ⊕ J i → EuclideanSpace ℝ (Fin m))
      (q : ∀ i, Fin m → cutTerminals (unitCell z) n (O i) → ℝ),
      (∀ i c, HasPatchCurrent z n (O i) a.field (fun x => w i (Sum.inl x) c) (q i c)
        (energy (Λ' i) fun ξ => w i ξ c)) →
      ∑ i, |∑ c, ∑ x : cutTerminals (unitCell z) n (O i), ψ i ((unitCell z).position x.1) *
          (v x.1 c * q i c x + (Λ *ᵥ fun x => v x c) x.1 * w i (Sum.inl x) c)| ≤
        C1 * H ^ e * mesh k ^ (-((1 + γ) / 2)) *
          (√(ρ * ∑ i, energy (Λ' i) (w i)) +
            √(∑ i, ∑ x : cutTerminals (unitCell z) n (O i),
              contactArea d n * ‖w i (Sum.inl x)‖ ^ 2)) := by
    intro w q hq
    choose W g mm qq htr hnt hint hen using hq
    set Y : ι → Fin m → ℝ := fun i c => contactEnergy (O i) (oldContacts (unitCell z) n (O i))
      a.field (fun x => ((W i c).grad x, mm i c x)) (fun x => w i (Sum.inl x) c) (g i c) (qq i c)
      with hY
    set Nw : ι → Fin m → ℝ := fun i c =>
      ∑ x : cutTerminals (unitCell z) n (O i), contactArea d n * w i (Sum.inl x) c ^ 2 with hNw
    have hNw0 : ∀ i c, 0 ≤ Nw i c := fun i c =>
      Finset.sum_nonneg fun _ _ => mul_nonneg harea (sq_nonneg _)
    have hY0 : ∀ i c, 0 ≤ Y i c := by
      intro i c
      refine add_nonneg (integral_nonneg_of_ae ((hellO i).mono fun x hx =>
        pairEnergy_nonneg hx _)) (Finset.sum_nonneg fun x _ => add_nonneg ?_ ?_)
      · exact mul_nonneg (inv_nonneg.2 (mesh_pos n).le) (integral_nonneg fun _ => sq_nonneg _)
      · exact mul_nonneg (inv_nonneg.2 (inv_nonneg.2 (mesh_pos n).le))
          (integral_nonneg fun _ => sq_nonneg _)
    have hYb : ∑ i, ∑ c, Y i c ≤ 2 * ∑ i, energy (Λ' i) (w i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [energy_eq_sum_components, Finset.mul_sum]
      exact Finset.sum_le_sum fun c _ => hen i c
    have hpair : ∀ i c, |∑ x : cutTerminals (unitCell z) n (O i),
          ψ i ((unitCell z).position x.1) *
            (v x.1 c * q i c x + (Λ *ᵥ fun x => v x c) x.1 * w i (Sum.inl x) c)| ≤
        c0 * H ^ c0 * mesh k ^ (-((1 + γ) / 2)) *
          (ρ * (√(X i c) * √(Y i c)) +
            √ρ * (√(Nv i c) * √(Y i c) + √(Nw i c) * √(X i c))) := by
      intro i c
      have h0 : ∀ x ∈ (O i).boundary \ (unitCell z).toBox.boundary, ψ i x = 0 := fun x hx =>
        hcover.eq_zero i x (closedSet_subset_cell (hcu i) hx.1.1) (Or.inr hx)
      have hp := hpp ρ H hρ hH z a hdesc n k hn hkn (O i) (hO i) (hcu i) (ψ i) (hψ i) h0
        (V i c) (W i c) (h i c) (g i c) (fun x => matVecMul (a.field x) ((F c).grad x)) (mm i c)
        (b i c) (qq i c) (fun x => v x.1 c) (fun x => w i (Sum.inl x) c)
        (hh i c) (htr i c) (hbn i c) (hnt i c)
      have hbint : ∀ x : cutTerminals (unitCell z) n (O i),
          ∫ y in (unitCell z).square x.1, b i c y ∂(O i).surface =
            (Λ *ᵥ fun x => v x c) x.1 := by
        intro x
        have h1 : ∫ y in (unitCell z).square x.1, b i c y ∂(O i).surface =
            ∫ y in (unitCell z).square x.1, (mesh n)⁻¹ * (v x.1 c - gF c y)
              ∂(unitCell z).toBox.surface := by
          rw [← surface_restrict_square hTS (hcu i) (hO i) x]
          have hae : h i c =ᵐ[(O i).surface.restrict ((unitCell z).square x.1)] gF c :=
            ae_mono (square_le_cell z x.1 _) (hgF i c)
          refine integral_congr_ae ?_
          filter_upwards [hae, ae_restrict_mem (square_measurableSet hCC z x.1)] with y hy hmem
          rw [hb]
          exact (squareSum_of_mem (square_disjoint hCC z n) _ hmem).trans (by rw [hy])
        rw [h1, integral_const_mul]
        exact (hcur c x.1).symm
      refine le_trans (le_of_eq (congrArg _ (Finset.sum_congr rfl fun x _ => ?_))) hp
      rw [hint i c x, hbint x]
    set R : ℝ := c0 * H ^ c0 * mesh k ^ (-((1 + γ) / 2)) with hR
    have hR0 : 0 ≤ R := mul_nonneg (mul_nonneg (le_trans zero_le_one hc0)
      (Real.rpow_nonneg hH0.le _)) (Real.rpow_nonneg hr0.le _)
    set S : ℝ := ∑ i, energy (Λ' i) (w i) with hS
    set Wn : ℝ := ∑ i, ∑ x : cutTerminals (unitCell z) n (O i),
      contactArea d n * ‖w i (Sum.inl x)‖ ^ 2 with hWn
    have hWn' : ∑ i, ∑ c, Nw i c ≤ Wn := by
      refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    have halg := cauchy_schwarz_patches (N := N) (A := A) (H := H) (S := S) (Wn := Wn) hρ0 hH hA0
      (Nat.cast_nonneg N) hXb.1 hY0 hNv0 hNw0 hXb.2 hYb hNvb hWn'
    refine (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun c _ => hpair i c)).trans ?_
    rw [Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm, ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left halg hR0).trans ?_
    have hHe : H ^ c0 * √H ≤ H ^ e := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hH0]
      exact Real.rpow_le_rpow_of_exponent_le hH (by rw [he]; linarith)
    have e1 : R * ((2 * √N + √(2 * N * A) + √(2 * N)) * √H * (√(ρ * S) + √Wn)) =
        C1 * (H ^ c0 * √H) * mesh k ^ (-((1 + γ) / 2)) * (√(ρ * S) + √Wn) := by
      rw [hR, hC1]; ring
    rw [e1]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hHe hC10) (Real.rpow_nonneg hr0.le _)) (by positivity)
  -- the two choices
  have hboth : ∀ w : ∀ i, cutTerminals (unitCell z) n (O i) ⊕ J i → EuclideanSpace ℝ (Fin m),
      let old := fun i => ∑ x : cutTerminals (unitCell z) n (O i),
        ψ i ((unitCell z).position x.1) * inner ℝ (∑ x', Λ x.1 x' • v x') (w i (Sum.inl x))
      let bound := C1 * H ^ e * mesh k ^ (-((1 + γ) / 2)) *
        (√(ρ * ∑ i, energy (Λ' i) (w i)) + √(∑ i, ∑ x : cutTerminals (unitCell z) n (O i),
          contactArea d n * ‖w i (Sum.inl x)‖ ^ 2))
      ∑ i, |pairing (Λ' i) (y i) (w i) + old i| ≤ bound ∧
        ∑ i, |-pairing (Λ' i)ᵀ (y i) (w i) + old i| ≤ bound := by
    intro w old bound
    have hpc := fun i c => patch_currents (k := k) (N := N') hRN hRE hTS hCC (hcu i) (hO i) hkn
      (hval i) (haO i) (hΛ' i) fun ξ => w i ξ c
    constructor
    · refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => congrArg _ ?_))
        (hest w (fun i c x => (Λ' i *ᵥ fun ξ => w i ξ c) (Sum.inl x)) fun i c => (hpc i c).1)
      change pairing (Λ' i) (cutVoltage (unitCell z) n (O i) (J i) (ψ i) v) (w i) + old i = _
      rw [pairing_cutVoltage, show old i = _ from old_eq Λ v (ψ i) (w i), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    · refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => congrArg _ ?_))
        (hest w (fun i c x => -((Λ' i)ᵀ *ᵥ fun ξ => w i ξ c) (Sum.inl x))
          fun i c => (hpc i c).2)
      change -pairing (Λ' i)ᵀ (cutVoltage (unitCell z) n (O i) (J i) (ψ i) v) (w i) + old i = _
      rw [pairing_cutVoltage, show old i = _ from old_eq Λ v (ψ i) (w i), ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
  have hrz0 : 0 ≤ mesh k ^ (-((1 + γ) / 2)) := Real.rpow_nonneg hr0.le _
  refine ⟨fun w => ?_, ?_⟩
  · intro old bound
    have hle : C1 * H ^ e * mesh k ^ (-((1 + γ) / 2)) ≤ c * H ^ c * mesh k ^ (-((1 + γ) / 2)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hC1c (Real.rpow_le_rpow_of_exponent_le hH hec)
        (Real.rpow_nonneg hH0.le _) (le_trans zero_le_one hc1)) hrz0
    have h := hboth w
    exact ⟨h.1.trans (mul_le_mul_of_nonneg_right hle (by positivity)),
      h.2.trans (mul_le_mul_of_nonneg_right hle (by positivity))⟩
  -- the energy of `y`
  set S : ℝ := ∑ i, energy (Λ' i) (y i) with hS
  have hnet : ∀ i, IsNetwork (Λ' i) := fun i =>
    ((hRN d (O i) (hO i) a.field (haO i) _ _ (hval i)).2 _ (hΛ' i)).1
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => (hnet i).energy_nonneg _
  have hSle : S ≤ C1 * H ^ e * mesh k ^ (-((1 + γ) / 2)) *
      (√(ρ * S) + √(∑ i, ∑ x : cutTerminals (unitCell z) n (O i),
        contactArea d n * ‖y i (Sum.inl x)‖ ^ 2)) := by
    have h := hboth y
    have h2 : 2 * S ≤ ∑ i, (|pairing (Λ' i) (y i) (y i) + ∑ x : cutTerminals (unitCell z) n (O i),
          ψ i ((unitCell z).position x.1) *
            inner ℝ (∑ x', Λ x.1 x' • v x') (y i (Sum.inl x))| +
        |-pairing (Λ' i)ᵀ (y i) (y i) + ∑ x : cutTerminals (unitCell z) n (O i),
          ψ i ((unitCell z).position x.1) *
            inner ℝ (∑ x', Λ x.1 x' • v x') (y i (Sum.inl x))|) := by
      rw [hS, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      refine le_trans ?_ (abs_sub _ _)
      rw [add_sub_add_right_eq_sub, sub_neg_eq_add, pairing_transpose, ← two_mul]
      exact le_abs_self _
    rw [Finset.sum_add_distrib] at h2
    have h3 := h2.trans (add_le_add h.1 h.2)
    linarith
  have hyn : ∑ i, ∑ x : cutTerminals (unitCell z) n (O i),
      contactArea d n * ‖y i (Sum.inl x)‖ ^ 2 ≤ κ ^ 2 * (N * A * H) := by
    have h1 : ∀ i, ∀ x : cutTerminals (unitCell z) n (O i),
        contactArea d n * ‖y i (Sum.inl x)‖ ^ 2 ≤
          κ ^ 2 * (contactArea d n * ‖v x.1‖ ^ 2) := by
      intro i x
      obtain ⟨χ, hχψ, hχ⟩ := exists_cutoff hκ0 (hψ i)
      have hpos : (unitCell z).position x.1 ∈ (unitCell z).toBox.closedSet :=
        (square_subset_cell_boundary z x.1 (position_mem_square z x.1)).1
      have hle : |ψ i ((unitCell z).position x.1)| ≤ κ := by
        rw [← hχψ _ hpos]
        exact hχ.bound _
      change contactArea d n * ‖ψ i ((unitCell z).position x.1) • v x.1‖ ^ 2 ≤ _
      rw [norm_smul, mul_pow, Real.norm_eq_abs, mul_left_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hle 2)
        (mul_nonneg harea (sq_nonneg _))
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => h1 i x).trans ?_
    rw [Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_coe_sort (cutTerminals (unitCell z) n (O i))
      fun x => contactArea d n * ‖v x‖ ^ 2, mul_assoc]
    refine (sum_cutTerminals_le hcover (fun x => contactArea d n * ‖v x‖ ^ 2)
      fun x => mul_nonneg harea (sq_nonneg _)).trans ?_
    exact mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)
  refine (absorb hρ hH (show (1 : ℝ) ≤ e by rw [he]; linarith) hC10 hκ0
    (mul_nonneg (Nat.cast_nonneg N) hA0) hr0 hr1 hγ0 hS0 (hSle.trans ?_)).trans ?_
  · refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_)
      (mul_nonneg (mul_nonneg hC10 (Real.rpow_nonneg hH0.le _)) hrz0)
    have h1 : √(κ ^ 2 * (N * A * H)) = κ * √(N * A * H) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hκ0]
    exact h1 ▸ Real.sqrt_le_sqrt hyn
  · have hr2 : 0 ≤ mesh k ^ (-(1 + γ)) := Real.rpow_nonneg hr0.le _
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hρ0.le) hr2
    exact mul_le_mul hC2c (Real.rpow_le_rpow_of_exponent_le hH h2e)
      (Real.rpow_nonneg hH0.le _) (le_trans zero_le_one hc1)

end HDHC
