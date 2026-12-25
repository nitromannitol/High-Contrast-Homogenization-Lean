module

public import HDHC.Proofs.Walk.ObservationDifference.Summation
public import Mathlib.Algebra.Order.Group.Pointwise.Interval

/-!
# The identity behind the change estimate

Lemma `w:l6.10` and the first lines of Lemma `w:l6.11`, samplewise and for a common datum `f` of
linear growth: `⟨g, 𝒯u₂ - u₁⟩ = Σ_C D_C(u₂, w) + μ Σ_z D_{m,z}(u₂, w) + μ (⟨f, 𝒯w⟩_{m₂} - ⟨f,
w⟩_{m₁})`. No property of `𝒫` is used here. Also: `𝒯w` has all moments in `ℓ¹(m₂)`.
-/

@[expose] public section

open Matrix

namespace HDHC.Change

variable {d n : ℕ}

theorem norm_interp_le_of_areaMean {v : Contact d n → ℝ} {z : Fin d → ℤ} {y : Vec d}
    (hy : y - intVec z ∈ closedCell d) {M : ℝ}
    (h : ∀ w ∈ latticeBox 1 z, |areaMean (cellVolt v w)| ≤ M) : |interp v y| ≤ M := by
  have h1 := Interp.abs_cornerInterp_sub_le (Interp.cornerVal v) hy (b := 0) (M := M)
    fun q hq => Interp.abs_cornerVal_sub_le fun w hw => by
      rw [sub_zero]; exact h w (Interp.mem_box_of_corner hq hw)
  rwa [sub_zero] at h1

/-- `𝒯` preserves a bound. -/
theorem abs_transfer_le (hd : 1 ≤ d) (O : Set (Fin d → ℤ)) {v : Contact d n → ℝ} {M : ℝ}
    (h : ∀ x, |v x| ≤ M) (x : Contact d n) : |transfer O v x| ≤ M := by
  obtain ⟨z, hz⟩ := Interp.exists_mem_closedCell x.point
  have h1 : |interp v x.point| ≤ M := norm_interp_le_of_areaMean hz fun w _ => by
    exact norm_areaMean_le_of_le hd (f := cellVolt v w) fun a => h _
  have h2 := Interp.cellCutoff_mem O x.point
  rw [transfer]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 h2.2), abs_of_nonneg h2.1]
  refine (add_le_add (mul_le_mul_of_nonneg_left (h x) (sub_nonneg.2 h2.2))
    (mul_le_mul_of_nonneg_left h1 h2.1)).trans_eq ?_
  ring

/-! ## The moments of `𝒯w` -/

private theorem summable_box {F : (Fin d → ℤ) → ℝ} (hF : Summable F) (k : ℕ) :
    Summable fun z => ∑ w ∈ latticeBox k z, F w := by
  have h : ∀ z : Fin d → ℤ, ∑ w ∈ latticeBox k z, F w = ∑ e ∈ latticeBox k 0, F (e + z) := by
    intro z
    have h1 : latticeBox k z = (latticeBox k 0).image fun e => e + z := by
      rw [latticeBox, latticeBox, Finset.image_add_right_Icc]
      congr 1 <;> funext i <;> simp only [Pi.add_apply, Pi.zero_apply] <;> ring
    rw [h1, Finset.sum_image fun a _ b _ hab => add_right_cancel hab]
  simp only [h]
  exact summable_sum fun e _ => hF.comp_injective (add_right_injective e)

/-- `𝒯w` has all moments for the second mass, if `O` is finite or `m₂(P_z)` grows at most
polynomially. -/
theorem isRapid_transfer (hd : 1 ≤ d) {O : Set (Fin d → ℤ)} {m₁ m₂ w : Contact d n → ℝ}
    (hm₁ : ∀ x, contactArea d n ≤ m₁ x) (hm₂ : ∀ x, contactArea d n ≤ m₂ x)
    (heq : ∀ z ∉ O, ∀ s, m₁ (z, s) = m₂ (z, s))
    (hO : O.Finite ∨ ∃ (q : ℕ) (b : ℝ), ∀ z, faceSum z m₂ ≤ b * (1 + (latticeSize z : ℝ)) ^ q)
    (hw : IsRapid m₁ w) : IsRapid m₂ (transfer O w) := by
  have hω := contactArea_pos d n
  have p₁ : ∀ x, 0 ≤ m₁ x := fun x => hω.le.trans (hm₁ x)
  have p₂ : ∀ x, 0 ≤ m₂ x := fun x => hω.le.trans (hm₂ x)
  intro q
  rcases hO with hO | ⟨q₀, b, hg⟩
  · have hfin : (latticeNbhd 1 O).Finite := by
      refine (hO.biUnion fun z _ => (latticeBox 1 z).finite_toSet).subset ?_
      rintro z ⟨z', hz', h⟩
      refine Set.mem_biUnion hz' (Finset.mem_coe.2 (Interp.mem_latticeBox.2 fun i => ?_))
      have := abs_le.1 (h i)
      omega
    refine (summable_congr_cofinite ?_).1 (hw q)
    refine Filter.eventually_cofinite.2 ?_
    refine ((hfin.prod Set.finite_univ).subset (t := latticeNbhd 1 O ×ˢ Set.univ) subset_rfl
      |>.subset fun x hx => ?_)
    refine Set.mem_prod.2 ⟨by_contra fun h => hx ?_, Set.mem_univ _⟩
    have hxO : x.1 ∉ O := fun h' => h ⟨x.1, h', fun i => by simp⟩
    have hcell : Contact.point (x : Contact d n) - intVec x.1 ∈ closedCell d := by
      have e : Contact.point (x : Contact d n) =
          intVec x.1 + (⟨x.2.1, true, x.2.2⟩ : Terminal d n).point := rfl
      rw [e, add_sub_cancel_left]
      exact Terminal.point_mem _
    have h0 := Interp.cellCutoff_eq_zero hcell h
    have e1 : transfer O w x = w x := by rw [transfer, h0]; ring
    change m₁ x * rho x.1 ^ q * |w x| = m₂ x * rho x.1 ^ q * |transfer O w x|
    rw [e1, show m₁ x = m₂ x from heq x.1 hxO x.2]
  · set g : Contact d n → ℝ := fun x => m₁ x * |w x| with hg'
    have g0 : ∀ x, 0 ≤ g x := fun x => mul_nonneg (p₁ x) (abs_nonneg _)
    set G : (Fin d → ℤ) → ℝ := fun z => ∑ z' ∈ latticeBox 2 z, faceSum z' g with hG
    have G0 : ∀ z, 0 ≤ G z := fun z =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => g0 _
    have hT : ∀ x : Contact d n, |transfer O w x| ≤ ((contactArea d n)⁻¹ + 1) * G x.1 := by
      intro x
      have hcell : x.point - intVec x.1 ∈ closedCell d := by
        have e : x.point = intVec x.1 + (⟨x.2.1, true, x.2.2⟩ : Terminal d n).point := rfl
        rw [e, add_sub_cancel_left]
        exact Terminal.point_mem _
      have h1 : |w x| ≤ (contactArea d n)⁻¹ * G x.1 := by
        rw [le_inv_mul_iff₀ hω]
        refine (mul_le_mul_of_nonneg_right (hm₁ x) (abs_nonneg _)).trans ?_
        refine le_trans (Finset.single_le_sum (f := fun s => g (x.1, s)) (fun _ _ => g0 _)
          (Finset.mem_univ x.2)) ?_
        exact Finset.single_le_sum (f := fun z' => faceSum z' g)
          (fun _ _ => Finset.sum_nonneg fun _ _ => g0 _) (Interp.self_mem_latticeBox 2 x.1)
      have h2 : |interp w x.point| ≤ G x.1 := by
        refine norm_interp_le_of_areaMean hcell fun v hv => ?_
        have h3 := norm_areaMean_le (cellVolt w v)
        rw [Real.norm_eq_abs] at h3
        refine h3.trans ?_
        have h4 : ∑ a, contactArea d n * ‖cellVolt w v a‖ ≤ G x.1 := by
          refine le_trans (Finset.sum_le_sum fun a _ => ?_)
            (Interp.sum_glue_le (Interp.glue_fst_mem hv) g0)
          exact mul_le_mul_of_nonneg_right (hm₁ _) (abs_nonneg _)
        have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
        exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (by linarith))
          (Finset.sum_nonneg fun _ _ => mul_nonneg hω.le (norm_nonneg _))).trans
          (by rwa [one_mul])
      have h5 := Interp.cellCutoff_mem O x.point
      rw [transfer, add_mul, one_mul]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (sub_nonneg.2 h5.2)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans h1
      · rw [abs_mul, abs_of_nonneg h5.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) h5.2).trans h2
    have hmom : Summable fun z => rho z ^ (q₀ + q) * G z := by
      have h1 : Summable fun z => rho z ^ (q₀ + q) * faceSum z g := by
        refine (summable_prod_face (hw (q₀ + q))).1.congr fun z => ?_
        rw [faceSum, faceSum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by simp only [hg']; ring
      refine Summable.of_nonneg_of_le (fun z => mul_nonneg (pow_nonneg (rho_pos z).le _) (G0 z))
        (fun z => ?_) ((summable_box h1 2).mul_left (3 ^ (q₀ + q)))
      rw [hG, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun z' hz' => ?_
      have h2 : z ∈ latticeBox 2 z' := Interp.mem_latticeBox.2 fun i => by
        have := Interp.mem_latticeBox.1 hz' i
        omega
      have h3 := rho_le_of_mem h2
      norm_num at h3
      rw [← mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (rho_pos z).le h3 _)
        (Finset.sum_nonneg fun _ _ => g0 _)
    have hnn : ∀ x : Contact d n, 0 ≤ m₂ x * rho x.1 ^ q * |transfer O w x| := fun x =>
      mul_nonneg (mul_nonneg (p₂ x) (pow_nonneg (rho_pos _).le _)) (abs_nonneg _)
    refine (summable_prod_of_nonneg hnn).2 ⟨fun _ => Summable.of_finite, ?_⟩
    refine Summable.of_nonneg_of_le (fun z => tsum_nonneg fun s => hnn (z, s)) (fun z => ?_)
      (hmom.mul_left (|b| * ((contactArea d n)⁻¹ + 1)))
    rw [tsum_fintype]
    have hC : 0 ≤ (contactArea d n)⁻¹ + 1 := add_nonneg (inv_nonneg.2 hω.le) zero_le_one
    have h1 : ∀ s : FacePlace d n, m₂ (z, s) * rho z ^ q * |transfer O w (z, s)| ≤
        m₂ (z, s) * (rho z ^ q * (((contactArea d n)⁻¹ + 1) * G z)) := fun s => by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hT (z, s))
        (pow_nonneg (rho_pos _).le _)) (p₂ _)
    refine (Finset.sum_le_sum fun s _ => h1 s).trans ?_
    rw [← Finset.sum_mul]
    have h2 : faceSum z m₂ ≤ |b| * rho z ^ q₀ := by
      refine (hg z).trans ?_
      have h3 : 1 + (latticeSize z : ℝ) ≤ rho z := by
        refine add_le_add_right ?_ 1
        have h4 : latticeSize z ≤ ⌊‖intVec z‖⌋₊ := Finset.sup_le fun i _ => by
          refine Nat.le_floor ?_
          have h6 := norm_le_pi_norm (intVec z) i
          rw [Real.norm_eq_abs, intVec, ← Int.cast_abs] at h6
          rw [Nat.cast_natAbs]
          exact h6
        exact (Nat.le_floor_iff (norm_nonneg _)).1 h4
      exact mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (by positivity) h3 _) (by positivity)
        (abs_nonneg _)
    have h5 : 0 ≤ rho z ^ q * (((contactArea d n)⁻¹ + 1) * G z) :=
      mul_nonneg (pow_nonneg (rho_pos _).le _) (mul_nonneg hC (G0 z))
    refine (mul_le_mul_of_nonneg_right h2 h5).trans_eq ?_
    rw [pow_add]; ring

/-! ## The identity -/

theorem change_identity {A₁ A₂ : (Fin d → ℤ) → CellMap d n} (hA₁ : ∀ z, IsNetwork (A₁ z))
    (hA₂ : ∀ z, IsNetwork (A₂ z)) {κ₀ : ℝ} (r₁ : ∀ z a, A₁ z a a ≤ κ₀ * contactArea d n)
    (r₂ : ∀ z a, A₂ z a a ≤ κ₀ * contactArea d n) {m₁ m₂ : Contact d n → ℝ}
    (hm₁ : ∀ x, contactArea d n ≤ m₁ x) (hm₂ : ∀ x, contactArea d n ≤ m₂ x) {μ : ℝ}
    {O : Set (Fin d → ℤ)} {u₁ u₂ f w g : Contact d n → ℝ}
    (hw : IsRapid m₁ w) (hTw : IsRapid m₂ (transfer O w))
    (hwe : ∀ x, glueSum (fun z => (A₁ z)ᵀ *ᵥ cellVolt w z) x + μ * m₁ x * w x = g x)
    (he₁ : ∀ x, glueSum (fun z => A₁ z *ᵥ cellVolt u₁ z) x + μ * m₁ x * u₁ x = μ * m₁ x * f x)
    (he₂ : ∀ x, glueSum (fun z => A₂ z *ᵥ cellVolt u₂ z) x + μ * m₂ x * u₂ x = μ * m₂ x * f x)
    (hu₁ : IsLinGrowth u₁) (hu₂ : IsLinGrowth u₂) (hTu : IsLinGrowth (transfer O u₂))
    (hf : IsLinGrowth f) :
    Summable (fun z => transferCell O A₁ A₂ z u₂ w) ∧
      Summable (fun z => transferMass O m₁ m₂ z u₂ w) ∧
      ∑' x, g x * (transfer O u₂ x - u₁ x) =
        ∑' z, transferCell O A₁ A₂ z u₂ w + μ * ∑' z, transferMass O m₁ m₂ z u₂ w +
          μ * ((∑' x, m₂ x * f x * transfer O w x) - ∑' x, m₁ x * f x * w x) := by
  have hω := contactArea_pos d n
  have p₁ : ∀ x, 0 ≤ m₁ x := fun x => hω.le.trans (hm₁ x)
  have p₂ : ∀ x, 0 ≤ m₂ x := fun x => hω.le.trans (hm₂ x)
  set v : Contact d n → ℝ := fun x => transfer O u₂ x - u₁ x with hv
  have hvg : IsLinGrowth v := hTu.sub hu₁
  -- the three pairings over the cells
  obtain ⟨-, sa, ea⟩ := tsum_mul_glueSum (fun z => (A₁ z)ᵀ *ᵥ cellVolt w z) v
    (summable_cellMap hA₁ r₁ hm₁ hw hvg).2
  obtain ⟨sb', -, eb⟩ := tsum_mul_glueSum (fun z => A₁ z *ᵥ cellVolt u₁ z) w
    (summable_cellMap hA₁ r₁ hm₁ hw hu₁).1
  obtain ⟨sc', -, ec⟩ := tsum_mul_glueSum (fun z => A₂ z *ᵥ cellVolt u₂ z) (transfer O w)
    (summable_cellMap hA₂ r₂ hm₂ hTw hu₂).1
  obtain ⟨sd', -, -⟩ := tsum_mul_glueSum (fun z => A₁ z *ᵥ cellVolt (transfer O u₂) z) w
    (summable_cellMap hA₁ r₁ hm₁ hw hTu).1
  -- the sums over the terminals
  have s1 := hw.summable_mul p₁ hTu
  have s2 := hw.summable_mul p₁ hf
  have s3 := hw.summable_mul p₁ hu₁
  have s4 := hTw.summable_mul p₂ hu₂
  have s5 := hTw.summable_mul p₂ hf
  -- the cells
  have hC : ∀ z, transferCell O A₁ A₂ z u₂ w =
      (A₁ z *ᵥ cellVolt (transfer O u₂) z) ⬝ᵥ cellVolt w z -
        (A₂ z *ᵥ cellVolt u₂ z) ⬝ᵥ cellVolt (transfer O w) z := fun _ => rfl
  have sC : Summable fun z => transferCell O A₁ A₂ z u₂ w := sd'.sub sc'
  have hM : ∀ z, transferMass O m₁ m₂ z u₂ w =
      faceSum z (fun x => m₁ x * transfer O u₂ x * w x) -
        faceSum z fun x => m₂ x * u₂ x * transfer O w x := fun _ => rfl
  have f1 := summable_prod_face s1
  have f4 := summable_prod_face s4
  have sM : Summable fun z => transferMass O m₁ m₂ z u₂ w := f1.1.sub f4.1
  refine ⟨sC, sM, ?_⟩
  have eC : ∑' z, transferCell O A₁ A₂ z u₂ w =
      ∑' z, (A₁ z *ᵥ cellVolt (transfer O u₂) z) ⬝ᵥ cellVolt w z -
        ∑' z, (A₂ z *ᵥ cellVolt u₂ z) ⬝ᵥ cellVolt (transfer O w) z := sd'.tsum_sub sc'
  have eM : ∑' z, transferMass O m₁ m₂ z u₂ w =
      ∑' x, m₁ x * transfer O u₂ x * w x - ∑' x, m₂ x * u₂ x * transfer O w x := by
    rw [← f1.2, ← f4.2]
    exact f1.1.tsum_sub f4.1
  -- sample one, tested with `w`
  have eA : ∑' z, ((A₁ z)ᵀ *ᵥ cellVolt w z) ⬝ᵥ cellVolt v z =
      ∑' z, (A₁ z *ᵥ cellVolt (transfer O u₂) z) ⬝ᵥ cellVolt w z -
        ∑' z, (A₁ z *ᵥ cellVolt u₁ z) ⬝ᵥ cellVolt w z := by
    rw [← sd'.tsum_sub sb']
    refine tsum_congr fun z => ?_
    have e : cellVolt v z = cellVolt (transfer O u₂) z - cellVolt u₁ z := rfl
    rw [e, mulVec_transpose, ← dotProduct_mulVec, mulVec_sub, dotProduct_sub,
      dotProduct_comm (cellVolt w z), dotProduct_comm (cellVolt w z)]
  have eB : ∑' z, (A₁ z *ᵥ cellVolt u₁ z) ⬝ᵥ cellVolt w z =
      μ * ∑' x, m₁ x * f x * w x - μ * ∑' x, m₁ x * u₁ x * w x := by
    rw [← eb, ← tsum_mul_left, ← tsum_mul_left, ← (s2.mul_left μ).tsum_sub (s3.mul_left μ)]
    exact tsum_congr fun x => by rw [eq_sub_of_add_eq (he₁ x)]; ring
  have eD : ∑' z, (A₂ z *ᵥ cellVolt u₂ z) ⬝ᵥ cellVolt (transfer O w) z =
      μ * ∑' x, m₂ x * f x * transfer O w x - μ * ∑' x, m₂ x * u₂ x * transfer O w x := by
    rw [← ec, ← tsum_mul_left, ← tsum_mul_left, ← (s5.mul_left μ).tsum_sub (s4.mul_left μ)]
    exact tsum_congr fun x => by rw [eq_sub_of_add_eq (he₂ x)]; ring
  have eG : ∑' x, g x * v x =
      ∑' x, v x * glueSum (fun z => (A₁ z)ᵀ *ᵥ cellVolt w z) x +
        (μ * ∑' x, m₁ x * transfer O u₂ x * w x - μ * ∑' x, m₁ x * u₁ x * w x) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← (s1.mul_left μ).tsum_sub (s3.mul_left μ),
      ← sa.tsum_add ((s1.mul_left μ).sub (s3.mul_left μ))]
    exact tsum_congr fun x => by rw [← hwe x]; simp only [hv]; ring
  rw [eG, ea, eA, eB, eC, eM, eD]
  ring

end HDHC.Change
