module

public import HDHC.Statements.Compact.LevelEnvironment
public import HDHC.Proofs.Network.ClassCellBounds
public import HDHC.Proofs.Walk.CompanionInstances
public import HDHC.Proofs.Walk.ConstantMono
import HDHC.Proofs.Compact.ChainExistence.Plates

/-!
# A network of the class is an environment with an admissible mass

Helper of the targets `ChainExistence.Stmt` and `ShapeAxioms.Stmt`.

This gives `LevelEnvironment.Stmt` (the lemma `levelEnvironment` at the end), with which
`exists_isLevel` constructs the mean matrices of the lower levels. Cells on which the network is not
irreducible form a null set; they are replaced by one fixed good cell, so that the mass is
measurable, shift covariant and local for every sample.
-/

public section

open Matrix MeasureTheory
open scoped ENNReal NNReal

namespace HDHC.CompactK1

variable {d n : ℕ}

/-! ## The class increases with its constant -/

theorem inClass_mono {l B B' : ℝ} (hl : 0 < l) (hB : 0 < B) (hBB : B ≤ B') {Λ : CellMap d n}
    (h : InClass l B Λ) : InClass l B' Λ where
  isNetwork := IsTestRegular.isNetwork h
  mean z := (IsTestRegular.mean h z).trans
    (mul_le_mul_of_nonneg_right hBB ((IsTestRegular.isNetwork h).energy_nonneg z))
  test m z δ G hδ hG := by
    refine IsTestRegular.test h m z δ G hδ ⟨hG.isGradient, hG.lipschitz, fun x hx y hy a => ?_⟩
    refine (hG.spatial x hx y hy a).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (eucDist_nonneg _ _)) (add_nonneg hδ (norm_nonneg _)))
    exact inv_anti₀ (mul_pos hB hl) (mul_le_mul_of_nonneg_right hBB hl.le)

/-! ## A measurable form of irreducibility -/

/-- `Λ + Λᵀ` plus the matrix of ones. For a network it is invertible exactly if the network is
irreducible. -/
private def symOne (Λ : CellMap d n) : CellMap d n := Matrix.of fun a b => Λ a b + Λ b a + 1

private def goodMaps : Set (CellMap d n) := {Λ | IsNetwork Λ ∧ (symOne Λ).det ≠ 0}

private theorem symOne_mulVec (Λ : CellMap d n) (f : Terminal d n → ℝ) (a : Terminal d n) :
    (symOne Λ *ᵥ f) a = (Λ *ᵥ f) a + (Λᵀ *ᵥ f) a + ∑ b, f b := by
  simp only [symOne, mulVec, dotProduct, of_apply, transpose_apply, add_mul, one_mul,
    Finset.sum_add_distrib]

private theorem isIrreducible_of_mem {Λ : CellMap d n} (h : Λ ∈ goodMaps) : IsIrreducible Λ := by
  obtain ⟨hn, hdet⟩ := h
  intro f hf x y
  have h0 : ∀ a b, Λ a b ≠ 0 → f a = f b := by
    intro a b hab
    by_cases hne : a = b
    · rw [hne]
    have hnn : ∀ a b : Terminal d n, 0 ≤ -Λ a b * ‖f a - f b‖ ^ 2 := by
      intro a b
      by_cases h : a = b
      · simp [h]
      · exact mul_nonneg (neg_nonneg.2 (hn.offDiag_nonpos a b h)) (sq_nonneg _)
    rw [hn.energy_eq] at hf
    have h1 : ∑ a, ∑ b, -Λ a b * ‖f a - f b‖ ^ 2 = 0 := by linarith only [hf]
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => hnn a b).1 h1 a (Finset.mem_univ _)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hnn a b).1 h2 b (Finset.mem_univ _)
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd (neg_eq_zero.1 h4) hab
    · exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h4))
  have h1 : Λ *ᵥ f = 0 := by
    funext a
    have : ∀ b, Λ a b * f b = Λ a b * f a := fun b => by
      by_cases hab : Λ a b = 0
      · simp [hab]
      · rw [h0 a b hab]
    simp only [mulVec, dotProduct, this, Pi.zero_apply, ← Finset.sum_mul, hn.row_sum, zero_mul]
  have h2 : Λᵀ *ᵥ f = 0 := by
    funext a
    have : ∀ b, Λ b a * f b = Λ b a * f a := fun b => by
      by_cases hab : Λ b a = 0
      · simp [hab]
      · rw [h0 b a hab]
    simp only [mulVec, dotProduct, transpose_apply, this, Pi.zero_apply, ← Finset.sum_mul,
      hn.col_sum, zero_mul]
  set c : ℝ := (∑ b, f b) / Fintype.card (Terminal d n) with hc
  have hv : symOne Λ *ᵥ (fun a => f a - c) = 0 := by
    have hconst : (fun a => f a - c) = f - c • (1 : Terminal d n → ℝ) := by
      funext a; simp
    have hone : Λ *ᵥ (1 : Terminal d n → ℝ) = 0 := by
      funext a; simp [mulVec, dotProduct, hn.row_sum]
    have hone' : Λᵀ *ᵥ (1 : Terminal d n → ℝ) = 0 := by
      funext a; simp [mulVec, dotProduct, hn.col_sum]
    have hsum : ∑ b, (f b - c) = 0 := by
      have : Nonempty (Terminal d n) := ⟨x⟩
      have hcard : (Fintype.card (Terminal d n) : ℝ) ≠ 0 := by
        exact_mod_cast Fintype.card_ne_zero
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
      field_simp
      ring
    funext a
    rw [symOne_mulVec, hsum, hconst, mulVec_sub, mulVec_sub, mulVec_smul, mulVec_smul, h1, h2,
      hone, hone']
    simp
  have h3 := eq_zero_of_mulVec_eq_zero hdet hv
  have hx := congrFun h3 x
  have hy := congrFun h3 y
  simp only [Pi.zero_apply, sub_eq_zero] at hx hy
  rw [hx, hy]

private theorem mem_goodMaps {Λ : CellMap d n} (hn : IsNetwork Λ) (hi : IsIrreducible Λ) :
    Λ ∈ goodMaps := by
  refine ⟨hn, fun hdet => ?_⟩
  obtain ⟨v, hv, h⟩ := exists_mulVec_eq_zero_iff.2 hdet
  have h1 : v ⬝ᵥ (symOne Λ *ᵥ v) = 2 * energy Λ v + (∑ b, v b) ^ 2 := by
    have : symOne Λ *ᵥ v = Λ *ᵥ v + Λᵀ *ᵥ v + fun _ => ∑ b, v b :=
      funext fun a => symOne_mulVec Λ v a
    have ht : v ⬝ᵥ (Λᵀ *ᵥ v) = v ⬝ᵥ (Λ *ᵥ v) := by
      rw [mulVec_transpose, dotProduct_comm, dotProduct_mulVec]
    have hc : v ⬝ᵥ (fun _ => ∑ b, v b) = (∑ b, v b) ^ 2 := by
      rw [dotProduct, ← Finset.sum_mul, sq]
    rw [this, dotProduct_add, dotProduct_add, ht, hc, energy, pairing_eq_dotProduct]
    ring
  rw [h, dotProduct_zero] at h1
  have h2 := hn.energy_nonneg v
  have h3 := sq_nonneg (∑ b, v b)
  have h4 : energy Λ v = 0 := by linarith only [h1, h2, h3]
  have h5 : (∑ b, v b) ^ 2 = 0 := by linarith only [h1, h2, h3]
  refine hv (funext fun a => ?_)
  have h6 : ∑ b, v b = Fintype.card (Terminal d n) * v a := by
    rw [Finset.sum_congr rfl fun b _ => hi v h4 b a, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  rw [(pow_eq_zero_iff two_ne_zero).1 h5] at h6
  have : Nonempty (Terminal d n) := ⟨a⟩
  exact (mul_eq_zero.1 h6.symm).resolve_left (by exact_mod_cast Fintype.card_ne_zero)

private theorem measurableSet_preimage_goodMaps {S : Type} [MeasurableSpace S]
    {A : S → CellMap d n} (hA : ∀ a b, Measurable fun y => A y a b) :
    MeasurableSet (A ⁻¹' goodMaps) := by
  have hdet : Measurable fun y => (symOne (A y)).det := by
    simp only [det_apply']
    refine Finset.measurable_sum _ fun σ _ => (Finset.measurable_prod _ fun a _ => ?_).const_mul _
    exact ((hA (σ a) a).add (hA a (σ a))).add_const _
  have h : A ⁻¹' goodMaps = (⋂ x, ⋂ y, {s | x ≠ y → A s x y ≤ 0}) ∩
      (⋂ x, {s | ∑ y, A s x y = 0}) ∩ (⋂ y, {s | ∑ x, A s x y = 0}) ∩
      {s | (symOne (A s)).det ≠ 0} := by
    ext s
    simp only [Set.mem_preimage, goodMaps, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨⟨⟨h.1.offDiag_nonpos, h.1.row_sum⟩, h.1.col_sum⟩, h.2⟩,
      fun h => ⟨⟨h.1.1.1, h.1.1.2, h.1.2⟩, h.2⟩⟩
  rw [h]
  refine (((MeasurableSet.iInter fun x => MeasurableSet.iInter fun y => ?_).inter
    (MeasurableSet.iInter fun x => ?_)).inter (MeasurableSet.iInter fun y => ?_)).inter ?_
  · by_cases hxy : x = y
    · simp [hxy]
    · simp only [ne_eq, hxy, not_false_eq_true, forall_const]
      exact measurableSet_le (hA x y) measurable_const
  · exact measurableSet_eq_fun (Finset.measurable_sum _ fun y _ => hA x y) measurable_const
  · exact measurableSet_eq_fun (Finset.measurable_sum _ fun x _ => hA x y) measurable_const
  · exact (hdet (measurableSet_singleton 0)).compl

/-! ## Monotonicity of the constant of a companion -/

/-- As `IsCompanion.mono_const`, with the regularity of `A` at another constant. -/
private theorem companion_mono {U c c' c'' H : ℝ} {A B : CellMap d n} (h : IsCompanion U c H A B)
    (hA : IsRegularCellMap U c'' H A) (hc : 0 ≤ c) (hU : 0 ≤ U) (hH : 1 ≤ H) (hcc : c ≤ c') :
    IsCompanion U c' H A B := by
  have hM : c * H ^ c ≤ c' * H ^ c' := mul_rpow_self_mono hc hcc hH
  have hN : ∀ v : Terminal d n → ℝ, 0 ≤ localNormSq U A v := fun v =>
    add_nonneg (mul_nonneg hU (hA.isNetwork.energy_nonneg v)) (areaNormSq_nonneg v)
  have hcomm : ∀ B' : CellMap d n, HasCompanionComm U (c * H ^ c) A B' →
      HasCompanionComm U (c' * H ^ c') A B' := fun B' h' ℓ v w b hb hℓ => by
    refine (h' ℓ v w b hb hℓ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM hb) (Real.sqrt_nonneg _)) ?_)
    positivity
  refine ⟨h.toIsPlateMap.mono hM, fun v k hk => ?_, fun ℓ v b s hb hℓ hs => ?_,
    hcomm _ h.comm, hcomm _ h.comm_transpose⟩
  · exact (h.price_le v k hk).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcc (Real.sqrt_nonneg _))
      (PriceN2.price_nonneg hA.isNetwork hA.isIrreducible v hk))
  · exact (h.product ℓ v b s hb hℓ hs).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hM (sq_nonneg _)) (hN v))

/-! ## The environment -/

/-- The mean matrices do not depend on the mass and the rate bound. -/
theorem isMeanMatrix_of_mass {S : Type*} [MeasurableSpace S] {E : WalkEnv d n S} {U : ℝ}
    {T Km : Mat d} (h : E.IsMeanMatrix U T Km) (m : Sample d S → Contact d n → ℝ) (κ₀ : ℝ) :
    ({E with mass := m, rateBound := κ₀} : WalkEnv d n S).IsMeanMatrix U T Km where
  posDef := h.posDef
  skew := h.skew
  current := h.current
  current_transpose := h.current_transpose
  energy := by
    rintro E' (rfl | rfl) p u hu
    · exact h.energy E (Or.inl rfl) p u hu
    · exact h.energy E.transpose (Or.inr rfl) p u hu

/-- For a stationary, measurable network in the class `𝔑(U; c)` there are a mass and a rate bound
with which `Λ / √U` is an environment with an admissible mass. The structure constants `s` depend
on `d`, `c` and the moments of the weights only. -/
theorem exists_environment (d : ℕ) (𝔟 : CompactBase) (c : ℝ) (hd : 1 ≤ d) (hc : 1 ≤ c) :
    ∃ s : WalkConst, ∀ (n : ℕ) (S : Type) [MeasurableSpace S] (V : CellEnv d S) (K : ℝ),
      IsCellEnv 𝔟 K V → ∀ (U : ℝ) (net : S → CellMap d n), 1 ≤ U →
      (∀ a b, Measurable fun y => net y a b) →
      (∀ᵐ x ∂V.law, ∀ z, InClass (√U) (c * V.weight (x z) ^ c) (net (x z))) →
      (∃ κ : ℝ, ∀ᵐ x ∂V.law, ∀ z a, net (x z) a a ≤ κ) →
      ∃ (m : Sample d S → Contact d n → ℝ) (κ₀ : ℝ),
        (⟨V.law, fun y => (√U)⁻¹ • net y, V.weight, m, κ₀⟩ : WalkEnv d n S).IsEnvironment s K U ∧
        (⟨V.law, fun y => (√U)⁻¹ • net y, V.weight, m, κ₀⟩ :
          WalkEnv d n S).HasAdmissibleMass s U := by
  obtain ⟨c₁, hc₁, hcb⟩ := ClassCellBounds.proof d hd
  set cR : ℝ := c₁ * c ^ 2 + 2 * c with hcR
  have hc0 : (0 : ℝ) ≤ c := zero_le_one.trans hc
  have hc10 : (0 : ℝ) ≤ c₁ := zero_le_one.trans hc₁
  have hc2 : (0 : ℝ) ≤ c₁ * c ^ 2 := mul_nonneg hc10 (sq_nonneg c)
  have hcR1 : (1 : ℝ) ≤ cR := by rw [hcR]; linarith only [hc, hc2]
  have hc1R : c₁ ≤ cR := by
    have : c₁ ≤ c₁ * c ^ 2 := le_mul_of_one_le_right hc10 (one_le_pow₀ hc)
    rw [hcR]; linarith only [this, hc0]
  have hcR0 : (0 : ℝ) ≤ cR := zero_le_one.trans hcR1
  obtain ⟨cm, hcm, hPM⟩ := PlateMassSpeed.proof d 1 cR hd hcR1
  obtain ⟨cc, hcc, hCI⟩ := CompanionInstances.proof d cR hd hcR1
  set C : ℝ := max cR (max cm cc) with hC
  have hRC : cR ≤ C := le_max_left _ _
  have hmC : cm ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hcC : cc ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨⟨C, 210 * d, 1, 𝔟.moment⟩, fun n S _ V K hV U net hU hmeas hclass ⟨κ, hκ⟩ => ?_⟩
  have hsU : (0 : ℝ) < √U := Real.sqrt_pos.2 (zero_lt_one.trans_le hU)
  set A : S → CellMap d n := fun y => (√U)⁻¹ • net y with hA
  have hAm : ∀ a b, Measurable fun y => A y a b := fun a b => (hmeas a b).const_mul _
  have hreg : ∀ᵐ x ∂V.law, ∀ z, 1 ≤ V.weight (x z) ∧
      IsRegularCellMap U cR (V.weight (x z)) (A (x z)) := by
    filter_upwards [hclass, hV.one_le_weight] with x h1 h2 z
    refine ⟨h2 z, ?_⟩
    set H := V.weight (x z) with hH
    have hH1 : 1 ≤ H := h2 z
    have hH0 : (0 : ℝ) ≤ H := zero_le_one.trans hH1
    have hB : 1 ≤ c * H ^ c := one_le_mul_of_one_le_of_one_le hc (Real.one_le_rpow hH1 hc0)
    obtain ⟨hn, hi, hb, -⟩ := hcb n U _ hU hB (net (x z)) (h1 z)
    have hAn : IsNetwork (A (x z)) := hn.smul (inv_nonneg.2 hsU.le)
    have hAi : IsIrreducible (A (x z)) := fun f hf => hi f (by
      rw [hA] at hf
      simp only [energy_smul] at hf
      exact (mul_eq_zero.1 hf).resolve_left (inv_ne_zero hsU.ne'))
    have hM : c₁ * (c * H ^ c) ^ 2 ≤ cR * H ^ cR := by
      have h2c : (H ^ c) ^ 2 ≤ H ^ cR := by
        rw [← Real.rpow_natCast (H ^ c) 2, ← Real.rpow_mul hH0]
        refine Real.rpow_le_rpow_of_exponent_le hH1 ?_
        rw [hcR]; push_cast; linarith only [hc2]
      calc c₁ * (c * H ^ c) ^ 2 = c₁ * c ^ 2 * (H ^ c) ^ 2 := by ring
        _ ≤ cR * H ^ cR := mul_le_mul (by rw [hcR]; linarith only [hc0]) h2c (sq_nonneg _) hcR0
    have hE : ∀ v : Terminal d n → ℝ, 0 ≤ energy (A (x z)) v := fun v => hAn.energy_nonneg v
    have hU0 : (0 : ℝ) ≤ U := zero_le_one.trans hU
    refine ⟨hAn, hAi, ⟨fun v => ?_, fun ℓ b hb0 hℓ => ?_, fun ℓ v b s hb0 hℓ hs => ?_,
      fun ℓ v w b hb0 hℓ => ?_⟩⟩
    · exact (hb.mean v).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hM hU0) (hE v))
    · exact (hb.voltage ℓ b hb0 hℓ).trans (mul_le_mul_of_nonneg_right hM (sq_nonneg b))
    · refine (hb.product ℓ v b s hb0 hℓ hs).trans (add_le_add ?_ ?_)
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1R (sq_nonneg s)) (hE v)
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM (sq_nonneg b))
          (add_nonneg (mul_nonneg hU0 (hE v)) (areaNormSq_nonneg v))
    · refine (hb.comm ℓ v w b hb0 hℓ).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hM hb0) ?_)
      positivity
  set G : Set S := A ⁻¹' goodMaps with hG
  have hGm : MeasurableSet G := measurableSet_preimage_goodMaps hAm
  have hxG : ∀ᵐ x ∂V.law, ∀ z, x z ∈ G := by
    filter_upwards [hreg] with x h z
    exact mem_goodMaps (h z).2.isNetwork (h z).2.isIrreducible
  have := hV.isProbabilityMeasure
  obtain ⟨x₀, hx₀⟩ := hxG.exists
  set y₀ : S := x₀ 0 with hy₀
  classical
  set ψ : S → S := fun y => if y ∈ G then y else y₀ with hψ
  have hψm : Measurable ψ := Measurable.ite hGm measurable_id measurable_const
  have hψG : ∀ y, ψ y ∈ G := fun y => by
    rw [hψ]; dsimp only
    split_ifs with h
    exacts [h, hx₀ 0]
  set B : Sample d S → (Fin d → ℤ) → CellMap d n := fun x z => A (ψ (x z)) with hBdef
  have hB : FieldFamily B :=
    { net := fun x z => (hψG (x z)).1
      irred := fun x z => isIrreducible_of_mem (hψG (x z))
      measurable := fun z a b => (hAm a b).comp (hψm.comp (measurable_pi_apply z))
      shift := fun _ _ _ => rfl
      congr := fun x x' z h => by simp only [hBdef, h] }
  obtain ⟨h, hT, hp, hpT, hmm, hms, hml⟩ := exists_mass hd hB
  set κ₀ : ℝ := max ((√U)⁻¹ * κ) 0 / contactArea d n with hκ₀
  set m : Sample d S → Contact d n → ℝ := fun x p => (massData B h hT x).mass p with hm
  have hgood : ∀ᵐ x ∂V.law, (B x = fun z => A (x z)) ∧ (∀ z, 1 ≤ V.weight (x z)) ∧
      IsNetworkField U cR κ₀ (fun z => A (x z)) (fun z => V.weight (x z)) := by
    filter_upwards [hreg, hxG, hκ] with x h1 h2 h3
    refine ⟨funext fun z => ?_, fun z => (h1 z).1, hU, fun z => (h1 z).1, fun z => (h1 z).2,
      fun z a => ?_⟩
    · simp only [hBdef, hψ, ite_eq_left (h2 z)]
    · rw [hκ₀, div_mul_cancel₀ _ (contactArea_pos d n).ne']
      refine le_trans ?_ (le_max_left _ _)
      exact mul_le_mul_of_nonneg_left (h3 z a) (inv_nonneg.2 hsU.le)
  have hPL : ∀ x, (B x = fun z => A (x z)) → (∀ z, 1 ≤ V.weight (x z)) →
      IsNetworkField U cR κ₀ (fun z => A (x z)) (fun z => V.weight (x z)) → ∀ c' : ℝ, cR ≤ c' →
      (massData B h hT x).IsPlateMass c' (fun z => A (x z)) (fun z => V.weight (x z)) := by
    intro x hBx hH hF c' hc'
    have hM : ∀ z, cR * V.weight (x z) ^ cR ≤ c' * V.weight (x z) ^ c' := fun z =>
      mul_rpow_self_mono hcR0 hc' (hH z)
    have hBz : ∀ z, B x z = A (x z) := fun z => congrFun hBx z
    refine
      { plateMap := fun _ _ z' => ?_
        plate := fun _ z => hp x z
        plateT := fun _ z => hpT x z
        actual := fun _ => ⟨0, fun z' _ => hBz z'⟩
        base_nonneg := fun _ _ => le_rfl
        base_sum_le := fun z => ?_ }
    · refine IsPlateMap.mono ?_ (hM z')
      change IsPlateMap _ (B x z')
      rw [hBz]
      exact ⟨(hF.regular z').isNetwork, (hF.regular z').isIrreducible,
        (hF.regular z').bounds.voltage⟩
    · change ∑ _a : Terminal d n, (0 : ℝ) ≤ _
      rw [Finset.sum_const_zero]
      exact mul_nonneg (hcR0.trans hc') (Real.rpow_nonneg (zero_le_one.trans (hH z)) _)
  refine ⟨m, κ₀, ?_, ?_⟩
  · refine
      { isProbabilityMeasure := hV.isProbabilityMeasure
        stationary := hV.stationary
        rangeDependent := hV.rangeDependent
        measurable_map := hAm
        measurable_weight := hV.measurable_weight
        isNetworkField := ?_
        moment := hV.moment
        measurable_mass := hmm
        mass_shift := hms
        mass_local := hml
        isSpeedMass := ?_ }
    · filter_upwards [hgood] with x hx
      exact hx.2.2.mono_const hRC
    · filter_upwards [hgood] with x ⟨hBx, hH, hF⟩
      have h1 := (hPM n U κ₀ _ _ hF _ (hPL x hBx hH hF cR le_rfl)).1
      exact h1.mono_const (zero_le_one.trans hcm) hH hmC
  · filter_upwards [hgood] with x ⟨hBx, hH, hF⟩
    have hBz : ∀ z, B x z = A (x z) := fun z => congrFun hBx z
    refine ⟨massData B h hT x, ?_, rfl⟩
    refine
      { toIsPlateMass := hPL x hBx hH hF C hRC
        companion := fun _ _ z' => ?_
        base_le := fun z v => ?_ }
    · change IsCompanion U C (V.weight (x z')) (A (x z')) (B x z')
      rw [hBz]
      exact companion_mono (hCI n U _ hU (hH z') _ (hF.regular z')).1 (hF.regular z')
        (zero_le_one.trans hcc) (zero_le_one.trans hU) (hH z') hcC
    · change ∑ a : Terminal d n, (0 : ℝ) * v a ^ 2 ≤ C * V.weight (x z) ^ C *
        localNormSq U (A (x z)) v
      simp only [zero_mul, Finset.sum_const_zero]
      exact mul_nonneg (mul_nonneg (hcR0.trans hRC)
        (Real.rpow_nonneg (zero_le_one.trans (hH z)) _))
        (add_nonneg (mul_nonneg (zero_le_one.trans hU)
          ((hF.regular z).isNetwork.energy_nonneg v)) (areaNormSq_nonneg v))

/-- `LevelEnvironment.Stmt`. -/
theorem levelEnvironment : LevelEnvironment.Stmt := by
  intro d 𝔟 c hd hc
  obtain ⟨s, h⟩ := exists_environment d 𝔟 c hd hc
  exact ⟨s, fun n S _ _ V K _ _ hV F h1 h2 h3 h4 => h n S V K hV F.U F.net h1 h2 h3 h4⟩

end HDHC.CompactK1
