module

public import HDHC.Statements.CellFour.SystemClass
public import HDHC.Proofs.CellFour.Elimination

/-!
# Proof of `SystemClass.Stmt`

At `zh = 0` (for a child at `y = 0`) and without the h-part, (4.5a) and (4.5b) are one inequality
on the network with nodes. At the extension of a terminal voltage it is an inequality for the
eliminated map, and this inequality gives the class.
-/

@[expose] public section

open Matrix

namespace HDHC

namespace CellA.SystemClass

/-- What is used of the elimination. -/
theorem of_elimination (hE : Elimination.Stmt) {X Y : Type} [Fintype X] [Fintype Y]
    {T : Matrix (X ⊕ Y) (X ⊕ Y) ℝ} (hT : IsNetwork T) {Λ : Matrix X X ℝ}
    (hΛ : IsElimination T Λ) :
    IsNetwork Λ ∧ ∀ (m : ℕ) (f : X → Volt m), (∃ fh, IsNodeExtension T f fh) ∧
      ∀ fh, IsNodeExtension T f fh → energy T fh = energy Λ f ∧
        ∀ g : X ⊕ Y → Volt m, pairing T g fh = pairing Λ (fun x => g (Sum.inl x)) f := by
  have h := ((hE X Y).1 T hT).2.2 Λ hΛ
  exact ⟨h.1, h.2.2⟩

section Shift

variable {X V : Type*} [Fintype X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Λ : Matrix X X ℝ}

theorem pairing_add_left (Λ : Matrix X X ℝ) (g g' f : X → V) :
    pairing Λ (fun x => g x + g' x) f = pairing Λ g f + pairing Λ g' f := by
  simp only [pairing, inner_add_left, mul_add, Finset.sum_add_distrib]

/-- A network does not see a constant in the second voltage. -/
theorem pairing_sub_const_right (hΛ : IsNetwork Λ) (g f : X → V) (c : V) :
    pairing Λ g (fun x => f x - c) = pairing Λ g f := by
  simp only [pairing, inner_sub_right, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    hΛ.row_sum, zero_mul, sub_zero]

/-- Nor in the first one. -/
theorem pairing_sub_const_left (hΛ : IsNetwork Λ) (g f : X → V) (c : V) :
    pairing Λ (fun x => g x - c) f = pairing Λ g f := by
  rw [← pairing_transpose Λ, pairing_sub_const_right hΛ.transpose, pairing_transpose]

theorem energy_sub_const (hΛ : IsNetwork Λ) (f : X → V) (c : V) :
    energy Λ (fun x => f x - c) = energy Λ f := by
  rw [energy, pairing_sub_const_left hΛ, pairing_sub_const_right hΛ, energy]

theorem pairing_smul_vector {e : V} (he : ‖e‖ = 1) (Λ : Matrix X X ℝ) (g f : X → ℝ) :
    pairing Λ (fun x => g x • e) (fun x => f x • e) = pairing Λ g f := by
  simp only [pairing, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    he, one_pow, mul_one, RCLike.inner_apply, conj_trivial]

end Shift

theorem areaMean_smul_vector {d n m : ℕ} (f : Terminal d n → ℝ) (e : Volt m) :
    areaMean (fun x => f x • e) = areaMean f • e := by
  simp only [areaMean, smul_eq_mul, Finset.mul_sum, Finset.sum_smul, Finset.smul_sum, smul_smul]

theorem areaMean_centred {d n m : ℕ} (hd : 1 ≤ d) (z : Terminal d n → Volt m) :
    areaMean (fun x => z x - areaMean z) = 0 := by
  rw [areaMean_sub, areaMean_const hd, sub_self]

theorem isTestFunction_zero {d m : ℕ} {κ L : ℝ} (hκ : 0 ≤ κ) (hL : 0 ≤ L) :
    IsTestFunction (d := d) κ L 0 (fun _ (_ : Volt m) => 0) := by
  refine ⟨⟨fun _ _ => 0, fun _ _ a => hasGradientAt_const a 0⟩, fun _ _ a b => ?_,
    fun x _ y _ a => ?_⟩
  · rw [sub_self, norm_zero]
    positivity
  · rw [sub_self, norm_zero, zero_add]
    exact mul_nonneg (mul_nonneg hκ (eucDist_nonneg x y)) (norm_nonneg a)

/-- The shifted and scaled test function `s/4 · G(x, a + c)`. -/
theorem isTestFunction_shift {d m : ℕ} {κ δ s : ℝ} (hκ : 0 ≤ κ) (hs : |s| = 1)
    {G : Vec d → Volt m → Volt m} (hG : IsTestFunction κ 1 δ G) (c : Volt m) :
    IsTestFunction κ (1 / 4) ((δ + ‖c‖) / 4) (fun x a => (s / 4) • G x (a + c)) := by
  have hs4 : ‖s / 4‖ = 1 / 4 := by
    rw [Real.norm_eq_abs, abs_div, hs, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  obtain ⟨Φ, hΦ⟩ := hG.isGradient
  refine ⟨⟨fun x a => (s / 4) * Φ x (a + c), fun x hx a => ?_⟩, fun x hx a b => ?_,
    fun x hx y hy a => ?_⟩
  · have h1 := (hΦ x hx (a + c)).hasFDerivAt.comp a ((hasFDerivAt_id a).add_const c)
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact h1.const_mul (s / 4)
  · rw [← smul_sub, norm_smul, hs4]
    have h1 := hG.lipschitz x hx (a + c) (b + c)
    rw [add_sub_add_right_eq_sub, one_mul] at h1
    exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  · rw [← smul_sub, norm_smul, hs4]
    have h1 := hG.spatial x hx y hy (a + c)
    have h2 := mul_nonneg hκ (eucDist_nonneg x y)
    have h3 : δ + ‖a + c‖ ≤ 4 * ((δ + ‖c‖) / 4 + ‖a‖) := by
      linarith [norm_add_le a c, norm_nonneg a]
    have h4 := h1.trans (mul_le_mul_of_nonneg_left h3 h2)
    linarith

/-- A network with nodes whose tests give nonnegative values has an elimination in the class. -/
theorem of_tests (hE : Elimination.Stmt) {d n b N : ℕ} (hd : 1 ≤ d) {B l : ℝ} (hB : 0 < B)
    (hl : 0 < l) {T : RefinedMap d n b N} (hT : IsNetwork T) {P : CellMap d n}
    (hP : IsElimination T P)
    (h : ∀ (m : ℕ) (f : RefinedVertex d n b N → Volt m) (δ : ℝ) (G : Vec d → Volt m → Volt m),
      areaMean (onTerminals f) = 0 → 0 ≤ δ → IsTestFunction (B * l)⁻¹ (1 / 4) δ G →
        0 ≤ pairing T (fun q => f q + G q.point (f q)) f + δ ^ 2 -
          B⁻¹ * areaNormSq (onTerminals f)) : IsTestRegular l B P := by
  obtain ⟨hN, hext⟩ := of_elimination hE hT hP
  have hκ : (0 : ℝ) ≤ (B * l)⁻¹ := inv_nonneg.2 (mul_pos hB hl).le
  have key : ∀ (m : ℕ) (v : Terminal d n → Volt m) (δ : ℝ) (G : Vec d → Volt m → Volt m),
      areaMean v = 0 → 0 ≤ δ → IsTestFunction (B * l)⁻¹ (1 / 4) δ G →
        B⁻¹ * areaNormSq v ≤ energy P v + pairing P (fun x => G x.point (v x)) v + δ ^ 2 := by
    intro m v δ G hv hδ hG
    obtain ⟨⟨fh, hfh⟩, hpair⟩ := hext m v
    have ht : onTerminals fh = v := funext hfh.eq_terminal
    have h1 := h m fh δ G (ht.symm ▸ hv) hδ hG
    rw [(hpair fh hfh).2, ht, pairing_add_left,
      show (fun x => fh (Sum.inl x)) = v from ht] at h1
    have h2 : (fun x => G (RefinedVertex.point (Sum.inl x : RefinedVertex d n b N))
        (fh (Sum.inl x))) = fun x => G x.point (v x) :=
      funext fun x => by
        rw [hfh.eq_terminal]
        rfl
    rw [h2] at h1
    rw [energy]
    linarith
  refine ⟨hN, fun z => ?_, fun m z δ G hδ hG => ?_⟩
  · set c := areaMean z with hc
    set e : Volt 1 := EuclideanSpace.single 0 1 with he
    have he1 : ‖e‖ = 1 := by rw [he, PiLp.norm_single, norm_one]
    have hv : areaMean (fun x => (z x - c) • e) = 0 := by
      rw [areaMean_smul_vector (fun x => z x - c), areaMean_sub, areaMean_const hd, hc, sub_self,
        zero_smul]
    have h1 := key 1 _ 0 (fun _ _ => 0) hv le_rfl (isTestFunction_zero hκ (by norm_num))
    have h2 : pairing P (fun _ => (0 : Volt 1)) (fun x => (z x - c) • e) = 0 := by
      simp [pairing]
    have h3 : areaNormSq (fun x => (z x - c) • e) = areaNormSq (fun x => z x - c) := by
      simp only [areaNormSq, norm_smul, he1, mul_one]
    rw [h2, h3, energy, pairing_smul_vector he1, ← energy, energy_sub_const hN, add_zero,
      zero_pow two_ne_zero, add_zero, inv_mul_le_iff₀ hB] at h1
    exact h1
  · set c := areaMean z with hc
    set v : Terminal d n → Volt m := fun x => z x - c with hv
    have hv0 : areaMean v = 0 := areaMean_centred hd z
    have hs : ∀ s : ℝ, |s| = 1 → 0 ≤ energy P z +
        s / 4 * pairing P (fun x => G x.point (z x)) z + ((δ + ‖c‖) / 4) ^ 2 := by
      intro s hs
      have h1 := key m v ((δ + ‖c‖) / 4) _ hv0 (by positivity)
        (isTestFunction_shift hκ hs hG c)
      have h2 : pairing P (fun x => (s / 4) • G x.point (v x + c)) v =
          s / 4 * pairing P (fun x => G x.point (z x)) z := by
        simp only [hv, sub_add_cancel]
        rw [pairing_sub_const_right hN]
        simp only [pairing, real_inner_smul_left, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      rw [h2, show energy P v = energy P z from energy_sub_const hN z c] at h1
      exact (mul_nonneg (inv_nonneg.2 hB.le) (areaNormSq_nonneg v)).trans h1
    have h1 := hs 1 abs_one
    have h2 := hs (-1) (by rw [abs_neg, abs_one])
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (δ - ‖c‖), sq_nonneg δ, sq_nonneg ‖c‖]

end CellA.SystemClass

open CellA.SystemClass in
theorem SystemClass.proof_of (hE : Elimination.Stmt) : SystemClass.Stmt := by
  intro d n b N hd ι C₀ B ρ l li _ hB hl _ hli P Mm T Tc _ hT hTc hsys
  have hB0 : 0 < B := by linarith
  have adm : ∀ (κ : ℝ) (k m : ℕ) (f : RefinedVertex d n b N → Volt m) (δ : ℝ)
      (G : Vec d → Volt m → Volt m), areaMean (onTerminals f) = 0 → 0 ≤ δ →
        IsTestFunction κ (1 / 4) δ G →
          (⟨f, fun _ => (0 : Volt 0), G, fun α => α.elim0, δ⟩ :
            NodeTest d n b N m 0).IsAdmissible κ k :=
    fun κ k m f δ G hf hδ hG => ⟨hf, hδ, hG, fun _ _ => rfl, fun α => α.elim0⟩
  have load : ∀ (m : ℕ) (f : RefinedVertex d n b N → Volt m) (δ : ℝ)
      (G : Vec d → Volt m → Volt m) (S : RefinedMap d n b N),
      (⟨f, fun _ => (0 : Volt 0), G, fun α => α.elim0, δ⟩ : NodeTest d n b N m 0).load B 0 S =
        pairing S (fun q => f q + G q.point (f q)) f := by
    intro m f δ G S
    simp [NodeTest.load, pairing]
  refine ⟨fun Λ hΛ => ?_, fun i Λ hΛ => ?_⟩
  · refine of_tests hE hd hB0 (by linarith) hT hΛ fun m f δ G hf hδ hG => ?_
    have h1 := hsys.parent m 0 _ 0 (adm _ N m f δ G hf hδ hG)
      (by simp [onTerminals, areaMean])
    have h2 : parentBias C₀ (l / ρ) P Mm
        (⟨f, fun _ => (0 : Volt 0), G, fun α => α.elim0, δ⟩ : NodeTest d n b N m 0) 0 = 0 := by
      simp [parentBias, nodeEnergy, nodeDeviation, nodeMean, onTerminals, energy, pairing]
    rw [load, h2, zero_add, NodeTest.defect] at h1
    linarith
  · have hli0 : 0 < li i := by linarith [(hli i).1]
    refine of_tests hE hd hB0 hli0 (hTc i) hΛ fun m f δ G hf hδ hG => ?_
    have h1 := hsys.child i m 0 _ 0 (adm _ _ m f δ G hf hδ hG)
      (by simp [onTerminals, areaMean])
    have h2 : (⟨f, fun _ => (0 : Volt 0), G, fun α => α.elim0, δ⟩ :
        NodeTest d n b N m 0).parentLoad (li i / l) 0 T = 0 := by
      simp [NodeTest.parentLoad, energy, pairing]
    rw [load, h2, add_zero, NodeTest.defect] at h1
    linarith

theorem SystemClass.proof : SystemClass.Stmt := SystemClass.proof_of Elimination.proof

end HDHC
