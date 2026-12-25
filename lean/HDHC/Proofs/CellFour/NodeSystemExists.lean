module

public import HDHC.Statements.CellFour.NodeSystemExists
public import HDHC.Statements.CellFour.NoNodeObstruction
public import HDHC.Statements.CellFour.NodeTestsBound
public import HDHC.Statements.CellFour.NodeTestsCombine
public import HDHC.Statements.Network.NetworkCompactness
public import HDHC.Statements.Network.NetworkSeparation
public import HDHC.Statements.Cell.RobinClass
public import HDHC.Defs.Network.Facts

/-!
# Networks with the conditions (4.5), from separation and compactness

One index of the linear system is a family of tests: one for the parent and one for each child. A
single condition (4.5a) or (4.5b) is the case in which the other tests are zero.
-/

@[expose] public section

namespace HDHC

noncomputable section

variable {d n b N : ℕ} {ι : Type} [Fintype ι]

/-- The test with no components. -/
def NodeTest.trivial (d n b N : ℕ) : NodeTest d n b N 0 0 where
  fc := 0
  fh := 0
  G := 0
  ℓ := 0
  δ := 0

namespace NodeTest

variable {mc mh : ℕ}

theorem isTestFunction_zero {κ : ℝ} (hκ : 0 ≤ κ) {m : ℕ} :
    IsTestFunction (d := d) κ (1 / 4) 0 (0 : Vec d → Volt m → Volt m) where
  isGradient := ⟨fun _ _ => 0, fun _ _ a => hasGradientAt_const a (0 : ℝ)⟩
  lipschitz x _ a a' := by simp
  spatial x _ y _ a := by
    have : 0 ≤ eucDist x y := Real.sqrt_nonneg _
    simp only [Pi.zero_apply, sub_self, norm_zero]
    positivity

theorem trivial_isAdmissible {κ : ℝ} (hκ : 0 ≤ κ) (k : ℕ) :
    (trivial d n b N).IsAdmissible κ k where
  mean := Subsingleton.elim _ _
  nonneg := le_rfl
  isTest := isTestFunction_zero hκ
  eq_zero _ _ := rfl
  isMultiplier α := α.elim0

theorem pairing_volt_zero {X : Type*} [Fintype X] (Λ : Matrix X X ℝ) (g f : X → Volt 0) :
    pairing Λ g f = 0 := by
  simp [pairing, Subsingleton.elim _ (0 : Volt 0)]

@[simp] theorem trivial_load (B : ℝ) (w : RefinedVertex d n b N → Volt 0) (T : RefinedMap d n b N) :
    (trivial d n b N).load B w T = 0 := by
  simp [load, pairing_volt_zero]

@[simp] theorem trivial_parentLoad (t : ℝ) (w : RefinedVertex d n b N → Volt 0)
    (T : RefinedMap d n b N) : (trivial d n b N).parentLoad t w T = 0 := by
  simp [parentLoad, energy, pairing_volt_zero]

@[simp] theorem trivial_defect (B : ℝ) : (trivial d n b N).defect B = 0 := by
  simp [defect, trivial, areaNormSq, onTerminals]

theorem trivial_parentBias (C₀ t : ℝ) (P : CellMap d n)
    (Mm : Matrix (InnerNode d b N) (Terminal d n) ℝ) (w : RefinedVertex d n b N → Volt 0) :
    parentBias C₀ t P Mm (trivial d n b N) w = 0 := by
  simp [parentBias, nodeEnergy, nodeDeviation, energy, pairing_volt_zero,
    Subsingleton.elim _ (0 : Volt 0)]

theorem load_add (D : NodeTest d n b N mc mh) (B : ℝ) (w : RefinedVertex d n b N → Volt mc)
    (S T : RefinedMap d n b N) : D.load B w (S + T) = D.load B w S + D.load B w T := by
  simp only [load, pairing, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem load_smul (D : NodeTest d n b N mc mh) (B : ℝ) (w : RefinedVertex d n b N → Volt mc)
    (s : ℝ) (T : RefinedMap d n b N) : D.load B w (s • T) = s * D.load B w T := by
  simp only [load, pairing, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_add, mul_assoc]

theorem parentLoad_add (D : NodeTest d n b N mc mh) (t : ℝ) (w : RefinedVertex d n b N → Volt mc)
    (S T : RefinedMap d n b N) :
    D.parentLoad t w (S + T) = D.parentLoad t w S + D.parentLoad t w T := by
  simp only [parentLoad, energy, pairing, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem parentLoad_smul (D : NodeTest d n b N mc mh) (t : ℝ)
    (w : RefinedVertex d n b N → Volt mc) (s : ℝ) (T : RefinedMap d n b N) :
    D.parentLoad t w (s • T) = s * D.parentLoad t w T := by
  have h : ∀ g f : RefinedVertex d n b N → Volt mc, pairing (s • T) g f = s * pairing T g f :=
    fun g f => pairing_smul s T g f
  simp only [parentLoad, energy, h]
  ring

@[simp] theorem load_zero (D : NodeTest d n b N mc mh) (B : ℝ)
    (w : RefinedVertex d n b N → Volt mc) : D.load B w 0 = 0 := by
  simpa using D.load_smul B w 0 0

@[simp] theorem parentLoad_zero (D : NodeTest d n b N mc mh) (t : ℝ)
    (w : RefinedVertex d n b N → Volt mc) : D.parentLoad t w 0 = 0 := by
  simpa using D.parentLoad_smul t w 0 0

end NodeTest

namespace NodeObstruction

/-- The admissible families of tests. -/
structure IsFamily (B l : ℝ) (li : ι → ℝ) (O : NodeObstruction d n b N ι) : Prop where
  parent : O.D.IsAdmissible (B * l)⁻¹ N
  parent_mean : areaMean (onTerminals O.zh) = 0
  child : ∀ i, (O.Di i).IsAdmissible (B * li i)⁻¹ (nodeDepth (li i))
  child_mean : ∀ i, areaMean (onTerminals (O.yi i)) = 0

/-- The sum of the parts of (4.5a), (4.5b) with the unknown networks. -/
def form (B l : ℝ) (li : ι → ℝ) (O : NodeObstruction d n b N ι)
    (T : Option ι → RefinedMap d n b N) : ℝ :=
  O.D.load B O.zh (T none) + ∑ i, ((O.Di i).load B (O.yi i) (T (some i)) +
    (O.Di i).parentLoad (li i / l) (O.yi i) (T none))

/-- `form` as a linear map. -/
def formLin (B l : ℝ) (li : ι → ℝ) (O : NodeObstruction d n b N ι) :
    (Option ι → RefinedMap d n b N) →ₗ[ℝ] ℝ where
  toFun := O.form B l li
  map_add' S T := by
    simp only [form, Pi.add_apply, NodeTest.load_add, NodeTest.parentLoad_add,
      Finset.sum_add_distrib]
    ring
  map_smul' s T := by
    simp only [form, Pi.smul_apply, NodeTest.load_smul, NodeTest.parentLoad_smul,
      Finset.sum_add_distrib, ← Finset.mul_sum, smul_eq_mul, RingHom.id_apply]
    ring

/-- The sum of the constant parts of (4.5a), (4.5b). -/
def const (C₀ B ρ l : ℝ) (P : CellMap d n) (Mm : Matrix (InnerNode d b N) (Terminal d n) ℝ)
    (O : NodeObstruction d n b N ι) : ℝ :=
  parentBias C₀ (l / ρ) P Mm O.D O.zh + (O.D.defect B + ∑ i, (O.Di i).defect B)

/-- A test together with a voltage. -/
abbrev Pack (d n b N : ℕ) : Type :=
  Σ (mc mh : ℕ), NodeTest d n b N mc mh × (RefinedVertex d n b N → Volt mc)

/-- The family with zero data. -/
def zeroPack (d n b N : ℕ) : Pack d n b N := ⟨0, 0, NodeTest.trivial d n b N, 0⟩

/-- A family from its members. -/
def ofPack (p : Pack d n b N) (q : ι → Pack d n b N) : NodeObstruction d n b N ι where
  mc := p.1
  mh := p.2.1
  D := p.2.2.1
  zh := p.2.2.2
  mci i := (q i).1
  mhi i := (q i).2.1
  Di i := (q i).2.2.1
  yi i := (q i).2.2.2

/-- The family with the one condition (4.5a). -/
def ofParent (ι : Type) (p : Pack d n b N) : NodeObstruction d n b N ι :=
  ofPack p fun _ => zeroPack d n b N

open Classical in
/-- The family with the one condition (4.5b) at the child `i`. -/
def ofChild (i : ι) (p : Pack d n b N) : NodeObstruction d n b N ι :=
  ofPack (zeroPack d n b N) (Function.update (fun _ => zeroPack d n b N) i p)

/-- Admissibility of one member. -/
def Pack.IsAdm (κ : ℝ) (k : ℕ) (p : Pack d n b N) : Prop :=
  p.2.2.1.IsAdmissible κ k ∧ areaMean (onTerminals p.2.2.2) = 0

theorem zeroPack_isAdm {κ : ℝ} (hκ : 0 ≤ κ) (k : ℕ) : (zeroPack d n b N).IsAdm κ k :=
  ⟨NodeTest.trivial_isAdmissible hκ k, Subsingleton.elim (α := Volt 0) _ _⟩

variable {C₀ B ρ l : ℝ} {li : ι → ℝ}

omit [Fintype ι] in
theorem isFamily_ofParent (hl : ∀ i, 0 ≤ (B * li i)⁻¹) {p : Pack d n b N}
    (hp : p.IsAdm (B * l)⁻¹ N) : (ofParent ι p).IsFamily B l li :=
  ⟨hp.1, hp.2, fun i => (zeroPack_isAdm (hl i) _).1, fun i => (zeroPack_isAdm (hl i) 0).2⟩

omit [Fintype ι] in
theorem isFamily_ofChild (hl0 : 0 ≤ (B * l)⁻¹) (hl : ∀ i, 0 ≤ (B * li i)⁻¹) (i : ι)
    {p : Pack d n b N} (hp : p.IsAdm (B * li i)⁻¹ (nodeDepth (li i))) :
    (ofChild i p).IsFamily B l li := by
  classical
  have h : ∀ j, (Function.update (fun _ => zeroPack d n b N) i p j).IsAdm (B * li j)⁻¹
      (nodeDepth (li j)) := by
    intro j
    by_cases hj : j = i
    · subst hj; simpa using hp
    · simpa [Function.update_of_ne hj] using zeroPack_isAdm (hl j) _
  exact ⟨(zeroPack_isAdm hl0 _).1, (zeroPack_isAdm hl0 0).2, fun j => (h j).1, fun j => (h j).2⟩

theorem form_ofParent (p : Pack d n b N) (T : Option ι → RefinedMap d n b N) :
    (ofParent ι p).form B l li T = p.2.2.1.load B p.2.2.2 (T none) := by
  simp [form, ofParent, ofPack, zeroPack]

theorem const_ofParent (P : CellMap d n) (Mm : Matrix (InnerNode d b N) (Terminal d n) ℝ)
    (p : Pack d n b N) : (ofParent ι p).const C₀ B ρ l P Mm =
      parentBias C₀ (l / ρ) P Mm p.2.2.1 p.2.2.2 + p.2.2.1.defect B := by
  simp [const, ofParent, ofPack, zeroPack]

theorem form_ofChild (i : ι) (p : Pack d n b N) (T : Option ι → RefinedMap d n b N) :
    (ofChild i p).form B l li T = p.2.2.1.load B p.2.2.2 (T (some i)) +
      p.2.2.1.parentLoad (li i / l) p.2.2.2 (T none) := by
  classical
  simp only [form, ofChild, ofPack]
  rw [Finset.sum_eq_single i]
  · have h := congrArg (fun q : Pack d n b N => q.2.2.1.load B q.2.2.2 (T (some i)) +
      q.2.2.1.parentLoad (li i / l) q.2.2.2 (T none))
      (Function.update_self i p fun _ => zeroPack d n b N)
    simpa [zeroPack] using h
  · intro j _ hj
    rw [Function.update_of_ne hj]
    simp [zeroPack]
  · simp

theorem const_ofChild (P : CellMap d n) (Mm : Matrix (InnerNode d b N) (Terminal d n) ℝ) (i : ι)
    (p : Pack d n b N) : (ofChild i p).const C₀ B ρ l P Mm = p.2.2.1.defect B := by
  classical
  simp only [const, ofChild, ofPack]
  rw [Finset.sum_eq_single i]
  · have h := congrArg (fun q : Pack d n b N => q.2.2.1.defect B)
      (Function.update_self i p fun _ => zeroPack d n b N)
    simpa [zeroPack, NodeTest.trivial_parentBias] using h
  · intro j _ hj
    rw [Function.update_of_ne hj]
    simp [zeroPack]
  · simp

end NodeObstruction

open NodeObstruction in
/-- The existence of the networks of Step 2, from separation, compactness and the lemmas on the
conditions. -/
theorem NodeSystemExists_of (hsep : NetworkSeparation.Stmt) (hcomp : NetworkCompactness.Stmt)
    (hbound : NodeTestsBound.Stmt) (hcombine : NodeTestsCombine.Stmt)
    (hno : NoNodeObstruction.Stmt) : NodeSystemExists.Stmt := by
  classical
  intro d hd γ hγ hγ1 a₀ b hab
  obtain ⟨C₀, c, hC₀, hc, hno⟩ := hno d hd γ hγ hγ1 a₀ b hab
  refine ⟨C₀, c, hC₀, hc, ?_⟩
  intro ρ H l B hH hl hlρ hB a ha n hn Λ hΛ Mm hMm ι _ li hli
  have hB0 : 0 ≤ B := le_trans (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)) hB
  have hκ : 0 ≤ (B * l)⁻¹ := inv_nonneg.2 (mul_nonneg hB0 (by linarith))
  have hκi : ∀ i, 0 ≤ (B * li i)⁻¹ := fun i =>
    inv_nonneg.2 (mul_nonneg hB0 (by linarith [(hli i).1]))
  have hno := hno ρ H l B hH hl hlρ hB a ha n hn Λ hΛ Mm hMm ι li hli
  obtain ⟨D, w, M, hD, hw, hdiag⟩ := hbound d n b (nodeDepth l) (by omega) ι C₀ B (l / ρ)
    (fun i => li i / l) hB0 (div_nonneg (by linarith) (by linarith))
    (fun i => div_nonneg (by linarith [(hli i).1]) (by linarith)) (ρ • Λ) Mm
  let J := {O : NodeObstruction d n b (nodeDepth l) ι // O.IsFamily B l li}
  let pk : RefinedVertex d n b (nodeDepth l) → Pack d n b (nodeDepth l) := fun q => ⟨1, 0, D q, w q⟩
  have hpk : ∀ q {κ : ℝ} (k : ℕ), 0 ≤ κ → (pk q).IsAdm κ k := fun q κ k h => ⟨hD q κ k h, hw q⟩
  let j₁ : RefinedVertex d n b (nodeDepth l) → J := fun q =>
    ⟨ofParent ι (pk q), isFamily_ofParent hκi (hpk q _ hκ)⟩
  let j₂ : ι × RefinedVertex d n b (nodeDepth l) → J := fun q =>
    ⟨ofChild q.1 (pk q.2), isFamily_ofChild hκ hκi q.1 (hpk q.2 _ (hκi q.1))⟩
  refine Exists.elim (hcomp (Option ι) (fun _ => RefinedVertex d n b (nodeDepth l)) J
    (fun O => O.1.formLin B l li) (fun O => O.1.const C₀ B ρ l (ρ • Λ) Mm)
    (Finset.univ.image j₁ ∪ Finset.univ.image j₂) M ?_ ?_) ?_
  · intro T hT h
    obtain ⟨h1, h2⟩ := hdiag (T none) (fun i => T (some i)) (hT none) (fun i => hT (some i))
      (fun q => by
        have h1 := h (j₁ q)
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ q)))
        change 0 ≤ (ofParent ι (pk q)).form B l li T +
          (ofParent ι (pk q)).const C₀ B ρ l (ρ • Λ) Mm at h1
        rwa [form_ofParent, const_ofParent] at h1)
      (fun i q => by
        have h1 := h (j₂ (i, q))
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, q))))
        change 0 ≤ (ofChild i (pk q)).form B l li T +
          (ofChild i (pk q)).const C₀ B ρ l (ρ • Λ) Mm at h1
        rwa [form_ofChild, const_ofChild] at h1)
    rintro (_ | i) x
    exacts [h1 x, h2 i x]
  · intro S
    rcases hsep (Option ι) (fun _ => RefinedVertex d n b (nodeDepth l)) S
      (fun O => O.1.1.formLin B l li)
      (fun O => O.1.1.const C₀ B ρ l (ρ • Λ) Mm) with ⟨T, hT, h⟩ | ⟨s, hs, hneg, h⟩
    · exact ⟨T, hT, fun i hi => h ⟨i, hi⟩⟩
    · exfalso
      obtain ⟨mc, mh, E, v, hE, hv, hE1, hE2, -, hE4⟩ :=
        hcombine d n b (nodeDepth l) (nodeDepth l) _ B hκ S _ _ (fun O => O.1.1.D)
        (fun O => O.1.1.zh) s (fun O => O.1.2.parent)
        (fun O => O.1.2.parent_mean) hs
      have hci := fun i => hcombine d n b (nodeDepth l) (nodeDepth (li i)) _ B (hκi i) S _ _
        (fun O => O.1.1.Di i) (fun O => O.1.1.yi i) s (fun O => O.1.2.child i)
        (fun O => O.1.2.child_mean i) hs
      choose mci mhi Ei vi hEi hvi hEi1 hEi2 hEi3 _ using hci
      have key := hno ⟨mc, mh, E, v, mci, mhi, Ei, vi⟩ ⟨hE, hv, hEi, hvi, fun σ => ?_,
        fun i σ => ?_⟩
      · refine absurd key (not_le.2 (lt_of_eq_of_lt ?_ hneg))
        simp only [hE1, hE4, hEi1, const, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        rw [Finset.sum_comm (s := Finset.univ (α := ι))]
      · refine le_of_eq_of_le ?_ (h none σ)
        simp only [hE2, hEi3, formLin, form, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same,
          mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        rw [Finset.sum_comm (s := Finset.univ (α := ι))]
        simp
      · refine le_of_eq_of_le ?_ (h (some i) σ)
        simp only [hEi2, formLin, form, LinearMap.coe_mk, AddHom.coe_mk]
        refine Finset.sum_congr rfl fun O _ => ?_
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          simp [hj]
        · simp
  · rintro T ⟨hT, h⟩
    refine ⟨T none, fun i => T (some i), hT none, fun i => hT (some i), ?_, ?_⟩
    · intro mc mh D zh hD hz
      have h1 := h ⟨ofParent ι ⟨mc, mh, D, zh⟩, isFamily_ofParent hκi ⟨hD, hz⟩⟩
      change 0 ≤ (ofParent ι ⟨mc, mh, D, zh⟩).form B l li T +
        (ofParent ι ⟨mc, mh, D, zh⟩).const C₀ B ρ l (ρ • Λ) Mm at h1
      rwa [form_ofParent, const_ofParent] at h1
    · intro i mc mh D y hD hy
      have h1 := h ⟨ofChild i ⟨mc, mh, D, y⟩, isFamily_ofChild hκ hκi i ⟨hD, hy⟩⟩
      change 0 ≤ (ofChild i ⟨mc, mh, D, y⟩).form B l li T +
        (ofChild i ⟨mc, mh, D, y⟩).const C₀ B ρ l (ρ • Λ) Mm at h1
      rwa [form_ofChild, const_ofChild] at h1

end

end HDHC
