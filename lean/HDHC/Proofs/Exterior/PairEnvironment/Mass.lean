module

public import HDHC.Defs.Exterior.NodalClass
public import HDHC.Proofs.Compact.ChainExistence.Plates

/-!
# The mass with all assignments, as a measurable local function of the array

Helper of the target `PairEnvironment.Stmt` (setup of Part C).

The field of an assignment depends on the center of the plate. The plate at the center `z` of the
sample `x` is the translate of the plate at the center `0` of the shifted sample. So only the plates
at the center `0` have to be constructed, and the covariance under shifts holds by the formula.
-/

public section

open Matrix MeasureTheory
open scoped ENNReal NNReal

namespace HDHC.X9

open HDHC.W3 HDHC.WalkW7 HDHC.CompactK1

variable {d n : ℕ} {S : Type} [MeasurableSpace S]

/-- The data of the two fields of cell maps: irreducible networks that depend measurably on the data
of one cell. -/
structure CellPair (A D : S → CellMap d n) : Prop where
  netA : ∀ y, IsNetwork (A y)
  irredA : ∀ y, IsIrreducible (A y)
  measA : ∀ a b, Measurable fun y => A y a b
  netD : ∀ y, IsNetwork (D y)
  irredD : ∀ y, IsIrreducible (D y)
  measD : ∀ a b, Measurable fun y => D y a b

/-- The field of the assignment `α` for the plate with center `z` in the sample `x`. -/
@[expose] def pairField (A D : S → CellMap d n) (α : PlateAssignment d) (z : Fin d → ℤ)
    (x : Sample d S) :
    (Fin d → ℤ) → CellMap d n :=
  assignedMap (fun c => A (x c)) (fun c => D (x c)) α z

variable {A D : S → CellMap d n}

omit [MeasurableSpace S] in
/-- A property of the two maps of a cell holds for the map of every assignment. -/
theorem pairField_cases (P : CellMap d n → Prop) (α : PlateAssignment d) (z : Fin d → ℤ)
    (x : Sample d S) (c : Fin d → ℤ) (hA : P (A (x c))) (hD : P (D (x c))) :
    P (pairField A D α z x c) := by
  unfold pairField assignedMap
  split_ifs <;> assumption

omit [MeasurableSpace S] in
theorem pairField_congr (α : PlateAssignment d) (z : Fin d → ℤ) {x x' : Sample d S}
    {c : Fin d → ℤ} (h : x c = x' c) : pairField A D α z x c = pairField A D α z x' c := by
  simp only [pairField, assignedMap, h]

omit [MeasurableSpace S] in
theorem pairField_shift (α : PlateAssignment d) (a z : Fin d → ℤ) (x : Sample d S)
    (c : Fin d → ℤ) :
    pairField A D α z (shiftSample a x) c = pairField A D α (z + a) x (c + a) := by
  simp only [pairField, assignedMap, shiftSample, add_sub_add_right_eq_sub]

theorem measurable_pairField (h : CellPair A D) (α : PlateAssignment d) (z c : Fin d → ℤ)
    (a b : Terminal d n) : Measurable fun x => pairField A D α z x c a b := by
  have hA : Measurable fun x : Sample d S => A (x c) a b :=
    (h.measA a b).comp (measurable_pi_apply c)
  have hD : Measurable fun x : Sample d S => D (x c) a b :=
    (h.measD a b).comp (measurable_pi_apply c)
  unfold pairField assignedMap
  split_ifs <;> assumption

theorem isNetwork_pairField (h : CellPair A D) (α : PlateAssignment d) (z : Fin d → ℤ)
    (x : Sample d S) (c : Fin d → ℤ) : IsNetwork (pairField A D α z x c) :=
  pairField_cases IsNetwork α z x c (h.netA _) (h.netD _)

theorem isIrreducible_pairField (h : CellPair A D) (α : PlateAssignment d) (z : Fin d → ℤ)
    (x : Sample d S) (c : Fin d → ℤ) : IsIrreducible (pairField A D α z x c) :=
  pairField_cases IsIrreducible α z x c (h.irredA _) (h.irredD _)

/-! ## The plates at the center `0` -/

/-- The plate at the center `0` of a field that depends on the data of each cell only: it exists, is
measurable and is local. -/
private theorem exists_plate_zero (hd : 1 ≤ d) {B : Sample d S → (Fin d → ℤ) → CellMap d n}
    (hnet : ∀ x c, IsNetwork (B x c)) (hirr : ∀ x c, IsIrreducible (B x c))
    (hmeas : ∀ c a b, Measurable fun x => B x c a b)
    (hcongr : ∀ x x' c, x c = x' c → B x c = B x' c) :
    ∃ h : Sample d S → Contact d n → ℝ, (∀ p, Measurable fun x => h x p) ∧
      (∀ x, IsPlate (globalNet (B x)) 0 (h x)) ∧
      ∀ x x', (∀ c ∈ latticeBox (100 * d + 1) (0 : Fin d → ℤ), x c = x' c) → h x = h x' := by
  have := infinite_contact (n := n) hd
  have h10 : (10 : ℝ) * d < 100 * d := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    linarith only [this]
  have hrate : ∀ (c : Fin d → ℤ) (p q : Contact d n),
      Measurable fun x => (globalNet (B x)).rate c p q := by
    intro c p q
    refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => ?_
    split_ifs
    · exact measurable_real_toNNReal.comp (hmeas c a b).neg
    · exact measurable_const
  set E : Set (Contact d n) := {p | ‖p.point - intVec (0 : Fin d → ℤ)‖ ≤ 10 * d} with hE
  set E₀ : Set (Contact d n) := {p | ‖p.point - intVec (0 : Fin d → ℤ)‖ < 100 * d} with hE₀
  have hfin : E₀.Finite :=
    (finite_contacts_dist 0 (100 * d)).subset fun x (hx : _ < _) => hx.le
  obtain ⟨g, hgm, hg⟩ := EquilibriumFunction.proof (Fin d → ℤ) (Contact d n) (Sample d S)
    (fun x => globalNet (B x)) (fun x => isRegular_globalNet (hnet x))
    (fun x => globalNet_const_of_energy hd (hnet x) (hirr x)) hrate E E₀
    (fun x (hx : _ ≤ _) => lt_of_le_of_lt hx h10) hfin
  have hp : ∀ x, IsPlate (globalNet (B x)) 0 (g x) := fun x => by
    obtain ⟨⟨h1, h0, hh⟩, -, -⟩ := hg x
    exact ⟨h1, fun p hp => h0 p (not_lt.2 hp), fun p hp hp' => hh p ⟨hp', not_le.2 hp⟩⟩
  have hu : ∀ x g', IsPlate (globalNet (B x)) 0 g' → g' = g x := fun x g' hg' =>
    (hg x).2.1 g' hg'.one (fun p hp => hg'.zero p (not_lt.1 hp))
      fun p hp => hg'.harmonic p (not_le.1 hp.2) hp.1
  refine ⟨g, hgm, hp, fun x x' hxx => ?_⟩
  refine (hu x (g x') ⟨(hp x').one, (hp x').zero, fun q hq hq' => ?_⟩).symm
  have hcell : ∀ (c : Fin d → ℤ) (b : Terminal d n), glue c b = q → B x c = B x' c := by
    intro c b hb
    refine hcongr x x' c (hxx c (latticeBox_mono (by omega) 0 (mem_box_of_near (a := b) ?_)))
    rwa [hb]
  have h1 : (globalNet (B x)).op (g x') q = (globalNet (B x')).op (g x') q := by
    rw [op_globalNet (hnet x), op_globalNet (hnet x'), glueSum_eq, glueSum_eq,
      hcell q.1 (posTerm q) (glue_posTerm q), hcell (nextCell q) (negTerm q) (glue_negTerm q)]
  rw [h1]
  exact (hp x').harmonic q hq hq'

/-- A translate of a plate at the center `0` is a plate at the center `z`. -/
private theorem isPlate_translate {B B' : (Fin d → ℤ) → CellMap d n} {z : Fin d → ℤ}
    (hB : ∀ c, B' c = B (c + z)) {g : Contact d n → ℝ} (hg : IsPlate (globalNet B') 0 g) :
    IsPlate (globalNet B) z fun p => g (shiftContact (-z) p) := by
  have h0 : intVec (0 : Fin d → ℤ) = 0 := by
    funext i
    simp [intVec]
  have hdist : ∀ q : Contact d n,
      (shiftContact (-z) q).point - intVec 0 = q.point - intVec z := by
    intro q
    rw [point_shiftContact, h0, sub_zero]
    funext i
    simp only [intVec, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Int.cast_neg]
    ring
  refine ⟨fun q hq => hg.one _ (by rwa [hdist]), fun q hq => hg.zero _ (by rwa [hdist]),
    fun q hq hq' => ?_⟩
  have hB' : ∀ c, B c = B' (c + -z) := fun c => by rw [hB, neg_add_cancel_right]
  rw [op_shift (-z) hB']
  exact hg.harmonic _ (by rwa [hdist]) (by rwa [hdist])

/-- The plates of the fields of all assignments, with the properties that the mass needs. -/
structure PairPlates (B : PlateAssignment d → (Fin d → ℤ) → Sample d S → (Fin d → ℤ) → CellMap d n)
    (h : PlateAssignment d → (Fin d → ℤ) → Sample d S → Contact d n → ℝ) : Prop where
  plate : ∀ α z x, IsPlate (globalNet (B α z x)) z (h α z x)
  measurable : ∀ α z p, Measurable fun x => h α z x p
  shift : ∀ α a z x p, h α z (shiftSample a x) p = h α (z + a) x (shiftContact a p)
  congr : ∀ α z x x', (∀ c ∈ latticeBox (100 * d + 1) z, x c = x' c) → h α z x = h α z x'

private theorem exists_pairPlates (hd : 1 ≤ d)
    {B : PlateAssignment d → (Fin d → ℤ) → Sample d S → (Fin d → ℤ) → CellMap d n}
    (hnet : ∀ α z x c, IsNetwork (B α z x c)) (hirr : ∀ α z x c, IsIrreducible (B α z x c))
    (hmeas : ∀ α z c a b, Measurable fun x => B α z x c a b)
    (hcongr : ∀ α z x x' c, x c = x' c → B α z x c = B α z x' c)
    (hshift : ∀ α a z x c, B α z (shiftSample a x) c = B α (z + a) x (c + a)) :
    ∃ h, PairPlates B h := by
  choose P hm hp hc using fun α =>
    exists_plate_zero hd (B := B α 0) (hnet α 0) (hirr α 0) (hmeas α 0) (hcongr α 0)
  have hsm : ∀ z : Fin d → ℤ, Measurable fun x : Sample d S => shiftSample z x := fun z =>
    Measurable.of_eval fun c => measurable_pi_apply (c + z)
  refine ⟨fun α z x p => P α (shiftSample z x) (shiftContact (-z) p), ?_⟩
  refine ⟨fun α z x => ?_, fun α z p => (hm α _).comp (hsm z), fun α a z x p => ?_,
    fun α z x x' hxx => ?_⟩
  · refine isPlate_translate (fun c => ?_) (hp α (shiftSample z x))
    rw [hshift, zero_add]
  · have h1 : shiftSample z (shiftSample a x) = shiftSample (z + a) x :=
      funext fun c => by simp only [shiftSample, add_assoc]
    have h2 : shiftContact (-(z + a)) (shiftContact a p) = shiftContact (-z) p :=
      Prod.ext (show p.1 + a + -(z + a) = p.1 + -z by abel) rfl
    simp only [h1, h2]
  · have h1 : P α (shiftSample z x) = P α (shiftSample z x') := by
      refine hc α _ _ fun c hcb => hxx (c + z) ?_
      rw [mem_latticeBox] at hcb ⊢
      intro i
      have := hcb i
      simp only [Pi.zero_apply, Pi.add_apply] at this ⊢
      omega
    simp only [h1]

/-! ## The mass -/

/-- The data of the mass: a list of assignments, no local term. For the mass of Proposition 9.1 the
list `σ` contains all of them. The list is a variable, so that its length is never computed. -/
@[expose] def pairData {N : ℕ} (σ : Fin N → PlateAssignment d) (A D : S → CellMap d n)
    (h hT : PlateAssignment d → (Fin d → ℤ) → Sample d S → Contact d n → ℝ) (x : Sample d S) :
    MassData d n N :=
  ⟨fun i z => pairField A D (σ i) z x, fun i z => h (σ i) z x, fun i z => hT (σ i) z x,
    fun _ _ => 0⟩

/-- The two terms of the assignment `α` and the center `z` at the contact `p`. -/
private noncomputable def pairTerm (A D : S → CellMap d n)
    (h hT : PlateAssignment d → (Fin d → ℤ) → Sample d S → Contact d n → ℝ)
    (α : PlateAssignment d) (z : Fin d → ℤ) (x : Sample d S) (p : Contact d n) : ℝ :=
  (globalNet (pairField A D α z x)).gamma (h α z x) p +
    (globalNet fun c => (pairField A D α z x c)ᵀ).gamma (hT α z x) p

omit [MeasurableSpace S] in
private theorem pairData_mass {N : ℕ} (σ : Fin N → PlateAssignment d)
    (h hT : PlateAssignment d → (Fin d → ℤ) → Sample d S → Contact d n → ℝ) (x : Sample d S)
    (p : Contact d n) :
    (pairData σ A D h hT x).mass p = contactArea d n +
      2 * ∑' z, ∑ i, pairTerm A D h hT (σ i) z x p := by
  have h0 : glueSum (pairData σ A D h hT x).base p = 0 := by
    rw [W3.glueSum_eq]
    simp [pairData]
  rw [MassData.mass, h0, add_zero]
  rfl

/-- The mass with all assignments: it has the plates of all fields and of their transposes, is
measurable, commutes with the shifts and is local. -/
theorem exists_pairMass {N : ℕ} (σ : Fin N → PlateAssignment d) (hd : 1 ≤ d)
    (hAD : CellPair A D) :
    ∃ h hT : PlateAssignment d → (Fin d → ℤ) → Sample d S → Contact d n → ℝ,
      (∀ α z x, IsPlate (globalNet (pairField A D α z x)) z (h α z x)) ∧
      (∀ α z x, IsPlate (globalNet fun c => (pairField A D α z x c)ᵀ) z (hT α z x)) ∧
      (∀ p, Measurable fun x => (pairData σ A D h hT x).mass p) ∧
      (∀ a x p, (pairData σ A D h hT (shiftSample a x)).mass p =
        (pairData σ A D h hT x).mass (shiftContact a p)) ∧
      ∀ x x' p, (∀ c ∈ latticeBox (210 * d) p.1, x c = x' c) →
        (pairData σ A D h hT x).mass p = (pairData σ A D h hT x').mass p := by
  obtain ⟨h, hh⟩ := exists_pairPlates hd (B := pairField A D)
    (isNetwork_pairField hAD) (isIrreducible_pairField hAD) (measurable_pairField hAD)
    (fun α z _ _ _ hc => pairField_congr α z hc) pairField_shift
  obtain ⟨hT, hhT⟩ := exists_pairPlates hd
    (B := fun α z x c => (pairField A D α z x c)ᵀ)
    (fun α z x c => (isNetwork_pairField hAD α z x c).transpose)
    (fun α z x c => (isIrreducible_pairField hAD α z x c).transpose)
    (fun α z c a b => measurable_pairField hAD α z c b a)
    (fun α z _ _ _ hc => congrArg Matrix.transpose (pairField_congr α z hc))
    (fun α a z x c => congrArg Matrix.transpose (pairField_shift α a z x c))
  have hsum : ∀ x (p : Contact d n), (pairData σ A D h hT x).mass p = contactArea d n +
      2 * ∑ z ∈ latticeBox (100 * d + 1) p.1, ∑ i,
        pairTerm A D h hT (σ i) z x p := by
    intro x p
    rw [pairData_mass σ, tsum_eq_sum fun z hz => Finset.sum_eq_zero fun i _ => ?_]
    unfold pairTerm
    rw [gamma_plate_eq_zero (hh.plate _ z x) hz, gamma_plate_eq_zero (hhT.plate _ z x) hz,
      add_zero]
  have hmeas : ∀ α z p, Measurable fun x => pairTerm A D h hT α z x p := by
    intro α z p
    exact (measurable_gamma (fun c a b => measurable_pairField hAD α z c a b)
        (fun q => hh.measurable α z q) p).add
      (measurable_gamma (fun c a b => measurable_pairField hAD α z c b a)
        (fun q => hhT.measurable α z q) p)
  have hshift : ∀ α a z x p, pairTerm A D h hT α z (shiftSample a x) p =
      pairTerm A D h hT α (z + a) x (shiftContact a p) := by
    intro α a z x p
    have e1 : h α z (shiftSample a x) = fun q => h α (z + a) x (shiftContact a q) :=
      funext fun q => hh.shift α a z x q
    have e2 : hT α z (shiftSample a x) = fun q => hT α (z + a) x (shiftContact a q) :=
      funext fun q => hhT.shift α a z x q
    unfold pairTerm
    rw [e1, e2]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact gamma_shift a (fun c => pairField_shift α a z x c) _ _
    · exact gamma_shift a
        (fun c => congrArg Matrix.transpose (pairField_shift α a z x c)) _ _
  have hlocal : ∀ α (x x' : Sample d S) (p : Contact d n),
      (∀ c ∈ latticeBox (210 * d) p.1, x c = x' c) → ∀ z ∈ latticeBox (100 * d + 1) p.1,
      pairTerm A D h hT α z x p = pairTerm A D h hT α z x' p := by
    intro α x x' p hxx z hz
    have hsub : ∀ c ∈ latticeBox (100 * d + 1) z, x c = x' c := by
      intro c hc
      refine hxx c ?_
      rw [mem_latticeBox] at hc hz ⊢
      intro j
      have h1 := hc j
      have h2 := hz j
      omega
    unfold pairTerm
    rw [← hh.congr α z x x' hsub, ← hhT.congr α z x x' hsub]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact gamma_plate_congr (hh.plate α z x).zero
        (fun c hc => pairField_congr α z (hsub c hc)) p
    · exact gamma_plate_congr (hhT.plate α z x).zero
        (fun c hc => congrArg Matrix.transpose (pairField_congr α z (hsub c hc))) p
  refine ⟨h, hT, hh.plate, hhT.plate, fun p => ?_, fun a x p => ?_, fun x x' p hxx => ?_⟩
  · simp only [hsum]
    exact ((Finset.measurable_sum _ fun z _ =>
      Finset.measurable_sum _ fun i _ => hmeas _ z p).const_mul _).const_add _
  · rw [pairData_mass σ, pairData_mass σ]
    refine congrArg (fun r : ℝ => contactArea d n + 2 * r) ?_
    rw [← (Equiv.addRight a).tsum_eq fun z =>
      ∑ i, pairTerm A D h hT (σ i) z x (shiftContact a p)]
    exact tsum_congr fun z => Finset.sum_congr rfl fun i _ => hshift _ a z x p
  · rw [hsum, hsum]
    refine congrArg (fun r : ℝ => contactArea d n + 2 * r) ?_
    exact Finset.sum_congr rfl fun z hz => Finset.sum_congr rfl fun i _ =>
      hlocal _ x x' p hxx z hz

end HDHC.X9
