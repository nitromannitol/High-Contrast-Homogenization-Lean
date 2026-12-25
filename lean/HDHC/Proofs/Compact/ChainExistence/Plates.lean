module

public import HDHC.Proofs.Walk.PlateMassSpeed
public import HDHC.Proofs.Walk.EquilibriumFunction
public import HDHC.Proofs.Walk.AffineEnvironment.Shift

/-!
# Plates of a measurable family of irreducible network fields

Helper of the targets `ChainExistence.Stmt` and `ShapeAxioms.Stmt`.

The plates of a field `B x` that is a network field and irreducible for **every** sample `x` are
measurable in `x`, commute with the shifts and are local. So the plate mass built from them is a
mass of `WalkEnv`, which asks for these properties everywhere.
-/

public section

open Matrix MeasureTheory
open scoped ENNReal NNReal

namespace HDHC.CompactK1

open HDHC.W3 HDHC.WalkW7

variable {d n : ℕ} {S : Type} [MeasurableSpace S]

/-- A family of network fields indexed by the samples: irreducible networks everywhere, measurable,
commuting with the shifts and local. -/
structure FieldFamily (B : Sample d S → (Fin d → ℤ) → CellMap d n) : Prop where
  net : ∀ x c, IsNetwork (B x c)
  irred : ∀ x c, IsIrreducible (B x c)
  measurable : ∀ c a b, Measurable fun x => B x c a b
  shift : ∀ a x c, B (shiftSample a x) c = B x (c + a)
  congr : ∀ x x' c, x c = x' c → B x c = B x' c

theorem FieldFamily.transpose {B : Sample d S → (Fin d → ℤ) → CellMap d n} (hB : FieldFamily B) :
    FieldFamily fun x c => (B x c)ᵀ where
  net x c := (hB.net x c).transpose
  irred x c := (hB.irred x c).transpose
  measurable c a b := hB.measurable c b a
  shift a x c := by rw [hB.shift]
  congr x x' c h := by rw [hB.congr x x' c h]

theorem rate_shift {B B' : (Fin d → ℤ) → CellMap d n} (a : Fin d → ℤ)
    (h : ∀ c, B' c = B (c + a)) (c : Fin d → ℤ) (p q : Contact d n) :
    (globalNet B').rate c p q =
      (globalNet B).rate (c + a) (shiftContact a p) (shiftContact a q) := by
  simp only [globalNet, ← shiftContact_glue, (shiftContact_injective a).eq_iff, h]

theorem op_shift {B B' : (Fin d → ℤ) → CellMap d n} (a : Fin d → ℤ)
    (h : ∀ c, B' c = B (c + a)) (v : Contact d n → ℝ) (p : Contact d n) :
    (globalNet B').op (fun q => v (shiftContact a q)) p =
      (globalNet B).op v (shiftContact a p) := by
  unfold RateNetwork.op
  rw [← ((Equiv.addRight a).prodCongr (shiftContactEquiv a)).tsum_eq
    (fun e : (Fin d → ℤ) × Contact d n =>
      ((globalNet B).rate e.1 (shiftContact a p) e.2 : ℝ) * (v (shiftContact a p) - v e.2))]
  exact tsum_congr fun e => by rw [rate_shift a h]; rfl

theorem gamma_shift {B B' : (Fin d → ℤ) → CellMap d n} (a : Fin d → ℤ)
    (h : ∀ c, B' c = B (c + a)) (v : Contact d n → ℝ) (p : Contact d n) :
    (globalNet B').gamma (fun q => v (shiftContact a q)) p =
      (globalNet B).gamma v (shiftContact a p) := by
  unfold RateNetwork.gamma
  rw [← ((Equiv.addRight a).prodCongr (shiftContactEquiv a)).tsum_eq
    (fun e : (Fin d → ℤ) × Contact d n =>
      ((globalNet B).rate e.1 (shiftContact a p) e.2 : ℝ) * (v (shiftContact a p) - v e.2) ^ 2)]
  congr 1
  exact tsum_congr fun e => by rw [rate_shift a h]; rfl

/-- The rates at a contact live on a finite set of cells and contacts that does not depend on the
maps. So `Γ(h)(p)` is measurable. -/
theorem measurable_gamma {B : Sample d S → (Fin d → ℤ) → CellMap d n}
    (hB : ∀ c a b, Measurable fun x => B x c a b) {v : Sample d S → Contact d n → ℝ}
    (hv : ∀ p, Measurable fun x => v x p) (p : Contact d n) :
    Measurable fun x => (globalNet (B x)).gamma (v x) p := by
  classical
  set T : Finset (Fin d → ℤ) := {p.1, nextCell p} with hT
  set Q : Finset (Contact d n) := T.biUnion fun c => Finset.univ.image (glue (n := n) c) with hQ
  have h : ∀ x, (globalNet (B x)).gamma (v x) p =
      1 / 2 * ∑ e ∈ T ×ˢ Q, ((globalNet (B x)).rate e.1 p e.2 : ℝ) * (v x p - v x e.2) ^ 2 := by
    intro x
    unfold RateNetwork.gamma
    rw [tsum_eq_sum (s := T ×ˢ Q)]
    rintro ⟨c, q⟩ he
    by_cases hr : (globalNet (B x)).rate c p q = 0
    · simp [hr]
    obtain ⟨a, b, ha, hb⟩ := exists_glue_of_rate_ne_zero hr
    have hc : c ∈ T := by
      rcases (glue_eq_iff c a p).1 ha with h | h <;> simp [hT, h.1]
    refine absurd (Finset.mem_product.2 ⟨hc, ?_⟩) he
    exact Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_image.2 ⟨b, Finset.mem_univ _, hb⟩⟩
  simp only [h]
  refine (Finset.measurable_sum _ fun e _ => ?_).const_mul _
  refine Measurable.mul ?_ (((hv p).sub (hv e.2)).pow_const 2)
  refine measurable_coe_nnreal_real.comp ?_
  refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => ?_
  split_ifs
  · exact measurable_real_toNNReal.comp (hB e.1 a b).neg
  · exact measurable_const

/-- The plates of a field family, with all the properties that the mass needs. -/
structure PlateFamily (B : Sample d S → (Fin d → ℤ) → CellMap d n)
    (h : (Fin d → ℤ) → Sample d S → Contact d n → ℝ) : Prop where
  plate : ∀ z x, IsPlate (globalNet (B x)) z (h z x)
  measurable : ∀ z p, Measurable fun x => h z x p
  shift : ∀ a z x p, h z (shiftSample a x) p = h (z + a) x (shiftContact a p)
  congr : ∀ z x x', (∀ c ∈ latticeBox (100 * d + 1) z, x c = x' c) → h z x = h z x'

theorem exists_plateFamily (hd : 1 ≤ d) {B : Sample d S → (Fin d → ℤ) → CellMap d n}
    (hB : FieldFamily B) : ∃ h, PlateFamily B h := by
  have := infinite_contact (n := n) hd
  have h10 : (10 : ℝ) * d < 100 * d := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    linarith only [this]
  have hrate : ∀ (c : Fin d → ℤ) (p q : Contact d n),
      Measurable fun x => (globalNet (B x)).rate c p q := by
    intro c p q
    refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => ?_
    split_ifs
    · exact measurable_real_toNNReal.comp (hB.measurable c a b).neg
    · exact measurable_const
  have key : ∀ z : Fin d → ℤ, ∃ h : Sample d S → Contact d n → ℝ,
      (∀ p, Measurable fun x => h x p) ∧ (∀ x, IsPlate (globalNet (B x)) z (h x)) ∧
      ∀ x g, IsPlate (globalNet (B x)) z g → g = h x := by
    intro z
    set D : Set (Contact d n) := {p | ‖p.point - intVec z‖ ≤ 10 * d} with hD
    set D₀ : Set (Contact d n) := {p | ‖p.point - intVec z‖ < 100 * d} with hD₀
    have hfin : D₀.Finite :=
      (finite_contacts_dist z (100 * d)).subset fun x (hx : _ < _) => hx.le
    obtain ⟨g, hgm, hg⟩ := EquilibriumFunction.proof (Fin d → ℤ) (Contact d n) (Sample d S)
      (fun x => globalNet (B x)) (fun x => isRegular_globalNet (hB.net x))
      (fun x => globalNet_const_of_energy hd (hB.net x) (hB.irred x)) hrate D D₀
      (fun x (hx : _ ≤ _) => lt_of_le_of_lt hx h10) hfin
    refine ⟨g, hgm, fun x => ?_, fun x g' hg' => ?_⟩
    · obtain ⟨⟨h1, h0, hh⟩, -, -⟩ := hg x
      exact ⟨h1, fun p hp => h0 p (not_lt.2 hp), fun p hp hp' => hh p ⟨hp', not_le.2 hp⟩⟩
    · exact (hg x).2.1 g' hg'.one (fun p hp => hg'.zero p (not_lt.1 hp))
        fun p hp => hg'.harmonic p (not_le.1 hp.2) hp.1
  choose h hm hp hu using key
  refine ⟨h, fun z x => hp z x, fun z p => hm z p, fun a z x p => ?_, fun z x x' hxx => ?_⟩
  · have hdist : ∀ q : Contact d n,
        (shiftContact a q).point - intVec (z + a) = q.point - intVec z := by
      intro q
      rw [point_shiftContact]
      funext i
      simp only [intVec, Pi.add_apply, Pi.sub_apply, Int.cast_add]
      ring
    have hg : IsPlate (globalNet (B (shiftSample a x))) z
        fun q => h (z + a) x (shiftContact a q) := by
      refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq hq' => ?_⟩
      · exact (hp (z + a) x).one _ (by rwa [hdist])
      · exact (hp (z + a) x).zero _ (by rwa [hdist])
      · rw [op_shift a (fun c => hB.shift a x c)]
        exact (hp (z + a) x).harmonic _ (by rwa [hdist]) (by rwa [hdist])
    exact (congrFun (hu z _ _ hg) p).symm
  · refine (hu z x (h z x') ⟨(hp z x').one, (hp z x').zero, fun q hq hq' => ?_⟩).symm
    have hcell : ∀ (c : Fin d → ℤ) (b : Terminal d n), glue c b = q → B x c = B x' c := by
      intro c b hb
      refine hB.congr x x' c (hxx c (latticeBox_mono (by omega) z (mem_box_of_near (a := b) ?_)))
      rwa [hb]
    have h1 : (globalNet (B x)).op (h z x') q = (globalNet (B x')).op (h z x') q := by
      rw [op_globalNet (hB.net x), op_globalNet (hB.net x'), glueSum_eq, glueSum_eq,
        hcell q.1 (posTerm q) (glue_posTerm q), hcell (nextCell q) (negTerm q) (glue_negTerm q)]
    rw [h1]
    exact (hp z x').harmonic q hq hq'

/-- `Γ` of the plate of `z` in the sample `x`, at the contact `p`. -/
noncomputable def plateTerm (B : Sample d S → (Fin d → ℤ) → CellMap d n)
    (h : (Fin d → ℤ) → Sample d S → Contact d n → ℝ) (x : Sample d S) (p : Contact d n)
    (z : Fin d → ℤ) : ℝ :=
  (globalNet (B x)).gamma (h z x) p

variable {B : Sample d S → (Fin d → ℤ) → CellMap d n}
  {h : (Fin d → ℤ) → Sample d S → Contact d n → ℝ}

theorem PlateFamily.term_eq_zero (hh : PlateFamily B h) (x : Sample d S) (p : Contact d n)
    (z : Fin d → ℤ) (hz : z ∉ latticeBox (100 * d + 1) p.1) : plateTerm B h x p z = 0 :=
  gamma_plate_eq_zero (hh.plate z x) hz

theorem PlateFamily.measurable_term (hB : FieldFamily B) (hh : PlateFamily B h) (p : Contact d n)
    (z : Fin d → ℤ) : Measurable fun x => plateTerm B h x p z :=
  measurable_gamma hB.measurable (fun q => hh.measurable z q) p

theorem PlateFamily.term_shift (hB : FieldFamily B) (hh : PlateFamily B h) (a : Fin d → ℤ)
    (x : Sample d S) (p : Contact d n) (z : Fin d → ℤ) :
    plateTerm B h (shiftSample a x) p z = plateTerm B h x (shiftContact a p) (z + a) := by
  have h1 : h z (shiftSample a x) = fun q => h (z + a) x (shiftContact a q) :=
    funext fun q => hh.shift a z x q
  rw [plateTerm, h1]
  exact gamma_shift a (fun c => hB.shift a x c) _ _

theorem PlateFamily.term_congr (hd : 1 ≤ d) (hB : FieldFamily B) (hh : PlateFamily B h)
    (x x' : Sample d S) (p : Contact d n) (hxx : ∀ c ∈ latticeBox (210 * d) p.1, x c = x' c)
    (z : Fin d → ℤ) (hz : z ∈ latticeBox (100 * d + 1) p.1) :
    plateTerm B h x p z = plateTerm B h x' p z := by
  have hsub : ∀ c ∈ latticeBox (100 * d + 1) z, x c = x' c := by
    intro c hc
    refine hxx c ?_
    rw [mem_latticeBox] at hc hz ⊢
    intro i
    have h1 := hc i
    have h2 := hz i
    omega
  rw [plateTerm, plateTerm, ← hh.congr z x x' hsub]
  exact gamma_plate_congr (hh.plate z x).zero (fun c hc => hB.congr x x' c (hsub c hc)) p

/-- The plate mass with the actual field as the only plate map and no local term. -/
@[expose] def massData (B : Sample d S → (Fin d → ℤ) → CellMap d n)
    (h hT : (Fin d → ℤ) → Sample d S → Contact d n → ℝ) (x : Sample d S) : MassData d n 1 :=
  ⟨fun _ _ z => B x z, fun _ z => h z x, fun _ z => hT z x, fun _ _ => 0⟩

omit [MeasurableSpace S] in
theorem massData_mass (B : Sample d S → (Fin d → ℤ) → CellMap d n)
    (h hT : (Fin d → ℤ) → Sample d S → Contact d n → ℝ) (x : Sample d S) (p : Contact d n) :
    (massData B h hT x).mass p = contactArea d n +
      2 * ∑' z, (plateTerm B h x p z + plateTerm (fun x c => (B x c)ᵀ) hT x p z) := by
  have h0 : glueSum (massData B h hT x).base p = 0 := by
    rw [glueSum_eq]
    simp [massData]
  rw [MassData.mass, h0, add_zero]
  simp [massData, plateTerm]

theorem massData_mass_sum {hT : (Fin d → ℤ) → Sample d S → Contact d n → ℝ}
    (hh : PlateFamily B h) (hhT : PlateFamily (fun x c => (B x c)ᵀ) hT) (x : Sample d S)
    (p : Contact d n) :
    (massData B h hT x).mass p = contactArea d n + 2 * ∑ z ∈ latticeBox (100 * d + 1) p.1,
      (plateTerm B h x p z + plateTerm (fun x c => (B x c)ᵀ) hT x p z) := by
  rw [massData_mass, tsum_eq_sum fun z hz => by
    rw [hh.term_eq_zero x p z hz, hhT.term_eq_zero x p z hz, add_zero]]

/-- The plate mass of a field family is measurable, commutes with the shifts and is local. -/
theorem exists_mass (hd : 1 ≤ d) (hB : FieldFamily B) :
    ∃ h hT, (∀ x z, IsPlate (globalNet (B x)) z (h z x)) ∧
      (∀ x z, IsPlate (globalNet fun c => (B x c)ᵀ) z (hT z x)) ∧
      (∀ p, Measurable fun x => (massData B h hT x).mass p) ∧
      (∀ a x p, (massData B h hT (shiftSample a x)).mass p =
        (massData B h hT x).mass (shiftContact a p)) ∧
      ∀ x x' p, (∀ c ∈ latticeBox (210 * d) p.1, x c = x' c) →
        (massData B h hT x).mass p = (massData B h hT x').mass p := by
  obtain ⟨h, hh⟩ := exists_plateFamily hd hB
  obtain ⟨hT, hhT⟩ := exists_plateFamily hd hB.transpose
  refine ⟨h, hT, fun x z => hh.plate z x, fun x z => hhT.plate z x, fun p => ?_,
    fun a x p => ?_, fun x x' p hxx => ?_⟩
  · simp only [massData_mass_sum hh hhT]
    refine ((Finset.measurable_sum _ fun z _ => ?_).const_mul _).const_add _
    exact (hh.measurable_term hB p z).add (hhT.measurable_term hB.transpose p z)
  · rw [massData_mass, massData_mass]
    congr 2
    rw [← (Equiv.addRight a).tsum_eq fun z => plateTerm B h x (shiftContact a p) z +
      plateTerm (fun x c => (B x c)ᵀ) hT x (shiftContact a p) z]
    exact tsum_congr fun z => by
      rw [hh.term_shift hB, hhT.term_shift hB.transpose]
      rfl
  · rw [massData_mass_sum hh hhT, massData_mass_sum hh hhT]
    congr 2
    exact Finset.sum_congr rfl fun z hz => by
      rw [hh.term_congr hd hB x x' p hxx z hz, hhT.term_congr hd hB.transpose x x' p hxx z hz]

end HDHC.CompactK1
