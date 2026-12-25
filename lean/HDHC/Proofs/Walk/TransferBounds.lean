module

public import HDHC.Proofs.Walk.InterpolationBounds
public import HDHC.Proofs.Walk.TransferBounds.Cell
public import HDHC.Statements.Walk.TransferBounds

/-!
# `TransferBounds.Stmt`: transfer between two samples

Lemma `w:l6.9`, with `k = k₂ + 2`. The oscillation bound (5.6)-area enters through
`InterpolationBounds.proof_of` and is a hypothesis, `AreaOscillation.Stmt`.
-/

public section

open Matrix

namespace HDHC

namespace Transfer

variable {d n : ℕ}

/-- The interpolation `𝒫w` on the terminals of the cell `z`. -/
noncomputable def cellInterp (w : Contact d n → ℝ) (z : Fin d → ℤ) (a : Terminal d n) : ℝ :=
  interp w (intVec z + a.point)

/-- The cutoff `χ_O` on the terminals of the cell `z`. -/
noncomputable def cellChi (O : Set (Fin d → ℤ)) (z : Fin d → ℤ) (a : Terminal d n) : ℝ :=
  cellCutoff O (intVec z + a.point)

theorem add_point_mem (z : Fin d → ℤ) (a : Terminal d n) :
    intVec z + a.point - intVec z ∈ closedCell d := by
  rw [add_sub_cancel_left]; exact a.point_mem

theorem cellVolt_transfer (O : Set (Fin d → ℤ)) (w : Contact d n → ℝ) (z : Fin d → ℤ) :
    cellVolt (transfer O w) z = fun a =>
      (1 - cellChi O z a) * cellVolt w z a + cellChi O z a * cellInterp w z a := by
  funext a
  simp only [cellVolt, transfer, glue_point, cellChi, cellInterp]

/-- A terminal of `P_z` is a terminal of the cell `z`. -/
theorem face_point (z : Fin d → ℤ) (s : FacePlace d n) :
    (Contact.point (z, s)) - intVec z ∈ closedCell d := by
  have h : ((z, s) : Contact d n) = glue z ⟨s.1, true, s.2⟩ := by simp [glue]
  rw [h, glue_point]
  exact add_point_mem _ _

theorem transfer_apply_of_eq_zero {O : Set (Fin d → ℤ)} {x : Contact d n}
    (h : cellCutoff O x.point = 0) (w : Contact d n → ℝ) : transfer O w x = w x := by
  rw [transfer, h]; ring

theorem transferCell_eq_zero {O : Set (Fin d → ℤ)} {A₁ A₂ : (Fin d → ℤ) → CellMap d n}
    {z : Fin d → ℤ} (hz : z ∉ latticeNbhd 1 O) (hA : z ∉ O → A₁ z = A₂ z)
    (u v : Contact d n → ℝ) : transferCell O A₁ A₂ z u v = 0 := by
  have hzO : z ∉ O := fun h => hz ⟨z, h, fun i => by simp⟩
  have h : ∀ w : Contact d n → ℝ, cellVolt (transfer O w) z = cellVolt w z := fun w => by
    funext a
    refine transfer_apply_of_eq_zero ?_ w
    rw [glue_point]
    exact Interp.cellCutoff_eq_zero (add_point_mem z a) hz
  rw [transferCell, h, h, hA hzO, sub_self]

theorem transferMass_eq_zero {O : Set (Fin d → ℤ)} {m₁ m₂ : Contact d n → ℝ} {z : Fin d → ℤ}
    (hz : z ∉ latticeNbhd 1 O) (hm : z ∉ O → ∀ s, m₁ (z, s) = m₂ (z, s))
    (u v : Contact d n → ℝ) : transferMass O m₁ m₂ z u v = 0 := by
  have hzO : z ∉ O := fun h => hz ⟨z, h, fun i => by simp⟩
  rw [transferMass, faceSum, faceSum, sub_eq_zero]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h0 : cellCutoff O (Contact.point (z, s)) = 0 :=
    Interp.cellCutoff_eq_zero (face_point z s) hz
  rw [transfer_apply_of_eq_zero h0, transfer_apply_of_eq_zero h0, hm hzO]

theorem sum_mul_abs_le {ι : Type*} (s : Finset ι) (m v : ι → ℝ) (hm : ∀ i, 0 ≤ m i) :
    ∑ i ∈ s, m i * |v i| ≤ √(∑ i ∈ s, m i) * √(∑ i ∈ s, m i * v i ^ 2) := by
  have h := Real.sum_sqrt_mul_sqrt_le s (f := m) (g := fun i => m i * v i ^ 2) hm
    (fun i => mul_nonneg (hm i) (sq_nonneg _))
  refine le_trans (Finset.sum_le_sum fun i _ => le_of_eq ?_) h
  rw [Real.sqrt_mul (hm i), ← mul_assoc, Real.mul_self_sqrt (hm i), Real.sqrt_sq_eq_abs]

/-- The bound for `D_{m,z}`. -/
theorem abs_transferMass_le (hd : 1 ≤ d) {O : Set (Fin d → ℤ)} {m₁ m₂ : Contact d n → ℝ}
    {z : Fin d → ℤ} (h₁ : ∀ x, contactArea d n ≤ m₁ x) (h₂ : ∀ x, contactArea d n ≤ m₂ x)
    (hm : z ∉ O → ∀ s, m₁ (z, s) = m₂ (z, s)) {N : ℝ} (hN : 1 ≤ N)
    (hN₁ : faceSum z m₁ ≤ N) (hN₂ : faceSum z m₂ ≤ N) (u v : Contact d n → ℝ) :
    |transferMass O m₁ m₂ z u v| ≤ 2 * N *
      √(∑ z' ∈ latticeBox 2 z, faceSum z' fun x => m₂ x * u x ^ 2) *
      √(∑ z' ∈ latticeBox 2 z, faceSum z' fun x => m₁ x * v x ^ 2) := by
  set N₂ := √(∑ z' ∈ latticeBox 2 z, faceSum z' fun x => m₂ x * u x ^ 2) with hX₂
  set N₁ := √(∑ z' ∈ latticeBox 2 z, faceSum z' fun x => m₁ x * v x ^ 2) with hX₁
  have p₁ : ∀ x, 0 ≤ m₁ x := fun x => (contactArea_pos d n).le.trans (h₁ x)
  have p₂ : ∀ x, 0 ≤ m₂ x := fun x => (contactArea_pos d n).le.trans (h₂ x)
  -- one half of the sum
  have half : ∀ (m f g : Contact d n → ℝ) (M B : ℝ), (∀ x, 0 ≤ m x) → 0 ≤ M →
      faceSum z m ≤ N → B = √(∑ z' ∈ latticeBox 2 z, faceSum z' fun x => m x * g x ^ 2) →
      (∀ s, |f (z, s)| ≤ M) → ∑ s : FacePlace d n, m (z, s) * (M * |g (z, s)|) ≤ N * M * B := by
    intro m f g M B hm0 hM hmN hB _
    have h1 := sum_mul_abs_le Finset.univ (fun s => m (z, s)) (fun s => g (z, s))
      fun s => hm0 _
    have h2 : √(∑ s : FacePlace d n, m (z, s)) ≤ N :=
      (Real.sqrt_le_left (zero_le_one.trans hN)).2 (hmN.trans (le_self_pow₀ hN two_ne_zero))
    have h3 : √(∑ s : FacePlace d n, m (z, s) * g (z, s) ^ 2) ≤ B := by
      rw [hB]
      refine Real.sqrt_le_sqrt ?_
      exact Finset.single_le_sum (f := fun z' => faceSum z' fun x => m x * g x ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (hm0 _) (sq_nonneg _))
        (Interp.self_mem_latticeBox 2 z)
    calc ∑ s : FacePlace d n, m (z, s) * (M * |g (z, s)|)
        = M * ∑ s : FacePlace d n, m (z, s) * |g (z, s)| := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ M * (N * B) := mul_le_mul_of_nonneg_left
          (h1.trans (mul_le_mul h2 h3 (Real.sqrt_nonneg _) (zero_le_one.trans hN))) hM
      _ = N * M * B := by ring
  have hPu : ∀ s : FacePlace d n, |interp u (Contact.point (z, s))| ≤ N₂ := fun s =>
    Interp.abs_interp_le_massNorm hd h₂ (face_point z s)
  have hPv : ∀ s : FacePlace d n, |interp v (Contact.point (z, s))| ≤ N₁ := fun s =>
    Interp.abs_interp_le_massNorm hd h₁ (face_point z s)
  have hterm : ∀ s : FacePlace d n,
      |m₁ (z, s) * transfer O u (z, s) * v (z, s) - m₂ (z, s) * u (z, s) * transfer O v (z, s)| ≤
        m₁ (z, s) * (N₂ * |v (z, s)|) + m₂ (z, s) * (N₁ * |u (z, s)|) := by
    intro s
    set χ := cellCutoff O (Contact.point ((z, s) : Contact d n)) with hχ
    have h0 : (1 - χ) * (m₁ (z, s) - m₂ (z, s)) = 0 := by
      by_cases hz : z ∈ O
      · rw [hχ, Interp.cellCutoff_eq_one (face_point z s) hz, sub_self, zero_mul]
      · rw [hm hz, sub_self, mul_zero]
    have e : m₁ (z, s) * transfer O u (z, s) * v (z, s) -
          m₂ (z, s) * u (z, s) * transfer O v (z, s) =
        χ * (m₁ (z, s) * (interp u (Contact.point (z, s)) * v (z, s))) -
          χ * (m₂ (z, s) * (interp v (Contact.point (z, s)) * u (z, s))) := by
      simp only [transfer, ← hχ]
      linear_combination (u (z, s) * v (z, s)) * h0
    have hb : ∀ (a b M c : ℝ), 0 ≤ a → |b| ≤ M → |χ * (a * (b * c))| ≤ a * (M * |c|) := by
      intro a b M c ha hbM
      rw [abs_mul χ, abs_mul a, abs_mul b, abs_of_nonneg ha]
      exact (mul_le_of_le_one_left (mul_nonneg ha (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
        (Interp.abs_cellCutoff_le_one _ _)).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbM (abs_nonneg _)) ha)
    rw [e]
    exact (abs_sub _ _).trans (add_le_add (hb _ _ _ _ (p₁ _) (hPu s)) (hb _ _ _ _ (p₂ _) (hPv s)))
  have s1 := half m₁ (fun x => interp u x.point) v N₂ N₁ p₁ (Real.sqrt_nonneg _) hN₁ hX₁ hPu
  have s2 := half m₂ (fun x => interp v x.point) u N₁ N₂ p₂ (Real.sqrt_nonneg _) hN₂ hX₂ hPv
  have e : transferMass O m₁ m₂ z u v = ∑ s : FacePlace d n,
      (m₁ (z, s) * transfer O u (z, s) * v (z, s) -
        m₂ (z, s) * u (z, s) * transfer O v (z, s)) := by
    rw [Finset.sum_sub_distrib]; rfl
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun s _ => hterm s).trans ?_)
  rw [Finset.sum_add_distrib]
  exact (add_le_add s1 s2).trans_eq (by ring)

end Transfer

theorem TransferBounds.proof_of (hA : AreaOscillation.Stmt) : TransferBounds.Stmt := by
  intro d k₂ c₁ hd hc₁
  obtain ⟨_, _, _, _, hI⟩ := InterpolationBounds.proof_of hA d hd
  obtain ⟨cI, hcI, hI⟩ := hI c₁ hc₁
  have hb₀ := Interp.one_le_cutoffLip hd
  set b₀ := Interp.cutoffLip d with hb₀d
  set c := (4 + 7 * b₀) * c₁ * cI + c₁ + cI with hc
  have hp : c₁ * cI ≤ (4 + 7 * b₀) * c₁ * cI := by
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    exact le_mul_of_one_le_left (by linarith) (by linarith)
  have hp1 : c₁ ≤ c₁ * cI := le_mul_of_one_le_right (by linarith) hcI
  refine ⟨c, k₂ + 2, by linarith, ?_⟩
  intro n U κ₀ A₁ A₂ H₁ H₂ m₁ m₂ f₁ f₂ s₁ s₂ O hO u v z
  refine ⟨fun h hW₁ hW₂ => ?_, fun hz =>
    ⟨Transfer.transferCell_eq_zero hz (fun h => (hO z h).1) u v,
      Transfer.transferMass_eq_zero hz (fun h => (hO z h).2) u v⟩⟩
  have hz : z ∈ latticeBox (k₂ + 2) z := Interp.self_mem_latticeBox _ z
  have hh : 1 ≤ h := (f₁.one_le_H z).trans (hW₁ z hz)
  have h0 : 0 ≤ h := zero_le_one.trans hh
  have hU : 0 ≤ U := zero_le_one.trans f₁.one_le_U
  set N := c₁ * h ^ c₁ with hN
  have hhc : 1 ≤ h ^ c₁ := Real.one_le_rpow hh (by linarith)
  have hN1 : 1 ≤ N := one_le_mul_of_one_le_of_one_le hc₁ hhc
  have hNz : ∀ H : (Fin d → ℤ) → ℝ, (∀ z, 1 ≤ H z) → H z ≤ h → c₁ * H z ^ c₁ ≤ N :=
    fun H h1 h2 => mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (zero_le_one.trans (h1 z)) h2 (by linarith)) (by linarith)
  have hcexp : c₁ + cI ≤ c := by
    have : 0 ≤ c₁ * cI := mul_nonneg (by linarith) (by linarith)
    linarith
  constructor
  · set K := cI * h ^ cI with hK
    have hhI : 1 ≤ h ^ cI := Real.one_le_rpow hh (by linarith)
    have hK1 : 1 ≤ K := one_le_mul_of_one_le_of_one_le hcI hhI
    have hw : ∀ H : (Fin d → ℤ) → ℝ, WeightBound H (k₂ + 2) z h → WeightBound H 2 z h :=
      fun H hW z' hz' => hW z' (Interp.latticeBox_mono (by omega) z hz')
    have hIu := hI n U κ₀ A₂ H₂ f₂ u z h (hw H₂ hW₂)
    have hIv := hI n U κ₀ A₁ H₁ f₁ v z h (hw H₁ hW₁)
    dsimp only at hIu hIv
    set bu := boxMean (latticeBox 2 z) u with hbu
    set bv := boxMean (latticeBox 2 z) v with hbv
    set S₁ := ∑ z' ∈ latticeBox 2 z, cellE A₁ z' v with hS₁
    set S₂ := ∑ z' ∈ latticeBox 2 z, cellE A₂ z' u with hS₂
    obtain ⟨hPu, hu⟩ := hIu
    obtain ⟨hPv, hv⟩ := hIv
    have hsingle : ∀ (A : (Fin d → ℤ) → CellMap d n) (H) (_ : IsNetworkField U c₁ κ₀ A H) (w),
        energy (A z) (cellVolt w z) ≤ ∑ z' ∈ latticeBox 2 z, cellE A z' w := fun A H f w =>
      Finset.single_le_sum (f := fun z' => cellE A z' w)
        (fun z' _ => (f.regular z').isNetwork.energy_nonneg _) (Interp.self_mem_latticeBox 2 z)
    have r₁ := f₁.regular z
    have r₂ := f₂.regular z
    have hχlip : HasLipBound (Transfer.cellChi (n := n) O z) (Interp.cutoffLip d) := fun a a' => by
      refine (Interp.cellCutoff_lip O _ _).trans_eq ?_
      rw [eucDist, eucDist, add_sub_add_left_eq_sub]
    have hPlip : ∀ (w : Contact d n → ℝ) (e : ℝ),
        (∀ y, y - intVec z ∈ closedCell d → ∀ y', y' - intVec z ∈ closedCell d →
          |interp w y - interp w y'| ≤ e * eucDist y y') →
        HasLipBound (Transfer.cellInterp (n := n) w z) e := fun w e h a a' => by
      refine (h _ (Transfer.add_point_mem z a) _ (Transfer.add_point_mem z a')).trans_eq ?_
      rw [eucDist, eucDist, add_sub_add_left_eq_sub]
    have hcase : (∀ a, Transfer.cellChi (n := n) O z a = 1) ∨ A₁ z = A₂ z := by
      by_cases hzO : z ∈ O
      · exact Or.inl fun a => Interp.cellCutoff_eq_one (Transfer.add_point_mem z a) hzO
      · exact Or.inr (hO z hzO).1
    have key := Transfer.abs_transferCell_le (A₁ := A₁ z) (A₂ := A₂ z) r₁.isNetwork
      r₁.isIrreducible r₂.isNetwork r₂.isIrreducible
      (χ := Transfer.cellChi O z) (u := cellVolt u z) (v := cellVolt v z)
      (P := Transfer.cellInterp u z) (Q := Transfer.cellInterp v z)
      (U := U) (N := N) (b₀ := b₀) (K := K) (bu := bu) (bv := bv) (S₁ := S₁) (S₂ := S₂)
      hU hN1 (zero_le_one.trans hb₀) hK1 (hsingle A₁ H₁ f₁ v) (hsingle A₂ H₂ f₂ u)
      (fun ℓ b hb hℓ => (r₁.bounds.voltage ℓ b hb hℓ).trans
        (mul_le_mul_of_nonneg_right (hNz H₁ f₁.one_le_H (hW₁ z hz)) (sq_nonneg _)))
      (fun ℓ b hb hℓ => (r₂.bounds.voltage ℓ b hb hℓ).trans
        (mul_le_mul_of_nonneg_right (hNz H₂ f₂.one_le_H (hW₂ z hz)) (sq_nonneg _)))
      (fun ℓ v' w b hb hℓ => (r₁.bounds.comm ℓ v' w b hb hℓ).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (hNz H₁ f₁.one_le_H (hW₁ z hz)) hb)
          (add_nonneg (add_nonneg (Real.sqrt_nonneg _)
            (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
            (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))))
      (fun a => Interp.abs_cellCutoff_le_one _ _) hχlip
      (fun a => (hPu _ (Transfer.add_point_mem z a)).1)
      (hPlip u _ fun y hy => (hPu y hy).2)
      (fun a => (hPv _ (Transfer.add_point_mem z a)).1)
      (hPlip v _ fun y hy => (hPv y hy).2)
      hu hv hcase
    rw [transferCell, Transfer.cellVolt_transfer, Transfer.cellVolt_transfer]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    have e : (4 + 7 * b₀) * (N * K) = (4 + 7 * b₀) * c₁ * cI * h ^ (c₁ + cI) := by
      rw [Real.rpow_add (zero_lt_one.trans_le hh), hN, hK]; ring
    rw [e]
    refine mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le hh hcexp)
      (by positivity) (by linarith)
  · have hmz : ∀ (A : (Fin d → ℤ) → CellMap d n) (H m), IsSpeedMass c₁ k₂ A H m →
        WeightBound H (k₂ + 2) z h → faceSum z m ≤ N := fun A H m s hW =>
      s.mass_le z h fun z' hz' => hW z' (Interp.latticeBox_mono (by omega) z hz')
    refine (Transfer.abs_transferMass_le hd s₁.area_le s₂.area_le (fun h => (hO z h).2) hN1
      (hmz _ _ _ s₁ hW₁) (hmz _ _ _ s₂ hW₂) u v).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
    have hc2 : 2 * c₁ ≤ c := by
      have h1 : 2 * c₁ ≤ c₁ + c₁ * cI := by linarith
      linarith
    have h3 : c₁ ≤ c := by linarith
    calc 2 * N = 2 * c₁ * h ^ c₁ := by rw [hN]; ring
      _ ≤ c * h ^ c := mul_le_mul hc2 (Real.rpow_le_rpow_of_exponent_le hh h3)
          (by positivity) (by linarith)

end HDHC
