import HDHCPlane.Proofs.Kernel.Localization.Split
import HDHCPlane.Proofs.Kernel.Localization.Tools
import HDHCPlane.Statements.Kernel.AverageBounds

/-!
# Tools for `Localization.Stmt`: one column of `G` and `F`

For one direction `e_i`: the solution `w = e · (x - y_k) + φ_e - c - u_e` with its `L²` bound from
the minimality of `u_e`; the slope `ξ` of (D8) and its bound from `l:avg` (iii) and `l:disc`; and
the two columns of `G` and `F`.
-/

open MeasureTheory Set

namespace HDHC.Plane.P10

/-- The powers of the radii in the part `h = w - ξ·x - φ_ξ`: with `R = max(s, X)`, `(R/s)² (R/ϱ)^a ≤
(X̂/ϱ)^a (X̂/r)² (1 + s/r + (r/s)²)`. -/
theorem ratio_le {a X r s ϱ : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hX : 0 < X) (hr : 0 < r)
    (hs : 0 < s) (hϱ : 0 < ϱ) :
    (max s X / s) ^ 2 * (max s X / ϱ) ^ a ≤
      (max r X / ϱ) ^ a * (max r X / r) ^ 2 * (1 + s / r + (r / s) ^ 2) := by
  set Y := max r X with hY
  have hY0 : 0 < Y := lt_max_of_lt_left hr
  have h1 : 1 ≤ Y / r := (one_le_div hr).2 (le_max_left _ _)
  have h2 : 1 ≤ (Y / r) ^ 2 := one_le_pow₀ h1
  have hsr : 0 ≤ s / r := by positivity
  have hrs : 0 ≤ (r / s) ^ 2 := by positivity
  rcases le_total X s with h | h
  · rw [max_eq_left h, div_self hs.ne', one_pow, one_mul]
    have e : s / ϱ = Y / ϱ * (s / Y) := by field_simp
    rw [e, Real.mul_rpow (by positivity) (by positivity)]
    have h3 : (s / Y) ^ a ≤ 1 + s / r + (r / s) ^ 2 := by
      have h4 : (s / Y) ^ a ≤ 1 + s / Y := by
        rcases le_total (s / Y) 1 with hle | hle
        · exact (Real.rpow_le_one (by positivity) hle ha).trans
            (le_add_of_nonneg_right (by positivity))
        · refine (Real.rpow_le_rpow_of_exponent_le hle ha1).trans ?_
          rw [Real.rpow_one]
          linarith
      have h5 : s / Y ≤ s / r := div_le_div_of_nonneg_left hs.le hr (le_max_left _ _)
      linarith
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (h3.trans ?_) (by positivity)
    exact le_mul_of_one_le_left (by positivity) h2
  · rw [max_eq_right h]
    have h3 : (X / ϱ) ^ a ≤ (Y / ϱ) ^ a :=
      Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_right (le_max_right _ _) hϱ.le) ha
    have h4 : (X / s) ^ 2 ≤ (Y / r) ^ 2 * (r / s) ^ 2 := by
      have e : Y / r * (r / s) = Y / s := by field_simp
      rw [← mul_pow, e]
      exact pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (le_max_right _ _) hs.le) 2
    have h5 : (r / s) ^ 2 ≤ 1 + s / r + (r / s) ^ 2 := by linarith
    calc (X / s) ^ 2 * (X / ϱ) ^ a
        ≤ ((Y / r) ^ 2 * (r / s) ^ 2) * (Y / ϱ) ^ a := by gcongr
      _ = (Y / ϱ) ^ a * (Y / r) ^ 2 * (r / s) ^ 2 := by ring
      _ ≤ (Y / ϱ) ^ a * (Y / r) ^ 2 * (1 + s / r + (r / s) ^ 2) := by
        exact mul_le_mul_of_nonneg_left h5 (by positivity)

theorem gradAt_apply (φ : Potential) (e x : Vec 2) (j : Fin 2) :
    φ.gradAt e x j = e 0 * φ.grad 0 x j + e 1 * φ.grad 1 x j := by
  simp [Potential.gradAt, Fin.sum_univ_two]

theorem gradAt_single (φ : Potential) (i : Fin 2) (x : Vec 2) :
    φ.gradAt (Pi.single i 1) x = φ.grad i x := by
  funext j
  rw [gradAt_apply]
  fin_cases i <;> simp

theorem ellipse_mono (q : Mat 2) (y : Vec 2) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ellipse q y s ⊆ ellipse q y t := fun x hx =>
  lt_of_lt_of_le (show gaugeSq q (x - y) < s ^ 2 from hx) (pow_le_pow_left₀ hs hst 2)

/-- The point `T · nearest T y` is within `T/2` of `y`. -/
theorem abs_sub_nearest_le {T : ℝ} (hT : 0 < T) (y : Vec 2) (i : Fin 2) :
    |y i - T * (nearest T y i : ℝ)| ≤ T / 2 := by
  have h1 := Int.floor_le (y i / T + 1 / 2)
  have h2 := Int.lt_floor_add_one (y i / T + 1 / 2)
  change (nearest T y i : ℝ) ≤ _ at h1
  change _ < (nearest T y i : ℝ) + 1 at h2
  have e : y i = T * (y i / T) := by field_simp
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1 hT.le,
    mul_le_mul_of_nonneg_left h2.le hT.le]

/-- The smallness of `ξ`'s coefficient: the choice of `C₁` and `m₁`. -/
theorem small_factor {CA κ Λ X ϱ : ℝ} {mA m₁ : ℕ} (hCA : 0 < CA) (hκ : 0 < κ) (hΛ : 1 ≤ Λ)
    (hX : 0 < X) (hϱ : 0 < ϱ) (hm : (mA : ℝ) / κ ≤ m₁)
    (h : max 4 (4 * (4 * CA) ^ κ⁻¹) * Λ ^ m₁ * X ≤ ϱ) :
    CA * Λ ^ mA * (X / (ϱ / 4)) ^ κ ≤ 1 / 4 := by
  set C₁ := max 4 (4 * (4 * CA) ^ κ⁻¹) with hC₁
  have hC0 : 0 < C₁ := lt_max_of_lt_left (by norm_num)
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  have h4CA : 0 < 4 * CA := by positivity
  have h1 : X / (ϱ / 4) ≤ 4 / C₁ / Λ ^ m₁ := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h2 : 4 / C₁ ≤ ((4 * CA) ^ κ⁻¹)⁻¹ := by
    have h3 : 0 < (4 * CA) ^ κ⁻¹ := Real.rpow_pos_of_pos h4CA _
    rw [div_le_iff₀ hC0, inv_mul_eq_div, le_div_iff₀ h3]
    exact le_max_right _ _
  have h5 : (4 / C₁) ^ κ ≤ (4 * CA)⁻¹ := by
    refine (Real.rpow_le_rpow (by positivity) h2 hκ.le).trans (le_of_eq ?_)
    rw [Real.inv_rpow (Real.rpow_nonneg h4CA.le _), Real.rpow_inv_rpow h4CA.le hκ.ne']
  have h6 : Λ ^ mA ≤ (Λ ^ m₁) ^ κ := by
    rw [← Real.rpow_natCast Λ mA, ← Real.rpow_natCast_mul hΛ0.le]
    refine Real.rpow_le_rpow_of_exponent_le hΛ ?_
    rwa [div_le_iff₀ hκ] at hm
  have h7 : (X / (ϱ / 4)) ^ κ ≤ (4 * CA)⁻¹ / Λ ^ mA := by
    refine (Real.rpow_le_rpow (by positivity) h1 hκ.le).trans ?_
    rw [Real.div_rpow (by positivity) (by positivity)]
    exact div_le_div₀ (by positivity) h5 (by positivity) h6
  refine (mul_le_mul_of_nonneg_left h7 (by positivity)).trans (le_of_eq ?_)
  field_simp


/-- The solution `w = e · (x - y_k) + φ_e - c - u_e` on the cube `n + Q_T`, with `‖w‖_{n+Q_T} ≤ 6
‖φ_e - ⨍φ_e‖_{U_k}`. -/
theorem local_solution (a : CoeffSpace 2) {φ : Potential}
    (hφ : ∀ l, IsH1Loc univ (φ.val l) (φ.grad l))
    (heq : ∀ e : Vec 2, IsWeakSol a.field univ fun x => e + φ.gradAt e x)
    {Q U : Cube 2} {T : ℝ} (hT0 : 0 < T) (hQside : Q.side = T) (hUside : U.side = 3 * T)
    (hclQ : closure Q.toSet ⊆ U.toSet) {k : Fin 2 → ℤ} {i : Fin 2} {u : Vec 2 → ℝ}
    {du : Vec 2 → Vec 2}
    (hu : IsLocalProjection U.toSet a (fun x => x i - T * k i) u du) :
    ∃ w : H1Function Q.toSet, (w.grad = fun x => Pi.single i 1 + φ.grad i x - du x) ∧
      IsWeakSol a.field Q.toSet w.grad ∧
      l2Norm Q.toSet (fun x => w.toFun x - 0) ≤ 6 * oscNorm U.toSet (φ.val i) := by
  have hQ0 : 0 < Q.side := hQside ▸ hT0
  have hQU : Q.toSet ⊆ U.toSet := subset_closure.trans hclQ
  set c₀ := volumeAverage U.toSet (φ.val i) with hc₀
  have hQcl := Q.isBounded.isCompact_closure
  have hUcl := U.isBounded.isCompact_closure
  set lin : Vec 2 → ℝ → H1Function Q.toSet := fun e d =>
    h1OfLoc (isH1Loc_affine e d) Q.isOpen hQcl (subset_univ _) with hlin
  set φH : Fin 2 → H1Function Q.toSet := fun l =>
    h1OfLoc (hφ l) Q.isOpen hQcl (subset_univ _) with hφH
  set uH : H1Function Q.toSet := h1OfLoc hu.isH1Loc Q.isOpen hQcl hclQ with huH
  -- the solution `w`
  set g₁ : H1Function Q.toSet := H1Function.ofLib
    ((lin (Pi.single i 1) (-(T * k i) - c₀)).toLib + (φH i).toLib) with hg₁
  set w : H1Function Q.toSet := H1Function.ofLib (g₁.toLib - uH.toLib) with hw
  have hg₁g : g₁.grad = fun x => Pi.single i 1 + φ.grad i x := rfl
  have hwg : w.grad = fun x => g₁.grad x - du x := by
    change (g₁.toLib - uH.toLib).grad = _
    rw [Homogenization.H1Function.sub_grad]
    rfl
  have hsingle : ∀ x : Vec 2, vecDot (Pi.single i 1) x = x i := fun x => by
    fin_cases i <;> simp [vecDot, Fin.sum_univ_two]
  have hwf : ∀ x, w.toFun x =
      (φ.val i x - c₀) + ((x i - T * k i) - u x) := fun x => by
    change (g₁.toLib - uH.toLib).toFun x = _
    rw [Homogenization.H1Function.sub_toFun]
    change vecDot (Pi.single i 1) x + (-(T * k i) - c₀) + φ.val i x - u x = _
    rw [hsingle]
    ring
  have heφ : IsWeakSol a.field Set.univ fun x => Pi.single i 1 + φ.grad i x := by
    have h := heq (Pi.single i 1)
    simpa only [gradAt_single] using h
  have hwsol : IsWeakSol a.field Q.toSet w.grad := by
    rw [hwg]
    exact isWeakSol_sub a hQ0 g₁.memLp_grad uH.memLp_grad
      (isWeakSol_mono heφ (subset_univ _)) (isWeakSol_mono hu.isWeakSol hQU)
  -- the `L²` bound of `w`, by minimality
  have hφU : MemLp (fun x => φ.val i x - c₀) 2 (volume.restrict U.toSet) := by
    have : IsFiniteMeasure (volume.restrict U.toSet) :=
      isFiniteMeasure_restrict.2 U.volume_ne_top
    exact (h1OfLoc (hφ i) U.isOpen hUcl (subset_univ _)).memL2.sub (memLp_const c₀)
  set w₀ : H1Function U.toSet := H1Function.ofLib
    ((h1OfLoc (isH1Loc_affine (Pi.single i 1) (-(T * k i) - c₀)) U.isOpen hUcl
        (subset_univ _)).toLib +
      (h1OfLoc (hφ i) U.isOpen hUcl (subset_univ _)).toLib) with hw₀
  have hψu : MemLp (fun x => (x i - T * k i) - u x) 2 (volume.restrict U.toSet) := by
    have h : MemLp (fun x => w₀.toFun x + c₀) 2 (volume.restrict U.toSet) := by
      have : IsFiniteMeasure (volume.restrict U.toSet) :=
        isFiniteMeasure_restrict.2 U.volume_ne_top
      exact w₀.memL2.add (memLp_const c₀)
    have e : (fun x => (x i - T * k i) - u x) =
        fun x => (w₀.toFun x + c₀) - (φ.val i x - c₀) - c₀ - u x := by
      funext x
      change _ = vecDot (Pi.single i 1) x + (-(T * k i) - c₀) + φ.val i x + c₀ -
        (φ.val i x - c₀) - c₀ - u x
      rw [hsingle]
      ring
    rw [e]
    have : IsFiniteMeasure (volume.restrict U.toSet) :=
      isFiniteMeasure_restrict.2 U.volume_ne_top
    exact ((h.sub hφU).sub (memLp_const c₀)).sub hu.memL2
  have hmin : ∫ x in U.toSet, ((x i - T * k i) - u x) ^ 2 ≤
      ∫ x in U.toSet, (φ.val i x - c₀) ^ 2 := by
    have h := hu.minimal w₀ (isWeakSol_mono heφ (subset_univ _))
    have e : (fun x : Vec 2 => (x i - T * k i) - w₀.toFun x) =
        fun x => -(φ.val i x - c₀) := by
      funext x
      change (x i - T * k i) -
        (vecDot (Pi.single i 1) x + (-(T * k i) - c₀) + φ.val i x) = _
      rw [hsingle]
      ring
    rw [e] at h
    unfold intNorm at h
    simp only [neg_sq] at h
    exact (Real.sqrt_le_sqrt_iff (integral_nonneg fun _ => sq_nonneg _)).1 h
  have hwL2 : ∫ x in Q.toSet, w.toFun x ^ 2 ≤
      4 * ∫ x in U.toSet, (φ.val i x - c₀) ^ 2 := by
    have hsum : MemLp (fun x => (φ.val i x - c₀) + ((x i - T * k i) - u x)) 2
        (volume.restrict U.toSet) := hφU.add hψu
    simp only [hwf]
    refine (setIntegral_mono_set hsum.integrable_sq (ae_of_all _ fun x => sq_nonneg _)
      (LE.le.eventuallySubset hQU)).trans ?_
    have h1 := integral_mono hsum.integrable_sq
      ((hφU.integrable_sq.const_mul 2).add (hψu.integrable_sq.const_mul 2))
      (fun x => by
        change _ ≤ 2 * (φ.val i x - c₀) ^ 2 + 2 * ((x i - T * k i) - u x) ^ 2
        nlinarith [sq_nonneg ((φ.val i x - c₀) - ((x i - T * k i) - u x))])
    rw [integral_add' (hφU.integrable_sq.const_mul 2) (hψu.integrable_sq.const_mul 2),
      integral_const_mul, integral_const_mul] at h1
    linarith
  have hl2 : l2Norm Q.toSet (fun x => w.toFun x - 0) ≤ 6 * oscNorm U.toSet (φ.val i) := by
    have e6 : (6 : ℝ) = √36 := by
      rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    unfold oscNorm l2Norm
    rw [e6, ← Real.sqrt_mul (by norm_num)]
    refine Real.sqrt_le_sqrt ?_
    simp only [sub_zero]
    rw [← hc₀]
    change (volume Q.toSet).toReal⁻¹ * ∫ x in Q.toSet, w.toFun x ^ 2 ≤
      36 * ((volume U.toSet).toReal⁻¹ * ∫ x in U.toSet, (φ.val i x - c₀) ^ 2)
    rw [Cube.volume_toSet, Cube.volume_toSet, hQside, hUside, ENNReal.toReal_pow,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hT0.le,
      ENNReal.toReal_ofReal (by positivity)]
    refine (mul_le_mul_of_nonneg_left hwL2 (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring
  exact ⟨w, hwg, hwsol, hl2⟩

/-- The slope `ξ` of (D8) for `w`, the remainder `h = w - ξ · x - φ_ξ`, and `|ξ| ≤ C Λ² W`. -/
theorem local_slope {c : Consts} (hc : c.IsValid) {Λ : ℝ} {sbar : Mat 2} {a : CoeffSpace 2}
    {φ σ : Potential} {X H : (Fin 2 → ℤ) → ℝ} (hom : IsHomSample c Λ sbar a φ σ X H)
    {y : Vec 2} {ϱ W K CA : ℝ} {mA : ℕ} {Q : Cube 2} (hQ0 : 0 < Q.side)
    (hX : 4 * X (nearest 1 y) ≤ ϱ) (hE2Q : ellipse (shape sbar) y (2 * ϱ) ⊆ Q.toSet)
    (hK0 : 0 ≤ K)
    (hdual : ∀ (s R : ℝ), IsAdmissible c.γ Λ (shape sbar) a y R → 0 < s → s ≤ R →
      ∀ w : H1Function (ellipse (shape sbar) y (2 * R)),
        IsWeakSol a.field (ellipse (shape sbar) y (2 * R)) w.grad → ∀ j : Fin 2,
          |∫ x, bump (shape sbar) s (x - y) * w.grad x j| ≤
            K * Λ ^ 2 * (R / s) ^ 2 *
              pairNorm a.field (ellipse (shape sbar) y (2 * R)) (solPair a.field w.grad))
    (hAvg : ∀ (e : Vec 2) (j : Fin 2),
      |∫ x, bump (shape sbar) (ϱ / 4) (x - y) * φ.gradAt e x j| ≤
        CA * Λ ^ mA * vecLen e * (X (nearest 1 y) / (ϱ / 4)) ^ c.κ)
    (hsmall : CA * Λ ^ mA * (X (nearest 1 y) / (ϱ / 4)) ^ c.κ ≤ 1 / 4)
    (w : H1Function Q.toSet) (hwsol : IsWeakSol a.field Q.toSet w.grad) (hW0 : 0 ≤ W)
    (hW2 : energyNorm a.field (ellipse (shape sbar) y (2 * ϱ)) w.grad ≤ W)
    (hWh : energyNorm a.field (ellipse (shape sbar) y (ϱ / 2)) w.grad ≤ W) :
    ∃ (ξ : Vec 2) (h : H1Function Q.toSet),
      (h.grad = fun x => w.grad x - (ξ + φ.gradAt ξ x)) ∧ IsWeakSol a.field Q.toSet h.grad ∧
      (∀ R : ℝ, X (nearest 1 y) ≤ R → R ≤ ϱ / 2 →
        energyNorm a.field (ellipse (shape sbar) y R) h.grad ≤
          c.C * (R / (2 * ϱ)) ^ (99 / 100 : ℝ) * W) ∧
      vecLen ξ ≤ 4 * K * Λ ^ 2 * (4 * (1 + c.C) * W) := by
  have hΛ1 := hom.isHomMatrix.one_le
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ1
  have hq := hom.isHomMatrix.isShape
  have hcC0 : 0 ≤ c.C := zero_le_one.trans hc.one_le_C
  set q := shape sbar with hqdef
  set X0 := X (nearest 1 y) with hX0
  have hX1 : 1 ≤ X0 := hom.one_le_X _
  have hX00 : 0 < X0 := one_pos.trans_le hX1
  have hϱ0 : 0 < ϱ := by linarith
  have h4X : 4 * X0 ≤ ϱ := hX
  have hEh : ellipse q y (ϱ / 2) ⊆ ellipse q y (2 * ϱ) :=
    ellipse_mono q y (by positivity) (by linarith)
  have hQcl := Q.isBounded.isCompact_closure
  set lin : Vec 2 → ℝ → H1Function Q.toSet := fun e d =>
    h1OfLoc (isH1Loc_affine e d) Q.isOpen hQcl (subset_univ _) with hlin
  set φH : Fin 2 → H1Function Q.toSet := fun l =>
    h1OfLoc (hom.isH1Loc l) Q.isOpen hQcl (subset_univ _) with hφH
  -- the regularity (D8)
  have hres : ∀ (f : H1Function Q.toSet) (R : ℝ), ellipse q y R ⊆ Q.toSet →
      ∃ f' : H1Function (ellipse q y R), f'.grad = f.grad := fun f R hR =>
    ⟨H1Function.ofLib (f.toLib.restrict (P1.isOpen_ellipse q y R) hR), rfl⟩
  obtain ⟨w2, hw2⟩ := hres w (2 * ϱ) hE2Q
  obtain ⟨ξ, hreg⟩ := hom.regularity y (2 * ϱ) (show 4 * X0 ≤ 2 * ϱ by linarith) w2
    (hw2 ▸ isWeakSol_mono hwsol hE2Q)
  set zξ : H1Function Q.toSet := H1Function.ofLib
    ((lin ξ 0).toLib + (ξ 0 • (φH 0).toLib + ξ 1 • (φH 1).toLib)) with hzξ
  have hzg : zξ.grad = fun x => ξ + φ.gradAt ξ x := by
    funext x
    change ξ + (ξ 0 • φ.grad 0 x + ξ 1 • φ.grad 1 x) = _
    simp [Potential.gradAt, Fin.sum_univ_two]
  set h : H1Function Q.toSet := H1Function.ofLib (w.toLib - zξ.toLib) with hh
  have hhg : h.grad = fun x => w.grad x - zξ.grad x := by
    change (w.toLib - zξ.toLib).grad = _
    rw [Homogenization.H1Function.sub_grad]
    rfl
  have hzsol : IsWeakSol a.field Q.toSet zξ.grad := by
    rw [hzg]
    exact isWeakSol_mono (hom.equation ξ) (subset_univ _)
  have hhsol : IsWeakSol a.field Q.toSet h.grad := by
    rw [hhg]
    exact isWeakSol_sub a hQ0 w.memLp_grad zξ.memLp_grad hwsol hzsol
  have hD8 : ∀ R : ℝ, X0 ≤ R → R ≤ ϱ / 2 → energyNorm a.field (ellipse q y R) h.grad ≤
      c.C * (R / (2 * ϱ)) ^ (99 / 100 : ℝ) * W := by
    intro R h1 h2
    have h3 := hreg R h1 (by linarith)
    rw [hw2] at h3
    have e : (fun x => w.grad x - ξ - φ.gradAt ξ x) = h.grad := by
      rw [hhg, hzg]
      funext x
      rw [sub_sub]
    rw [e] at h3
    have h4 : 0 ≤ R := hX00.le.trans h1
    exact h3.trans (mul_le_mul_of_nonneg_left hW2 (by positivity))
  -- the bound of `ξ`
  set Z := pairNorm a.field (ellipse q y (ϱ / 2)) (solPair a.field zξ.grad) with hZ
  have hZle : Z ≤ 4 * (1 + c.C) * W := by
    have hsub : ellipse q y (ϱ / 2) ⊆ Q.toSet := hEh.trans hE2Q
    rw [hZ, pairNorm_solPair a hQ0 hsub]
    have e : zξ.grad = fun x => w.grad x - h.grad x := by
      rw [hhg]
      funext x
      rw [sub_sub_cancel]
    have h1 := energyNorm_sub_le a hQ0 hsub w.memLp_grad h.memLp_grad
    rw [← e] at h1
    have h2 : energyNorm a.field (ellipse q y (ϱ / 2)) h.grad ≤ c.C * W := by
      refine (hD8 (ϱ / 2) (by linarith) le_rfl).trans ?_
      have h3 : (ϱ / 2 / (2 * ϱ)) ^ (99 / 100 : ℝ) ≤ 1 := by
        refine Real.rpow_le_one (by positivity) ?_ (by norm_num)
        rw [div_le_one (by positivity)]
        linarith
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hcC0 h3) hW0
    have hs2 : √2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    refine (mul_le_mul hs2 (h1.trans (mul_le_mul_of_nonneg_left (add_le_add hWh h2)
      two_pos.le)) (Real.sqrt_nonneg _) two_pos.le).trans (le_of_eq ?_)
    ring
  have hξ : vecLen ξ ≤ 4 * K * Λ ^ 2 * (4 * (1 + c.C) * W) := by
    have hξj : ∀ j : Fin 2, |ξ j| ≤ K * Λ ^ 2 * Z + vecLen ξ / 4 := by
      intro j
      have hs : 0 < ϱ / 4 := by positivity
      have hXs : X0 ≤ ϱ / 4 := by linarith
      obtain ⟨z2, hz2⟩ := hres zξ (2 * (ϱ / 4)) (by
        rw [show 2 * (ϱ / 4) = ϱ / 2 by ring]; exact hEh.trans hE2Q)
      have h1 := hdual (ϱ / 4) (ϱ / 4) (hom.admissible y _ hXs) hs le_rfl z2
        (hz2 ▸ isWeakSol_mono hzsol (by
          rw [show 2 * (ϱ / 4) = ϱ / 2 by ring]; exact hEh.trans hE2Q)) j
      rw [div_self hs.ne', one_pow, mul_one, hz2,
        show 2 * (ϱ / 4) = ϱ / 2 by ring, ← hZ] at h1
      have h3 : |∫ x, bump q (ϱ / 4) (x - y) * φ.gradAt ξ x j| ≤ vecLen ξ / 4 := by
        have h5 := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ vecLen ξ from Real.sqrt_nonneg _)
        refine (hAvg ξ j).trans (le_of_eq_of_le ?_ (h5.trans (le_of_eq (by ring))))
        ring
      have hint : Integrable fun x => bump q (ϱ / 4) (x - y) * φ.gradAt ξ x j := by
        refine integrable_bump_mul hq hs ?_
        have : IsFiniteMeasure (volume.restrict (ellipse q y (ϱ / 4))) :=
          isFiniteMeasure_restrict.2 (isBounded_ellipse hq y _).measure_lt_top.ne
        simp only [gradAt_apply]
        exact ((((memLp_ellipse hq (hom.isH1Loc 0) y _).2.eval j).integrable
          one_le_two).const_mul _).add
            ((((memLp_ellipse hq (hom.isH1Loc 1) y _).2.eval j).integrable
              one_le_two).const_mul _)
      have h6 : ∫ x, bump q (ϱ / 4) (x - y) * zξ.grad x j =
          ξ j + ∫ x, bump q (ϱ / 4) (x - y) * φ.gradAt ξ x j := by
        have i1 : Integrable fun x => bump q (ϱ / 4) (x - y) * ξ j :=
          ((P7.integrable_bump hq hs).comp_sub_right y).mul_const _
        simp only [hzg, Pi.add_apply, mul_add]
        rw [integral_add i1 hint, integral_mul_const,
          integral_sub_right_eq_self (fun x => bump q (ϱ / 4) x) y,
          P7.integral_bump hq hs, one_mul]
      rw [h6] at h1
      calc |ξ j| = |(ξ j + ∫ x, bump q (ϱ / 4) (x - y) * φ.gradAt ξ x j) -
            ∫ x, bump q (ϱ / 4) (x - y) * φ.gradAt ξ x j| := by rw [add_sub_cancel_right]
        _ ≤ _ := (abs_sub _ _).trans (add_le_add h1 h3)
    have hlen : vecLen ξ ≤ |ξ 0| + |ξ 1| := by
      unfold vecLen
      rw [Real.sqrt_le_left (by positivity)]
      simp only [vecNormSq, vecDot, Fin.sum_univ_two]
      nlinarith [mul_nonneg (abs_nonneg (ξ 0)) (abs_nonneg (ξ 1)), abs_mul_abs_self (ξ 0),
        abs_mul_abs_self (ξ 1)]
    have h1 : vecLen ξ ≤ 4 * K * Λ ^ 2 * Z := by linarith [hξj 0, hξj 1]
    exact h1.trans (mul_le_mul_of_nonneg_left hZle (by positivity))
  exact ⟨ξ, h, hhg.trans (by rw [hzg]), hhsol, hD8, hξ⟩

/-- The column `i` of `G` and of `F`: `u_e = e' · x + φ_{e'} - h` up to a constant, with `e' = e -
ξ`. -/
theorem local_entries {c : Consts} (hc : c.IsValid) {Λ : ℝ} {sbar : Mat 2} {a : CoeffSpace 2}
    {φ σ : Potential} {X H : (Fin 2 → ℤ) → ℝ} (hom : IsHomSample c Λ sbar a φ σ X H)
    (hgrφ : HasGrowth (shape sbar) φ) (hgrσ : HasGrowth (shape sbar) σ)
    {y : Vec 2} {r ϱ W K CA Cμ : ℝ} {mA : ℕ} {Q : Cube 2} (hQ0 : 0 < Q.side) (hr : 0 < r)
    (hX : 4 * X (nearest 1 y) ≤ ϱ) (hE2Q : ellipse (shape sbar) y (2 * ϱ) ⊆ Q.toSet)
    (hK0 : 0 ≤ K) (hCA0 : 0 < CA) (hW0 : 0 ≤ W)
    (hdual : ∀ (s R : ℝ), IsAdmissible c.γ Λ (shape sbar) a y R → 0 < s → s ≤ R →
      ∀ w : H1Function (ellipse (shape sbar) y (2 * R)),
        IsWeakSol a.field (ellipse (shape sbar) y (2 * R)) w.grad → ∀ j : Fin 2,
          |∫ x, bump (shape sbar) s (x - y) * w.grad x j| ≤
              K * Λ ^ 2 * (R / s) ^ 2 *
                pairNorm a.field (ellipse (shape sbar) y (2 * R)) (solPair a.field w.grad) ∧
            |∫ x, bump (shape sbar) s (x - y) * matVecMul (a.field x) (w.grad x) j| ≤
              K * Λ ^ 2 * (R / s) ^ 2 *
                pairNorm a.field (ellipse (shape sbar) y (2 * R)) (solPair a.field w.grad))
    (hAvg : ∀ (s : ℝ) (e : Vec 2) (j : Fin 2), ϱ / 4 < s →
      |∫ x, bump (shape sbar) s (x - y) * φ.gradAt e x j| +
        |∫ x, bump (shape sbar) s (x - y) * fluxError a.field sbar φ e x j| ≤
          CA * Λ ^ mA * vecLen e)
    (hmom : IntegrableOn (fun s => 1 + s / r + (r / s) ^ 2) (Ioc 0 (ϱ / 4)) (mixLaw r) ∧
      ∫ s in Ioc 0 (ϱ / 4), (1 + s / r + (r / s) ^ 2) ∂(mixLaw r) ≤ Cμ)
    (h : H1Function Q.toSet) (hhsol : IsWeakSol a.field Q.toSet h.grad)
    (hD8 : ∀ R : ℝ, X (nearest 1 y) ≤ R → R ≤ ϱ / 2 →
      energyNorm a.field (ellipse (shape sbar) y R) h.grad ≤
        c.C * (R / (2 * ϱ)) ^ (99 / 100 : ℝ) * W)
    {e' : Vec 2} {du : Vec 2 → Vec 2}
    (hu_eq : ∀ x, du x = e' + φ.gradAt e' x - h.grad x) (j : Fin 2) :
    |(∫ x, truncKernel (shape sbar) r ϱ (x - y) * du x j) -
        (e' j + matVecMul (heatGrad (shape sbar) r φ y) e' j)| ≤
      (2 + CA) * Λ ^ (mA + 1) * vecLen e' * (mixLaw r).real (Ioi (ϱ / 4)) +
        K * Λ ^ 2 * (2 * c.C * W) * (max r (X (nearest 1 y)) / ϱ) ^ (99 / 100 : ℝ) *
          (max r (X (nearest 1 y)) / r) ^ 2 * Cμ ∧
    |(∫ x, truncKernel (shape sbar) r ϱ (x - y) * matVecMul (a.field x) (du x) j) -
        (matVecMul sbar e' j +
          matVecMul (rot * heatGrad (shape sbar) r σ y) e' j)| ≤
      (2 + CA) * Λ ^ (mA + 1) * vecLen e' * (mixLaw r).real (Ioi (ϱ / 4)) +
        K * Λ ^ 2 * (2 * c.C * W) * (max r (X (nearest 1 y)) / ϱ) ^ (99 / 100 : ℝ) *
          (max r (X (nearest 1 y)) / r) ^ 2 * Cμ := by
  have hΛ1 := hom.isHomMatrix.one_le
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ1
  have hq := hom.isHomMatrix.isShape
  have hcC0 : 0 ≤ c.C := zero_le_one.trans hc.one_le_C
  have hκ := hc.κ_pos
  set q := shape sbar with hqdef
  set X0 := X (nearest 1 y) with hX0
  have hX1 : 1 ≤ X0 := hom.one_le_X _
  have hX00 : 0 < X0 := one_pos.trans_le hX1
  set Y := max r X0 with hY
  have hY0 : 0 < Y := lt_max_of_lt_left hr
  have hϱ0 : 0 < ϱ := by linarith
  have h4X : 4 * X0 ≤ ϱ := hX
  have hEh : ellipse q y (ϱ / 2) ⊆ ellipse q y (2 * ϱ) :=
    ellipse_mono q y (by positivity) (by linarith)
  have hE4Q : ellipse q y (ϱ / 4) ⊆ Q.toSet :=
    (ellipse_mono q y (by positivity) (by linarith)).trans hE2Q
  have hres : ∀ (f : H1Function Q.toSet) (R : ℝ), ellipse q y R ⊆ Q.toSet →
      ∃ f' : H1Function (ellipse q y R), f'.grad = f.grad := fun f R hR =>
    ⟨H1Function.ofLib (f.toLib.restrict (P1.isOpen_ellipse q y R) hR), rfl⟩
  -- the part `h`
  set Mh : ℝ := K * Λ ^ 2 * (2 * c.C * W) * (Y / ϱ) ^ (99 / 100 : ℝ) * (Y / r) ^ 2 with hMh
  have hMh0 : 0 ≤ Mh := by positivity
  have hhb : ∀ s ∈ Ioc 0 (ϱ / 4),
      |∫ x, bump q s (x - y) * h.grad x j| ≤ Mh * (1 + s / r + (r / s) ^ 2) ∧
        |∫ x, bump q s (x - y) * matVecMul (a.field x) (h.grad x) j| ≤
          Mh * (1 + s / r + (r / s) ^ 2) := by
    intro s hs
    set R := max s X0 with hR
    have hs0 : 0 < s := hs.1
    have hR0 : 0 < R := lt_max_of_lt_left hs0
    have hRϱ : R ≤ ϱ / 4 := max_le hs.2 (by linarith)
    have hsub : ellipse q y (2 * R) ⊆ Q.toSet :=
      (ellipse_mono q y (by positivity) (by linarith : 2 * R ≤ ϱ / 2)).trans (hEh.trans hE2Q)
    obtain ⟨h2, hh2⟩ := hres h (2 * R) hsub
    have h1 := hdual s R (hom.admissible y R (le_max_right _ _)) hs0
      (le_max_left _ _) h2 (hh2 ▸ isWeakSol_mono hhsol hsub) j
    rw [hh2, pairNorm_solPair a hQ0 hsub] at h1
    have h3 := hD8 (2 * R) (by linarith [le_max_right s X0]) (by linarith)
    have e : 2 * R / (2 * ϱ) = R / ϱ := mul_div_mul_left _ _ two_ne_zero
    rw [e] at h3
    have hs2 : √2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have h4 : K * Λ ^ 2 * (R / s) ^ 2 *
          (√2 * energyNorm a.field (ellipse q y (2 * R)) h.grad) ≤
        Mh * (1 + s / r + (r / s) ^ 2) := by
      have h5 := ratio_le (a := 99 / 100) (X := X0) (r := r) (s := s) (ϱ := ϱ) (by norm_num)
        (by norm_num) hX00 hr hs0 hϱ0
      rw [← hR, ← hY] at h5
      calc K * Λ ^ 2 * (R / s) ^ 2 *
            (√2 * energyNorm a.field (ellipse q y (2 * R)) h.grad)
          ≤ K * Λ ^ 2 * (R / s) ^ 2 * (2 * (c.C * (R / ϱ) ^ (99 / 100 : ℝ) * W)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul hs2 h3 (Real.sqrt_nonneg _)
              two_pos.le) (by positivity)
        _ = K * Λ ^ 2 * (2 * c.C * W) * ((R / s) ^ 2 * (R / ϱ) ^ (99 / 100 : ℝ)) := by ring
        _ ≤ K * Λ ^ 2 * (2 * c.C * W) * ((Y / ϱ) ^ (99 / 100 : ℝ) * (Y / r) ^ 2 *
              (1 + s / r + (r / s) ^ 2)) := mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = _ := by rw [hMh]; ring
    exact ⟨h1.1.trans h4, h1.2.trans h4⟩
  have hQfin : IsFiniteMeasure (volume.restrict Q.toSet) :=
    isFiniteMeasure_restrict.2 Q.volume_ne_top
  have hhi : IntegrableOn (fun x => h.grad x j) Q.toSet :=
    (h.memLp_grad.eval j).integrable one_le_two
  have hhfi : IntegrableOn (fun x => matVecMul (a.field x) (h.grad x) j) Q.toSet :=
    ((memLp_flux a hQ0 h.memLp_grad).eval j).integrable one_le_two
  have hIh := abs_integral_truncKernel_le (ϱ := ϱ) hq hr hE4Q Q.measurableSet hhi hMh0
    hmom (fun s hs => (hhb s hs).1)
  have hIhf := abs_integral_truncKernel_le (ϱ := ϱ) hq hr hE4Q Q.measurableSet hhfi hMh0
    hmom (fun s hs => (hhb s hs).2)
  -- the tails
  set Bt : ℝ := (2 + CA) * Λ ^ (mA + 1) * vecLen e' with hBt
  have he'0 : 0 ≤ vecLen e' := Real.sqrt_nonneg _
  have hBt0 : 0 ≤ Bt := by positivity
  have he'l : ∀ l, |e' l| ≤ vecLen e' := fun l => by
    refine Real.abs_le_sqrt ?_
    simp only [vecNormSq, vecDot, Fin.sum_univ_two, sq]
    fin_cases l
    · exact le_add_of_nonneg_right (mul_self_nonneg _)
    · exact le_add_of_nonneg_left (mul_self_nonneg _)
  have hΛpow : Λ ^ mA ≤ Λ ^ (mA + 1) := pow_le_pow_right₀ hΛ1 (Nat.le_succ _)
  have hsumφ : (fun x => ∑ k, ∑ l, (if k = j then e' l else 0) * φ.grad l x k) =
      fun x => φ.gradAt e' x j := by
    funext x
    rw [gradAt_apply]
    fin_cases j <;> simp [Fin.sum_univ_two]
  have hsumσ : (fun x => ∑ k, ∑ l, (rot j k * e' l) * σ.grad l x k) =
      fun x => matVecMul rot (σ.gradAt e' x) j := by
    funext x
    simp only [matVecMul, gradAt_apply, Fin.sum_univ_two]
    ring
  have hTφ := abs_integral_truncKernel_sub_le (ϱ := ϱ) (y := y) hq hgrφ hr hϱ0 hE4Q
    Q.measurableSet Q.isBounded (e' j) (fun k l => if k = j then e' l else 0) (B := Bt) (by
      intro s hs
      rw [congrArg (fun g : Vec 2 → ℝ => ∫ x, bump q s (x - y) * g x) hsumφ]
      refine (abs_add_le _ _).trans ?_
      have h1 := (le_add_of_nonneg_right (abs_nonneg _)).trans (hAvg s e' j hs)
      refine (add_le_add (he'l j) h1).trans ?_
      have h2 : (1 : ℝ) ≤ Λ ^ (mA + 1) := one_le_pow₀ hΛ1
      have h3 : CA * Λ ^ mA * vecLen e' ≤ CA * Λ ^ (mA + 1) * vecLen e' := by gcongr
      have h4 : vecLen e' ≤ Λ ^ (mA + 1) * vecLen e' := le_mul_of_one_le_left he'0 h2
      have h5 : 0 ≤ Λ ^ (mA + 1) * vecLen e' := by positivity
      rw [hBt]
      nlinarith)
  have hstream : ∀ᵐ x ∂volume, matVecMul (a.field x) (e' + φ.gradAt e' x) j =
      matVecMul sbar e' j + matVecMul rot (σ.gradAt e' x) j := by
    filter_upwards [hom.stream e'] with x hx
    have h1 := congrFun hx j
    unfold fluxError at h1
    rw [Pi.sub_apply] at h1
    linarith
  have hTσ := abs_integral_truncKernel_sub_le (ϱ := ϱ) (y := y) hq hgrσ hr hϱ0 hE4Q
    Q.measurableSet Q.isBounded (matVecMul sbar e' j) (fun k l => rot j k * e' l) (B := Bt) (by
      intro s hs
      rw [congrArg (fun g : Vec 2 → ℝ => ∫ x, bump q s (x - y) * g x) hsumσ]
      refine (abs_add_le _ _).trans ?_
      have h0 : ∫ x, bump q s (x - y) * matVecMul rot (σ.gradAt e' x) j =
          ∫ x, bump q s (x - y) * fluxError a.field sbar φ e' x j := by
        refine integral_congr_ae ?_
        filter_upwards [hom.stream e'] with x hx
        rw [hx]
      rw [h0]
      have h1 := (le_add_of_nonneg_left (abs_nonneg _)).trans (hAvg s e' j hs)
      have h2 : |matVecMul sbar e' j| ≤ 2 * Λ * vecLen e' := by
        simp only [matVecMul, Fin.sum_univ_two]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have h3 := mul_le_mul (abs_entry_le hom.isHomMatrix j 0) (he'l 0) (abs_nonneg _)
          hΛ0.le
        have h4 := mul_le_mul (abs_entry_le hom.isHomMatrix j 1) (he'l 1) (abs_nonneg _)
          hΛ0.le
        linarith
      refine (add_le_add h2 h1).trans ?_
      have h3 : CA * Λ ^ mA * vecLen e' ≤ CA * Λ ^ (mA + 1) * vecLen e' := by gcongr
      have h4 : Λ * vecLen e' ≤ Λ ^ (mA + 1) * vecLen e' :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ hΛ1 (Nat.succ_ne_zero _)) he'0
      rw [hBt]
      nlinarith)
  have hsplit : ∀ (g₀ g₁' g₂ : Vec 2 → ℝ), IntegrableOn g₁' Q.toSet → IntegrableOn g₂ Q.toSet →
      (∀ᵐ x ∂volume, g₀ x = g₁' x - g₂ x) → ∀ z : ℝ,
      |(∫ x, truncKernel q r ϱ (x - y) * Q.toSet.indicator g₁' x) - z| ≤
        Bt * (mixLaw r).real (Ioi (ϱ / 4)) →
      |∫ x, truncKernel q r ϱ (x - y) * Q.toSet.indicator g₂ x| ≤ Mh * Cμ →
        |(∫ x, truncKernel q r ϱ (x - y) * g₀ x) - z| ≤
          Bt * (mixLaw r).real (Ioi (ϱ / 4)) + Mh * Cμ := by
    intro g₀ g₁' g₂ i1 i2 he z b1 b2
    have j1 := (integral_truncKernel_mul (ϱ := ϱ) hq hr y
      ((integrable_indicator_iff Q.measurableSet).2 i1)).1
    have j2 := (integral_truncKernel_mul (ϱ := ϱ) hq hr y
      ((integrable_indicator_iff Q.measurableSet).2 i2)).1
    have e : ∫ x, truncKernel q r ϱ (x - y) * g₀ x =
        (∫ x, truncKernel q r ϱ (x - y) * Q.toSet.indicator g₁' x) -
          ∫ x, truncKernel q r ϱ (x - y) * Q.toSet.indicator g₂ x := by
      rw [integral_truncKernel_indicator hE4Q, ← integral_sub j1 j2]
      refine integral_congr_ae ?_
      filter_upwards [he] with x hx
      by_cases hxQ : x ∈ Q.toSet
      · simp only [indicator_of_mem hxQ, hx, mul_sub]
      · simp only [indicator_of_notMem hxQ, mul_zero, sub_zero]
    rw [e, sub_right_comm]
    exact (abs_sub _ _).trans (add_le_add b1 b2)
  constructor
  · have h1 := hTφ.2
    have h2 : ∑ k, ∑ l, (if k = j then e' l else 0) * heatGrad q r φ y k l =
        matVecMul (heatGrad q r φ y) e' j := by
      simp only [matVecMul, Fin.sum_univ_two]
      fin_cases j <;> simp [mul_comm]
    rw [h2] at h1
    refine hsplit (fun x => du x j) _ (fun x => h.grad x j) hTφ.1 hhi
      (ae_of_all _ fun x => ?_) _ h1 hIh
    have h3 := congrFun hsumφ x
    rw [hu_eq x, h3]
    rfl
  · have h1 := hTσ.2
    have h2 : ∑ k, ∑ l, (rot j k * e' l) * heatGrad q r σ y k l =
        matVecMul (rot * heatGrad q r σ y) e' j := by
      simp only [matVecMul, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    rw [h2] at h1
    refine hsplit (fun x => matVecMul (a.field x) (du x) j) _
      (fun x => matVecMul (a.field x) (h.grad x) j) hTσ.1 hhfi ?_ _ h1 hIhf
    filter_upwards [hstream] with x hx
    have h3 := congrFun hsumσ x
    have h4 : matVecMul (a.field x) (du x) j =
        matVecMul (a.field x) (e' + φ.gradAt e' x) j -
          matVecMul (a.field x) (h.grad x) j := by
      rw [hu_eq x]
      simp only [matVecMul, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [h4, hx, h3]

theorem vecLen_single_sub_le (i : Fin 2) {ξ : Vec 2} {Cξ ω L : ℝ}
    (hξ : vecLen ξ ≤ Cξ * L * ω) (hC : 0 ≤ Cξ) (hω : 0 ≤ ω) (hL : 1 ≤ L) :
    vecLen (Pi.single i 1 - ξ) ≤ (1 + Cξ) * L * (1 + ω) := by
  have h3 : vecLen (Pi.single i 1 - ξ) ≤ 1 + vecLen ξ := by
    have h4 : ∀ v : Vec 2, vecLen v = ‖WithLp.toLp 2 v‖ := fun v => by
      unfold vecLen
      rw [← norm_toLp_sq, Real.sqrt_sq (norm_nonneg _)]
    have h5 : vecLen (Pi.single i 1 : Vec 2) = 1 := by
      unfold vecLen
      fin_cases i <;> simp [vecNormSq, vecDot, Fin.sum_univ_two]
    refine le_trans ?_ (add_le_add h5.le le_rfl)
    rw [h4, h4, h4, WithLp.toLp_sub]
    exact norm_sub_le _ _
  refine h3.trans ((add_le_add le_rfl hξ).trans ?_)
  have h7 : 0 ≤ Cξ * L := mul_nonneg hC (zero_le_one.trans hL)
  nlinarith [mul_nonneg h7 hω, mul_nonneg (sub_nonneg.2 hL) hω,
    mul_nonneg hC (zero_le_one.trans hL)]

/-- The tail and the part `h` of one column are within the bound of `l:local`. -/
theorem column_arith {Λ K cC Cc Cμ CA Cξ M ω V Z R v μ : ℝ} {mA p : ℕ} (hΛ : 1 ≤ Λ)
    (hK : 0 ≤ K) (hcC : 0 ≤ cC) (hCc : 0 ≤ Cc) (hCμ : 0 ≤ Cμ) (hCA : 0 ≤ CA) (hCξ : 0 ≤ Cξ)
    (hM : 0 ≤ M) (hω : 0 ≤ ω) (hZ : 0 ≤ Z) (hR : 0 ≤ R)
    (hv : v ≤ (1 + Cξ) * Λ ^ (p + 3) * (1 + ω)) (hμ0 : 0 ≤ μ) (hμ : μ ≤ M * R) :
    (2 + CA) * Λ ^ (mA + 1) * v * μ +
        K * Λ ^ 2 * (2 * cC * (48 * (6 * Cc) * Λ ^ (p + 1) * ω)) * Z * V ^ 2 * Cμ ≤
      (K * (2 * cC) * (48 * (6 * Cc)) * Cμ + (2 + CA) * (1 + Cξ) * M) * Λ ^ (mA + p + 4) *
        (V ^ 2 * Z * ω + (1 + ω) * R) := by
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  set AH := K * (2 * cC) * (48 * (6 * Cc)) * Cμ with hAH
  set AT := (2 + CA) * (1 + Cξ) * M with hAT
  have hAH0 : 0 ≤ AH := by positivity
  have hAT0 : 0 ≤ AT := by positivity
  have htail : (2 + CA) * Λ ^ (mA + 1) * v * μ ≤ AT * Λ ^ (mA + p + 4) * ((1 + ω) * R) := by
    calc (2 + CA) * Λ ^ (mA + 1) * v * μ
        ≤ (2 + CA) * Λ ^ (mA + 1) * ((1 + Cξ) * Λ ^ (p + 3) * (1 + ω)) * (M * R) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hv (by positivity)) hμ hμ0 (by positivity)
      _ = _ := by
          rw [hAT, show mA + p + 4 = (mA + 1) + (p + 3) by omega, pow_add Λ (mA + 1)]
          ring
  have hh : K * Λ ^ 2 * (2 * cC * (48 * (6 * Cc) * Λ ^ (p + 1) * ω)) * Z * V ^ 2 * Cμ ≤
      AH * Λ ^ (mA + p + 4) * (V ^ 2 * Z * ω) := by
    have h2 : Λ ^ (p + 3) ≤ Λ ^ (mA + p + 4) := pow_le_pow_right₀ hΛ (by omega)
    have e : K * Λ ^ 2 * (2 * cC * (48 * (6 * Cc) * Λ ^ (p + 1) * ω)) * Z * V ^ 2 * Cμ =
        AH * Λ ^ (p + 3) * (V ^ 2 * Z * ω) := by
      rw [hAH]
      ring
    rw [e]
    gcongr
  refine (add_le_add htail hh).trans ?_
  have h1 : 0 ≤ V ^ 2 * Z * ω := by positivity
  have h2 : 0 ≤ (1 + ω) * R := by positivity
  have h3 : 0 ≤ Λ ^ (mA + p + 4) := by positivity
  nlinarith [mul_nonneg (mul_nonneg hAT0 h3) h1, mul_nonneg (mul_nonneg hAH0 h3) h2]

/-- The inclusions and the two volumes that the localization compares: `n + Q_T ⊂ U_k` with its
closure, `E_{2ϱ}(y) ⊂ n + Q_{T/9}`, `|E_{ϱ/2}| ≥ (ϱ/2)²`. -/
theorem local_geometry {Λ ϱ T : ℝ} {q : Mat 2} {y : Vec 2} {Q U : Cube 2} (hΛ1 : 1 ≤ Λ)
    (hq : IsShape q Λ) (hϱ2 : 2 ≤ ϱ) (hT1 : 72 * Λ * ϱ ≤ T) (hT2 : T < 216 * Λ * ϱ)
    (hQside : Q.side = T) (hUside : U.side = 3 * T)
    (hQc : ∀ i, Q.center i = (nearest 1 y i : ℝ))
    (hUc : ∀ i, U.center i = T * (nearest T y i : ℝ)) :
    closure Q.toSet ⊆ U.toSet ∧
      (⟨Q.center, Q.side / 9⟩ : Cube 2).toSet ⊆ Q.toSet ∧
      ellipse q y (2 * ϱ) ⊆ (⟨Q.center, Q.side / 9⟩ : Cube 2).toSet ∧
      (ϱ / 2) ^ 2 ≤ volume.real (ellipse q y (ϱ / 2)) ∧
      volume.real (⟨Q.center, Q.side / 9⟩ : Cube 2).toSet ≤ (48 * Λ) ^ 2 * (ϱ / 2) ^ 2 := by
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ1
  have hϱ0 : 0 < ϱ := by linarith
  have hΛϱ : ϱ ≤ Λ * ϱ := le_mul_of_one_le_left hϱ0.le hΛ1
  have hTϱ : 72 * Λ * ϱ ≤ T := hT1
  have hTbig : ϱ ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hQ0 : 0 < Q.side := hQside ▸ hT0
  set n := nearest 1 y with hn
  set k := nearest T y with hk
  set Qs : Cube 2 := ⟨Q.center, Q.side / 9⟩ with hQs
  have hyn : ∀ i, |y i - (n i : ℝ)| ≤ 1 / 2 := fun i => by
    have := abs_sub_nearest_le one_pos y i
    simpa only [one_mul] using this
  have hyk : ∀ i, |y i - T * (k i : ℝ)| ≤ T / 2 := abs_sub_nearest_le hT0 y
  have hclQ : closure Q.toSet ⊆ U.toSet := by
    have h1 : closure Q.toSet ⊆ {x | ∀ i, |x i - (n i : ℝ)| ≤ T / 2} := by
      refine closure_minimal (fun x hx i => ?_) ?_
      · have h := hx i
        rw [hQc, hQside] at h
        rw [abs_le]
        constructor <;> linarith [h.1, h.2]
      · rw [Set.ofPred_forall]
        exact isClosed_iInter fun i =>
          isClosed_le ((continuous_apply i).sub continuous_const).abs continuous_const
    intro x hx i
    have h2 := abs_le.1 (h1 hx i)
    have h3 := abs_le.1 (hyn i)
    have h4 := abs_le.1 (hyk i)
    rw [hUc, hUside]
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  have hQsQ : Qs.toSet ⊆ Q.toSet := by
    intro x hx i
    have h := hx i
    simp only [hQs] at h
    constructor <;> linarith [h.1, h.2]
  have hE2 : ellipse q y (2 * ϱ) ⊆ Qs.toSet := by
    intro x hx i
    have h1 := abs_le.1 (P3.abs_sub_le_of_mem_ellipse hq hΛ0.le (by positivity) hx i)
    have h2 := abs_le.1 (hyn i)
    change Q.center i - Q.side / 9 / 2 < x i ∧ x i < Q.center i + Q.side / 9 / 2
    rw [hQc, hQside]
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  -- the volumes
  have hbox : (⟨y, ϱ / 2⟩ : Cube 2).toSet ⊆ ellipse q y (ϱ / 2) := by
    intro x hx
    rw [P3.mem_ellipse_iff q y x (by positivity)]
    refine (P3.norm_inv_mulVec_le hq _).trans_lt ?_
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    have h : ∀ i, (x - y) i * (x - y) i ≤ ϱ / 4 * (ϱ / 4) := fun i => by
      have h := hx i
      refine mul_self_le_mul_self_of_le_of_neg_le ?_ ?_ <;>
        simp only [Pi.sub_apply] <;> linarith [h.1, h.2]
    rw [norm_toLp_sq, vecNormSq, vecDot, Fin.sum_univ_two]
    nlinarith [h 0, h 1]
  have hvolh : (ϱ / 2) ^ 2 ≤ volume.real (ellipse q y (ϱ / 2)) := by
    refine le_of_eq_of_le ?_
      (measureReal_mono hbox (isBounded_ellipse hq y _).measure_lt_top.ne)
    rw [measureReal_def, Cube.volume_toSet, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (show (0 : ℝ) ≤ ϱ / 2 by positivity)]
  have hvolQs : volume.real Qs.toSet ≤ (48 * Λ) ^ 2 * (ϱ / 2) ^ 2 := by
    rw [measureReal_def, Cube.volume_toSet, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (show (0 : ℝ) ≤ Qs.side by change 0 ≤ Q.side / 9; positivity),
      ← mul_pow]
    refine pow_le_pow_left₀ (by change 0 ≤ Q.side / 9; positivity) ?_ 2
    change Q.side / 9 ≤ 48 * Λ * (ϱ / 2)
    rw [hQside]
    linarith
  exact ⟨hclQ, hQsQ, hE2, hvolh, hvolQs⟩

/-- One column of `l:local`: the slope `ξ` of (D8) for `w = e · (x - y_k) + φ_e - c - u_e`, its
bound, and the two columns of `G` and `F`. -/
theorem local_column {c : Consts} (hc : c.IsValid) {Λ : ℝ} {sbar : Mat 2} {a : CoeffSpace 2}
    {φ σ : Potential} {X H : (Fin 2 → ℤ) → ℝ} (hom : IsHomSample c Λ sbar a φ σ X H)
    (hgrφ : HasGrowth (shape sbar) φ) (hgrσ : HasGrowth (shape sbar) σ)
    {y : Vec 2} {r ϱ T Cc K CA Cμ : ℝ} {mA p : ℕ} {Q U : Cube 2} {k : Fin 2 → ℤ} {i : Fin 2}
    {u : Vec 2 → ℝ} {du : Vec 2 → Vec 2}
    (hu : IsLocalProjection U.toSet a (fun x => x i - T * k i) u du)
    (hT0 : 0 < T) (hr : 0 < r) (hϱ2 : 2 ≤ ϱ) (h4X : 4 * X (nearest 1 y) ≤ ϱ)
    (hQside : Q.side = T) (hUside : U.side = 3 * T) (hclQ : closure Q.toSet ⊆ U.toSet)
    (hU : U = localCube T (nearest T y))
    (hQsQ : (⟨Q.center, Q.side / 9⟩ : Cube 2).toSet ⊆ Q.toSet)
    (hE2 : ellipse (shape sbar) y (2 * ϱ) ⊆ (⟨Q.center, Q.side / 9⟩ : Cube 2).toSet)
    (hvolh : (ϱ / 2) ^ 2 ≤ volume.real (ellipse (shape sbar) y (ϱ / 2)))
    (hvolQs : volume.real (⟨Q.center, Q.side / 9⟩ : Cube 2).toSet ≤
      (48 * Λ) ^ 2 * (ϱ / 2) ^ 2)
    (hCc0 : 0 ≤ Cc) (hp : 1 / (1 - c.γ) ≤ p)
    (hCacc : ∀ w : H1Function Q.toSet, IsWeakSol a.field Q.toSet w.grad → ∀ c₀ : ℝ,
      energyNorm a.field (Cube.toSet ⟨Q.center, Q.side / 9⟩) w.grad ≤
        Cc * Λ ^ (1 / (1 - c.γ)) * Q.side⁻¹ * l2Norm Q.toSet fun x => w.toFun x - c₀)
    (hK0 : 0 ≤ K) (hCA0 : 0 < CA)
    (hdual : ∀ (s R : ℝ), IsAdmissible c.γ Λ (shape sbar) a y R → 0 < s → s ≤ R →
      ∀ w : H1Function (ellipse (shape sbar) y (2 * R)),
        IsWeakSol a.field (ellipse (shape sbar) y (2 * R)) w.grad → ∀ j : Fin 2,
          |∫ x, bump (shape sbar) s (x - y) * w.grad x j| ≤
              K * Λ ^ 2 * (R / s) ^ 2 *
                pairNorm a.field (ellipse (shape sbar) y (2 * R)) (solPair a.field w.grad) ∧
            |∫ x, bump (shape sbar) s (x - y) * matVecMul (a.field x) (w.grad x) j| ≤
              K * Λ ^ 2 * (R / s) ^ 2 *
                pairNorm a.field (ellipse (shape sbar) y (2 * R)) (solPair a.field w.grad))
    (hAvg : ∀ (s : ℝ) (e : Vec 2) (j : Fin 2), 0 < s → X (nearest 1 y) ≤ s →
      |∫ x, bump (shape sbar) s (x - y) * φ.gradAt e x j| +
        |∫ x, bump (shape sbar) s (x - y) * fluxError a.field sbar φ e x j| ≤
          CA * Λ ^ mA * vecLen e * (X (nearest 1 y) / s) ^ c.κ)
    (hmom : IntegrableOn (fun s => 1 + s / r + (r / s) ^ 2) (Ioc 0 (ϱ / 4)) (mixLaw r) ∧
      ∫ s in Ioc 0 (ϱ / 4), (1 + s / r + (r / s) ^ 2) ∂(mixLaw r) ≤ Cμ)
    (hsmall : CA * Λ ^ mA * (X (nearest 1 y) / (ϱ / 4)) ^ c.κ ≤ 1 / 4) :
    ∃ ξ : Vec 2, vecLen ξ ≤ 4 * K * (4 * (1 + c.C)) * (48 * (6 * Cc)) * Λ ^ (p + 3) *
        localOsc T φ y ∧ ∀ j : Fin 2,
      |(∫ x, truncKernel (shape sbar) r ϱ (x - y) * du x j) -
          ((Pi.single i 1 - ξ : Vec 2) j +
            matVecMul (heatGrad (shape sbar) r φ y) (Pi.single i 1 - ξ) j)| ≤
        (2 + CA) * Λ ^ (mA + 1) * vecLen (Pi.single i 1 - ξ) *
            (mixLaw r).real (Ioi (ϱ / 4)) +
          K * Λ ^ 2 * (2 * c.C * (48 * (6 * Cc) * Λ ^ (p + 1) * localOsc T φ y)) *
            (max r (X (nearest 1 y)) / ϱ) ^ (99 / 100 : ℝ) *
            (max r (X (nearest 1 y)) / r) ^ 2 * Cμ ∧
      |(∫ x, truncKernel (shape sbar) r ϱ (x - y) * matVecMul (a.field x) (du x) j) -
          (matVecMul sbar (Pi.single i 1 - ξ) j +
            matVecMul (rot * heatGrad (shape sbar) r σ y) (Pi.single i 1 - ξ) j)| ≤
        (2 + CA) * Λ ^ (mA + 1) * vecLen (Pi.single i 1 - ξ) *
            (mixLaw r).real (Ioi (ϱ / 4)) +
          K * Λ ^ 2 * (2 * c.C * (48 * (6 * Cc) * Λ ^ (p + 1) * localOsc T φ y)) *
            (max r (X (nearest 1 y)) / ϱ) ^ (99 / 100 : ℝ) *
            (max r (X (nearest 1 y)) / r) ^ 2 * Cμ := by
  have hΛ1 := hom.isHomMatrix.one_le
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ1
  have hq := hom.isHomMatrix.isShape
  have hcC0 : 0 ≤ c.C := zero_le_one.trans hc.one_le_C
  have hκ := hc.κ_pos
  set q := shape sbar with hqdef
  have hX00 : 0 < X (nearest 1 y) := one_pos.trans_le (hom.one_le_X _)
  have hϱ0 : 0 < ϱ := by linarith
  have hQ0 : 0 < Q.side := hQside ▸ hT0
  have hE2Q : ellipse q y (2 * ϱ) ⊆ Q.toSet := hE2.trans hQsQ
  have hEh : ellipse q y (ϱ / 2) ⊆ ellipse q y (2 * ϱ) :=
    ellipse_mono q y (by positivity) (by linarith)
  set Qs : Cube 2 := ⟨Q.center, Q.side / 9⟩ with hQs
  set ω := localOsc T φ y with hω
  have hω0 : 0 ≤ ω :=
    le_max_of_le_left (mul_nonneg (inv_nonneg.2 hT0.le) (Real.sqrt_nonneg _))
  obtain ⟨w, hwg, hwsol, hwl2⟩ := local_solution a hom.isH1Loc hom.equation hT0 hQside hUside
    hclQ hu
  have hosc : oscNorm U.toSet (φ.val i) ≤ T * ω := by
    have h : T⁻¹ * oscNorm U.toSet (φ.val i) ≤ ω := by
      rw [hω, hU]
      unfold localOsc
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    rwa [inv_mul_le_iff₀ hT0] at h
  have hl2 : l2Norm Q.toSet (fun x => w.toFun x - 0) ≤ 6 * (T * ω) :=
    hwl2.trans (mul_le_mul_of_nonneg_left hosc (by norm_num))
  -- Caccioppoli
  set E0 := energyNorm a.field Qs.toSet w.grad with hE0
  have hE00 : 0 ≤ E0 := Real.sqrt_nonneg _
  have hE0le : E0 ≤ 6 * Cc * Λ ^ p * ω := by
    have h := hCacc w hwsol 0
    have hpow : Λ ^ (1 / (1 - c.γ)) ≤ Λ ^ p := by
      rw [← Real.rpow_natCast Λ p]
      exact Real.rpow_le_rpow_of_exponent_le hΛ1 hp
    refine h.trans ?_
    rw [hQside]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow hCc0) (inv_nonneg.2 hT0.le)) hl2 (Real.sqrt_nonneg _)
      (by positivity)).trans (le_of_eq ?_)
    field_simp
  set W := 48 * (6 * Cc) * Λ ^ (p + 1) * ω with hW
  have hW0 : 0 ≤ W := by positivity
  have hEW : 48 * Λ * E0 ≤ W := by
    refine (mul_le_mul_of_nonneg_left hE0le (by positivity)).trans (le_of_eq ?_)
    rw [hW]
    ring
  have hmonoE : ∀ S : Set (Vec 2), S ⊆ ellipse q y (2 * ϱ) → (ϱ / 2) ^ 2 ≤ volume.real S →
      energyNorm a.field S w.grad ≤ W := by
    intro S hS hvol
    refine le_trans ?_ hEW
    refine energyNorm_mono a hQ0 (hS.trans hE2) hQsQ w.memLp_grad (by positivity)
      (lt_of_lt_of_le (by positivity) hvol) ?_
    exact hvolQs.trans (mul_le_mul_of_nonneg_left hvol (sq_nonneg _))
  have hW2 : energyNorm a.field (ellipse q y (2 * ϱ)) w.grad ≤ W :=
    hmonoE _ Subset.rfl (hvolh.trans
      (measureReal_mono hEh (isBounded_ellipse hq y _).measure_lt_top.ne))
  have hWh : energyNorm a.field (ellipse q y (ϱ / 2)) w.grad ≤ W := hmonoE _ hEh hvolh
  obtain ⟨ξ, h, hhg, hhsol, hD8, hξ0⟩ := local_slope hc hom (mA := mA) (CA := CA) (ϱ := ϱ)
    (y := y) hQ0 h4X hE2Q hK0
    (fun s R h1 h2 h3 z hz j => (hdual s R h1 h2 h3 z hz j).1)
    (fun e j => by
      have hs : 0 < ϱ / 4 := by positivity
      have h1 := hAvg (ϱ / 4) e j hs (by linarith)
      exact (le_add_of_nonneg_right (abs_nonneg _)).trans h1)
    hsmall
    w hwsol hW0 hW2 hWh
  have hξ : vecLen ξ ≤ 4 * K * (4 * (1 + c.C)) * (48 * (6 * Cc)) * Λ ^ (p + 3) * ω := by
    refine hξ0.trans (le_of_eq ?_)
    rw [hW]
    ring
  refine ⟨ξ, hξ, fun j => ?_⟩
  set e' : Vec 2 := Pi.single i 1 - ξ with he'
  have hu_eq : ∀ x, du x = e' + φ.gradAt e' x - h.grad x := by
    intro x
    have h1 : φ.gradAt e' x = φ.grad i x - φ.gradAt ξ x := by
      rw [← gradAt_single φ i x]
      funext l
      simp only [Pi.sub_apply, gradAt_apply, he']
      ring
    rw [h1]
    simp only [hhg, hwg, he']
    abel
  have hent := local_entries hc hom hgrφ hgrσ (mA := mA) (CA := CA) (Cμ := Cμ) (ϱ := ϱ)
    (y := y) (r := r) hQ0 hr h4X hE2Q hK0 hCA0 hW0
    hdual
    (fun s e j hs => by
      have hs0 : 0 < s := lt_trans (by positivity) hs
      have hXs : X (nearest 1 y) ≤ s := by linarith
      have h1 := hAvg s e j hs0 hXs
      refine h1.trans (mul_le_of_le_one_right
        (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) ?_)
      exact Real.rpow_le_one (div_nonneg hX00.le hs0.le) ((div_le_one hs0).2 hXs) hκ.le)
    hmom h hhsol hD8 (e' := e') (du := du) hu_eq j
  exact hent

end HDHC.Plane.P10
