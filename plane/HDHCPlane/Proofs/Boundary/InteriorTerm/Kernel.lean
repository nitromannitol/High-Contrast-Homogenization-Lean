import HDHCPlane.Proofs.Kernel.HeatPotential
import HDHCPlane.Proofs.Kernel.GaussKernel
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Derivatives of `G * g_τ` of all orders

The derivatives of `g_τ` of order `n` are at most `C τ^{-n/2} g_{2τ}`, and `∂_τ = div 𝐪² ∇` commutes
with `∇`.
-/

open MeasureTheory Set
open scoped ContDiff

namespace HDHC.Plane.P12

open P7

variable {q : Mat 2} {Λ τ : ℝ} {G : Vec 2 → ℝ}

/-- The iterated partial derivative `∂_{l_0} ∂_{l_1} ⋯ g`. -/
noncomputable def pd : List (Fin 2) → (Vec 2 → ℝ) → Vec 2 → ℝ
  | [], g => g
  | k :: l, g => fun x => grad (pd l g) x k

theorem pd_append (l m : List (Fin 2)) (g : Vec 2 → ℝ) : pd (l ++ m) g = pd l (pd m g) := by
  induction l with
  | nil => rfl
  | cons k l ih => simp only [List.cons_append, pd, ih]

theorem pd_eq_iteratedFDeriv {g : Vec 2 → ℝ} (hg : ContDiff ℝ ∞ g) (l : List (Fin 2))
    (x : Vec 2) : pd l g x = iteratedFDeriv ℝ l.length g x fun i => Pi.single (l.get i) 1 := by
  induction l generalizing x with
  | nil => simp [pd]
  | cons k l ih =>
    set m : Fin l.length → Vec 2 := fun i => Pi.single (l.get i) 1 with hm
    have e : pd l g = fun y => ContinuousMultilinearMap.apply ℝ (fun _ => Vec 2) ℝ m
        (iteratedFDeriv ℝ l.length g y) := funext fun y => ih y
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ l.length g) x := by
      have hm' : ((l.length : ℕ∞) : WithTop ℕ∞) < ∞ :=
        WithTop.coe_lt_coe.2 (ENat.natCast_lt_top _)
      exact (hg.differentiable_iteratedFDeriv (m := l.length) hm') x
    have h := ((ContinuousMultilinearMap.apply ℝ (fun _ => Vec 2) ℝ m).hasFDerivAt.comp x
      hd.hasFDerivAt).fderiv
    change fderiv ℝ (pd l g) x (Pi.single k 1) = _
    rw [e]
    change fderiv ℝ ((ContinuousMultilinearMap.apply ℝ (fun _ => Vec 2) ℝ m) ∘
      iteratedFDeriv ℝ l.length g) x (Pi.single k 1) = _
    rw [h]
    simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
      List.length_cons]
    rw [iteratedFDeriv_succ_apply_left]
    rfl

theorem abs_pd_le {g : Vec 2 → ℝ} (hg : ContDiff ℝ ∞ g) (l : List (Fin 2)) (x : Vec 2) :
    |pd l g x| ≤ ‖iteratedFDeriv ℝ l.length g x‖ := by
  rw [pd_eq_iteratedFDeriv hg, ← Real.norm_eq_abs]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans (le_of_eq ?_)
  simp [Pi.norm_single]

/-- The derivatives of `g_τ` and of `G * g_τ` have the same polynomial coefficients. -/
theorem exists_pd_coef (h : IsShape q Λ) (l : List (Fin 2)) :
    ∃ a : ℝ × Vec 2 → ℝ, IsCoef a ∧
      (∀ s : ℝ, 0 < s → pd l (gauss q s) = fun x => ker q a (s, x)) ∧
      ∀ G : Vec 2 → ℝ, Moderate G → ∀ s : ℝ, 0 < s →
        pd l (fun x => conv q (fun _ => 1) G (s, x)) = fun x => conv q a G (s, x) := by
  induction l with
  | nil =>
    refine ⟨fun _ => 1, IsCoef.const 1, fun s _ => funext fun x => ?_, fun _ _ _ _ => rfl⟩
    exact (ker_one q (s, x)).symm
  | cons k l ih =>
    obtain ⟨a, ha, h1, h2⟩ := ih
    obtain ⟨a', ha', hda⟩ := exists_deriv_coef ha
    set D : Fin 3 → ℝ × Vec 2 → ℝ := fun m p => a' m p + a p * gaussCoef q m p with hD
    have hDc : ∀ m, IsCoef (D m) := fun m => (ha' m).add (ha.mul (isCoef_gaussCoef q m))
    have hker : ∀ p : ℝ × Vec 2, 0 < p.1 →
        HasFDerivAt (ker q a) (∑ m, ker q (D m) p • dirs m) p := fun p hp =>
      hasFDerivAt_ker h hp (hda p hp.ne')
    have ev : ∀ c : Fin 3 → ℝ,
        (∑ m, c m • dirs m).comp (ContinuousLinearMap.inr ℝ ℝ (Vec 2)) (Pi.single k 1) =
          c k.succ := by
      intro c
      fin_cases k <;> simp [dirs, Fin.sum_univ_three]
    refine ⟨D k.succ, hDc _, fun s hs => funext fun x => ?_, fun G hG s hs => funext fun x => ?_⟩
    · have d := (hker (s, x) hs).comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) s x)
      change fderiv ℝ (pd l (gauss q s)) x (Pi.single k 1) = _
      rw [h1 s hs]
      change fderiv ℝ (ker q a ∘ fun y => (s, y)) x (Pi.single k 1) = _
      rw [d.fderiv]
      exact ev _
    · have d := (hasFDerivAt_conv h hG ha hDc hker (p := (s, x)) hs).comp x
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) s x)
      change fderiv ℝ (pd l fun y => conv q (fun _ => 1) G (s, y)) x (Pi.single k 1) = _
      rw [h2 G hG s hs]
      change fderiv ℝ (conv q a G ∘ fun y => (s, y)) x (Pi.single k 1) = _
      rw [d.fderiv]
      exact ev _

/-- `∂_{l} (G * g_τ) (x)`, as a function of `p = (τ, x)`. -/
noncomputable def heatD (q : Mat 2) (G : Vec 2 → ℝ) (l : List (Fin 2)) (p : ℝ × Vec 2) : ℝ :=
  pd l (fun y => conv q (fun _ => 1) G (p.1, y)) p.2

theorem moderate_abs (hG : Moderate G) : Moderate fun z => |G z| := by
  refine ⟨continuous_abs.comp_aestronglyMeasurable hG.1, fun a ha => ?_⟩
  refine (hG.2 a ha).norm.congr (ae_of_all _ fun z => ?_)
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]

/-- `|∂_l (G * g_τ)| ≤ C_n τ^{-n/2} |G| * g_{2τ}`, `n` the order. -/
theorem exists_abs_heatD_le (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ : ℝ) (q : Mat 2), IsShape q Λ → ∀ G : Vec 2 → ℝ, Moderate G →
      ∀ l : List (Fin 2), l.length = n → ∀ τ : ℝ, 0 < τ → ∀ x : Vec 2,
        |heatD q G l (τ, x)| ≤
          C * τ ^ (-((n : ℝ) / 2)) * ∫ z, gauss q (2 * τ) (x - z) * |G z| := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_iteratedFDeriv_gauss n
  refine ⟨C, hC0, fun Λ q h G hG l hl τ hτ x => ?_⟩
  obtain ⟨a, _, h1, h2⟩ := exists_pd_coef h l
  have hb : ∀ y, |ker q a (τ, y)| ≤ C * τ ^ (-((n : ℝ) / 2)) * gauss q (2 * τ) y := by
    intro y
    have e : ker q a (τ, y) = pd l (gauss q τ) y := by rw [h1 τ hτ]
    rw [e]
    refine (abs_pd_le (contDiff_gauss q τ) l y).trans ?_
    rw [hl]
    exact hC Λ q h τ hτ y
  have e : heatD q G l (τ, x) = conv q a G (τ, x) := congrFun (h2 G hG τ hτ) x
  have hi := (integrable_gauss_mul h (moderate_abs hG) (mul_pos two_pos hτ) x).const_mul
    (C * τ ^ (-((n : ℝ) / 2)))
  rw [e, conv, ← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le hi (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)

theorem contDiffOn_heatD (h : IsShape q Λ) (hG : Moderate G) (l : List (Fin 2)) :
    ContDiffOn ℝ ∞ (heatD q G l) (Ioi 0 ×ˢ univ) := by
  obtain ⟨a, ha, _, h2⟩ := exists_pd_coef h l
  exact (contDiffOn_conv h hG ha).congr fun p hp => congrFun (h2 G hG p.1 hp.1) p.2

theorem differentiableAt_heatD (h : IsShape q Λ) (hG : Moderate G) (l : List (Fin 2))
    {p : ℝ × Vec 2} (hp : 0 < p.1) : DifferentiableAt ℝ (heatD q G l) p :=
  ((contDiffOn_heatD h hG l).contDiffAt
    ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)).differentiableAt (by simp)

/-- The space derivatives of `heatD` are the joint derivative in the directions `(0, e_k)`. -/
theorem heatD_cons (h : IsShape q Λ) (hG : Moderate G) (k : Fin 2) (l : List (Fin 2))
    {p : ℝ × Vec 2} (hp : 0 < p.1) :
    heatD q G (k :: l) p = fderiv ℝ (heatD q G l) p (0, Pi.single k 1) := by
  have d := (differentiableAt_heatD h hG l (p := (p.1, p.2)) hp).hasFDerivAt.comp p.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
  change fderiv ℝ (heatD q G l ∘ fun y => (p.1, y)) p.2 (Pi.single k 1) = _
  rw [d.fderiv]
  rfl

theorem hasDerivAt_heatD_fderiv (h : IsShape q Λ) (hG : Moderate G) (l : List (Fin 2))
    (hτ : 0 < τ) (x : Vec 2) :
    HasDerivAt (fun σ => heatD q G l (σ, x)) (fderiv ℝ (heatD q G l) (τ, x) (1, 0)) τ := by
  have d := (differentiableAt_heatD h hG l (p := (τ, x)) hτ).hasFDerivAt
  have c : HasDerivAt (fun σ : ℝ => (σ, x)) ((1 : ℝ), (0 : Vec 2)) τ :=
    (hasDerivAt_id τ).prodMk (hasDerivAt_const τ x)
  exact d.comp_hasDerivAt (f := fun σ : ℝ => (σ, x)) τ c

/-- The heat equation for all derivatives of `G * g_τ`. -/
theorem hasDerivAt_heatD (h : IsShape q Λ) (hG : Moderate G) (l : List (Fin 2)) (hτ : 0 < τ)
    (x : Vec 2) :
    HasDerivAt (fun σ => heatD q G l (σ, x))
      (∑ a, ∑ b, (q * q) a b * heatD q G (l ++ [a, b]) (τ, x)) τ := by
  induction l generalizing τ x with
  | nil =>
    have e : (fun σ => heatD q G [] (σ, x)) = fun σ => heat q σ G x :=
      funext fun σ => conv_one q G σ x
    have e2 : ∀ a b : Fin 2, heatD q G ([] ++ [a, b]) (τ, x) = hess (heat q τ G) x a b := by
      intro a b
      have : (fun y => conv q (fun _ => 1) G (τ, y)) = heat q τ G :=
        funext fun y => conv_one q G τ y
      change pd [a, b] (fun y => conv q (fun _ => 1) G (τ, y)) x = _
      rw [this]
      rfl
    rw [e]
    simp only [e2]
    exact hasDerivAt_heat h hG hτ x
  | cons k l ih =>
    set F := heatD q G l with hF
    have hU : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set (Vec 2))) := isOpen_Ioi.prod isOpen_univ
    have hmem : (τ, x) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (Vec 2)) := ⟨hτ, mem_univ _⟩
    have h2 : ContDiffAt ℝ 2 F (τ, x) :=
      contDiffAt_infty.1 ((contDiffOn_heatD h hG l).contDiffAt (hU.mem_nhds hmem)) 2
    have hdd : DifferentiableAt ℝ (fderiv ℝ F) (τ, x) :=
      (h2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hsymm := h2.isSymmSndFDerivAt (by simp)
    -- the time derivative of `∂_k F`
    have d1 : HasDerivAt (fun σ => fderiv ℝ F (σ, x) (0, Pi.single k 1))
        (fderiv ℝ (fderiv ℝ F) (τ, x) (1, 0) (0, Pi.single k 1)) τ := by
      have c0 : HasDerivAt (fun σ : ℝ => (σ, x)) ((1 : ℝ), (0 : Vec 2)) τ :=
        (hasDerivAt_id τ).prodMk (hasDerivAt_const τ x)
      have c : HasDerivAt (fun σ : ℝ => fderiv ℝ F (σ, x))
          (fderiv ℝ (fderiv ℝ F) (τ, x) (1, 0)) τ :=
        hdd.hasFDerivAt.comp_hasDerivAt (f := fun σ : ℝ => (σ, x)) τ c0
      exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (Pi.single k 1 : Vec 2))).hasFDerivAt
        (x := fderiv ℝ F (τ, x))).comp_hasDerivAt τ c
    have e1 : (fun σ => heatD q G (k :: l) (σ, x)) =ᶠ[nhds τ]
        fun σ => fderiv ℝ F (σ, x) (0, Pi.single k 1) := by
      filter_upwards [Ioi_mem_nhds hτ] with σ hσ
      exact heatD_cons h hG k l (p := (σ, x)) hσ
    refine (d1.congr_of_eventuallyEq e1).congr_deriv ?_
    rw [hsymm.eq]
    -- the space derivative of `∂_τ F`
    have e3 : (fun y => fderiv ℝ F (τ, y) (1, 0)) =
        fun y => ∑ a, ∑ b, (q * q) a b * heatD q G (l ++ [a, b]) (τ, y) :=
      funext fun y => (hasDerivAt_heatD_fderiv h hG l hτ y).unique (ih hτ y)
    have d2 : HasFDerivAt (fun y => fderiv ℝ F (τ, y) (1, 0))
        ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Vec 2))).comp
          ((fderiv ℝ (fderiv ℝ F) (τ, x)).comp (ContinuousLinearMap.inr ℝ ℝ (Vec 2)))) x :=
      by
        have c1 : HasFDerivAt (fun y => fderiv ℝ F (τ, y))
            ((fderiv ℝ (fderiv ℝ F) (τ, x)).comp (ContinuousLinearMap.inr ℝ ℝ (Vec 2))) x :=
          HasFDerivAt.comp (f := fun y : Vec 2 => (τ, y)) x hdd.hasFDerivAt
            (hasFDerivAt_prodMk_right (𝕜 := ℝ) τ x)
        exact HasFDerivAt.comp (f := fun y => fderiv ℝ F (τ, y)) x
          ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Vec 2))).hasFDerivAt
            (x := fderiv ℝ F (τ, x))) c1
    have d3 : HasFDerivAt
        (fun y => ∑ a, ∑ b, (q * q) a b * heatD q G (l ++ [a, b]) (τ, y))
        (∑ a, ∑ b, (q * q) a b • fderiv ℝ (fun y => heatD q G (l ++ [a, b]) (τ, y)) x) x := by
      refine HasFDerivAt.fun_sum fun a _ => HasFDerivAt.fun_sum fun b _ => ?_
      refine HasFDerivAt.const_mul ?_ _
      exact ((differentiableAt_heatD h hG _ (p := (τ, x)) hτ).comp x
        ((differentiableAt_const τ).prodMk differentiableAt_id)).hasFDerivAt
    rw [e3] at d2
    have := congrArg (fun L : Vec 2 →L[ℝ] ℝ => L (Pi.single k 1)) (d2.unique d3)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.inr_apply, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at this
    rw [this]
    rfl

/-- The derivative of `x ↦ ∂_l (G * g_{σ(x)}) (x)`. -/
theorem hasFDerivAt_heatD_comp (h : IsShape q Λ) (hG : Moderate G) (l : List (Fin 2))
    {σ : Vec 2 → ℝ} {x : Vec 2} (hσ : DifferentiableAt ℝ σ x) (h0 : 0 < σ x) :
    DifferentiableAt ℝ (fun y => heatD q G l (σ y, y)) x ∧
      ∀ k, grad (fun y => heatD q G l (σ y, y)) x k =
        (∑ a, ∑ b, (q * q) a b * heatD q G (l ++ [a, b]) (σ x, x)) * grad σ x k +
          heatD q G (k :: l) (σ x, x) := by
  have c : HasFDerivAt (fun y => (σ y, y))
      ((fderiv ℝ σ x).prod (ContinuousLinearMap.id ℝ (Vec 2))) x :=
    hσ.hasFDerivAt.prodMk (hasFDerivAt_id x)
  have d := HasFDerivAt.comp (f := fun y => (σ y, y)) x
    (differentiableAt_heatD h hG l (p := (σ x, x)) h0).hasFDerivAt c
  refine ⟨d.differentiableAt, fun k => ?_⟩
  change fderiv ℝ (heatD q G l ∘ fun y => (σ y, y)) x (Pi.single k 1) = _
  rw [d.fderiv]
  have e : ((fderiv ℝ σ x).prod (ContinuousLinearMap.id ℝ (Vec 2))) (Pi.single k 1) =
      grad σ x k • ((1 : ℝ), (0 : Vec 2)) + (0, Pi.single k 1) := by
    ext <;> simp [grad]
  rw [ContinuousLinearMap.comp_apply, e, map_add, map_smul, smul_eq_mul, mul_comm,
    (hasDerivAt_heatD_fderiv h hG l h0 x).unique (hasDerivAt_heatD h hG l h0 x),
    heatD_cons h hG k l (p := (σ x, x)) h0]

end HDHC.Plane.P12
