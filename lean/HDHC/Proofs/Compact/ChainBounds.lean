module

public import HDHC.Proofs.Compact.ChainFields
public import HDHC.Proofs.Compact.FirstMomentExponents
public import HDHC.Statements.Compact.DifferenceCost
public import HDHC.Statements.Compact.FieldBounds
public import HDHC.Statements.Compact.PotentialMoments
public import HDHC.Statements.Compact.PotentialPrice

/-!
# The loads of the chain: prices and moments

`DifferenceCost` with `PotentialPrice` for `q = 1` gives the mean prices of the derivatives of a
load of the chain, `PotentialMoments` with `PotentialPrice` for `q = p₁ / 2` their higher moment.
-/

@[expose] public section

open MeasureTheory Matrix HDHC.CompactK2 HDHC.MeanPotential
open scoped ENNReal ContDiff

namespace HDHC

namespace TrialLoad

variable {d n : ℕ} {S : Type*}

theorem lqNorm_one {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} (X : Ω → ℝ≥0∞) :
    lqNorm 1 X Q = ∫⁻ x, X x ∂Q := by simp [lqNorm]

/-- The function `φ` of the difference `(I - P_{L'}) P_L`. -/
noncomputable def termPhi (χ : Vec d → ℝ) (L L' : Mat d) (b : BlockVec d)
    (u₁ u₂ : Sample d S → Contact d n → ℝ) (x : Sample d S) : Vec d → ℝ :=
  meanDiff χ (some L) L' (potential b.1 (u₁ x + u₂ x))

/-- The skew potential `σ` of the difference `(I - P_{L'}) P_L`. -/
noncomputable def termSigma (F : Level d n S) (ρ χ : Vec d → ℝ) (L L' K' : Mat d) (b : BlockVec d)
    (u₁ u₂ : Sample d S → Contact d n → ℝ) (x : Sample d S) : Vec d → Mat d :=
  skewPotential χ L' (driftField χ (some L) K' (minGrad b u₁ u₂ x) (minFlux F ρ b u₁ u₂ x))

/-- The load `(φ ∇θ, φ K ∇θ + σ ∇θ)`. -/
noncomputable def termLoad (φ θ : Vec d → ℝ) (σ : Vec d → Mat d) (K' : Mat d) (y : Vec d) :
    BlockVec d :=
  (φ y • vecGrad θ y, φ y • (K' *ᵥ vecGrad θ y) + σ y *ᵥ vecGrad θ y)

/-- The matrices and the sign of a term of the chain in `listCut`. -/
theorem load_some (F : Level d n S) (β e E K : ℝ) (N₁ : ℕ) (G : ℕ → Level d n S)
    (ρ χ θ : Vec d → ℝ) (b : BlockVec d) (u₁ u₂ : Sample d S → Contact d n → ℝ) (i : Fin N₁)
    (ς : Bool) : ∃ (t : ℝ) (a a' : ℕ), a ≤ N₁ ∧ a' ≤ N₁ ∧ (t = 1 ∨ t = -1) ∧
      chainTerm (fun i : Fin (N₁ + 1) => (G i).L β e E K) (fun (i : Fin N₁) _ => (G i).Km)
        (some (i, ς)) = ⟨t, some ((G a).L β e E K), (G a').L β e E K, (G i).Km⟩ ∧
      ∀ x, (listCut F β e E K N₁ G ρ χ θ b u₁ u₂ x).load (some (i, ς)) = fun y => t •
        termLoad (termPhi χ ((G a).L β e E K) ((G a').L β e E K) b u₁ u₂ x) θ
          (termSigma F ρ χ ((G a).L β e E K) ((G a').L β e E K) (G i).Km b u₁ u₂ x)
          (G i).Km y := by
  cases ς
  · exact ⟨-1, i + 1, i, i.2, i.2.le, Or.inr rfl, rfl, fun x => rfl⟩
  · exact ⟨1, i, i + 1, i.2.le, i.2, Or.inl rfl, rfl, fun x => rfl⟩

/-- `φ` and `σ` are smooth for every sample. -/
theorem contDiff_termPhi (hFR : FieldRegularity.Stmt) (hd : 1 ≤ d) {ρ χ : Vec d → ℝ}
    (hρ : IsBump ρ) (hχ : IsBump χ) {L L' : Mat d} (hL : L.PosDef) (hL' : L'.PosDef)
    (b : BlockVec d) (u₁ u₂ : Sample d S → Contact d n → ℝ) (x : Sample d S) :
    ContDiff ℝ ∞ (termPhi χ L L' b u₁ u₂ x) :=
  (contDiff_term hFR hd hρ hχ hL hL' 0 b.1 b.2 (u₁ x + u₂ x) 0).1

theorem contDiff_termSigma (hFR : FieldRegularity.Stmt) (hd : 1 ≤ d) (F : Level d n S)
    {ρ χ : Vec d → ℝ} (hρ : IsBump ρ) (hχ : IsBump χ) {L L' : Mat d} (hL : L.PosDef)
    (hL' : L'.PosDef) (K' : Mat d) (b : BlockVec d) (u₁ u₂ : Sample d S → Contact d n → ℝ)
    (x : Sample d S) (i j : Fin d) :
    ContDiff ℝ ∞ fun y => termSigma F ρ χ L L' K' b u₁ u₂ x y i j :=
  (contDiff_term hFR hd hρ hχ hL hL' K' b.1 b.2 (u₁ x + u₂ x)
    (pairCurrent F (u₁ x) (u₂ x) x)).2.2 i j

theorem _root_.HDHC.WalkEnv.IsSolution.measurable_volt' [MeasurableSpace S] {E : WalkEnv d n S}
    {U : ℝ} {p : Vec d} {u : Sample d S → Contact d n → ℝ} (h : E.IsSolution U p u)
    (y : Contact d n) : Measurable fun x => u x y :=
  IsStationaryPair.measurable_volt h y

theorem measurable_minimizer_volt [MeasurableSpace S] {V : CellEnv d S} {F : Level d n S}
    {b : BlockVec d} {u₁ u₂ : Sample d S → Contact d n → ℝ} (hu : IsMinimizer V F b u₁ u₂)
    (y : Contact d n) : Measurable fun x => (u₁ x + u₂ x) y := by
  have h1 := WalkEnv.IsSolution.measurable_volt' hu.forward y
  have h2 := WalkEnv.IsSolution.measurable_volt' hu.adjoint y
  exact h1.add h2

theorem measurable_potential_uncurry [MeasurableSpace S] (hFR : FieldRegularity.Stmt)
    (hd : 1 ≤ d) {ρ : Vec d → ℝ} (hρ : IsBump ρ) (a : Vec d) {v : Sample d S → Contact d n → ℝ}
    (hv : ∀ y, Measurable fun x => v x y) :
    Measurable (Function.uncurry fun x => potential a (v x)) :=
  measurable_uncurry_of_continuous (fun x => ((hFR d n ρ hd hρ).1 a (v x)).1.continuous)
    (measurable_potential a hv)

/-- `φ` is measurable at every point. -/
theorem measurable_termPhi [MeasurableSpace S] {V : CellEnv d S} (hFR : FieldRegularity.Stmt)
    (hd : 1 ≤ d) {F : Level d n S} {ρ χ : Vec d → ℝ} (hρ : IsBump ρ) (hχ : IsBump χ) (L L' : Mat d)
    {b : BlockVec d} {u₁ u₂ : Sample d S → Contact d n → ℝ} (hu : IsMinimizer V F b u₁ u₂)
    (y : Vec d) : Measurable fun x => termPhi χ L L' b u₁ u₂ x y :=
  (measurable_meanDiff hχ.contDiff.continuous.measurable (some L) L'
    (measurable_potential_uncurry hFR hd hρ b.1 (measurable_minimizer_volt hu))).of_uncurry_right

/-- `σ` is measurable at every point. -/
theorem measurable_termSigma [MeasurableSpace S] (hFR : FieldRegularity.Stmt)
    (hd : 1 ≤ d) (F : Level d n S) {ρ χ : Vec d → ℝ} (hρ : IsBump ρ) (hχ : IsBump χ) (L L' : Mat d)
    (K' : Mat d) {b : BlockVec d} {u₁ u₂ : Sample d S → Contact d n → ℝ}
    (hJm : ∀ y, Measurable fun x => minFlux F ρ b u₁ u₂ x y)
    (hFm : Measurable (fun q : Sample d S × Vec d => minGrad b u₁ u₂ q.1 q.2)) (y : Vec d)
    (i j : Fin d) : Measurable fun x => termSigma F ρ χ L L' K' b u₁ u₂ x y i j := by
  have hreg := hFR d n ρ hd hρ
  have hJm' : Measurable (Function.uncurry (minFlux F ρ b u₁ u₂)) :=
    measurable_uncurry_of_continuous (fun x => (hreg.2 _ _).1.continuous) hJm
  have hχm : Measurable χ := hχ.contDiff.continuous.measurable
  exact measurable_skewPotential hχm L' (measurable_driftField hχm (some L) K' hFm hJm') y i j

theorem measurable_termLoad {Ω : Type*} [MeasurableSpace Ω] {φ : Ω → Vec d → ℝ}
    {σ : Ω → Vec d → Mat d} (hφ : ∀ y, Measurable fun x => φ x y)
    (hσ : ∀ y i j, Measurable fun x => σ x y i j) (θ : Vec d → ℝ) (K' : Mat d) (y : Vec d) :
    Measurable fun x => termLoad (φ x) θ (σ x) K' y := by
  refine Measurable.prodMk ((hφ y).smul_const _) (((hφ y).smul_const _).add ?_)
  refine measurable_pi_iff.2 fun i' => ?_
  simp only [mulVec, dotProduct]
  exact Finset.measurable_fun_sum _ fun j _ => (hσ y i' j).mul_const _

/-- The numbers of item 3: the exponent of `U` is at most the loss. -/
theorem mean_numerics {K U Z R S CP τ C₁ A δ γ ε D : ℝ} (hK : 1 < K) (hU : 1 ≤ U) (hR : 0 < R)
    (hD : D ^ 2 = (2 * K) ^ C₁ * U ^ δ * U ^ γ * S ^ 2) (hε : γ + ε ≤ 0)
    (hg : U / Z * S ^ 2 ≤ (2 * K) ^ A * U ^ ε * R ^ 2) :
    ENNReal.ofReal ((2 * K) ^ CP * (((2 * K) ^ τ) ^ 2 * (U / Z) * D ^ 2 / R ^ 2)) ≤
      lossFactor K U (CP + 2 * τ + C₁ + A) δ := by
  have hU0 : 0 < U := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  rw [lossFactor]
  refine ENNReal.ofReal_le_ofReal ?_
  have h5 : U ^ δ * (U ^ γ * U ^ ε) ≤ U ^ δ := by
    rw [← Real.rpow_add hU0]
    exact mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos hU hε)
  have h6 : ((2 * K) ^ τ) ^ 2 = (2 * K) ^ (2 * τ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2K0.le]; congr 1; push_cast; ring
  calc (2 * K) ^ CP * (((2 * K) ^ τ) ^ 2 * (U / Z) * D ^ 2 / R ^ 2)
      = (2 * K) ^ CP * (2 * K) ^ (2 * τ) * (2 * K) ^ C₁ * (U ^ δ * U ^ γ) *
        (U / Z * S ^ 2) / R ^ 2 := by rw [hD, h6]; ring
    _ ≤ (2 * K) ^ CP * (2 * K) ^ (2 * τ) * (2 * K) ^ C₁ * (U ^ δ * U ^ γ) *
        ((2 * K) ^ A * U ^ ε * R ^ 2) / R ^ 2 := by gcongr
    _ = (2 * K) ^ CP * (2 * K) ^ (2 * τ) * (2 * K) ^ C₁ * (2 * K) ^ A *
        (U ^ δ * (U ^ γ * U ^ ε)) := by field_simp
    _ ≤ _ := by
        rw [Real.rpow_add h2K0, Real.rpow_add h2K0, Real.rpow_add h2K0]
        gcongr

/-- `U D² = loss · large · S²` for the `D` of the first list. -/
theorem exists_mean_scale {K U C₁ δ γ S : ℝ} (hK : 1 < K) (hU : 1 ≤ U) (hS : 0 < S) :
    ∃ D : ℝ, 0 < D ∧ D ^ 2 = (2 * K) ^ C₁ * U ^ δ * U ^ γ * S ^ 2 := by
  have hU0 : 0 < U := by linarith
  have h : 0 < (2 * K) ^ C₁ * U ^ δ * U ^ γ * S ^ 2 := by
    have : 0 < 2 * K := by linarith
    positivity
  exact ⟨_, Real.sqrt_pos.2 h, Real.sq_sqrt h.le⟩

/-- Item 3 of C22: the mean prices of the derivatives of the loads of the chain. -/
theorem chain_mean (hDC : DifferenceCost.Stmt) (hPP : PotentialPrice.Stmt)
    (hFR : FieldRegularity.Stmt) (hFB : FieldBounds.Stmt) (hdec : LevelDecay.Stmt)
    (hcomp : MeanComparison.Stmt) (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e η Δ : ℝ)
    (m₀ : ℕ) (hd : 3 ≤ d) (hκ : 2000 ≤ 𝔟.compare) (hE₀ : IsThreshold d 𝔟 E₀) (hβ : IsShape β e)
    (hm₀ : 2 ≤ m₀) (hη : 0 < η) (hη1 : η < 1) (h1 : 6 * Δ < (2 * β - 1) * η)
    (h3 : β * η ≤ β - 1 / 2) (hCB : CompactBound d 𝔟 E₀ β e m₀) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N₁ : ℕ, N₀ ≤ N₁ → ∀ c E : ℝ, 1 ≤ c → E₀ e c ≤ E →
    ∀ (s : WalkConst) (a C₀ δ₁ M : ℝ) (cw : ℝ → ℝ → ℕ → ℝ → ℝ), 0 < a → 0 < δ₁ →
    ∀ ρ χ : Vec d → ℝ, IsBump ρ → IsBump χ → ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → ∀ (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ T₀ : ℝ)
      (G : ℕ → Level d n S), IsMassLevel 𝔟 s K c V F m κ₀ → 1 ≤ T₀ → T₀ ≤ (2 * K * F.U) ^ M →
      HasDecay (F.walkEnv V m κ₀) K F.U T₀ a C₀ δ₁ cw → IsFirstList 𝔟 V c η N₁ F G →
      ∀ (b : BlockVec d) (u₁ u₂ : Sample d S → Contact d n → ℝ), F.form b = 1 →
        IsMinimizer V F b u₁ u₂ → ∀ (x₀ : Vec d) (θ : Vec d → ℝ),
        IsCutoff ((F.radius β e E K * F.U ^ (-(3 * Δ))) • F.A) x₀ (m₀ + d + 3) θ →
        ∀ (i : Fin N₁) (ς : Bool),
          (∀ x, ContDiff ℝ ∞ ((listCut F β e E K N₁ G ρ χ θ b u₁ u₂ x).load (some (i, ς)))) ∧
          (∀ y, Measurable fun x =>
            (listCut F β e E K N₁ G ρ χ θ b u₁ u₂ x).load (some (i, ς)) y) ∧
          ∀ y, ∀ k ≤ m₀ + d + 1, ∀ J : Fin k → Fin d,
            ∫⁻ x, ENNReal.ofReal ((G i).form (coordDeriv ((G i).L β e E K) J
              ((listCut F β e E K N₁ G ρ χ θ b u₁ u₂ x).load (some (i, ς))) y)) ∂V.law ≤
              lossFactor K F.U C δ := by
  obtain ⟨C₂₀, hC₂₀, hDC⟩ := hDC d β e m₀ hd hβ hm₀
  obtain ⟨N₀, hN₀, hexp⟩ := firstMoment_exponents (β := β) (Δ := Δ) hC₂₀ hη h1 h3
  refine ⟨N₀, hN₀, fun N₁ hN₁ c E hc hE s a C₀ δ₁ M cw ha hδ₁ ρ χ hρ hχ δ hδ => ?_⟩
  obtain ⟨e1, e2, e3, -⟩ := hexp N₁ hN₁
  obtain ⟨p₁, -, hFB⟩ := hFB d 𝔟 s c a C₀ δ₁ M cw hd hc ha hδ₁
  obtain ⟨CF, -, hFB⟩ := hFB ρ hρ 0 0 0 1 le_rfl one_pos
  obtain ⟨C₁, hC₁, hDC⟩ := hDC 𝔟 E₀ hκ hE₀ hCB N₁ c E (hN₀.trans hN₁) hc hE ρ χ hρ hχ δ hδ
  obtain ⟨CP, hCP, hPP⟩ := hPP d 𝔟 E₀ β e c E (m₀ + d + 1) hd hE₀ hβ hc hE (by omega)
  obtain ⟨A, hA, hgeo⟩ := exists_list_geometry hdec hcomp d 𝔟 E₀ β e η Δ hd hE₀ hβ hη hη1 e1 N₁
    c E hc hE
  set τ : ℝ := d + (d + A) * ((m₀ + d + 3 : ℕ) : ℝ) with hτ
  have hτ0 : 0 ≤ τ := by positivity
  refine ⟨CP + 2 * τ + C₁ + A, by positivity, ?_⟩
  intro n S _ _ V K hn hK F m κ₀ T₀ G hml hT1 hTM hD hL b u₁ u₂ hb hu x₀ θ hθ i ς
  have hF := hml.level
  have hU := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  set R := F.radius β e E K * F.U ^ (-(3 * Δ)) with hR
  have hi := i.2.le
  have hG := fun (l : ℕ) (hl : l ≤ N₁) => hgeo n S V K hn hK hml.cellEnv F G hF hL l hl
  obtain ⟨hR0, hS0, -, g1, g2, g3, -, -, -, g4⟩ := hG i hi
  have hZ := hL.level i hi
  have hZ0 : 0 < (G i).U := by linarith [hZ.one_le]
  have hZU : (G i).U ≤ F.U := (hL.U_le hi).trans
    ((Real.rpow_le_rpow_of_exponent_le hU (by linarith : 1 - η ≤ 1)).trans_eq (Real.rpow_one _))
  obtain ⟨hJm, hFm, -⟩ := hFB n S V K hn hK F m κ₀ T₀ hml hT1 hTM hD b u₁ u₂ hb hu
  obtain ⟨t, l, l', hl, hl', ht, hT, hload⟩ := load_some F β e E K N₁ G ρ χ θ b u₁ u₂ i ς
  set L := (G l).L β e E K with hLd
  set L' := (G l').L β e E K with hL'd
  have hLp : L.PosDef := (Level.posDef_A (hL.level l hl)).smul (hG l hl).2.1
  have hLp' : L'.PosDef := (Level.posDef_A (hL.level l' hl')).smul (hG l' hl').2.1
  have hφs := contDiff_termPhi hFR (by omega : 1 ≤ d) hρ hχ hLp hLp' b u₁ u₂
  have hσs := contDiff_termSigma hFR (by omega : 1 ≤ d) F hρ hχ hLp hLp' (G i).Km b u₁ u₂
  have hφm := measurable_termPhi hFR (by omega : 1 ≤ d) hρ hχ L L' hu
  have hσm := measurable_termSigma hFR (by omega : 1 ≤ d) F hρ hχ L L' (G i).Km hJm hFm
  set φ := termPhi χ L L' b u₁ u₂ with hφd
  set σ := termSigma F ρ χ L L' (G i).Km b u₁ u₂ with hσd
  have hgs : ∀ x, ContDiff ℝ ∞ (termLoad (φ x) θ (σ x) (G i).Km) := fun x =>
    contDiff_load _ (hφs x) (hσs x) hθ.contDiff
  refine ⟨fun x => ?_, fun y => ?_, ?_⟩
  · rw [hload x]
    exact (hgs x).const_smul t
  · simp only [hload]
    exact (measurable_termLoad hφm hσm θ _ y).const_smul t
  -- the prices
  obtain ⟨D, hD0, hD2⟩ := exists_mean_scale (K := K) (U := F.U) (C₁ := C₁) (δ := δ)
    (γ := 2 * C₂₀ / N₁) (S := (G i).radius β e E K) hK hU hS0
  have hconv : ∀ w : ℝ, 0 ≤ w → lossFactor K F.U C₁ δ *
      ENNReal.ofReal (F.U ^ (2 * C₂₀ / N₁) * F.U * w * (G i).radius β e E K ^ 2) =
        ENNReal.ofReal (F.U * w * D ^ 2) := fun w hw => by
    rw [lossFactor, ← ENNReal.ofReal_mul (by positivity), hD2]
    congr 1; ring
  intro y k hk J
  have hbase := fun (y ν : Vec d) (hν : vecNormSq ν = 1) =>
    (hDC n S V K hn hK hml.cellEnv F G hF (fun l hl => hL.level l hl) hL.first hL.step hL.last
      b u₁ u₂ θ hb hu y ν hν).1 i ς
  have hpot : ∀ x, (minCut F ρ χ θ b u₁ u₂ (fun i : Fin (N₁ + 1) => (G i).L β e E K)
      (fun (i : Fin N₁) _ => (G i).Km) x).termPot (some (i, ς)) = φ x := fun x => by
    change meanDiff χ (chainTerm (fun i : Fin (N₁ + 1) => (G i).L β e E K)
      (fun (i : Fin N₁) _ => (G i).Km) (some (i, ς))).inner
      (chainTerm (fun i : Fin (N₁ + 1) => (G i).L β e E K)
      (fun (i : Fin N₁) _ => (G i).Km) (some (i, ς))).outer (potential b.1 (u₁ x + u₂ x)) = _
    rw [hT]
    rfl
  have hsk : ∀ x, skewPotential χ (chainTerm (fun i : Fin (N₁ + 1) => (G i).L β e E K)
      (fun (i : Fin N₁) _ => (G i).Km) (some (i, ς))).outer
      (driftField χ (chainTerm (fun i : Fin (N₁ + 1) => (G i).L β e E K)
      (fun (i : Fin N₁) _ => (G i).Km) (some (i, ς))).inner
      (chainTerm (fun i : Fin (N₁ + 1) => (G i).L β e E K)
      (fun (i : Fin N₁) _ => (G i).Km) (some (i, ς))).skew
      (minGrad b u₁ u₂ x) (minFlux F ρ b u₁ u₂ x)) = σ x := fun x => by rw [hT]; rfl
  have hmain := (hPP n S V K hn hK hml.cellEnv (G i) hZ 1 F.U D ((2 * K) ^ τ) R R
    ((G i).radius β e E K) θ φ σ le_rfl hZU hD0 (by positivity) hR0 hR0 le_rfl hθ.contDiff
    hφm hσm hφs hσs
    (fun y ν hν k hk J => by
      obtain ⟨q1, q2⟩ := hbase y ν hν k (by omega) J
      rw [lqNorm_one, lqNorm_one]
      constructor
      · have h5 := hconv 1 zero_le_one
        rw [mul_one, mul_one] at h5
        rw [← h5]
        refine (le_of_eq (lintegral_congr fun x => ?_)).trans q1
        rw [← hpot x]
        rfl
      · have h5 := hconv ((G i).U)⁻¹ (by positivity)
        have e5 : F.U ^ (2 * C₂₀ / N₁) * F.U * (G i).U⁻¹ = F.U ^ (2 * C₂₀ / N₁) * F.U / (G i).U :=
          (div_eq_mul_inv _ _).symm
        rw [div_eq_mul_inv F.U, ← h5, e5]
        refine (le_of_eq (lintegral_congr fun x => ?_)).trans q2
        rw [← hsk x]
        rfl)
    (fun y k hk J => cutoff_bounds (by omega) hK hA hR0 (Level.posDef_A hF) hθ g1 g2 g3 y hk J)
    y).1 k hk J
  rw [lqNorm_one] at hmain
  refine (le_of_eq (lintegral_congr fun x => ?_)).trans (hmain.trans
    (mean_numerics hK hU hR0 hD2 (by linarith) g4))
  rw [hload x, form_coordDeriv_sign _ _ _ ht (hgs x)]
  rfl

end TrialLoad

end HDHC
