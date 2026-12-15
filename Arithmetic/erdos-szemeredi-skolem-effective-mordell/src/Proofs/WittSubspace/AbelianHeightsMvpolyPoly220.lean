module
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsNs810
public import Proofs.AbelianHeights.LogHeightFinrankPart4
public import Proofs.AbelianHeights.DataWittPoly

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Height Module SharpForm

section h_step_hyp_31052

variable {𝒞 : Cone} {d₀ d' : ℕ}

variable (𝒞 d') in
abbrev mvpolyPolyDef_220 (complex_analytic_eq_lem_98 : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) :=
  Fin d' ⊕ ({G // G ∈ complex_analytic_eq_lem_98} × Fin d') ⊕ Fin d'

variable (𝒞 d') in
abbrev mvpolyPolyDef_1442 (complex_analytic_eq_lem_98 : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) :=
  (Bool × mvpolyPolyDef_220 𝒞 d' complex_analytic_eq_lem_98) ⊕ wittSubspaceDef_218 𝒞 d' ⊕ Fin 3

def absMvpolyPolyDef (complex_analytic_eq_lem_98 : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) (g : ℕ) (c : Bool) :
    mvpolyPolyDef_220 𝒞 d' complex_analytic_eq_lem_98 → mvpolyPolyDef_678 𝒞 d₀ d'
  | Sum.inl k => polyDef_26 c ((polySumDef_8 c).comp (polyDef_12 c)) k
  | Sum.inr (Sum.inl (G, k)) => polyDef_26 c (aeval (mvpolyPolyDef_974 c) G.1) k
  | Sum.inr (Sum.inr k) => polyDef_26 c
      (∑ f, polyDef_36 c f * aeval (mvpolyPolyDef_974 c) (𝒞.W f) ^ g - polyDef_16 c ^ g) k

def IsMvpolyPolyPropPred68 (complex_analytic_eq_lem_98 : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) (g e a a' : ℕ) :
    mvpolyPolyDef_1442 𝒞 d' complex_analytic_eq_lem_98 → mvpolyPolyDef_678 𝒞 d₀ d'
  | Sum.inl (c, i) => wittSubspaceDef_208 (absMvpolyPolyDef complex_analytic_eq_lem_98 g c i)
  | Sum.inr (Sum.inl i) => wittSubspaceDef_208 (polyAbsDef_2 i)
  | Sum.inr (Sum.inr i) => absAbsDef_4 g e a a' i

end h_step_hyp_31052

def IsMvpolyPolyIdealNeZeroPred14 : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e a a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A)
    (complex_analytic_eq_lem_98 : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)),
    Ideal.span (complex_analytic_eq_lem_98 : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I →
    (∀ ζ : SharpForm 𝒞 d₀ d' → ℤ, ζ (den true) ≠ 0 → ζ (den false) ≠ 0 → ζ wittSubspaceDef_268 ≠ 0 →
      ((∀ i, eval ζ (absDef_142 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) ↔
        ∀ i, eval ζ (IsMvpolyPolyPropPred68 (d₀ := d₀) (d' := d') complex_analytic_eq_lem_98 g e a a' i) = 0)) ∧
    ∀ (p : ℕ) [Fact p.Prime] (S : Type) [Field S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S]
      (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S),
      IsUnit ((aeval x (polyDerivProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
      ((∀ i, aeval x (absDef_142 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) ↔
        ∀ i, aeval x (IsMvpolyPolyPropPred68 (d₀ := d₀) (d' := d') complex_analytic_eq_lem_98 g e a a' i) = 0)

def IsMvpolyPolyCardLePred8 (F : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N d₀ d' g e a a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A)
    (complex_analytic_eq_lem_98 : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)),
    complex_analytic_eq_lem_98.card ≤ N → (∀ G ∈ complex_analytic_eq_lem_98, G.totalDegree ≤ N ∧ ∀ m, |G.coeff m| ≤ N) →
    Fintype.card 𝒞.θ ≤ N → Fintype.card 𝒞.η ≤ N → Fintype.card 𝒞.Φ ≤ N → 𝒞.k₁ ≤ N →
    (∀ y, 𝒞.wt y ≤ N) → (∀ f, (𝒞.W f).totalDegree ≤ N ∧ ∀ m, |(𝒞.W f).coeff m| ≤ N) →
    (𝒞.Δ α).totalDegree ≤ N → (∀ m, |(𝒞.Δ α).coeff m| ≤ N) →
    d₀ ≤ N → d' ≤ N → g ≤ N → e ≤ N →
    IsMvpolyPolyPropPred88 (IsMvpolyPolyPropPred68 (d₀ := d₀) (d' := d') complex_analytic_eq_lem_98 g e a a') (F N a a') ∧
      (polyDerivProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α).totalDegree ≤ F N a a' ∧
      ∀ m, |(polyDerivProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α).coeff m| ≤ F N a a'

def IsComputableExistsPred8 : Prop :=
  ∃ F : ℕ → ℕ → ℕ → ℕ, Computable (fun x : ℕ × ℕ × ℕ => F x.1 x.2.1 x.2.2) ∧
    IsMvpolyPolyCardLePred8 F

def IsPrimeExistsPred178 (a' p₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N d₀ d' g e b a : ℕ) (a₀ : 𝒞.θ), d₀ ≤ N → d' ≤ N → g ≤ N → e ≤ N → b ≤ N →
    ∀ (p : ℕ) [Fact p.Prime], p₀ N a < p → a * b ≤ p →
    ∀ P : 𝒞.Φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth, 𝒞.IsPrimePropPred4 p g e b P →
      ∀ c : Bool, ∃ R, IsPrimePropPred34 (d₀ := d₀) (d' := d') p g a b (a' N a) a₀ c P R

def IsComputableExistsPred160 : Prop :=
  ∃ a' p₀ : ℕ → ℕ → ℕ, Computable₂ a' ∧ Computable₂ p₀ ∧ IsPrimeExistsPred178 a' p₀

def IsPrimeLePred94 : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e b a a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A) (p : ℕ) [Fact p.Prime], a * b ≤ p →
    ∀ (P : 𝒞.Φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth), 𝒞.IsPrimePropPred4 p g e b P →
    ∀ R R' : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_182 𝒞 d₀ d'),
      IsPrimePropPred34 p g a b a' a₀ true P R → IsPrimePropPred34 p g a b a' a₀ false P R' →
      ∀ (S : Type) [Field S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S),
        (∀ i, aeval x (absDef_142 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) →
        IsUnit ((aeval x (polyDerivProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
        ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x (IsPolynomialRingsExistsPred102 p _ _ (X (norm_iff_lem 1)) * R) =
          ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x (IsPolynomialRingsExistsPred102 p _ _ (X (norm_iff_lem 0)) * R')

def IsWittPrimeLePred : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e b a a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A) (p : ℕ) [Fact p.Prime], a * b ≤ p →
    ∀ (P : 𝒞.Φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth), 𝒞.IsPrimePropPred4 p g e b P →
    ∀ R : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_182 𝒞 d₀ d'), IsPrimePropPred34 p g a b a' a₀ true P R →
    ∀ (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') (MatrixLinearNs370.AlgClosureLoc6 p)) (ρ : Fin d' → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)),
      (∀ i, aeval x (absDef_142 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) →
      IsUnit ((aeval x (polyDerivProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
      (polySumDef true).map (wittDef_36 x) = ∏ σ, (Polynomial.X - Polynomial.C (ρ σ)) →
      (∀ σ, ∃ f, ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittDef_32 true x (ρ σ)) (P f) ≠ 0) →
      ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x R ≠ 0

def IsFinrankEqZeroPred8 (a₁ : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g e d n : ℕ), 𝒞.AbelianHeightsNs38 N → 0 < g → g ≤ N → e ≤ N → d ≤ N →
    ∀ a : ℕ, a₁ n ≤ a → ∀ (d₀ d' a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A),
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L'],
      finrank ℚ L = d₀ → finrank ℚ L' = d' → d' ≤ d →
      ∀ (t : 𝒞.θ → L) (y : 𝒞.η → L'), IntermediateField.adjoin L (Set.range y) = ⊤ →
      (∀ G ∈ 𝒞.I, aeval (𝒞.abelianHeightsDef_86 t y) G = 0) → aeval (𝒞.abelianHeightsDef_86 t y) (𝒞.Δ α) ≠ 0 →
      t a₀ ≠ 0 →
      (e + 1 / (n + 1 : ℝ)) * (logHeight t / d₀) + g * (Real.log |(discr L : ℝ)| / d₀) +
          C N n a a' < g * (logHeight (fun f => aeval (𝒞.abelianHeightsDef_86 t y) (𝒞.W f)) / d') →
      ∃ ζ : SharpForm 𝒞 d₀ d' → ℤ,
        (∀ i, eval ζ (absDef_142 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) ∧
        eval ζ (polyDerivProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α) ≠ 0 ∧ 0 < ζ (norm_iff_lem 2) ∧
        (∀ l, Arithmetic2.artinGaloisDef (ζ l) ≤ C N n a a' * (logHeight t / d₀ + 1)) ∧
        (∀ l, absDef_4 true l → Arithmetic2.artinGaloisDef (ζ l) ≤ Arithmetic2.artinGaloisDef (ζ (den true)) + C N n a a') ∧
        a' * Arithmetic2.artinGaloisDef (ζ (den true)) + a * (logHeight t / d₀) / (2 * (n + 1)) ≤
          Real.log ((ζ (norm_iff_lem 2) : ℤ) : ℝ)

def IsComputableExistsPred80 : Prop :=
  ∃ (a₁ : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ), Computable a₁ ∧
    Computable (fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) ∧ IsFinrankEqZeroPred8 a₁ C

section IsPolynomialRingsLePred50

open CoreArithmeticNs3828

def IsLogHeightFinrankExistsPred16 (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g d K : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.AbelianHeightsNs38 N → g ≤ N → d ≤ N → K ≤ N →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L'), 𝒞.IsAbelianHeightsPropPred26 d K a₀ α t y →
      ∃ D : CoreArithmeticNs3828 𝒞 L L', D.IsSumNeZeroPred2 g t y ∧ D.IsExpNormExistsPred14 (F N) t y ∧
        logHeight ![(1 : L'), D.val_fld_3814] / finrank ℚ L' ≤ F N * (logHeightFinrankDef_4 t + 1) ∧
        logHeight ![(1 : L), D.mvpolyPolyDef_720] / finrank ℚ L ≤ F N * (logHeightFinrankDef_4 t + 1) ∧
        (∀ v, logHeight ![(1 : L'), D.core_arithmetic_nonempty_lem t y v] / finrank ℚ L' ≤ F N * (logHeightFinrankDef_4 t + 1)) ∧
        logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ F N * (logHeightFinrankDef_4 t + 1) ∧
        ∀ f, logHeight ![(1 : L'), D.A f] / finrank ℚ L' ≤ F N * (logHeightFinrankDef_4 t + 1)

def IsLogHeightFinrankLePred (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g d K C₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.AbelianHeightsNs38 N → g ≤ N → d ≤ N → K ≤ N →
    C₀ ≤ N →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : CoreArithmeticNs3828 𝒞 L L'), 𝒞.IsAbelianHeightsPropPred26 d K a₀ α t y →
      D.IsSumNeZeroPred2 g t y → D.IsExpNormExistsPred14 C₀ t y →
      logHeight ![(1 : L'), D.val_fld_3814] / finrank ℚ L' ≤ C₀ * (logHeightFinrankDef_4 t + 1) →
      logHeight ![(1 : L), D.mvpolyPolyDef_720] / finrank ℚ L ≤ C₀ * (logHeightFinrankDef_4 t + 1) →
      (∀ v, logHeight ![(1 : L'), D.core_arithmetic_nonempty_lem t y v] / finrank ℚ L' ≤ C₀ * (logHeightFinrankDef_4 t + 1)) →
      logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C₀ * (logHeightFinrankDef_4 t + 1) →
      (∀ f, logHeight ![(1 : L'), D.A f] / finrank ℚ L' ≤ C₀ * (logHeightFinrankDef_4 t + 1)) →
      ∃ ζ : SharpForm 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ, D.ArtinGaloisNs138 _ _ true t y ζ ∧
        Real.log (ζ (den true)) ≤ F N * (logHeightFinrankDef_4 t + 1) ∧
        ∀ l, absDef_4 true l → |(ζ l : ℝ)| ≤ ζ (den true) * Real.exp (F N)

def IsLogHeightFinrankLePred18 (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g d K C₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.AbelianHeightsNs38 N → g ≤ N → d ≤ N → K ≤ N →
    C₀ ≤ N →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : CoreArithmeticNs3828 𝒞 L L') (n : ℤ), 𝒞.IsAbelianHeightsPropPred26 d K a₀ α t y →
      D.IsSumNeZeroPred2 g t y → D.IsExpNormExistsPred14 C₀ t y →
      logHeight ![(1 : L'), D.val_fld_3814] / finrank ℚ L' ≤ C₀ * (logHeightFinrankDef_4 t + 1) →
      logHeight ![(1 : L), D.mvpolyPolyDef_720] / finrank ℚ L ≤ C₀ * (logHeightFinrankDef_4 t + 1) →
      (∀ v, logHeight ![(1 : L'), D.core_arithmetic_nonempty_lem t y v] / finrank ℚ L' ≤ C₀ * (logHeightFinrankDef_4 t + 1)) →
      logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C₀ * (logHeightFinrankDef_4 t + 1) →
      0 < n → Real.log n ≤ C₀ * (logHeightFinrankDef_4 t + 1) →
      ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime) ∧ D.IsPolyPrimeSpectrumIdealMemPred S n t y ∧
        ∑ q ∈ S, Real.log q ≤ F N * (logHeightFinrankDef_4 t + 1)

def IsLogHeightFinrankLePred2 (c₀ F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g d K C₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.AbelianHeightsNs38 N → g ≤ N → d ≤ N → K ≤ N →
    C₀ ≤ N → 0 < c₀ N ∧
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : CoreArithmeticNs3828 𝒞 L L') (n : ℤ) (S : Finset ℕ),
      𝒞.IsAbelianHeightsPropPred26 d K a₀ α t y → D.IsSumNeZeroPred2 g t y → D.IsExpNormExistsPred14 C₀ t y →
      (∀ v, logHeight ![(1 : L'), D.core_arithmetic_nonempty_lem t y v] / finrank ℚ L' ≤ C₀ * (logHeightFinrankDef_4 t + 1)) →
      (∀ q ∈ S, q.Prime) → D.IsPolyPrimeSpectrumIdealMemPred S n t y → ∑ q ∈ S, Real.log q ≤ C₀ * (logHeightFinrankDef_4 t + 1) →
      ∃ IsMvpolyPolyExistsPred176 : CoreArithmeticNs3828 𝒞 L L', IsMvpolyPolyExistsPred176.IsSumNeZeroPred2 g t y ∧ IsMvpolyPolyExistsPred176.IsPadicValSubmoduleExistsPred S (c₀ N) t y ∧
        logHeight ![(1 : L'), IsMvpolyPolyExistsPred176.val_fld_3814] / finrank ℚ L' ≤ F N * (logHeightFinrankDef_4 t + 1) ∧
        logHeight ![(1 : L), IsMvpolyPolyExistsPred176.mvpolyPolyDef_720] / finrank ℚ L ≤ F N * (logHeightFinrankDef_4 t + 1) ∧
        logHeight ![(1 : L), IsMvpolyPolyExistsPred176.s / D.s] / finrank ℚ L ≤ F N * (logHeightFinrankDef_4 t + 1) ∧
        (∀ v, logHeight ![(1 : L'), IsMvpolyPolyExistsPred176.core_arithmetic_nonempty_lem t y v] / finrank ℚ L' ≤ F N * (logHeightFinrankDef_4 t + 1)) ∧
        logHeight ![(1 : L'), IsMvpolyPolyExistsPred176.G] / finrank ℚ L' ≤ F N * (logHeightFinrankDef_4 t + 1) ∧
        ∀ f, logHeight ![(1 : L'), IsMvpolyPolyExistsPred176.A f] / finrank ℚ L' ≤ F N * (logHeightFinrankDef_4 t + 1)

def IsLogHeightPrimeLePred (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g d K C₀ c₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.AbelianHeightsNs38 N → g ≤ N → d ≤ N →
    K ≤ N → C₀ ≤ N →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (IsMvpolyPolyExistsPred176 : CoreArithmeticNs3828 𝒞 L L') (S : Finset ℕ),
      (∀ q ∈ S, q.Prime) →
      𝒞.IsAbelianHeightsPropPred26 d K a₀ α t y → IsMvpolyPolyExistsPred176.IsSumNeZeroPred2 g t y → IsMvpolyPolyExistsPred176.IsPadicValSubmoduleExistsPred S c₀ t y →
      logHeight ![(1 : L'), IsMvpolyPolyExistsPred176.val_fld_3814] / finrank ℚ L' ≤ C₀ * (logHeightFinrankDef_4 t + 1) →
      logHeight ![(1 : L), IsMvpolyPolyExistsPred176.mvpolyPolyDef_720] / finrank ℚ L ≤ C₀ * (logHeightFinrankDef_4 t + 1) →
      (∀ v, logHeight ![(1 : L'), IsMvpolyPolyExistsPred176.core_arithmetic_nonempty_lem t y v] / finrank ℚ L' ≤ C₀ * (logHeightFinrankDef_4 t + 1)) →
      logHeight ![(1 : L'), IsMvpolyPolyExistsPred176.G] / finrank ℚ L' ≤ C₀ * (logHeightFinrankDef_4 t + 1) →
      (∀ f, logHeight ![(1 : L'), IsMvpolyPolyExistsPred176.A f] / finrank ℚ L' ≤ C₀ * (logHeightFinrankDef_4 t + 1)) →
      ∃ ζ : SharpForm 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ, IsMvpolyPolyExistsPred176.ArtinGaloisNs138 _ _ false t y ζ ∧
        (∀ q ∈ S, padicValInt q (ζ (den false)) ≤ padicValNat q c₀) ∧
        Real.log (ζ (den false)) ≤ F N c₀ * (logHeightFinrankDef_4 t + 1) ∧
        ∀ l, absDef_4 false l → Arithmetic2.artinGaloisDef (ζ l) ≤ F N c₀ * (logHeightFinrankDef_4 t + 1)

def IsLogHeightFinrankLePred8 (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g d K C₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.AbelianHeightsNs38 N → g ≤ N → d ≤ N → K ≤ N →
    C₀ ≤ N →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D IsMvpolyPolyExistsPred176 : CoreArithmeticNs3828 𝒞 L L'), 𝒞.IsAbelianHeightsPropPred26 d K a₀ α t y →
      D.IsSumNeZeroPred2 g t y → IsMvpolyPolyExistsPred176.IsSumNeZeroPred2 g t y →
      logHeight ![(1 : L'), D.val_fld_3814] / finrank ℚ L' ≤ C₀ * (logHeightFinrankDef_4 t + 1) →
      logHeight ![(1 : L'), IsMvpolyPolyExistsPred176.val_fld_3814] / finrank ℚ L' ≤ C₀ * (logHeightFinrankDef_4 t + 1) →
      logHeight ![(1 : L), D.mvpolyPolyDef_720] / finrank ℚ L ≤ C₀ * (logHeightFinrankDef_4 t + 1) →
      logHeight ![(1 : L), IsMvpolyPolyExistsPred176.s / D.s] / finrank ℚ L ≤ C₀ * (logHeightFinrankDef_4 t + 1) →
      ∃ ζ : SharpForm 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ, IsAbelianHeightsLtPred6 _ _ D IsMvpolyPolyExistsPred176 ζ ∧
        ∀ l : wittSubspaceDef_770 (finrank ℚ L) (finrank ℚ L'), Arithmetic2.artinGaloisDef (ζ (Sum.inr (Sum.inl l))) ≤
          F N * (logHeightFinrankDef_4 t + 1)

def IsLogHeightFinrankLePred4 (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g e d K C₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.AbelianHeightsNs38 N → g ≤ N → e ≤ N →
    d ≤ N → K ≤ N → C₀ ≤ N → ∀ a a' : ℕ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D IsMvpolyPolyExistsPred176 : CoreArithmeticNs3828 𝒞 L L') (n convexMeasureDef_254 : ℤ),
      𝒞.IsAbelianHeightsPropPred26 d K a₀ α t y → D.IsSumNeZeroPred2 g t y → IsMvpolyPolyExistsPred176.IsSumNeZeroPred2 g t y →
      logHeight ![(1 : L), D.mvpolyPolyDef_720] / finrank ℚ L ≤ C₀ * (logHeightFinrankDef_4 t + 1) →
      logHeight ![(1 : L), IsMvpolyPolyExistsPred176.mvpolyPolyDef_720] / finrank ℚ L ≤ C₀ * (logHeightFinrankDef_4 t + 1) →
      logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C₀ * (logHeightFinrankDef_4 t + 1) →
      logHeight ![(1 : L'), IsMvpolyPolyExistsPred176.G] / finrank ℚ L' ≤ C₀ * (logHeightFinrankDef_4 t + 1) →
      logHeight ![(1 : L), IsMvpolyPolyExistsPred176.s / D.s] / finrank ℚ L ≤ C₀ * (logHeightFinrankDef_4 t + 1) →
      0 < n → 0 < convexMeasureDef_254 → Real.log n ≤ C₀ * (logHeightFinrankDef_4 t + 1) →
      Real.log convexMeasureDef_254 ≤ C₀ * (logHeightFinrankDef_4 t + 1) →
      abelianHeightsDef_436 D IsMvpolyPolyExistsPred176 n convexMeasureDef_254 g e a a' ≠ 0 ∧
        logHeight₁ (abelianHeightsDef_436 D IsMvpolyPolyExistsPred176 n convexMeasureDef_254 g e a a') ≤ F N * (a + a' + 1) * (logHeightFinrankDef_4 t + 1)

def IsPrimeLePred26 (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g e d K C₀ c₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.AbelianHeightsNs38 N → g ≤ N → e ≤ N →
    d ≤ N → K ≤ N → C₀ ≤ N → ∀ a a' : ℕ, 0 < a →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D IsMvpolyPolyExistsPred176 : CoreArithmeticNs3828 𝒞 L L') (n convexMeasureDef_254 : ℤ) (S : Finset ℕ),
      𝒞.IsAbelianHeightsPropPred26 d K a₀ α t y → D.IsSumNeZeroPred2 g t y → D.IsExpNormExistsPred14 C₀ t y →
      (∀ q ∈ S, q.Prime) → D.IsPolyPrimeSpectrumIdealMemPred S n t y → 0 < n →
      IsMvpolyPolyExistsPred176.IsSumNeZeroPred2 g t y → IsMvpolyPolyExistsPred176.IsPadicValSubmoduleExistsPred S c₀ t y → 0 < convexMeasureDef_254 →
      (∀ q ∈ S, padicValInt q convexMeasureDef_254 ≤ padicValNat q c₀) →
      (a' : ℝ) * Real.log n + a * finrank ℚ L' * (g * (logHeight
          (fun f => aeval (𝒞.abelianHeightsDef_86 t y) (𝒞.W f)) / finrank ℚ L') - e * logHeightFinrankDef_4 t -
          g * (Real.log |(discr L : ℝ)| / finrank ℚ L)) - finrank ℚ L' * logHeightFinrankDef_4 t -
          F N c₀ * (a + a' + 1) ≤
        Real.log (padicValProdDef S (abelianHeightsDef_436 D IsMvpolyPolyExistsPred176 n convexMeasureDef_254 g e a a').num)

def IsComputableExistsPred200 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ IsLogHeightFinrankExistsPred16 F

def IsComputableExistsPred58 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ IsLogHeightFinrankLePred F

def IsComputableExistsPred74 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ IsLogHeightFinrankLePred18 F

def IsComputableExistsPred178 : Prop :=
  ∃ c₀ F : ℕ → ℕ, Computable c₀ ∧ Computable F ∧ IsLogHeightFinrankLePred2 c₀ F

def IsComputableExistsPred194 : Prop := ∃ F : ℕ → ℕ → ℕ, Computable₂ F ∧ IsLogHeightPrimeLePred F

def IsComputableExistsPred216 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ IsLogHeightFinrankLePred8 F

def IsComputableExistsPred122 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ IsLogHeightFinrankLePred4 F

def IsComputableExistsPred130 : Prop := ∃ F : ℕ → ℕ → ℕ, Computable₂ F ∧ IsPrimeLePred26 F

def IsWittSubspaceEqPred278 : Prop :=
  IsComputableExistsPred48 → IsComputableExistsPred188 → IsComputableExistsPred64 → IsComputableExistsPred110 →
    IsComputableExistsPred22 → IsComputableExistsPred200

def IsWittSubspaceEqPred184 : Prop :=
  IsComputableExistsPred138 → IsComputableExistsPred198 → IsComputableExistsPred58

def IsWittSubspaceEqPred42 : Prop := IsComputableExistsPred198 → IsComputableExistsPred74

def IsWittSubspaceEqPred1172 : Prop :=
  IsComputableExistsPred52 → IsComputableExistsPred68 → IsComputableExistsPred56 → IsComputableExistsPred110 →
    IsComputableExistsPred22 → IsComputableExistsPred178

def IsWittSubspaceEqPred1518 : Prop := IsComputableExistsPred138 → IsComputableExistsPred198 → IsComputableExistsPred194

def IsWittSubspaceEqPred92 : Prop := IsComputableExistsPred198 → IsComputableExistsPred216

def IsWittSubspaceEqPred1058 : Prop := IsComputableExistsPred198 → IsComputableExistsPred122

def IsWittSubspaceEqPred730 : Prop :=
  IsComputableExistsPred42 → IsComputableExistsPred200 → IsComputableExistsPred58 → IsComputableExistsPred74 →
    IsComputableExistsPred178 → IsComputableExistsPred194 → IsComputableExistsPred216 → IsLogHeightPrimeExistsPred → IsComputableExistsPred122 →
    IsComputableExistsPred130 → IsFinrankEqPred2 → IsComputableExistsPred80

end IsPolynomialRingsLePred50

def IsWittSubspaceLePred94 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (g e b N : ℕ) (p₀ : ℕ → ℕ), 𝒞.AbelianHeightsNs38 N → 0 < g → g ≤ N → e ≤ N → b ≤ N →
    𝒞.IsWeightedHomogPrimeTotDegExistsPred2 g e b p₀ → ∀ d n : ℕ, p₀ d ≤ N →
      𝒞.WittSubspaceNs914 g e d (1 / (n + 1 : ℝ)) fun D _ => g * D + C N d n

def IsComputableExistsPred84 : Prop :=
  ∃ C : ℕ → ℕ → ℕ → ℕ, Computable (fun x : ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2) ∧
    IsWittSubspaceLePred94 C

def IsWittSubspaceEqPred766 : Prop :=
  IsComputableExistsPred94 → IsMvpolyPolyIdealNeZeroPred14 → IsComputableExistsPred8 →
    IsPrimeEqPred2 → IsComputableExistsPred160 → IsPrimeLePred94 → IsWittPrimeLePred →
    IsWittPrimeEqPred2 → IsComputableExistsPred80 → IsAbelianHeightsEqPred94 → IsComputableExistsPred42 →
    IsComputableExistsPred84

def IsComputableExistsPred102 : Prop :=
  IsComputableExistsPred126 → IsComputableExistsPred84 → IsComputableExistsPred146 → IsAbelianHeightsNeZeroPred16 →
    ∃ (M₀ : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ), Computable M₀ ∧
      Computable (fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) ∧ IsAbelianHeightsLePred92 M₀ C

end Arithmetic2.AbelianHeights
