module
public import Proofs.AbelianHeights.MatrixLinearNs2836LogHeightDiscr
public import Proofs.MatrixLinear.MatrixLinearNs2836MatrixLinearNs2320
public import Proofs.WittSubspace.MatrixLinearNs2836LawsCoreArithmeticNs2822
public import Proofs.WittSubspace.PolynomialRingsNs1904PolynomialRingsNs958
public import Proofs.AbelianHeights.LogHeightDiscrPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836
open MvPolynomial Arithmetic2.V.EffectiveForm NumberField Height Module Fintype Matrix PolynomialRingsNs1904
open scoped Nat

variable {g M : ℕ}

abbrev MatrixStruct28 (g M : ℕ) : Type := {e : CoreArithmeticNs3768 g M // ∀ j, Even (e.1 j : ℕ) ∧ Even (e.2 j : ℕ)}

def mvpolyPolyMatrixDef (τ : Matrix (Fin g) (Fin g) ℂ) (e : MatrixStruct28 g M) (j : Fin g) : ℂ := matrixDef_900 {j} M τ 0 e

def mvpolyPolyDef_22 (τ : Matrix (Fin g) (Fin g) ℂ) (c : CoreArithmeticNs3768 g M × CoreArithmeticNs3768 g M)
    (P : MvPolynomial (Fin g) ℂ) : ℂ := ∑' n : (Fin g → ℤ) × (Fin g → ℤ),
  let u : Fin g → ℝ := fun j => n.1 j + ((c.1.1 j : ℕ) : ℝ) / M
  let u' : Fin g → ℝ := fun j => n.2 j + ((c.2.1 j : ℕ) : ℝ) / M
  eval (fun j => u j + Complex.I * u' j) P * matrixDef_738 τ (fun j => ((c.1.2 j : ℕ) : ℂ) / M) u *
    matrixDef_738 τ (fun j => ((c.2.2 j : ℕ) : ℂ) / M) u'

def mvpolyPolyMatrixDef_62 (τ : Matrix (Fin g) (Fin g) ℂ) (q : (Fin g → MatrixStruct28 g M) × Fin g) :
    MvPolynomial (Fin g) ℂ := ((Matrix.of fun i l => C (mvpolyPolyMatrixDef τ (q.1 i) l)).updateRow q.2 X).det

def matrixDef_238 (τ : Matrix (Fin g) (Fin g) ℂ) {s D : ℕ} (q : (Fin s → CoreArithmeticNs3768 g M × CoreArithmeticNs3768 g M) ×
    (Fin D → Fin s × (Fin g → MatrixStruct28 g M) × Fin g)) : ℂ :=
  ∏ j, mvpolyPolyDef_22 τ (q.1 j) (∏ i with (q.2 i).1 = j, mvpolyPolyMatrixDef_62 τ (q.2 i).2)

def IsMatrixPropPred18 (M₀ : ℕ → ℕ → ℕ) (P : ∀ (g _ M : ℕ) (_ : Matrix (Fin g) (Fin g) ℂ) (L : Type) [Field L]
    [NumberField L], (L →+* ℂ) → (CoreArithmeticNs3768 g M → L) → Prop) : Prop :=
  ∀ g n, 2 ≤ g → 0 < M₀ g n ∧ ∀ M, 0 < M → M₀ g n ∣ M → ∀ τ, Siegel τ → ∀ (L : Type) [Field L] [NumberField L]
    (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L), IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y → P g n M τ L i y

variable (M₀ : ℕ → ℕ → ℕ) (G : ℕ → ℕ)

def PolynomialRingsNs312 : Prop := IsMatrixPropPred18 M₀ fun g n M τ _ _ _ _ _ => ∀ P : MvPolynomial (Fin g) ℂ, P ≠ 0 →
  P.totalDegree ≤ n → ∃ c : CoreArithmeticNs3768 g M × CoreArithmeticNs3768 g M, mvpolyPolyDef_22 τ c P ≠ 0

def IsWittSubspaceExistsPred276 : Prop := IsMatrixPropPred18 M₀ fun g n M τ L _ _ i y => ∀ s D, s + D ≤ n →
  ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (i' : L' →+* ℂ) (w : _ → L'),
    i'.comp (algebraMap L L') = i ∧ IsAbelianHeightsExistsPred10 i' (matrixDef_238 (M := M) (s := s) (D := D) τ) w ∧
      abelianHeightsDef_280 L w ≤ (D * (g + 1) + 2 * s + 1) * logHeight y + G (g + n + M) * finrank ℚ L

def IsWittSubspaceEqPred186 : Prop := IsMatrixPropPred18 M₀ fun g n M τ L _ _ i y =>
  let D := fun E : Fin g → MatrixStruct28 g M => matrixDetMatrixDef_14 M τ (Subtype.val ∘ E)
  D ≠ 0 ∧ ∀ w : _ → L, IsAbelianHeightsExistsPred10 i D w →
    (g + 2 - 1 / (n + 1 : ℝ)) * logHeight y ≤ logHeight w + G (g + n + M) * finrank ℚ L

def Positivity : Prop := IsMatrixPropPred18 M₀ fun g n M τ L _ _ i y => ∀ (H : MatrixStruct28 g M → Fin g → L)
  (Λ : Matrix (Fin g) (Fin g) ℂ), (∀ e, mvpolyPolyMatrixDef τ e = (i ∘ H e) ᵥ* Λ) → ∀ D ≤ 2 * g ^ 3,
    IsMvpolyPolySumNeZeroPred H D ((D - 1 / (n + 1 : ℝ)) * logHeight y - G (g + n + M) * finrank ℚ L)

def IsMvpolyPolyPropPred154 (s : ℕ) (R : CoreArithmeticNs3768 g M → MatrixStruct28 g M → MatrixStruct28 g M → CoreArithmeticNs3768 g M →
    MvPolynomial (Option (CoreArithmeticNs3768 g M)) ℤ) : Prop := ∀ a e e',
  (∀ c, Bounded2 s (R a e e' c) ∧ (R a e e' c).IsWeightedHomogeneous (fun o => o.elim 0 fun _ => 1) 3) ∧
  ∀ τ, Siegel τ → let r := fun c => aeval (fun o : Option _ => o.elim (matrixLinearDef_1310 M) (matrixDef_668 M τ)) (R a e e' c)
    ∑ c, r c * matrixDef_668 M τ c = 0 ∧ ∀ j k, 2 ^ g * matrixDef_668 M τ a ^ 2 *
      (mvpolyPolyMatrixDef τ e j * mvpolyPolyMatrixDef τ e' k + mvpolyPolyMatrixDef τ e k * mvpolyPolyMatrixDef τ e' j) = ∑ c, r c * matrixDef_900 {j, k} M τ 0 c

def IsMvpolyPolyExistsPred168 : Prop := ∀ g M, 0 < M → 2 ∣ M → ∃ R, IsMvpolyPolyPropPred154 (g := g) (M := M) (G (g + M)) R

def mvpolyPolyDef_358 (T : PolynomialRingsNs1592 g M) (R : CoreArithmeticNs3768 g M → MatrixStruct28 g M → MatrixStruct28 g M →
    CoreArithmeticNs3768 g M → MvPolynomial (Option (CoreArithmeticNs3768 g M)) ℤ)
    (U : T.cone.A → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) : WittSubspaceLawsNs2 T.cone g where
  E := MatrixStruct28 g M
  D E := T.D (Subtype.val ∘ E)
  R a e e' c := aeval (fun o : Option _ => o.elim T.root fun b => X (.inl (T.val_fld_4770.symm b))) (R (T.val_fld_4770 a) e e' (T.val_fld_4770 c))
  U := U

def IsWittSubspaceExistsPred238 (P : ∀ (g M _ : ℕ) (T : PolynomialRingsNs1592 g M), WittSubspaceLawsNs2 T.cone g → Prop) : Prop :=
  ∀ (g M s : ℕ) (T : PolynomialRingsNs1592 g M) R U, IsWittSubspaceExistsPred62 g M → PolynomialRingsBoundsNs2 T s → IsMvpolyPolyPropPred154 s R →
    (∀ α, Bounded2 s (U α) ∧ ∃ n a : ℕ, n ∣ s ! ^ a ∧ T.cone.Δ α = n • U α) → P g M s T (mvpolyPolyDef_358 T R U)

def IsWittSubspaceEqPred56 : Prop := IsWittSubspaceExistsPred238 fun _ _ s _ 𝓗 => 𝓗.Sized2 (G s)

def PolynomialRingsNs730 : Prop := IsWittSubspaceExistsPred238 fun _ _ _ _ 𝓗 => 𝓗.CoreArithmeticNs134

def IsIdealExistsPred76 : Prop := IsWittSubspaceExistsPred238 fun g M s T 𝓗 =>
  ∃ (N : ℕ) (F : MatrixLinearNs1642 T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) g) (ι : 𝓗.E → F.val_fld_2828), T.N₀ ∣ N ∧ N ∣ (G s)! ∧
    F.schemes_curves_prop_lem_1272 ∣ (G s)! ∧ F.rank ≤ G s ∧ F.coreArithmeticDef_1082 ≤ G s ∧ card F.val_fld_466 ≤ s ∧
    (∀ a, ∃ c, F.coord a = coreArithmeticDef_2682 M c) ∧ Nonempty (T.ComplexAnalyticStruct8 N F) ∧
    IsWittSubspacePropPred16 F ι (𝓗.IsCardAbsSumLePred2 rfl (Ideal.Quotient.mk T.cone.I))

def IsWittSubspaceExistsPred272 : Prop := IsWittSubspaceExistsPred238 fun _ _ s _ 𝓗 => ∃ b ≤ G s, 𝓗.WittSubspaceNs788 b (G s)

def CombinatoricsGraphNs1104 : Prop := ∀ (g M : ℕ) (T : PolynomialRingsNs1592 g M) (τ : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ), Siegel τ → κ ≠ 0 →
  (∃ E, matrixDetMatrixDef_14 M τ E ≠ 0) → ∃ x : T.cone.θ ⊕ T.cone.η → ℂ, (∀ P ∈ T.cone.I, aeval x P = 0) ∧
    (∀ a, x (.inl a) = κ * matrixDef_668 M τ (T.val_fld_4770 a)) ∧ aeval x T.root = matrixLinearDef_1310 M ∧
    (∀ f, aeval x (T.cone.W f) = T.c * κ ^ abelianHeightsDef_282 g * matrixDetMatrixDef_8 M τ (T.val_fld_2292 f)) ∧
    (∀ E, aeval x (T.D E) = T.c * κ ^ (g + 2) * matrixDetMatrixDef_14 M τ E) ∧ (∃ α, aeval x (T.cone.Δ α) ≠ 0) ∧
    ∀ v, WittSubspaceLawsNs2.ConvexMeasureConeNs6 T.cone x v → ∃ (μ : ℂ) (B : Matrix (Fin g) (Fin g) ℂ), B.IsSymm ∧
      ∀ a, v (.inl a) = μ * x (.inl a) + ∑ j, ∑ k, B j k * matrixDef_900 {j, k} M τ 0 (T.val_fld_4770 a)

def IsAbsExistsPred316 : Prop := IsWittSubspaceExistsPred238 fun g M s T 𝓗 => ∀ N, M₀ g N ∣ M → ∀ τ, Siegel τ → ∀ (L : Type) [Field L]
  [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L) a₀, IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y →
  y (T.val_fld_4770 a₀) = 1 → ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (x : _ → L') (E₀ : _),
    𝓗.CoreArithmeticNs3170 N (G (s + N + finrank ℚ L)) (y ∘ T.val_fld_4770) x a₀ E₀

def IsWittSubspaceExistsPred92 (M₁ : ℕ → ℕ) : Prop := ∀ g, 2 ≤ g → 0 < M₁ g ∧ ∀ M, 0 < M → M₁ g ∣ M →
  IsWittSubspaceExistsPred62 g M ∧ ∀ s₀, ∃ s, s₀ ≤ s ∧ s ≤ G (g + M + s₀) ∧ ∃ T : PolynomialRingsNs1592 g M, PolynomialRingsBoundsNs2 T s

def wittSubspaceDef_444 (g n : ℕ) : ℕ := 100 * (g + 1) ^ 8 * (n + 1)

def IsWittSubspaceEqPred2 : Prop := PolynomialRingsNs312 M₀ ∧ ∀ G G', CoreArithmeticNs78 1 G G' → IsWittSubspaceExistsPred276 M₀ G' ∧ IsWittSubspaceEqPred186 M₀ G'
def PolynomialRingsNs1430 : Prop := ∀ M₁ G G', Lift G G' → PolynomialRingsNs312 M₁ → IsWittSubspaceExistsPred276 M₁ G → IsWittSubspaceEqPred186 M₁ G →
  Positivity (fun g n => M₁ g (wittSubspaceDef_444 g n)) G'
def IsWittSubspaceEqPred920 : Prop := ∀ G G', Lift G G' → IsMvpolyPolyExistsPred168 G'
def IsWittSubspaceEqPred182 : Prop := ∀ G G', Lift G G' → IsWittSubspaceEqPred56 G'
def PolynomialRingsNs424 : Prop := ∀ G G', Lift G G' → IsWittSubspaceEqPred448 G → IsWittSubspaceNeZeroPred8 G → IsIdealExistsPred76 G'
def IsWittSubspaceEqPred888 : Prop := PolynomialRingsNs806 → IsPrimeExistsPred158 → WittSubspaceNs1094 →
  ∀ G G', Lift G G' → IsWittSubspaceEqPred448 G → IsIdealExistsPred76 G → IsWittSubspaceExistsPred272 G'
def ArtinGaloisNs1178 : Prop := CombinatoricsGraphNs1104 → ∀ M₁ M₂ M₃ G G', Lift G G' →
  (IsAbelianHeightsLePred86 M₁ fun g n M d => G (g + n + M) * d) → IsWittSubspaceEqPred186 M₂ G → Positivity M₃ G →
    IsAbsExistsPred316 (fun g n => M₁ g n * M₂ g n * M₃ g n) G'
def AbelianHeightsNs88 : Prop := IsMatrixExistsPred28 → PolynomialRingsNs730 → ∀ M₁ M₂ G G', Lift G G' → (∀ g n, 2 ≤ g → 0 < M₂ g n) →
  IsWittSubspaceExistsPred92 G M₁ → IsMvpolyPolyExistsPred168 G → IsWittSubspaceEqPred56 G → IsWittSubspaceExistsPred272 G → IsAbsExistsPred316 M₂ G → CoreArithmeticNs3806 G →
    IsLogHeightDiscrFinrankLePred (fun g n => M₁ (max g 2) * M₂ (max g 2) (matrix_linear_le_lem_536 (max g 2) n)) fun g n M d => G' (g + n + M + d)

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
