import Proofs.ArtinGalois.MatrixLinearNs1896LatticeMatrixLinearLe

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

def IsSubadditiveTensorNorm : Prop := ArtinGaloisStruct86 fun L Ω _ _ _ t => ∀ (Y : Type) [AddCommGroup Y] [Module Ω Y] (S : Finset Y),
  MatrixLinearLocalNs (fun b : ArtinGaloisDefsNs6 L t => expDef_2 b.1 (S : Set Y)) (.span Ω (S : Set Y)) ∧
  ∀ (b : ArtinGaloisDefsNs6 L t), ∀ φ ∈ Submodule.span Ω (S : Set Y), ∀ r, expDef_2 b.1 (S : Set Y) φ ≤ r ↔
    ∃ c : Y → Ω, (∀ s ∈ S, b.1 (c s) ≤ r) ∧ φ = ∑ s ∈ S, c s • s

def CoreArithmeticNs202 : Prop := ArtinGaloisStruct86 fun L Ω _ _ _ t => ∀ (Y : Type) [AddCommGroup Y] [Module Ω Y] (ν : ArtinGaloisDefsNs6 L t → Y → ℝ≥0)
  (U : Submodule Ω Y) (f : Y →ₗ[Ω] Y) (S : Finset Y), MatrixLinearLocalNs ν U → ∃ (ν' : ArtinGaloisDefsNs6 L t → Y → ℝ≥0) (U' : Submodule Ω Y),
    MatrixLinearLocalNs ν' U' ∧ (∀ φ ∈ U, f φ ∈ U' ∧ ∀ b, ν' b (f φ) ≤ ν b φ) ∧ MatrixLinearNs622 ν' U' (S : Set Y) ∧
    ∀ b, ∀ ψ ∈ U', ν' b ψ ≤ 1 → ∃ φ ∈ U, ν b φ ≤ 1 ∧ ∃ c : Y → Ω, (∀ s ∈ S, b.1 (c s) ≤ 1) ∧ ψ = f φ + ∑ s ∈ S, c s • s

def WittSubspaceSetupNs : Prop := ArtinGaloisStruct86 fun L Ω _ _ _ t => ∀ (J : Type) [Fintype J] (l : J → ArtinGaloisDefsNs6 L t → ℝ≥0), (∀ j, PolynomialRingsNs10 (l j)) →
  MatrixLinearLocalNs (prod_eq_lem_8 l) (⊤ : Submodule Ω (J → Ω)) ∧ submoduleDef_78 (prod_eq_lem_8 l) (⊤ : Submodule Ω (J → Ω)) = -∑ j, integrable_integral_eq_of_tendsto_lem fun b => matrixLinearDef_900 (l j b)

def IsFinrankSubmoduleExistsPred10 : Prop := ArtinGaloisStruct86 fun L Ω _ _ _ t => ∀ (Y : Type) [AddCommGroup Y] [Module Ω Y] (ν : ArtinGaloisDefsNs6 L t → Y → ℝ≥0)
  (U : Submodule Ω Y) (u : Y →ₗ[Ω] Y), MatrixLinearLocalNs ν U → ∃ (h_step_hyp_23374 ν₂ : ArtinGaloisDefsNs6 L t → Y → ℝ≥0) (U₀ U₂ : Submodule Ω Y),
    MatrixLinearLocalNs h_step_hyp_23374 U₀ ∧ MatrixLinearLocalNs ν₂ U₂ ∧ finrank Ω U₀ + finrank Ω U₂ = 2 * finrank Ω U ∧
    submoduleDef_78 h_step_hyp_23374 U₀ + submoduleDef_78 ν₂ U₂ = 2 * submoduleDef_78 ν U ∧
    (∀ b, ∀ φ ∈ U₀, h_step_hyp_23374 b φ ≤ 1 → φ ∈ U ∧ ν b φ ≤ 1 ∧ u φ ∈ U ∧ ν b (u φ) ≤ 1) ∧
    ∀ b, ∀ φ ∈ U₂, ν₂ b φ ≤ 1 → ∃ ψ ∈ U, ∃ χ ∈ U, ν b ψ ≤ 1 ∧ ν b χ ≤ 1 ∧ φ = ψ + u χ

def IsFinrankSubmoduleSumExistsPred : Prop := ArtinGaloisStruct86 fun L Ω _ _ _ t => ∀ (Y Y' ι : Type) [AddCommGroup Y] [Module Ω Y] [AddCommGroup Y']
  [Module Ω Y'] [Fintype ι] [LinearOrder ι] (ν : ArtinGaloisDefsNs6 L t → Y → ℝ≥0) (U : Submodule Ω Y) (p : ι → Y →ₗ[Ω] Y'),
  MatrixLinearLocalNs ν U → (∀ φ ∈ U, (∀ i, p i φ = 0) → φ = 0) → ∃ (ν' : ι → ArtinGaloisDefsNs6 L t → Y' → ℝ≥0) (U' : ι → Submodule Ω Y'),
    finrank Ω U = ∑ i, finrank Ω (U' i) ∧ submoduleDef_78 ν U = ∑ i, submoduleDef_78 (ν' i) (U' i) ∧ ∀ i, MatrixLinearLocalNs (ν' i) (U' i) ∧
    (∀ φ ∈ U, (∀ j, i < j → p j φ = 0) → p i φ ∈ U' i ∧ ∀ b, ν' i b (p i φ) ≤ ν b φ) ∧
    ∀ b, ∀ a ∈ U' i, ∃ φ ∈ U, (∀ j, i < j → p j φ = 0) ∧ p i φ = a ∧ ν b φ = ν' i b a

def IsArtinGaloisExistsPred6 : Prop := ArtinGaloisStruct86 fun L Ω _ _ _ t => ∀ φ : ArtinGaloisDefsNs6 L t → ℝ, ConvexMeasureNs18 φ → 0 < integrable_integral_eq_of_tendsto_lem φ →
  ∃ a : Ω, a ≠ 0 ∧ ∀ b, 0 ≤ matrixLinearDef_900 (b.1 a) + φ b

def IsArtinGaloisExistsPred350 : Prop := ArtinGaloisStruct86 fun L Ω _ _ _ t => ∀ V : ValuationSubring Ω, (∀ c : L, algebraMap L Ω c ∈ V) →
  ∃ b : ArtinGaloisDefsNs6 L t, ∀ a, b.1 a ≤ 1 → a ∈ V

def MvpolyPolyCoeffStruct46 : Prop := ArtinGaloisStruct86 fun L Ω _ _ _ t => ∀ (ι : Type) [Fintype ι],
  (∀ Q : Finset (ι → L), 0 ∉ Q → ∃ l : ι → L, ∀ z ∈ Q, l ⬝ᵥ z ≠ 0) ∧
  (∀ (Y : Type) [AddCommGroup Y] [Module Ω Y] (a : ι → Y), a ≠ 0 → ∃ z : ι → L, z ≠ 0 ∧ ∀ l : ι → L, l ⬝ᵥ z ≠ 0 →
    ∑ i, algebraMap L Ω (l i) • a i ≠ 0) ∧ ∀ (a : ι → Ω) (l₀ : ι → L), ∑ i, algebraMap L Ω (l₀ i) * a i ≠ 0 →
    WittSubspaceNs266 (fun b : ArtinGaloisDefsNs6 L t => b.1 (∑ i, algebraMap L Ω (l₀ i) * a i) = Finset.univ.sup fun i => b.1 (a i)) ∧
    ∃ Q : Finset (ι → L), 0 ∉ Q ∧ ∀ l₁ : ι → L, (∀ z ∈ Q, l₁ ⬝ᵥ z ≠ 0) → ∀ p : ArtinGaloisDefsNs6 L t → Prop, WittSubspaceNs266 p →
      {c : L | ∃ b, ¬p b ∧
        b.1 (∑ i, algebraMap L Ω (l₀ i + c * l₁ i) * a i) ≠ Finset.univ.sup fun i => b.1 (a i)}.Finite

def IsSubmoduleExistsPred2 : Prop := IsArtinGaloisPropPred84 fun L Ω K _ _ _ _ _ t _ => ∀ (Y : Type) [AddCommGroup Y] [Module Ω Y]
  (Λ : ValuationSubring K → Set Y) (ν : ArtinGaloisDefsNs6 L t → Y → ℝ≥0) (U : Submodule Ω Y), ArtinGaloisDegreeNs Λ ν U → 0 < submoduleDef_78 ν U →
    ∃ φ : Y, φ ≠ 0 ∧ ∀ V, Over L Ω V → φ ∈ Λ V

def IsNormSumLePred10 : Prop := IsArtinGaloisPropPred84 fun L Ω K _ _ _ _ _ _ x => ∀ (F : Type) [Field F] [Algebra Ω F] [Algebra F K]
  [IsScalarTower Ω F K] (y : F), algebraMap F K y = x → ∀ T : Finset F, ArtinGaloisMemNs T → ∃ (l : List F) (R : Finset F),
    PolynomialRingsNs910 Ω l ∧ ArtinGaloisMemNs R ∧ CombinatoricsGraphNs772 L Ω (artinGaloisDef_1180 K l) (core_arithmetic_eq_lem_154 K T + core_arithmetic_eq_lem_154 K R)

def MatrixLinearNs30 : Prop := IsArtinGaloisPropPred84 fun L Ω K _ _ _ _ _ _ _ => ∀ D : ArtinGaloisNs28 K, PolynomialRingsNs30 L Ω K D

def Sub : Prop := IsArtinGaloisPropPred84 fun _ _ K _ _ _ _ _ _ _ => ∀ (W : Type) [AddCommGroup W] [Module K W]
  [Module.Finite K W] (G : Finset W) (A : Submodule K W), ∃ (G' : Finset W) (S : Finset K), ArtinGaloisMemNs S ∧ ∀ V γ w,
    w ∈ convex_measure_mem_lem_12 V γ (G' : Set W) ↔ w ∈ A ∧ w ∈ convex_measure_mem_lem_12 V (γ * matrix_linear_le_lem_4 (core_arithmetic_eq_lem_154 K S) V) (G : Set W)

def IsSubmoduleExistsPred62 : Prop := IsArtinGaloisPropPred84 fun L Ω K _ _ _ _ _ _ _ => ∀ (W : Type) [AddCommGroup W] [Module K W]
  [Module.Finite K W] (G : Finset W) (A : Submodule K W) (w : W),
  (Submodule.span K (G : Set W) = ⊤ → w ∉ A → ∃ M, CoreArithmeticNs24 L Ω G A w M) ∧ 
    ∀ M w' M', CoreArithmeticNs24 L Ω G A w M → CoreArithmeticNs24 L Ω G A w' M' → A ⊔ K ∙ w = A ⊔ K ∙ w' → PolynomialRingsChainNs4 L Ω M M'

def IsArtinGaloisPropPred44 (L Ω K : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] (p : ∀ (W σ : Type)
    [AddCommGroup W] [Module K W] [Fintype σ], artinGaloisDef_192 σ → Finset W → Basis σ K W → (σ → ArtinGaloisNs28 K) → Prop) : Prop :=
  ∀ (W σ : Type) [AddCommGroup W] [Module K W] [Fintype σ] (o : artinGaloisDef_192 σ) (G : Finset W) (e : Basis σ K W)
    (M : σ → ArtinGaloisNs28 K), Chain2 L Ω o G e M → p W σ o G e M

def Frames2 : Prop := IsArtinGaloisPropPred84 fun L Ω K _ _ _ _ _ _ _ => IsArtinGaloisPropPred44 L Ω K fun W σ _ _ _ o G e M => ∀ V,
  Over L Ω V → ∃ w : σ → W, (∀ i, w i ∈ convex_measure_mem_lem_12 V 1 (G : Set W) ∧ (∀ j, ArtinGaloisNormNs2 o i j → e.repr (w i) j = 0) ∧
    V.valuation (e.repr (w i) i) = matrix_linear_le_lem_4 (M i) V) ∧ ∀ g ∈ convex_measure_mem_lem_12 V 1 (G : Set W), ∃ c : σ → K, (∀ i, c i ∈ V) ∧
      g = ∑ i, c i • w i

def PolynomialRingsWeightedNs : Prop := IsArtinGaloisPropPred84 fun L Ω K _ _ _ _ _ _ _ => IsArtinGaloisPropPred44 L Ω K fun _ _ _ _ _ o G e M => ∀ V,
  Over L Ω V → ∀ m D φ, IsCoreArithmeticExistsPred16 G e m D V φ → ∀ α, (∀ β, α ≺[o] β → φ.coeff β = 0) →
    V.valuation (φ.coeff α) ≤ matrix_linear_le_lem_4 (mono M α + D) V

def CoreArithmeticNs3032 : Prop := IsArtinGaloisPropPred84 fun L Ω K _ _ _ _ _ _ _ => IsArtinGaloisPropPred44 L Ω K fun _ _ _ _ _ _ G e M => ∀ o' M',
  Chain2 L Ω o' G e M' → CombinatoricsGraphNs772 L Ω (∑ i, M i) (∑ i, M' i)

def CardSumStruct : Prop := ∀ (σ : Type) [Fintype σ] (m : ℕ) (I : Finset (σ →₀ ℕ)), (∀ α, α ∈ I ↔ ∑ i, α i = m) →
  ∀ (b : σ → σ → ℝ) (ρ : ℝ), ρ = Fintype.card σ → ρ * (ρ + 1) * ∑ α ∈ I, ∑ i, ∑ j, α i * α j * b i j =
    I.card * (m * (m + ρ) * ∑ i, b i i + m * (m - 1) * ∑ i, ∑ j, b i j)

def IsArtinGaloisExistsPred64 : Prop := IsArtinGaloisPropPred84 fun L Ω K _ _ _ _ _ _ _ => ∀ (W : Type) [AddCommGroup W] [Module K W]
  [Module.Finite K W] (G : Finset W), ∃ R : ArtinGaloisNs28 K, ∀ (σ : Type) [Fintype σ] (e : Basis σ K W) m D φ, φ ≠ 0 →
    (∀ V, Over L Ω V → IsCoreArithmeticExistsPred16 G e m D V φ) → EffectiveForm L Ω (D + (m : ℚ) • R)

def IsSumExistsPred46 : Prop := IsArtinGaloisPropPred84 fun L Ω K _ _ _ _ _ _ _ => ∀ (W : Type) [AddCommGroup W] [Module K W]
  (o : artinGaloisDef_192 (Fin 2)) (G : Finset W) (e : Basis (Fin 2) K W) M, Chain2 L Ω o G e M → ∀ m D φ, φ ≠ 0 →
    (∀ V, Over L Ω V → IsCoreArithmeticExistsPred16 G e m D V φ) → ∃ (w : Fin m → W) (N : Fin m → ArtinGaloisNs28 K),
      (∀ i, CoreArithmeticNs24 L Ω G ⊥ (w i) (N i)) ∧ EffectiveForm L Ω (∑ i, N i + D)

def WittSubspaceNs1140 : Prop := ∀ ρ : ℕ, (∃ o : artinGaloisDef_192 (Fin ρ), ∀ i j, ArtinGaloisNormNs2 o i j ↔ i < j) ∧
  ∃ o : artinGaloisDef_192 (Fin ρ), ∀ i j, ArtinGaloisNormNs2 o i j ↔ j < i

def CombinatoricsGraphNs30 : Prop := IsArtinGaloisPropPred84 fun _ Ω K _ _ _ _ _ _ x => ∀ S : Finset K, ∃ F : IntermediateField Ω K,
  MatrixLinearNs232 Ω F ∧ x ∈ F ∧ ∀ s ∈ S, s ∈ F

def IsArtinGaloisEqPred652 : Prop := Base → WittSubspaceSetupNs → IsSubadditiveTensorNorm
def IsArtinGaloisEqPred354 : Prop := Base → IsSubadditiveTensorNorm → CoreArithmeticNs202
def IsMatrixLinearEqPred1650 : Prop := Base → WittSubspaceSetupNs
def IsArtinGaloisEqPred424 : Prop := Base → IsFinrankSubmoduleExistsPred10
def IsArtinGaloisEqPred514 : Prop := Base → IsFinrankSubmoduleSumExistsPred
def IsArtinGaloisEqPred232 : Prop := Base → IsArtinGaloisExistsPred6
def IsArtinGaloisEqPred1900 : Prop := Base → IsArtinGaloisExistsPred350
def IsArtinGaloisEqPred670 : Prop := Base → MvpolyPolyCoeffStruct46
def IsArtinGaloisEqPred1266 : Prop := Base → IsArtinGaloisExistsPred6 → IsArtinGaloisExistsPred350 → IsSubmoduleExistsPred2
def IsArtinGaloisEqPred108 : Prop := IsNormSumLePred10
def IsWittSubspaceEqPred1406 : Prop := MatrixLinearNs30
def CoreArithmeticNs3982 : Prop := Sub
def IsArtinGaloisEqPred1626 : Prop := Sub → IsSubmoduleExistsPred62
def AbelianHeightsNs200 : Prop := Frames2
def IsArtinGaloisEqPred798 : Prop := Frames2 → PolynomialRingsWeightedNs
def IsMatrixLinearEqPred1020 : Prop := Frames2 → CoreArithmeticNs3032
def IsArtinGaloisEqPred1972 : Prop := CardSumStruct
def IsArtinGaloisEqPred2104 : Prop := IsArtinGaloisExistsPred64
def IsMatrixLinearEqPred1060 : Prop := IsSubmoduleExistsPred62 → Frames2 → IsSumExistsPred46
def IsMatrixLinearEqPred1848 : Prop := WittSubspaceNs1140
def IsMonoNeZeroPred : Prop := Base → CombinatoricsGraphNs30

end Arithmetic2.Parshin.MatrixLinearNs1896
