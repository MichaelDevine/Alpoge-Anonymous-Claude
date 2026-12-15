import Proofs.MatrixLinear.ArtinGaloisNs2MatrixLinearPred16
import Proofs.MatrixLinear.ArtinGaloisNs2MatrixLinearPred8

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

section CMFieldProperties

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ} {t : Ω}

structure IsCoreArithmeticPropPred12 (E : Ext Ω F ρ r) (N : CoreArithmeticNs172 L t) (j : (Ω ≃ₐ[N.1] Ω) → CoreArithmeticValuesNs2 Ω F F) : Prop where
  base : ∀ γ c, (j γ).τ c = γ c
  fixed : ∀ γ, E.ArtinGaloisNs22 L t (j γ)
  one : ∀ f, (j 1).σ f = f
  cont : ∀ f, ∃ N' : CoreArithmeticNs172 L t, ∀ γ γ', (∀ a ∈ N'.1, γ a = γ' a) → (j γ).σ f = (j γ').σ f

variable (L Ω) in
def ConvexMeasureNs2124 {ι : Type} [Fintype ι] (s : ι → F) (p : F → Prop) : Prop :=
  ∃ Z : Finset (ι → L), 0 ∉ Z ∧ ∀ l : ι → L, (∀ z ∈ Z, l ⬝ᵥ z ≠ 0) → p (∑ i, IsAbelianHeightsLePred24 Ω (l i) * s i)

variable (K : Type) [Field K] [Algebra Ω K] [Algebra F K] (t) (E : Ext Ω F ρ r) (d : Finset (MatrixLinearBaseNs Ω F ρ))

def cont_deriv_norm_eq_lem_4 : ArtinGaloisNs28 K := IsSubmoduleIffPred (algebraMap F K ∘ fun i : d => i.1.s)

def artinGaloisDef_1328 : ArtinGaloisNs28 K := (1 / 3 : ℚ) • (IsSubmoduleIffPred (algebraMap F K ∘ fun q : E.l => q.1) - (E.k : ℚ) • convex_measure_eq_lem_120 K t)

def artinGaloisDef_34 : ArtinGaloisNs28 K := cont_deriv_norm_eq_lem_4 K d + artinGaloisDef_1328 t K E - IsSubmoduleIffPred (algebraMap F K ∘ fun i : d => i.1.g.2)

variable (L) in
def FewOptimal (n : ℤ) (z : ArtinGaloisDefsNs6 L t → ℝ) (q : F) : Prop := ∀ b, ∃ μ, IsValIffPred2 t E b.1 d μ ∧ matrixLinearDef_392 E.X μ n q ≤ z b

end CMFieldProperties

def IsArtinGaloisPropPred98 (p : ∀ (L Ω F K : Type) [Field L] [Field Ω] [Field F] [Field K] [Algebra L Ω] [Algebra Ω F] [Algebra Ω K]
    [Algebra F K] [MatrixLinearNs232 Ω F] (_ : Ω) (ρ r : ℕ), Ext Ω F ρ r → (ArtinGaloisNs28 K →ₗ[ℚ] ArtinGaloisNs28 K →ₗ[ℚ] ℝ) → Prop) : Prop :=
  IsMatrixLinearPropPred8 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (K : Type) [Field K] [Algebra Ω K] [Algebra F K] [IsScalarTower Ω F K],
    CoreArithmeticValuesNs Ω (algebraMap F K E.X.x) → ∀ B, ArtinGaloisStruct472 L t (algebraMap F K E.X.x) B → p L Ω F K t ρ r E B

def ConvexMeasureNs30 : Prop := IsMatrixLinearPropPred70 fun L Ω F _ _ _ _ _ _ t C => ∀ (r : ℕ) (ξ : Fin r → F →ₗ[Ω] Ω) (d : Derivation ℤ Ω Ω)
  (a : Derivation ℤ F F), d t = 1 → (∀ c, d (algebraMap L Ω c) = 0) → ConvexMeasureNs256 d a →
  (∀ η ∈ C.X.R 2 0, (∀ i, ξ i η = 0) → sumDef_80 C.X a η = 0) →
    ∃ (ρ : ℕ) (E : Ext Ω F ρ r) (η : _), E.X = C.X ∧ E.Is L t η ξ ∧ ∀ v, E.Ξ *ᵥ v = 0 → E.κ ⬝ᵥ v = 0

def ArtinGaloisNs8 : Prop := IsMatrixLinearPropPred8 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ =>
  CoreArithmeticValuesNs Ω (algebraMap F (AlgebraicClosure F) E.X.x) ∧ 0 < finrank Ω⟮E.X.x⟯ F ∧
  ∃ A A', MatrixLinearStruct40 L t (algebraMap F (AlgebraicClosure F) E.X.x) A A' ∧
    ∀ f, A (algebraMap F _ f) = algebraMap F _ (E.a f) ∧ A' (algebraMap F _ f) = algebraMap F _ (E.X.D f)

def ArtinGaloisNs2536 : Prop := IsMatrixLinearPropPred8 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ N₀ : CoreArithmeticNs172 L t,
  ∃ (N : CoreArithmeticNs172 L t) (j : _), N₀.1 ≤ N.1 ∧ IsCoreArithmeticPropPred12 E N j

def MatrixLinearValueNs : Prop := IsMatrixLinearPropPred8 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ j, E.ArtinGaloisNs22 L t j → ∀ (b b' : ArtinGaloisDefsNs6 L t) n d,
  b.ConvexMeasureNs1152 j.τ b' → (PolynomialRingsNs232 L t E n b'.1 d → PolynomialRingsNs232 L t E n b.1 (d.image (MatrixLinearBaseNs.matrix_linear_eq_lem_120 j))) ∧
    ∀ z y, IsSubmoduleMatrixDetExistsPred4 E b'.1 d z y → IsSubmoduleMatrixDetExistsPred4 E b.1 (d.image (MatrixLinearBaseNs.matrix_linear_eq_lem_120 j)) z y

def CoreArithmeticNs3938 : Prop := IsMatrixLinearPropPred8 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ j, E.ArtinGaloisNs22 L t j → ∀ (b b' : ArtinGaloisDefsNs6 L t) n d μ 𝒱 z,
  b.ConvexMeasureNs1152 j.τ b' → Count2 t E n b'.1 d μ 𝒱 z → ∃ μ' prop_fld_496, Count2 t E n b.1 (d.image (MatrixLinearBaseNs.matrix_linear_eq_lem_120 j)) μ' prop_fld_496 z ∧
    ∀ (k : ℤ) q, q ≠ 0 → matrixLinearDef_392 E.X μ' k (j.σ q) = matrixLinearDef_392 E.X μ k q

def CoreArithmeticNs206 : Prop := IsMatrixLinearPropPred8 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : ArtinGaloisDefsNs6 L t) n d d' y, CoreArithmeticNs3170 L t E n b.1 d y →
  d ⊆ d' → (∀ i ∈ d', i ∈ d ∨ CombinatoricsGraphNs12 b.1 d i) → CoreArithmeticNs3170 L t E n b.1 d' y

def CoreArithmeticNs3364 : Prop := IsMatrixLinearPropPred8 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : ArtinGaloisDefsNs6 L t) n d y (c : Ω), c ≠ 0 →
  CoreArithmeticNs3170 L t E n b.1 d y → CoreArithmeticNs3170 L t E n b.1 (d.image (MatrixLinearBaseNs.matrix_linear_le_lem_2338 c)) y

def Bounded2 : Prop := IsMatrixLinearPropPred8 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b₀ : ArtinGaloisDefsNs6 L t) n d d', PolynomialRingsNs232 L t E n b₀.1 d →
  ConvexMeasureNs1540 E n d' → ∃ A : Finset Ω, ∀ (b : ArtinGaloisDefsNs6 L t) (c c' : Ω), c ≠ 0 → b.1 c' ≤ b.1 c → (∀ a ∈ A, b.1 (c' * a) ≤ b.1 c) →
    ∀ i ∈ d', CombinatoricsGraphNs12 b.1 (d.image (MatrixLinearBaseNs.matrix_linear_le_lem_2338 c)) (i.matrix_linear_le_lem_2338 c')

def ArtinGaloisNs1288 : Prop := IsMatrixLinearPropPred8 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ n d, ConvexMeasureNs1540 E n d → WittSubspaceNs266 fun b : ArtinGaloisDefsNs6 L t =>
  core_arithmetic_mem_lem_4 b.1 d = {v | ∀ j, b.1 (v j) ≤ 1} ∧ IsSubmoduleMatrixDetExistsPred4 E b.1 d 0 0 ∧ (∀ v ∈ core_arithmetic_mem_lem_4 b.1 d, b.1 (E.κ ⬝ᵥ v * t) ≤ 1) ∧
  Count2 t E n b.1 d 0 ∅ 0 ∧ ∀ V, MatrixLinearNs622 b.1 V → mvpoly_poly_ideal_mem_lem_34 d V ≠ 0 ∧ sumDef_8 d V ≠ 0 ∧
    sumDef_8 d V ^ 3 * absDef_436 t E V = mvpoly_poly_ideal_mem_lem_34 d V ^ 3 * E.l.sup V.valuation

def WittSubspaceSystemNs : Prop := IsMatrixLinearPropPred8 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b₀ : ArtinGaloisDefsNs6 L t) n d, PolynomialRingsNs232 L t E n b₀.1 d →
  WittSubspaceNs266 fun b : ArtinGaloisDefsNs6 L t => PolynomialRingsNs232 L t E n b.1 d

def ArtinGaloisNs760 : Prop := ArtinGaloisStruct86 fun L Ω _ _ _ t => ∀ (I : Type) (N : CoreArithmeticNs172 L t) (matrix_linear_le_lem_2338 : Ω → I → I)
  (mv : (Ω ≃ₐ[N.1] Ω) → I → I) (p : ArtinGaloisDefsNs6 L t → Finset I → Prop) (dom : ArtinGaloisDefsNs6 L t → Finset I → I → Prop),
  (∀ i, ∃ N' : CoreArithmeticNs172 L t, ∀ γ γ', (∀ a ∈ N'.1, γ a = γ' a) → mv γ i = mv γ' i) →
  (∀ (γ : Ω ≃ₐ[N.1] Ω) b b' d, b.ConvexMeasureNs1152 γ b' → p b' d → p b (d.image (mv γ))) → (∀ b, ∃ d, p b d) →
  (∀ b d, p b d → WittSubspaceNs266 fun b' => p b' d) → (∀ b d d', p b d → d ⊆ d' → (∀ i ∈ d', i ∈ d ∨ dom b d i) → p b d') →
  (∀ b d c, c ≠ 0 → p b d → p b (d.image (matrix_linear_le_lem_2338 c))) →
  (∀ b₀ b₁ d d', p b₀ d → p b₁ d' → ∃ A : Finset Ω, ∀ b c c', c ≠ 0 → b.1 c' ≤ b.1 c →
    (∀ a ∈ A, b.1 (c' * a) ≤ b.1 c) → ∀ i ∈ d', dom b (d.image (matrix_linear_le_lem_2338 c)) (matrix_linear_le_lem_2338 c' i)) → ∃ d, ∀ b, p b d

def MatrixLinearNs2872 : Prop := IsMatrixLinearPropPred8 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ =>
  (∀ b : ArtinGaloisDefsNs6 L t, ∃ (S : MatrixLinearNs2202 L) (M : ComplexAnalyticNs64 Ω F S), CoreArithmeticStruct400 E.X b.1 M ∅) ∧ WittSubspaceNs266 fun b : ArtinGaloisDefsNs6 L t =>
    ∃ (S : MatrixLinearNs2202 L) (M : ComplexAnalyticNs64 Ω F S), CoreArithmeticStruct400 E.X b.1 M ∅ ∧ S.convexMeasureDef_14 = ∅ ∧ sumDef_256 E.X b.1 M ∅ ξ ≤ 0

def Uniform2 : Prop := IsMatrixLinearPropPred8 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (φ : ArtinGaloisDefsNs6 L t → ℝ) (ε : ℝ), ConvexMeasureNs18 φ →
  (∀ b, ConvexMeasureNs1734 L E.X b.1 ξ (φ b)) → 0 < ε → ∃ (y : ArtinGaloisDefsNs6 L t → ℝ) (n : ℕ), ConvexMeasureNs18 y ∧ integrable_integral_eq_of_tendsto_lem y ≤ integrable_integral_eq_of_tendsto_lem φ + ε ∧
    ∀ b, ∃ d, CoreArithmeticNs3170 L t E n b.1 d (y b)

def IsPrimeSpectrumIdealNormIdealExistsPred50 : Prop := IsMatrixLinearPropPred8 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (y : ArtinGaloisDefsNs6 L t → ℝ) n, ConvexMeasureNs18 y →
  (∀ b, ∃ d, CoreArithmeticNs3170 L t E n b.1 d (y b)) → ∃ d, ∀ b, CoreArithmeticNs3170 L t E n b.1 d (y b)

def ArtinGaloisNs490 : Prop := ∀ (L Ω F : Type) [Field L] [Infinite L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (ι : Type)
  [Fintype ι] (s : ι → F), (∀ p, ConvexMeasureNs2124 L Ω s p → ∃ l : ι → L, p (∑ i, IsAbelianHeightsLePred24 Ω (l i) * s i)) ∧ (s ≠ 0 →
    ∀ 𝒱 : Finset (ValuationSubring F), (∀ V ∈ 𝒱, Over L Ω V) →
      ConvexMeasureNs2124 L Ω s fun q => q ≠ 0 ∧ ∀ V ∈ 𝒱, V.valuation q = Finset.univ.sup fun i => V.valuation (s i))

def MatrixLinearNs666 : Prop := IsMatrixLinearPropPred8 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ =>
  ((fun q : E.l => q.1) ≠ 0 ∧ matrix_eq_of_mvpoly_poly_lem_14 Ω (fun q : E.l => q.1) = (3 : ℤ) • E.X.K) ∧ ∀ n d, ConvexMeasureNs1540 E n d →
    ((fun i : d => i.1.s) ≠ 0 ∧ matrix_eq_of_mvpoly_poly_lem_14 Ω (fun i : d => i.1.s) = (n : ℤ) • E.X.K) ∧
    ((fun i : d => i.1.g.2) ≠ 0 ∧ matrix_eq_of_mvpoly_poly_lem_14 Ω (fun i : d => i.1.g.2) = (n + 1 : ℤ) • E.X.K) ∧
    ∀ i ∈ d, i.s ∈ E.X.R n 0 ∧ i.g.2 ∈ E.X.R (n + 1) 0

def ArtinGaloisNs2320 : Prop := IsMatrixLinearPropPred8 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (y z : ArtinGaloisDefsNs6 L t → ℝ) (n : ℕ) d, ConvexMeasureNs18 z →
  (∀ b, CoreArithmeticNs3170 L t E n b.1 d (y b)) → (∀ b z', IsSubmoduleMatrixDetExistsPred4 E b.1 d z' (y b) → z' ≤ z b) →
    ConvexMeasureNs2124 L Ω (fun i : d => i.1.g.2) (FewOptimal L t E d (n + 1) z) ∧ ConvexMeasureNs2124 L Ω (fun i : d => i.1.s) (FewOptimal L t E d n 0) ∧
      ConvexMeasureNs2124 L Ω (fun q : E.l => q.1) (FewOptimal L t E d 3 0)

def HeightGap : Prop := IsMatrixLinearPropPred8 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ n d, ConvexMeasureNs1540 E n d → ∀ y : Place Ω F,
  ∃ ψ : ArtinGaloisDefsNs6 L t → ℝ, ConvexMeasureNs18 ψ ∧ 3 * integrable_integral_eq_of_tendsto_lem ψ = 3 * affineHeight L (fun i : d => i.1.s) t y + affineHeight L (fun q : E.l => q.1) t y -
    E.k - 3 * affineHeight L (fun i : d => i.1.g.2) t y ∧ ∀ b μ, IsValIffPred2 t E b.1 d μ → ψ b ≤ μ y

def IsFinrankNeZeroPred16 : Prop := IsArtinGaloisPropPred98 fun L Ω F K _ _ _ _ _ _ _ _ _ t ρ r E B => ∀ n d, ConvexMeasureNs1540 E n d → ∀ (ι : Type) [Fintype ι]
  (s : ι → F) (k : ℤ) (z : ArtinGaloisDefsNs6 L t → ℝ), s ≠ 0 → matrix_eq_of_mvpoly_poly_lem_14 Ω s = k • E.X.K → ConvexMeasureNs18 z → ConvexMeasureNs2124 L Ω s (FewOptimal L t E d k z) →
    finrank Ω⟮E.X.x⟯ F * B (artinGaloisDef_34 t K E d) (IsSubmoduleIffPred (algebraMap F K ∘ s)) ≤ integrable_integral_eq_of_tendsto_lem z

def ArtinGaloisNs2404 : Prop := IsArtinGaloisPropPred98 fun L Ω F K _ _ _ _ _ _ _ _ _ t ρ r E B => IsMatrixLinearLePred8 L Ω B (artinGaloisDef_1328 t K E) ∧
  B (convex_measure_eq_lem_120 K t) (convex_measure_eq_lem_120 K t) = 0 ∧ finrank Ω⟮E.X.x⟯ F * B (convex_measure_eq_lem_120 K t) (artinGaloisDef_1328 t K E) = 2 * genus Ω F - 2

def ArtinGaloisNs1370 : Prop := IsArtinGaloisPropPred98 fun L Ω F K _ _ _ _ _ _ _ _ _ t ρ r E B => ∀ C : AbelianHeightsStateNs L F t, C.X = E.X →
  C.matrixLinearDef_800 ≤ finrank Ω⟮E.X.x⟯ F * B (artinGaloisDef_1328 t K E) (artinGaloisDef_1328 t K E)

def CoreArithmeticNs144 : Prop := IsArtinGaloisPropPred98 fun L Ω F K _ _ _ _ _ _ _ _ _ t ρ r E B => ∀ (A A' : Derivation ℤ K K) n d
  (ν : ArtinGaloisDefsNs6 L t → (Fin ρ → Ω) → ℝ≥0),
  (∀ f, A (algebraMap F K f) = algebraMap F K (E.a f) ∧ A' (algebraMap F K f) = algebraMap F K (E.X.D f)) →
  (∀ b : ArtinGaloisDefsNs6 L t, PolynomialRingsNs232 L t E n b.1 d) → MatrixLinearLocalNs ν (⊤ : Submodule Ω (Fin ρ → Ω)) →
  (∀ b v, ν b v ≤ 1 ↔ v ∈ core_arithmetic_mem_lem_4 b.1 d) →
    EffectiveForm L Ω (artinGaloisDef_34 t K E d) ∧ ∃ G, PolynomialRingsNs1658 A A' E.κ ν (sum_eq_lem_1098 d) G (cont_deriv_norm_eq_lem_4 K d) (artinGaloisDef_1328 t K E) (artinGaloisDef_34 t K E d)

def IsSumExistsPred80 : Prop := IsArtinGaloisPropPred98 fun L Ω F K _ _ _ _ _ _ _ _ _ t ρ r E B => ∀ n d (z : ArtinGaloisDefsNs6 L t → ℝ) (k : ℕ), ConvexMeasureNs1540 E n d →
  ConvexMeasureNs18 z → EffectiveForm L Ω (artinGaloisDef_34 t K E d) → ConvexMeasureNs2124 L Ω (fun i : d => i.1.g.2) (FewOptimal L t E d (n + 1) z) →
  ConvexMeasureNs2124 L Ω (fun i : d => i.1.s) (FewOptimal L t E d n 0) → ConvexMeasureNs2124 L Ω (fun q : E.l => q.1) (FewOptimal L t E d 3 0) →
    CoreArithmeticNs1444 L t B (cont_deriv_norm_eq_lem_4 K d + (k : ℚ) • convex_measure_eq_lem_120 K t) (artinGaloisDef_1328 t K E) (artinGaloisDef_34 t K E d) (integrable_integral_eq_of_tendsto_lem z / finrank Ω⟮E.X.x⟯ F)

def IsArtinGaloisEqPred1638 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → ConvexMeasureNs30
def IsMatrixLinearEqPred890 : Prop := ArtinGaloisNs206 → ArtinGaloisNs8
def IsArtinGaloisEqPred1046 : Prop := ArtinGaloisNs206 → ArtinGaloisNs2536
def IsArtinGaloisEqPred1134 : Prop := ArtinGaloisNs206 → MatrixLinearValueNs
def IsArtinGaloisEqPred1360 : Prop := ArtinGaloisNs206 → CoreArithmeticNs3938
def IsArtinGaloisEqPred438 : Prop := ArtinGaloisNs206 → CoreArithmeticNs206
def IsSchemesCurvesEqPred110 : Prop := ArtinGaloisNs206 → CoreArithmeticNs3364
def IsWittSubspaceEqPred1540 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → MatrixLinearNs666 → Bounded2
def IsArtinGaloisEqPred2052 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → MatrixLinearNs666 → ArtinGaloisNs1288
def IsWittSubspaceEqPred1080 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → MatrixLinearNs666 → ArtinGaloisNs1288 → WittSubspaceSystemNs
def IsWittSubspaceEqPred322 : Prop := ArtinGaloisNs206 → ArtinGaloisNs760
def IsArtinGaloisEqPred1704 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → MatrixLinearNs2872
def CoreArithmeticNs2886 : Prop := ArtinGaloisNs206 → ConvexMeasureNs → IsWittSubspaceLePred48 → ArtinGaloisNs2536 → MatrixLinearValueNs → CoreArithmeticNs3938 → MatrixLinearNs2872 → Uniform2
def IsMatrixLinearEqPred478 : Prop := ArtinGaloisNs206 → ArtinGaloisNs2536 → MatrixLinearValueNs → CoreArithmeticNs3938 → CoreArithmeticNs206 → CoreArithmeticNs3364 → Bounded2 → ArtinGaloisNs1288 → WittSubspaceSystemNs → ArtinGaloisNs760 →
  IsPrimeSpectrumIdealNormIdealExistsPred50
def IsArtinGaloisEqPred810 : Prop := ArtinGaloisNs490
def IsArtinGaloisEqPred428 : Prop := ArtinGaloisNs206 → MatrixLinearNs666
def IsCoreArithmeticEqPred2730 : Prop := ArtinGaloisNs206 → ArtinGaloisNs2536 → CoreArithmeticNs3938 → ArtinGaloisNs1288 → ArtinGaloisNs490 → MatrixLinearNs666 → ArtinGaloisNs2320
def IsArtinGaloisEqPred656 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → MatrixLinearNs666 → HeightGap
def IsArtinGaloisEqPred258 : Prop := ArtinGaloisNs206 → ArtinGaloisNs490 → MatrixLinearNs666 → HeightGap → IsFinrankNeZeroPred16
def IsArtinGaloisEqPred366 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → MatrixLinearNs666 → ArtinGaloisNs2404
def IsArtinGaloisEqPred2066 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → ArtinGaloisNs974 → MatrixLinearNs2872 → MatrixLinearNs666 → ArtinGaloisNs2404 → ArtinGaloisNs1370
def IsArtinGaloisEqPred1388 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → IsAbelianHeightsExistsPred240 → MatrixLinearNs666 → ArtinGaloisNs1288 → CoreArithmeticNs144
def IsArtinGaloisEqPred1206 : Prop := ArtinGaloisNs206 → ArtinGaloisNs8 → MatrixLinearNs666 → IsFinrankNeZeroPred16 → ArtinGaloisNs2404 → ArtinGaloisNs1370 → IsSumExistsPred80

end Arithmetic2.Parshin.ArtinGaloisNs2
