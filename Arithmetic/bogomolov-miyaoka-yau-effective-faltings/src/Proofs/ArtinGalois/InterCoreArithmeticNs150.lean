import Proofs.MatrixLinear.CoreArithmeticNs12ArtinGaloisStruct86

noncomputable section

namespace Arithmetic2.Parshin.Inter

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

section CMFieldProperties

variable {L Ω F ι κ : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [Fintype ι] [Fintype κ]

def CoreArithmeticNs150 (Φ : Finset F) (s : ι → F) : Prop := s ≠ 0 ∧ ∀ i j, s i / s j ∈ Φ

def IsArtinGaloisNeZeroPred2 {S : MatrixLinearNs2202 L} (M : ComplexAnalyticNs64 Ω F S) (s : ι → F) (β : S.CoreArithmeticNs3758) : F :=
  Classical.epsilon fun g => g ≠ 0 ∧ g ∈ Set.range s ∧ ∀ j, s j / g ∈ M.CoreArithmeticNs16 β

variable (Ω) in
def polynomial_rings_eq_lem_776 (s : ι → F) (σ : F) : SchemesCurvesNs8 Ω F := core_arithmetic_eq_lem_300 Ω σ + matrix_eq_of_mvpoly_poly_lem_14 Ω s

variable (L) in
def CoreArithmeticNs3170 (t : Ω) (Φ : Finset F) (s : ι → F) (σ : F) : Prop := σ ≠ 0 ∧ σ ∈ matrixDef_200 Ω (matrix_eq_of_mvpoly_poly_lem_14 Ω s) ∧ ∀ b : ArtinGaloisDefsNs6 L t,
  ∃ (S : MatrixLinearNs2202 L) (M : ComplexAnalyticNs64 Ω F S) (r : ℝ≥0), CoreArithmeticNs2878 b.1 M ∧ MatrixLinearNs364 M Φ ∧
    ∀ i, M.v i σ = r * Finset.univ.sup fun e => M.v i (s e)

variable (L) in
def abelian_heights_le_lem_14 (t : Ω) (s' : κ → F) (s : ι → F) (σ : F) : ℝ := (polynomial_rings_eq_lem_776 Ω s σ).sum (fun P k => k * affineHeight L s' t P) +
  submoduleDef_186 (fun b : ArtinGaloisDefsNs6 L t => IsAbsExistsPred84 s 1 b.1) σ * (matrix_eq_of_mvpoly_poly_lem_14 Ω s').deg_ne_lem

variable (Ω) in
def convex_measure_mem_of_norm_lem_2 (s : ι → F) (l : ι → L) : F := ∑ i, IsAbelianHeightsLePred24 Ω (l i) * s i

section
variable {S : MatrixLinearNs2202 L} (M : ComplexAnalyticNs64 Ω F S) (b : Valuation Ω ℝ≥0)

def sumDef_500 (β : S.CoreArithmeticNs3758) (f f' : F) : ℝ := (∑ᶠ (x) (_ : M.Over x β), x.nat_deg_exists_lem f * matrixLinearDef_900 (b (x.val f'))) -
  matrixLinearDef_900 (M.v β.1 f') * M.idealIdealDef Ω β f - if β ∈ S.convexMeasureDef_14 then matrixLinearDef_900 (M.v (S.matrix_linear_eq_lem_3368 β).1 f') * M.idealIdealDef Ω (S.matrix_linear_eq_lem_3368 β) f else 0

def tensorLiouvilleDef_8 (G G' : S.CoreArithmeticNs3758 → F) (σ σ' : F) : ℝ :=
  (core_arithmetic_eq_lem_300 Ω σ + log_height_le_lem_26 M G).sum (fun x k => k * matrixLinearDef_900 (b (x.val (σ' / G' (M.sp x))))) +
    ∑ i, matrixLinearDef_900 (M.v i σ / artinGaloisDef_732 M G i) * artinGaloisDef_464 M G' i

end

structure Sub (Ω : Type) {K : Type} [Field Ω] [Field K] [Algebra Ω K] (x : K) where
  F : Type
  [field : Field F]
  [alg : Algebra Ω F]
  [polynomial_rings_prop_lem_142 : Algebra F K]
  [tower : IsScalarTower Ω F K]
  [polynomial_rings_mem_of_has_deriv_deriv_lem : MatrixLinearNs232 Ω F]
  y : F
  hy : algebraMap F K y = x

attribute [instance] Sub.field Sub.alg Sub.polynomial_rings_prop_lem_142 Sub.tower Sub.polynomial_rings_mem_of_has_deriv_deriv_lem

variable {K : Type} [Field K] [Algebra Ω K]

variable (L) in
def IsFinrankEqPred20 (t : Ω) (x : K) (T' T : Finset K) (r : ℝ) : Prop := ∀ (C : Sub Ω x) (ι κ : Type) [Fintype ι] [Fintype κ]
  (s : ι → C.F) (s' : κ → C.F) (Φ : Finset C.F) (σ : C.F), Finset.univ.image (algebraMap C.F K ∘ s) = T →
  Finset.univ.image (algebraMap C.F K ∘ s') = T' → CoreArithmeticNs150 Φ s → CoreArithmeticNs150 Φ s' → CoreArithmeticNs3170 L t Φ s σ →
    finrank Ω⟮C.y⟯ C.F * r = abelian_heights_le_lem_14 L t s' s σ

variable (L) in
def IsForm (t : Ω) (x : K) (B : ArtinGaloisNs28 K →ₗ[ℚ] ArtinGaloisNs28 K →ₗ[ℚ] ℝ) : Prop :=
  ∀ T' T : WittSubspaceNs1120 K, IsFinrankEqPred20 L t x T'.1 T.1 (B (Finsupp.single T' 1) (Finsupp.single T 1))

end CMFieldProperties

def IsArtinGaloisPropPred82 (p : ∀ (L Ω F ι : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [Fintype ι],
    Ω → (ι → F) → Prop) : Prop :=
  IsCoreArithmeticEqPred1124 fun L Ω F _ _ _ _ _ t => ∀ (ι : Type) [Fintype ι] (s : ι → F), s ≠ 0 → p L Ω F ι t s

def ConvexMeasureNs1988 : Prop := IsArtinGaloisPropPred82 fun L Ω F ι _ _ _ _ _ _ t s => (∀ P : Place Ω F, matrix_eq_of_mvpoly_poly_lem_14 Ω s P = -low s P ∧
    (∀ i, P.suppSumProdDef (low s P) (s i)) ∧ (∃ i, s i ≠ 0 ∧ P.nat_deg_exists_lem (s i) = low s P) ∧ (∀ b : ArtinGaloisDefsNs6 L t, core_arithmetic_eq_lem_236 s P b.1 ≠ 0) ∧
    ConvexMeasureNs18 (fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (core_arithmetic_eq_lem_236 s P b.1)) ∧ 0 ≤ affineHeight L s t P) ∧ 0 ≤ (matrix_eq_of_mvpoly_poly_lem_14 Ω s).deg_ne_lem ∧
  (∀ l : ι → L, convex_measure_mem_of_norm_lem_2 Ω s l ∈ matrixDef_200 Ω (matrix_eq_of_mvpoly_poly_lem_14 Ω s)) ∧
  (∀ σ, σ ≠ 0 → (polynomial_rings_eq_lem_776 Ω s σ).deg_ne_lem = (matrix_eq_of_mvpoly_poly_lem_14 Ω s).deg_ne_lem ∧ (σ ∈ matrixDef_200 Ω (matrix_eq_of_mvpoly_poly_lem_14 Ω s) ↔ 0 ≤ polynomial_rings_eq_lem_776 Ω s σ)) ∧
  ∀ (κ : Type) [Fintype κ] (s' : κ → F), Set.range s' = Set.range s → matrix_eq_of_mvpoly_poly_lem_14 Ω s' = matrix_eq_of_mvpoly_poly_lem_14 Ω s ∧
    affineHeight L s' t = affineHeight L s t ∧ (∀ n (b : Valuation Ω ℝ≥0), IsAbsExistsPred84 s' n b = IsAbsExistsPred84 s n b) ∧
    ∀ Φ, (CoreArithmeticNs150 Φ s → CoreArithmeticNs150 Φ s') ∧ ∀ σ, CoreArithmeticNs3170 L t Φ s σ → CoreArithmeticNs3170 L t Φ s' σ

def IsArtinGaloisLePred178 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ X b S M => ∀ (ι : Type) [Fintype ι] (s : ι → F) Φ,
  CoreArithmeticNs150 Φ s → MatrixLinearNs364 M Φ → AbsStruct16 M (IsArtinGaloisNeZeroPred2 M s) ∧ log_height_le_lem_26 M (IsArtinGaloisNeZeroPred2 M s) = matrix_eq_of_mvpoly_poly_lem_14 Ω s ∧
    (∀ β, IsArtinGaloisNeZeroPred2 M s β ∈ Set.range s ∧ ∀ j, s j / IsArtinGaloisNeZeroPred2 M s β ∈ M.CoreArithmeticNs16 β) ∧
    (∀ i, 0 ≤ artinGaloisDef_464 M (IsArtinGaloisNeZeroPred2 M s) i ∧ artinGaloisDef_732 M (IsArtinGaloisNeZeroPred2 M s) i = Finset.univ.sup fun e => M.v i (s e)) ∧
    ∀ x, core_arithmetic_eq_lem_236 s x b = b (x.val (IsArtinGaloisNeZeroPred2 M s (M.sp x) / x.polynomial_rings_exists_lem_18 ^ low s x))

def IsArtinGaloisExistsPred168 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ X b S M => ∀ (ι : Type) [Fintype ι] (s : ι → F) Φ,
  CoreArithmeticNs150 Φ s → MatrixLinearNs364 M Φ → ∀ n : ℕ, ∀ φ ∈ matrixDef_200 Ω (n • matrix_eq_of_mvpoly_poly_lem_14 Ω s), IsAbsExistsPred84 s n b φ = artinGaloisDef_1494 M (IsArtinGaloisNeZeroPred2 M s ^ (n : ℤ)) φ ∧
    (φ ≠ 0 → ∃ c : Ω, c ≠ 0 ∧ b c = IsAbsExistsPred84 s n b φ ∧ ∀ V, MatrixLinearNs622 b V → ∃ i, ∃ a ∈ V, φ = c • (a * s i ^ n))

def IsArtinGaloisExistsPred478 : Prop := IsArtinGaloisPropPred82 fun L Ω F ι _ _ _ _ _ _ t s => ∀ b : ArtinGaloisDefsNs6 L t,
  (∀ l : ι → L, IsAbsExistsPred84 s 1 b.1 (convex_measure_mem_of_norm_lem_2 Ω s l) ≤ 1) ∧ ∀ n : ℕ, AbelianHeightsNs22 b.1 (IsAbsExistsPred84 s n b.1) (matrixDef_200 Ω (n • matrix_eq_of_mvpoly_poly_lem_14 Ω s)) ∧
    ∀ φ ∈ matrixDef_200 Ω (n • matrix_eq_of_mvpoly_poly_lem_14 Ω s),
    (φ ≠ 0 → ∃ c : Ω, c ≠ 0 ∧ b.1 c = IsAbsExistsPred84 s n b.1 φ ∧ ∀ V, MatrixLinearNs622 b.1 V → ∃ i, ∃ a ∈ V, φ = c • (a * s i ^ n)) ∧
    (∀ x : Place Ω F, b.1 (x.val (φ / x.polynomial_rings_exists_lem_18 ^ (n * low s x))) ≤ IsAbsExistsPred84 s n b.1 φ * core_arithmetic_eq_lem_236 s x b.1 ^ n) ∧
    ∀ Φ σ, CoreArithmeticNs150 Φ s → CoreArithmeticNs3170 L t Φ s σ → IsAbsExistsPred84 s (n + 1) b.1 (σ * φ) = IsAbsExistsPred84 s 1 b.1 σ * IsAbsExistsPred84 s n b.1 φ

def ArtinGaloisNs34 : Prop := IsArtinGaloisPropPred82 fun L Ω F ι _ _ _ _ _ _ t s => ∀ n : ℕ,
  MatrixLinearLocalNs (fun b : ArtinGaloisDefsNs6 L t => IsAbsExistsPred84 s n b.1) (matrixDef_200 Ω (n • matrix_eq_of_mvpoly_poly_lem_14 Ω s))

def LinearRecurrenceSymbolsNs : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ X b S M => ∀ β f f', f ≠ 0 → f' ≠ 0 →
  (∀ x, M.Over x β → x.nat_deg_exists_lem f = 0 ∨ x.nat_deg_exists_lem f' = 0) → sumDef_500 M b β f f' = sumDef_500 M b β f' f

def ArtinGaloisNs1706 : Prop := IsCoreArithmeticPropPred48 fun L Ω F _ _ _ _ _ _ X b S M => ∀ G G' σ σ', AbsStruct16 M G → AbsStruct16 M G' → σ ≠ 0 → σ' ≠ 0 →
  (∀ x, (core_arithmetic_eq_lem_300 Ω σ + log_height_le_lem_26 M G) x = 0 ∨ (core_arithmetic_eq_lem_300 Ω σ' + log_height_le_lem_26 M G') x = 0) → tensorLiouvilleDef_8 M b G G' σ σ' = tensorLiouvilleDef_8 M b G' G σ' σ

def IsArtinGaloisPropPred86 (p : ∀ (L Ω F ι J : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [Fintype ι] [Fintype J]
    (κ : J → Type) [∀ j, Fintype (κ j)] (t : Ω) (s : ι → F) (σ : F) (s' : ∀ j, κ j → F) (m : J → ℤ) (φ : F)
    (E : SchemesCurvesNs8 Ω F) (c : ArtinGaloisDefsNs6 L t → Ω), Prop) : Prop :=
  IsArtinGaloisPropPred82 fun L Ω F ι _ _ _ _ _ _ t s => ∀ (J : Type) [Fintype J] (κ : J → Type) [∀ j, Fintype (κ j)]
    (s' : ∀ j, κ j → F) (m : J → ℤ) (φ σ : F) (Φ : Finset F) (E : SchemesCurvesNs8 Ω F) (c : ArtinGaloisDefsNs6 L t → Ω),
    CoreArithmeticNs150 Φ s → (∀ j, CoreArithmeticNs150 Φ (s' j)) → CoreArithmeticNs3170 L t Φ s σ → φ ≠ 0 → E = core_arithmetic_eq_lem_300 Ω φ + ∑ j, m j • matrix_eq_of_mvpoly_poly_lem_14 Ω (s' j) →
    (∀ x, E x = 0 ∨ polynomial_rings_eq_lem_776 Ω s σ x = 0) → (∀ b, c b ≠ 0 ∧ ∀ V, MatrixLinearNs622 b.1 V → ∀ a : ∀ j, κ j,
      (∀ j, s' j (a j) ≠ 0 ∧ ∀ e, s' j e / s' j (a j) ∈ V) → (c b)⁻¹ • φ / ∏ j, s' j (a j) ^ m j ∈ V) →
      p L Ω F ι J κ t s σ s' m φ E c

def ArtinGaloisNs2584 : Prop := IsArtinGaloisPropPred86 fun L Ω F ι J _ _ _ _ _ _ _ κ _ t s σ s' m φ E c => 0 ≤ E ∧ ∀ b : ArtinGaloisDefsNs6 L t,
  E.sum (fun x k => k * (matrixLinearDef_900 (b.1 (x.val (σ / x.polynomial_rings_exists_lem_18 ^ x.nat_deg_exists_lem σ))) - matrixLinearDef_900 (core_arithmetic_eq_lem_236 s x b.1))) +
      matrixLinearDef_900 (b.1 (c b)) * (matrix_eq_of_mvpoly_poly_lem_14 Ω s).deg_ne_lem ≤
    (polynomial_rings_eq_lem_776 Ω s σ).sum (fun x k => k * (matrixLinearDef_900 (b.1 (x.val (φ / x.polynomial_rings_exists_lem_18 ^ x.nat_deg_exists_lem φ))) - ∑ j, m j * matrixLinearDef_900 (core_arithmetic_eq_lem_236 (s' j) x b.1))) +
      matrixLinearDef_900 (IsAbsExistsPred84 s 1 b.1 σ) * ∑ j, m j * (matrix_eq_of_mvpoly_poly_lem_14 Ω (s' j)).deg_ne_lem

def Quantitative : Prop := IsArtinGaloisPropPred86 fun L Ω F ι J _ _ _ _ _ _ _ κ _ t s σ s' m φ E c => ConvexMeasureNs18 (fun b => matrixLinearDef_900 (b.1 (c b))) →
  0 ≤ E ∧ E.sum (fun x k => k * affineHeight L s t x) + integrable_integral_eq_of_tendsto_lem (fun b => matrixLinearDef_900 (b.1 (c b))) * (matrix_eq_of_mvpoly_poly_lem_14 Ω s).deg_ne_lem ≤
    ∑ j, m j * abelian_heights_le_lem_14 L t (s' j) s σ

def WittSubspaceNs224 : Prop := ∀ (L ι : Type) [Field L] [Infinite L] [Fintype ι] (Z : Finset (ι → L)), 0 ∉ Z →
  ∃ l : ι → L, ∀ z ∈ Z, l ⬝ᵥ z ≠ 0

def General : Prop := IsArtinGaloisPropPred82 fun L Ω F ι _ _ _ _ _ _ t s => ∀ (Φ : Finset F) (Y : Finset (Place Ω F)), CoreArithmeticNs150 Φ s →
  ∃ Z : Finset (ι → L), 0 ∉ Z ∧ ∀ l, (∀ z ∈ Z, l ⬝ᵥ z ≠ 0) → CoreArithmeticNs3170 L t Φ s (convex_measure_mem_of_norm_lem_2 Ω s l) ∧
    ∀ y ∈ Y, polynomial_rings_eq_lem_776 Ω s (convex_measure_mem_of_norm_lem_2 Ω s l) y = 0

def CombinatoricsGraphNs10 : Prop := IsArtinGaloisPropPred82 fun L Ω F ι _ _ _ _ _ _ t s => ∀ Z : Finset (ι → L), 0 ∉ Z →
  ∃ l, (∀ z ∈ Z, l ⬝ᵥ z ≠ 0) ∧ convex_measure_mem_of_norm_lem_2 Ω s l ≠ 0 ∧ ∀ y, polynomial_rings_eq_lem_776 Ω s (convex_measure_mem_of_norm_lem_2 Ω s l) y ≤ 1

def Indep : Prop := IsArtinGaloisPropPred82 fun L Ω F ι _ _ _ _ _ _ t s => ∀ (κ : Type) [Fintype κ] (s' : κ → F) Φ Φ' σ σ',
  CoreArithmeticNs150 Φ s → CoreArithmeticNs150 Φ s' → CoreArithmeticNs150 Φ' s → CoreArithmeticNs150 Φ' s' → CoreArithmeticNs3170 L t Φ s σ →
    (CoreArithmeticNs3170 L t Φ' s' σ' → abelian_heights_le_lem_14 L t s' s σ = abelian_heights_le_lem_14 L t s s' σ') ∧ (CoreArithmeticNs3170 L t Φ' s σ' → abelian_heights_le_lem_14 L t s' s σ = abelian_heights_le_lem_14 L t s' s σ')

def IsSumLePred50 : Prop := IsArtinGaloisPropPred82 fun L Ω F ι _ _ _ _ _ _ t s => ∀ (n : ℕ) (Y : Finset (Place Ω F)),
  submoduleDef_78 (fun b : ArtinGaloisDefsNs6 L t => IsAbsExistsPred84 s n b.1) (matrixDef_200 Ω (n • matrix_eq_of_mvpoly_poly_lem_14 Ω s)) ≤ n * ∑ y ∈ Y, affineHeight L s t y +
    submoduleDef_78 (fun b : ArtinGaloisDefsNs6 L t => IsAbsExistsPred84 s n b.1) (matrixDef_200 Ω (n • matrix_eq_of_mvpoly_poly_lem_14 Ω s - ∑ y ∈ Y, Finsupp.single y 1))

def CoreArithmeticNs56 : Prop := IsArtinGaloisPropPred82 fun L Ω F ι _ _ _ _ _ _ t s => ∀ Φ σ, CoreArithmeticNs150 Φ s → CoreArithmeticNs3170 L t Φ s σ → 0 < (matrix_eq_of_mvpoly_poly_lem_14 Ω s).deg_ne_lem →
  ∃ c : ℝ, ∀ n : ℕ, submoduleDef_78 (fun b : ArtinGaloisDefsNs6 L t => IsAbsExistsPred84 s n b.1) (matrixDef_200 Ω (n • matrix_eq_of_mvpoly_poly_lem_14 Ω s)) ≤
    n ^ 2 / 2 * abelian_heights_le_lem_14 L t s s σ + c * (n + 1)

def ArtinGaloisStruct468 : Prop := ∀ (F K : Type) [Field F] [Field K] (j : F →+* K) (V : ValuationSubring F),
  ∃ V' : ValuationSubring K, ∀ a, j a ∈ V' ↔ a ∈ V

def CoreArithmeticNs144 : Prop := IsCoreArithmeticEqPred1124 fun L Ω F _ _ _ _ _ t => ∀ (F' : Type) [Field F'] [Algebra Ω F'] [MatrixLinearNs232 Ω F']
  (j : F →ₐ[Ω] F') (y : F), Transcendental Ω y → ∃ d : ℕ, 0 < d ∧ finrank Ω⟮j y⟯ F' = d * finrank Ω⟮y⟯ F ∧
    ∀ (ι : Type) [Fintype ι] (s : ι → F), s ≠ 0 → (∀ Q, ∃ P, affineHeight L (j ∘ s) t Q = affineHeight L s t P) ∧
      ∀ (κ : Type) [Fintype κ] (s' : κ → F) σ, s' ≠ 0 → σ ≠ 0 →
        abelian_heights_le_lem_14 L t (j ∘ s') (j ∘ s) (j σ) = d * abelian_heights_le_lem_14 L t s' s σ

def CoreArithmeticNs202 : Prop := ∀ (Ω K : Type) [Field Ω] [Field K] [Algebra Ω K] (x : K), CoreArithmeticValuesNs Ω x → Nonempty (Sub Ω x) ∧
  (∀ C : Sub Ω x, Transcendental Ω C.y ∧ 0 < finrank Ω⟮C.y⟯ C.F) ∧ ∀ (C₁ C₂ : Sub Ω x) (T : Finset K),
    ∃ (C : Sub Ω x) (j₁ : C₁.F →ₐ[Ω] C.F) (j₂ : C₂.F →ₐ[Ω] C.F), (∀ a ∈ T, ∃ a', algebraMap C.F K a' = a) ∧
      (∀ a, algebraMap C.F K (j₁ a) = algebraMap C₁.F K a) ∧ ∀ a, algebraMap C.F K (j₂ a) = algebraMap C₂.F K a

def WittSubspaceNs2 : Prop := IsArtinGaloisPropPred84 fun L Ω K _ _ _ _ _ t x => ∀ T' T : WittSubspaceNs1120 K, ∃ r, IsFinrankEqPred20 L t x T'.1 T.1 r

def IsSuppProdExistsPred : Prop := IsArtinGaloisPropPred84 fun L Ω K _ _ _ _ _ t x => ∀ D : ArtinGaloisNs28 K, EffectiveForm L Ω D → ∃ (n : ℕ) (m : WittSubspaceNs1120 K → ℤ) (φ : K),
  0 < n ∧ (∀ T, (m T : ℚ) = n * D T) ∧ φ ≠ 0 ∧ ∀ V, Over L Ω V → ∀ a : D.support → K,
    (∀ T, a T ∈ T.1.1 ∧ a T ≠ 0 ∧ ∀ e ∈ T.1.1, e / a T ∈ V) → φ / ∏ T, a T ^ m T ∈ V

def IsArtinGaloisPropPred96 (p : ∀ (L Ω K : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] (t : Ω) (x : K),
    (ArtinGaloisNs28 K →ₗ[ℚ] ArtinGaloisNs28 K →ₗ[ℚ] ℝ) → Prop) : Prop :=
  IsArtinGaloisPropPred84 fun L Ω K _ _ _ _ _ t x => ∀ B, IsForm L t x B → p L Ω K t x B

def IsArtinGaloisEqPred1378 : Prop := IsArtinGaloisPropPred96 fun L Ω K _ _ _ _ _ t x B => ∀ D D', B D D' = B D' D

def IsFinrankNeZeroPred14 : Prop := IsArtinGaloisPropPred96 fun L Ω K _ _ _ _ _ t x B => ∀ (C : Sub Ω x) (ι : Type) [Fintype ι] (s : ι → C.F),
  s ≠ 0 → finrank Ω⟮C.y⟯ C.F * B (convex_measure_eq_lem_120 K t) (IsSubmoduleIffPred (algebraMap C.F K ∘ s)) = (matrix_eq_of_mvpoly_poly_lem_14 Ω s).deg_ne_lem

def IsArtinGaloisNeZeroPred10 : Prop := IsArtinGaloisPropPred96 fun L Ω K _ _ _ _ _ t x B => ∀ (C : Sub Ω x) (ι : Type) [Fintype ι] (s : ι → C.F),
  s ≠ 0 → ∀ a : ℝ, (∀ P, a ≤ affineHeight L s t P) → ∀ D, EffectiveForm L Ω D → a * B (convex_measure_eq_lem_120 K t) D ≤ B (IsSubmoduleIffPred (algebraMap C.F K ∘ s)) D

def CoreArithmeticNs3040 : Prop := IsArtinGaloisPropPred96 fun L Ω K _ _ _ _ _ t x B => ArtinGaloisStruct472 L t x B

def IsAnalyticDerivSumEqPred : Prop := ArtinGaloisNs206 → ConvexMeasureNs1988
def IsArtinGaloisEqPred1318 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → ConvexMeasureNs1988 → IsArtinGaloisLePred178
def IsArtinGaloisEqPred186 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → IsArtinGaloisLePred178 → IsArtinGaloisExistsPred168
def IsArtinGaloisEqPred1036 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → ConvexMeasureNs1988 → IsArtinGaloisLePred178 → IsArtinGaloisExistsPred168 → IsArtinGaloisExistsPred478
def IsCoreArithmeticEqPred956 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → IsArtinGaloisLePred178 → IsArtinGaloisExistsPred168 → IsArtinGaloisExistsPred478 → ArtinGaloisNs34
def IsArtinGaloisEqPred822 : Prop := ArtinGaloisNs206 → LinearRecurrenceSymbolsNs
def IsArtinGaloisEqPred376 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → LinearRecurrenceSymbolsNs → ArtinGaloisNs1706
def IsArtinGaloisEqPred504 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → ConvexMeasureNs1988 → IsArtinGaloisLePred178 → IsArtinGaloisExistsPred168 → ArtinGaloisNs1706 → ArtinGaloisNs2584
def IsArtinGaloisEqPred566 : Prop := ArtinGaloisNs206 → ConvexMeasureNs1988 → ArtinGaloisNs34 → ArtinGaloisNs2584 → Quantitative
def IsArtinGaloisEqPred716 : Prop := WittSubspaceNs224
def IsIdealEqPred8 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → ConvexMeasureNs1988 → IsArtinGaloisLePred178 → General
def IsArtinGaloisEqPred840 : Prop := ArtinGaloisNs206 → ConvexMeasureNs1988 → WittSubspaceNs224 → General → CombinatoricsGraphNs10
def IsArtinGaloisEqPred1876 : Prop := ArtinGaloisNs206 → ConvexMeasureNs1988 → IsArtinGaloisExistsPred478 → ArtinGaloisNs34 → Quantitative → WittSubspaceNs224 → General → Indep
def IsArtinGaloisEqPred76 : Prop := ArtinGaloisNs206 → ConvexMeasureNs1988 → IsArtinGaloisExistsPred478 → ArtinGaloisNs34 → IsSumLePred50
def IsArtinGaloisEqPred2142 : Prop := ArtinGaloisNs206 → ConvexMeasureNs1988 → IsArtinGaloisExistsPred478 → ArtinGaloisNs34 → General → CombinatoricsGraphNs10 → Indep → IsSumLePred50 → CoreArithmeticNs56
def IsArtinGaloisEqPred1482 : Prop := ArtinGaloisStruct468
def IsArtinGaloisEqPred1388 : Prop := ArtinGaloisNs206 → ConvexMeasureNs1988 → ArtinGaloisStruct468 → CoreArithmeticNs144
def IsArtinGaloisEqPred354 : Prop := ArtinGaloisNs206 → CoreArithmeticNs202
def IsArtinGaloisEqPred1622 : Prop := ConvexMeasureNs1988 → WittSubspaceNs224 → General → Indep → CoreArithmeticNs144 → CoreArithmeticNs202 → WittSubspaceNs2
def IsArtinGaloisEqPred2148 : Prop := IsSuppProdExistsPred
def IsArtinGaloisEqPred712 : Prop := WittSubspaceNs224 → General → Indep → CoreArithmeticNs202 → IsArtinGaloisEqPred1378
def IsArtinGaloisEqPred100 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → ConvexMeasureNs1988 → WittSubspaceNs224 → General → IsFinrankNeZeroPred14
def IsArtinGaloisEqPred102 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → ConvexMeasureNs1988 → Quantitative → WittSubspaceNs224 → General → ArtinGaloisStruct468 → CoreArithmeticNs144 → CoreArithmeticNs202 → IsSuppProdExistsPred → IsArtinGaloisEqPred1378 →
  IsFinrankNeZeroPred14 → IsArtinGaloisNeZeroPred10
def IsArtinGaloisEqPred370 : Prop := ArtinGaloisNs206 → ConvexMeasureNs1988 → ArtinGaloisNs34 → WittSubspaceNs224 → General → CoreArithmeticNs56 → CoreArithmeticNs202 → IsArtinGaloisEqPred1378 → IsFinrankNeZeroPred14 → IsArtinGaloisNeZeroPred10 → CoreArithmeticNs3040

end Arithmetic2.Parshin.Inter
