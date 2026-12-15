import Proofs.ArtinGalois.MatrixLinearNs1896SubadditiveTensorNorm

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

def IsArtinGaloisPropPred58 (p : ∀ (L Ω K F : Type) [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]
    [Algebra Ω F] [Algebra F K], Ω → Prop) : Prop :=
  IsArtinGaloisPropPred84 fun L Ω K _ _ _ _ _ t _ => ∀ (F : Type) [Field F] [Algebra Ω F] [Algebra F K] [IsScalarTower Ω F K]
    [MatrixLinearNs232 Ω F], p L Ω K F t

def PolynomialRingsNs232 : Prop := IsArtinGaloisPropPred96 fun L Ω K _ _ _ _ _ t x B => B (convex_measure_eq_lem_120 K t) (convex_measure_eq_lem_120 K t) = 0 ∧
  (∀ D, ∃ q : ℚ, B (convex_measure_eq_lem_120 K t) D = q) ∧ B (convex_measure_eq_lem_120 K t) (core_arithmetic_eq_lem_154 K ({1, x} : Finset K)) = 1 ∧ EffectiveForm L Ω (convex_measure_eq_lem_120 K t) ∧
  ∀ D, EffectiveForm L Ω D → 0 ≤ B (convex_measure_eq_lem_120 K t) D

def IsArtinGaloisIffPred50 : Prop := IsArtinGaloisPropPred58 fun L Ω K F _ _ _ _ _ _ _ _ t => ∀ (P : Place Ω F) (b : ArtinGaloisDefsNs6 L t),
  ∃ V : ValuationSubring K, ArtinGaloisMemNs2 b.1 V ∧ ∀ a : F, algebraMap F K a ∈ V ↔ P.suppSumProdDef 0 a ∧ b.1 (P.val a) ≤ 1

def Local2 : Prop := CoreArithmeticNs3454 fun L Ω K F _ _ _ _ _ _ _ _ t y B =>
  ∃ (E : ArtinGaloisNs28 K → SchemesCurvesNs8 Ω F) (l : ArtinGaloisNs28 K → Place Ω F → ArtinGaloisDefsNs6 L t → ℝ≥0), Loc y B E l

def PolynomialRingsNs1928 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [MatrixLinearNs232 Ω F] (E : SchemesCurvesNs8 Ω F)
  (Z : Finset (Place Ω F)), ∃ ev : F →ₗ[Ω] Z → Ω, (∀ a ∈ matrixDef_200 Ω E, ∀ P : Z, ev a P = P.1.val (a * P.1.polynomial_rings_exists_lem_18 ^ E P)) ∧
    matrixDef_200 Ω E ⊓ LinearMap.ker ev = matrixDef_200 Ω (E - ∑ P ∈ Z, Finsupp.single P 1) ∧
    (2 * (genus Ω F : ℤ) + Z.card ≤ E.deg_ne_lem → (matrixDef_200 Ω E).map ev = ⊤) ∧
    (E - ∑ P ∈ Z, Finsupp.single P 1 : SchemesCurvesNs8 Ω F).deg_ne_lem = E.deg_ne_lem - Z.card

def MatrixLinearNs1578 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [MatrixLinearNs232 Ω F],
  (∀ S : Finset F, ArtinGaloisMemNs S → (∀ s ∈ S, s ∈ matrixDef_200 Ω (val_iff_lem_160 Ω S)) ∧ 0 ≤ (val_iff_lem_160 Ω S).deg_ne_lem ∧ ∀ P : Place Ω F,
    val_iff_lem_160 Ω S P = -low (fun s : S => (s : F)) P ∧ ∃ s ∈ S, s ≠ 0 ∧ P.nat_deg_exists_lem s = -val_iff_lem_160 Ω S P) ∧
  (∀ (a : F) (E : SchemesCurvesNs8 Ω F), a ≠ 0 → ∀ φ, a * φ ∈ matrixDef_200 Ω (E - core_arithmetic_eq_lem_300 Ω a) ↔ φ ∈ matrixDef_200 Ω E) ∧
  ∀ u : F, PolynomialRingsNs910 Ω [u] → {c : Ω | ∃ P : Place Ω F, 2 ≤ P.nat_deg_exists_lem (u - algebraMap Ω F c)}.Finite ∧
    0 < (val_iff_lem_160 Ω {1, u}).deg_ne_lem

def CoreArithmeticNs3170 : Prop := IsArtinGaloisPropPred58 fun L Ω _ F _ _ _ _ _ _ _ _ t => ∀ S : Finset F, ArtinGaloisMemNs S → 0 < (val_iff_lem_160 Ω S).deg_ne_lem →
  ∀ Q : Finset (S → L), 0 ∉ Q → ∃ (l : S → L) (a : F) (Z : Finset (Place Ω F)), (∀ z ∈ Q, l ⬝ᵥ z ≠ 0) ∧
    a = ∑ s : S, IsAbelianHeightsLePred24 Ω (l s) * (s : F) ∧ CutOutInWeight L S a Z ∧ ∀ b : ArtinGaloisDefsNs6 L t, ∃ P : Place Ω F,
      b.1 (P.val (a * P.polynomial_rings_exists_lem_18 ^ val_iff_lem_160 Ω S P)) = core_arithmetic_eq_lem_236 (fun s : S => (s : F)) P b.1

def ConvexMeasureNs34 : Prop := CoreArithmeticNs3454 fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ E (l : ArtinGaloisNs28 K → Place Ω F → ArtinGaloisDefsNs6 L t → ℝ≥0),
  Loc y B E l → ∀ S : Finset F, ArtinGaloisMemNs S → 0 < (val_iff_lem_160 Ω S).deg_ne_lem → ∀ (J : Type) [Fintype J] (R : J → Finset F),
    (∀ j, ArtinGaloisMemNs (R j)) → ∃ a Z, CutOutInWeight L S a Z ∧ ∀ α : J →₀ ℕ, sum_eq_lem_42 Ω y B (mono (fun j => core_arithmetic_eq_lem_154 K (R j)) α) (core_arithmetic_eq_lem_154 K S) =
      -∑ P ∈ Z, integrable_integral_eq_of_tendsto_lem fun b => matrixLinearDef_900 (l (core_arithmetic_eq_lem_154 K (∏ j, R j ^ α j)) P b)

def IsMatrixLinearEventuallyPred16 : Prop := CoreArithmeticNs3454 fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ E (l : ArtinGaloisNs28 K → Place Ω F → ArtinGaloisDefsNs6 L t → ℝ≥0),
  Loc y B E l → ∀ N (u : F), MatrixLinearProductsNs L t y B N → PolynomialRingsNs910 Ω [u] → {c : L | ¬∃ Z : Finset (Place Ω F),
    CutOutInWeight L {1, u} (u - IsAbelianHeightsLePred24 Ω c) Z ∧ (∀ P ∈ Z, P.nat_deg_exists_lem (u - IsAbelianHeightsLePred24 Ω c) = 1 ∧ val_iff_lem_160 Ω {1, u} P = 0 ∧
      ∀ b, l (core_arithmetic_eq_lem_154 K {1, u}) P b = 1) ∧ -∑ P ∈ Z, integrable_integral_eq_of_tendsto_lem (fun b => matrixLinearDef_900 (l N P b)) ≤ sum_eq_lem_42 Ω y B N (core_arithmetic_eq_lem_154 K {1, u})}.Finite

def MatrixLinearNs2846 : Prop := CoreArithmeticNs3454 fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ E (l : ArtinGaloisNs28 K → Place Ω F → ArtinGaloisDefsNs6 L t → ℝ≥0),
  Loc y B E l → ∀ N, MatrixLinearProductsNs L t y B N → (finrank Ω (matrixDef_200 Ω (E N)) : ℝ) = core_arithmetic_le_lem_14 t y B N ∧
    ∀ (ν : ArtinGaloisDefsNs6 L t → F → ℝ≥0) U, ArtinGaloisDegreeNs (poly_eq_lem_2 F N) ν U → U ≤ matrixDef_200 Ω (E N) ∧
      ∀ b, ∀ a ∈ U, ∀ P : Place Ω F, b.1 (P.val (a * P.polynomial_rings_exists_lem_18 ^ E N P)) ≤ l N P b * ν b a

def WittSubspaceWeightsNs : Prop := CoreArithmeticNs3454 fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ N (u : F), MatrixLinearProductsNs L t y B N → PolynomialRingsNs910 Ω [u] → ∃ C : ℝ,
  ∀ (j : ℕ) (ν : ArtinGaloisDefsNs6 L t → F → ℝ≥0) U, ArtinGaloisDegreeNs (poly_eq_lem_2 F (N + (j : ℚ) • core_arithmetic_eq_lem_154 K {1, u})) ν U →
    (finrank Ω U : ℝ) = core_arithmetic_le_lem_14 t y B (N + (j : ℚ) • core_arithmetic_eq_lem_154 K {1, u}) → submoduleDef_78 ν U ≤ j * sum_eq_lem_42 Ω y B N (core_arithmetic_eq_lem_154 K {1, u}) + C

def IsFinrankExistsPred74 : Prop := CoreArithmeticNs3454 fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ E (l : ArtinGaloisNs28 K → Place Ω F → ArtinGaloisDefsNs6 L t → ℝ≥0),
  Loc y B E l → ∀ (S₀ S : Finset F) a Z, ArtinGaloisNs1314 Ω S₀ S → CutOutInWeight L S a Z → ∃ C : ℝ, ∀ (R : Finset F) N N', ArtinGaloisMemNs R →
    MatrixLinearProductsNs L t y B N → CombinatoricsGraphNs772 L Ω N' (N + core_arithmetic_eq_lem_154 K S) → CombinatoricsGraphNs772 L Ω N' (core_arithmetic_eq_lem_154 K S₀ + core_arithmetic_eq_lem_154 K R) →
    ∀ (ν ν' : ArtinGaloisDefsNs6 L t → F → ℝ≥0) U U', ArtinGaloisDegreeNs (poly_eq_lem_2 F N) ν U → (finrank Ω U : ℝ) = core_arithmetic_le_lem_14 t y B N →
      ArtinGaloisDegreeNs (poly_eq_lem_2 F N') ν' U' → (∀ φ ∈ U, a * φ ∈ U' ∧ ∀ b, ν' b (a * φ) ≤ ν b φ) →
      MatrixLinearNs622 ν' U' (S₀ * R : Finset F) → (finrank Ω U' : ℝ) = core_arithmetic_le_lem_14 t y B N' ∧
        submoduleDef_78 ν U - ∑ P ∈ Z, integrable_integral_eq_of_tendsto_lem (fun b => matrixLinearDef_900 (l (core_arithmetic_eq_lem_154 K R) P b)) - C ≤ submoduleDef_78 ν' U'

def FixedDegree : Prop := CoreArithmeticNs3454 fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ (J : Type) [Fintype J] (S₀ : Finset F) (S : J → Finset F),
  (∀ j, ArtinGaloisNs1314 Ω S₀ (S j)) → ∃ C : ℝ, ∀ j, ∃ (l : S j → L) (a : F), a = ∑ s : S j, IsAbelianHeightsLePred24 Ω (l s) * (s : F) ∧
    ∀ α β : J →₀ ℕ, β = α + Finsupp.single j 1 → ∀ (ν ν' : ArtinGaloisDefsNs6 L t → F → ℝ≥0) U U',
      ArtinGaloisDegreeNs (poly_eq_lem_2 F (core_arithmetic_eq_of_matrix_lem_476 K S₀ S α)) ν U → (finrank Ω U : ℝ) = core_arithmetic_le_lem_14 t y B (core_arithmetic_eq_of_matrix_lem_476 K S₀ S α) →
      ArtinGaloisDegreeNs (poly_eq_lem_2 F (core_arithmetic_eq_of_matrix_lem_476 K S₀ S β)) ν' U' → (∀ φ ∈ U, a * φ ∈ U' ∧ ∀ b, ν' b (a * φ) ≤ ν b φ) →
      MatrixLinearNs622 ν' U' (prods_2 S₀ S β) → (finrank Ω U' : ℝ) = core_arithmetic_le_lem_14 t y B (core_arithmetic_eq_of_matrix_lem_476 K S₀ S β) ∧
        submoduleDef_78 ν U - sum_eq_lem_42 Ω y B (core_arithmetic_eq_of_matrix_lem_476 K S₀ S α) (core_arithmetic_eq_of_matrix_lem_476 K S₀ S α) / 2 - C ≤
          submoduleDef_78 ν' U' - sum_eq_lem_42 Ω y B (core_arithmetic_eq_of_matrix_lem_476 K S₀ S β) (core_arithmetic_eq_of_matrix_lem_476 K S₀ S β) / 2

def IsFinrankSumExistsPred6 : Prop := CoreArithmeticNs3454 fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ (J : Type) [Fintype J] [Nonempty J] (S₀ : Finset F)
  (S : J → Finset F), (∀ j, ArtinGaloisNs1314 Ω S₀ (S j)) → ∃ C : ℝ, ∀ (α : J →₀ ℕ) (ν : ArtinGaloisDefsNs6 L t → F → ℝ≥0) U,
    ArtinGaloisDegreeNs (poly_eq_lem_2 F (core_arithmetic_eq_of_matrix_lem_476 K S₀ S α)) ν U → MatrixLinearNs622 ν U (prods_2 S₀ S α) → (finrank Ω U : ℝ) = core_arithmetic_le_lem_14 t y B (core_arithmetic_eq_of_matrix_lem_476 K S₀ S α) ∧
      sum_eq_lem_42 Ω y B (core_arithmetic_eq_of_matrix_lem_476 K S₀ S α) (core_arithmetic_eq_of_matrix_lem_476 K S₀ S α) / 2 - C * (∑ j, (α j : ℝ) + 1) ≤ submoduleDef_78 ν U

def IsMeasurableExistsPred4 : Prop := CoreArithmeticNs3454 fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ (Y ι : Type) [AddCommGroup Y] [Module Ω Y] [Fintype ι]
  [LinearOrder ι] (Λ : ValuationSubring K → Set Y) (p : ι → Y →ₗ[Ω] F) N (ν : ArtinGaloisDefsNs6 L t → Y → ℝ≥0) U,
  MatrixLinearNs130 L Λ p N → ArtinGaloisDegreeNs Λ ν U → ∃ (ν' : ι → ArtinGaloisDefsNs6 L t → F → ℝ≥0) (U' : ι → Submodule Ω F),
    finrank Ω U = ∑ i, finrank Ω (U' i) ∧ submoduleDef_78 ν U = ∑ i, submoduleDef_78 (ν' i) (U' i) ∧
    (∀ i, ArtinGaloisDegreeNs (poly_eq_lem_2 F (N i)) (ν' i) (U' i) ∧
      ∀ φ ∈ U, (∀ j, i < j → p j φ = 0) → p i φ ∈ U' i ∧ ∀ b, ν' i b (p i φ) ≤ ν b φ) ∧
    ((∀ i, MatrixLinearProductsNs L t y B (N i)) → (finrank Ω U : ℝ) ≤ ∑ i, core_arithmetic_le_lem_14 t y B (N i) ∧
      ((finrank Ω U : ℝ) = ∑ i, core_arithmetic_le_lem_14 t y B (N i) → ∀ i, (finrank Ω (U' i) : ℝ) = core_arithmetic_le_lem_14 t y B (N i)))

def IsArtinGaloisEqPred1270 (q : ℕ → Prop) : Prop := CoreArithmeticNs3454 fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ (Y ι : Type) [AddCommGroup Y]
  [Module Ω Y] [Module F Y] [IsScalarTower Ω F Y] [Fintype ι] (Λ : ArtinGaloisNs28 K → ValuationSubring K → Set Y)
  (N : ι → ArtinGaloisNs28 K), ConvexMeasureNs L Ω F Λ N → ∀ (l : List F) D (a : ℝ), q l.length → PolynomialRingsNs910 Ω l →
    (∀ i, MatrixLinearProductsNs L t y B (N i + D)) → ConvexMeasureNs74 L t y B (Λ (D + artinGaloisDef_1180 K l)) (fun i => N i + (D + artinGaloisDef_1180 K l)) a →
      ConvexMeasureNs74 L t y B (Λ D) (fun i => N i + D) (a + l.length)

def SchemesCurvesNs42 : Prop := IsArtinGaloisEqPred1270 (· = 1)

def IsArtinGaloisEqPred1906 : Prop := IsArtinGaloisEqPred1270 fun _ => True

def IsFinrankSumExistsPred10 : Prop := CoreArithmeticNs3454 fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ (J : Type) [Fintype J] [Nonempty J] (S₀ : Finset F)
  (S R : J → Finset F), (∀ j, ArtinGaloisNs1314 Ω S₀ (S j) ∧ ArtinGaloisNs1314 Ω S₀ (R j) ∧
    ∃ l : List F, PolynomialRingsNs910 Ω l ∧ CombinatoricsGraphNs772 L Ω (artinGaloisDef_1180 K l) (core_arithmetic_eq_lem_154 K (S j) + core_arithmetic_eq_lem_154 K (R j))) →
  ∃ C : ℝ, ∀ (α : J →₀ ℕ) (ν : ArtinGaloisDefsNs6 L t → F → ℝ≥0) U, ArtinGaloisDegreeNs (poly_eq_lem_2 F (core_arithmetic_eq_of_matrix_lem_476 K S₀ S α)) ν U →
    (finrank Ω U : ℝ) = core_arithmetic_le_lem_14 t y B (core_arithmetic_eq_of_matrix_lem_476 K S₀ S α) →
      submoduleDef_78 ν U ≤ sum_eq_lem_42 Ω y B (core_arithmetic_eq_of_matrix_lem_476 K S₀ S α) (core_arithmetic_eq_of_matrix_lem_476 K S₀ S α) / 2 + C * (∑ j, (α j : ℝ) + 1)

def ArtinGaloisStruct614 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [MatrixLinearNs232 Ω F] (J : Type) [Fintype J]
  (S : J → Finset F), (∀ j, ArtinGaloisMemNs (S j) ∧ 0 < (val_iff_lem_160 Ω (S j)).deg_ne_lem) → ∃ S₀, ∀ j, ArtinGaloisNs1314 Ω S₀ (S j)

def IsArtinGaloisEqPred522 : Prop := IsArtinGaloisPropPred58 fun L Ω K F _ _ _ _ _ _ _ _ _ => IsArtinGaloisPropPred44 L Ω K fun _ _ _ _ _ o G e M =>
  ∀ m I, ConvexMeasureNs L Ω F (coeffSumDef_2 F G e m I) (fun α : I => mono M α) ∧ ∀ D, Closed2 Ω (coeffSumDef_2 F G e m I D) ∧ letI := idealDef_278 o I
    MatrixLinearNs130 L (coeffSumDef_2 F G e m I D) (fun α : I => (lcoeff F α.1).restrictScalars Ω) fun α => mono M α + D

def IsValIffPred4 : Prop := IsArtinGaloisPropPred58 fun L Ω K F _ _ _ _ _ _ _ _ _ => IsArtinGaloisPropPred44 L Ω K fun _ σ _ _ _ o G e M =>
  ∀ E (H : σ → Finset (σ →₀ F)), ArtinGaloisNs2124 L Ω o G e M E H → ∀ S₀ : Finset F, ArtinGaloisMemNs S₀ → ∀ m I, IsMvpolyPolyFinrankExistsPred102 o m I → ∀ α ∈ I,
    ∀ s ∈ prods_2 S₀ (fun i => (H i).image (· i)) α, ∃ φ : MvPolynomial σ F,
      (∀ V, Over L Ω V → φ ∈ coeffSumDef_2 F G e m I (core_arithmetic_eq_lem_154 K S₀ + (m : ℚ) • E) V) ∧ (∀ β, α ≺[o] β → φ.coeff β = 0) ∧ φ.coeff α = s

def Top : Prop := CoreArithmeticNs3454 fun L Ω K F _ _ _ _ _ _ _ _ t y B => IsArtinGaloisPropPred44 L Ω K fun _ σ _ _ _ o G e M => Nonempty σ →
  ∀ E (H : σ → Finset (σ →₀ F)), ArtinGaloisNs2124 L Ω o G e M E H → ∀ S₀, (∀ i, ArtinGaloisNs1314 Ω S₀ ((H i).image (· i))) → ∃ C : ℝ,
    ∀ m I, IsMvpolyPolyFinrankExistsPred102 o m I → ConvexMeasureNs74 L t y B (coeffSumDef_2 F G e m I (core_arithmetic_eq_lem_154 K S₀ + (m : ℚ) • E))
      (fun α : I => mono M α + (core_arithmetic_eq_lem_154 K S₀ + (m : ℚ) • E)) (C * (m + 1) * I.card)

def Lift : Prop := IsArtinGaloisPropPred96 fun L Ω K _ _ _ _ _ t _ B => IsArtinGaloisPropPred44 L Ω K fun _ σ _ _ _ o G e M => ∀ o' M',
  Chain2 L Ω o' G e M' → ∀ X, ∃ (l : List K) (H H' : σ → Finset (σ →₀ K)), PolynomialRingsNs910 Ω l ∧
    ArtinGaloisNs2124 L Ω o G e M (X + artinGaloisDef_1180 K l) H ∧ ArtinGaloisNs2124 L Ω o' G e M' (X + artinGaloisDef_1180 K l) H' ∧
    ∀ i, 0 < B (convex_measure_eq_lem_120 K t) (M i + (X + artinGaloisDef_1180 K l)) ∧ 0 < B (convex_measure_eq_lem_120 K t) (M' i + (X + artinGaloisDef_1180 K l))

def IsArtinGaloisExistsPred548 : Prop := IsArtinGaloisPropPred96 fun L Ω K _ _ _ _ _ _ x _ => IsArtinGaloisPropPred44 L Ω K fun _ σ _ _ _ o G e M => ∀ o' M',
  Chain2 L Ω o' G e M' → ∀ X, ∃ (F : Type) (_ : Field F) (_ : Algebra Ω F) (_ : Algebra F K) (_ : IsScalarTower Ω F K)
    (_ : MatrixLinearNs232 Ω F) (y : F) (l : List F) (H H' : σ → Finset (σ →₀ F)), algebraMap F K y = x ∧
    PolynomialRingsNs910 Ω l ∧ ArtinGaloisNs2124 L Ω o G e M (X + artinGaloisDef_1180 K l) H ∧ ArtinGaloisNs2124 L Ω o' G e M' (X + artinGaloisDef_1180 K l) H' ∧
    ∀ i, 0 < (val_iff_lem_160 Ω ((H i).image (· i))).deg_ne_lem ∧ 0 < (val_iff_lem_160 Ω ((H' i).image (· i))).deg_ne_lem

def IsWeightedHomogPrimeTotDegExistsPred : Prop := IsArtinGaloisPropPred96 fun L Ω K _ _ _ _ _ t _ B => IsArtinGaloisPropPred44 L Ω K fun _ σ _ _ _ o G e M => Nonempty σ →
  ∀ X, ∃ C : ℝ, ∀ m I, IsMvpolyPolyFinrankExistsPred102 o m I → (∀ α ∈ I, C ≤ B (convex_measure_eq_lem_120 K t) (mono (fun i => M i + X) α)) →
    C * (m + 1) * I.card < ∑ α ∈ I, B (mono (fun i => M i + X) α) (mono (fun i => M i + X) α) →
      ∃ φ, φ ≠ 0 ∧ ∀ V, Over L Ω V → IsCoreArithmeticExistsPred16 G e m ((m : ℚ) • X) V φ

def CoreArithmeticNs152 : Prop := IsArtinGaloisPropPred96 fun L Ω K _ _ _ _ _ _ _ B => IsArtinGaloisPropPred44 L Ω K fun _ σ _ _ _ _ G e M => Nonempty σ →
  ∀ o' M', Chain2 L Ω o' G e M' → ∃ (E D : ArtinGaloisNs28 K) (C : ℝ), ∀ (m : ℕ) (I : Finset (σ →₀ ℕ)),
    (∀ α, α ∈ I ↔ ∑ i, α i = m) → ∑ α ∈ I, B (mono (fun i => M i + E) α + D) (mono (fun i => M i + E) α + D) ≤
      ∑ α ∈ I, B (mono (fun i => M' i + E) α + D) (mono (fun i => M' i + E) α + D) + C * (m + 1) * I.card

def IsCoreArithmeticExistsPred20 : Prop := IsArtinGaloisPropPred96 fun L Ω K _ _ _ _ _ _ _ B => IsArtinGaloisPropPred44 L Ω K fun _ _ _ _ _ _ G e M => ∀ o' M',
  Chain2 L Ω o' G e M' → ∑ i, B (M i) (M i) ≤ ∑ i, B (M' i) (M' i)

def IsPolynomialRingsEqPred1158 : Prop := Base → CombinatoricsGraphNs30 → MatrixLinearNs1578 → PolynomialRingsNs232
def IsArtinGaloisEqPred752 : Prop := Base → IsArtinGaloisIffPred50
def IsCoreArithmeticEqPred126 : Prop := Base → IsArtinGaloisExistsPred350 → MatrixLinearNs1578 → IsArtinGaloisIffPred50 → Local2
def IsArtinGaloisEqPred542 : Prop := Base → PolynomialRingsNs1928
def IsCoreArithmeticEqPred1910 : Prop := Base → MatrixLinearNs1578
def IsArtinGaloisEqPred1994 : Prop := Base → MvpolyPolyCoeffStruct46 → MatrixLinearNs1578 → CoreArithmeticNs3170
def IsMatrixLinearEqPred2012 : Prop := Base → MatrixLinearNs1578 → IsArtinGaloisIffPred50 → CoreArithmeticNs3170 → ConvexMeasureNs34
def IsMatrixLinearEqPred302 : Prop := Base → MatrixLinearNs1578 → IsMatrixLinearEventuallyPred16
def IsMatrixLinearEqPred1602 : Prop := Base → IsArtinGaloisExistsPred350 → MatrixLinearNs2846
def PolynomialRingsNs1688 : Prop := Base → WittSubspaceSetupNs → PolynomialRingsNs1928 → MatrixLinearNs1578 → Local2 → IsMatrixLinearEventuallyPred16 → MatrixLinearNs2846 → WittSubspaceWeightsNs
def IsArtinGaloisEqPred1976 : Prop := Base → WittSubspaceSetupNs → PolynomialRingsNs1928 → MatrixLinearNs1578 → MatrixLinearNs2846 → IsFinrankExistsPred74
def CoreArithmeticNs2412 : Prop := Base → MatrixLinearNs1578 → Local2 → ConvexMeasureNs34 → IsFinrankExistsPred74 → FixedDegree
def IsArtinGaloisEqPred1252 : Prop := Base → IsSubadditiveTensorNorm → MatrixLinearNs1578 → Local2 → MatrixLinearNs2846 → FixedDegree → IsFinrankSumExistsPred6
def IsArtinGaloisEqPred1594 : Prop := Base → IsArtinGaloisExistsPred350 → IsFinrankSubmoduleSumExistsPred → Local2 → MatrixLinearNs2846 → IsMeasurableExistsPred4
def IsSchemesCurvesEqPred132 : Prop := PolynomialRingsNs232 → IsFinrankSubmoduleExistsPred10 → IsMeasurableExistsPred4 → WittSubspaceWeightsNs → SchemesCurvesNs42
def IsArtinGaloisEqPred1054 : Prop := PolynomialRingsNs232 → SchemesCurvesNs42 → IsArtinGaloisEqPred1906
def IsArtinGaloisEqPred578 : Prop := Base → CoreArithmeticNs202 → MatrixLinearNs1578 → Local2 → FixedDegree → IsArtinGaloisEqPred1906 → WittSubspaceWeightsNs → IsFinrankSumExistsPred10
def IsArtinGaloisEqPred2214 : Prop := Base → MatrixLinearNs1578 → ArtinGaloisStruct614
def IsArtinGaloisEqPred1142 : Prop := PolynomialRingsWeightedNs → IsArtinGaloisEqPred522
def IsArtinGaloisEqPred610 : Prop := IsValIffPred4
def IsMatrixExistsPred110 : Prop := Base → IsSubadditiveTensorNorm → IsArtinGaloisEqPred522 → IsValIffPred4 → IsMeasurableExistsPred4 → IsFinrankSumExistsPred6 → Top
def ArtinGaloisNs1700 : Prop := PolynomialRingsNs232 → IsNormSumLePred10 → MatrixLinearNs30 → Sub → Lift
def IsArtinGaloisEqPred1624 : Prop := Base → CombinatoricsGraphNs30 → Lift → IsArtinGaloisExistsPred548
def IsWittSubspaceEqPred344 : Prop := Base → IsSubmoduleExistsPred2 → IsNormSumLePred10 → IsArtinGaloisExistsPred548 → ArtinGaloisStruct614 → IsArtinGaloisEqPred522 → Top → IsArtinGaloisEqPred1906 → IsWeightedHomogPrimeTotDegExistsPred
def IsCoreArithmeticEqPred2288 : Prop :=
  Base → IsNormSumLePred10 → MatrixLinearNs1578 → Local2 → IsArtinGaloisExistsPred548 → ArtinGaloisStruct614 → IsArtinGaloisEqPred522 → Top → IsMeasurableExistsPred4 → IsFinrankSumExistsPred10 → CoreArithmeticNs152
def IsArtinGaloisEqPred1866 : Prop := CoreArithmeticNs3032 → CardSumStruct → CoreArithmeticNs152 → IsCoreArithmeticExistsPred20

end Arithmetic2.Parshin.MatrixLinearNs1896
