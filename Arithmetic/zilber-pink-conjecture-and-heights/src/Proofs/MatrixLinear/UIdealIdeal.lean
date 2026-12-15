import Proofs.CoreArithmetic.CoreArithmeticNs1418OptimalBound
import Proofs.CoreArithmetic.CoreArithmeticNs1418InjCardAbs
import Proofs.PolynomialRings.CoreArithmeticNs1418SchemesCurvesNs450

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs1418.U
open MatrixLinearNs2372 Matrix MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g j : ℕ}

def idealIdealDef (i : Fin j) (a : Fin g) : Fin (j * g) := finProdFinEquiv (i, a)
def matrixLinearDef_486 (τ : Fin j → ArtinGaloisNs1088 g) : ArtinGaloisNs1088 (j * g) := of fun a b =>
  if a.divNat = b.divNat then τ a.divNat a.modNat b.modNat else 0
def ComplexAnalyticNs62 : Set ℂ := Set.range (Rat.cast : ℚ → ℂ)
abbrev Sub (M : ℕ) (W : Set (ArtinGaloisNs1088 g)) : Prop := Subvariety (artinGaloisDef_872 M) W
abbrev matrixLinearDef_510 (M : ℕ) (W : Set (ArtinGaloisNs1088 g)) : ℕ := dim (artinGaloisDef_872 M) W
abbrev polynomial_rings_prop_lem_664 (M : ℕ) (W : Set (ArtinGaloisNs1088 g)) : ℤ := defect (artinGaloisDef_872 M) (artin_galois_exists_of_submodule_lem g M) W
abbrev OptimalWithin (M : ℕ) (V W : Set (ArtinGaloisNs1088 g)) : Prop := Optimal (artinGaloisDef_872 M) (artin_galois_exists_of_submodule_lem g M) V W
def ConvexMeasureSitesNs (g M : ℕ) : Prop := ConvexMeasureCellNs8 g M (IsCoreArithmeticIffPred24 g M) ∧ IsMatrixLinearExistsPred524 g M
def IsNcardAbsLePred38 (K : Set ℂ) (g M δ ω : ℕ) : Prop := ∀ V : Set (ArtinGaloisNs1088 g), IsMvpolyPolyAbsExistsPred30 K M δ V →
  {W | OptimalWithin M V W}.Finite ∧ {W | OptimalWithin M V W}.ncard ≤ ω ∧ ∀ W, OptimalWithin M V W → IsMvpolyPolyExistsPred94 Set.univ M (matrixLinearDef_510 M W) ω W
def CoreArithmeticNs2354 (M D : ℕ) (V : Set (ArtinGaloisNs1088 g)) : Prop := ∃ Θ : MvPolynomial (MatrixLinearNs1568 g M) ℂ, PolynomialRingsNs232 Set.univ D Θ ∧
  (∃ τ ∈ V, eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) Θ ≠ 0) ∧ ∀ W, Sub M W → W ⊆ V → polynomial_rings_prop_lem_664 M W < polynomial_rings_prop_lem_664 M V → ∀ τ ∈ W, eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) Θ = 0
def PolynomialRingsNs712 (K : Subfield ℂ) (S : Set ℂ) (c r : ℕ) : Prop := ∀ n : ℕ,
  Module.Finite K ↥(Submodule.span K (insert 1 S) ^ n) ∧ Module.finrank K ↥(Submodule.span K (insert 1 S) ^ n) ≤ c * (n + 1) ^ r

def MatrixLinearNs1632 : Prop := ∀ g j, (∀ τ : Fin j → ArtinGaloisNs1088 g, (∀ i, τ i ∈ absDef_314 g) → matrixLinearDef_486 τ ∈ absDef_314 (j * g) ∧
    ∀ M c, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (matrixLinearDef_486 τ) c = ∏ i, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (τ i) (c ∘ Sum.map (idealIdealDef i) (idealIdealDef i))) ∧
  (∃ φ : ∀ (R : Type) [CommRing R], (Fin j → AbelianHeightsNs14 g R) →ₐ[R] AbelianHeightsNs14 (j * g) R, (∀ (R : Type) [CommRing R],
      Function.Injective (φ R) ∧ ∀ A, PolynomialRingsNs660 (φ R A) ↔ ∀ i, PolynomialRingsNs660 (A i)) ∧ (∀ A, toR (φ ℚ A) = φ ℝ fun i => toR (A i)) ∧
    ∀ τ : Fin j → ArtinGaloisNs1088 g, (∀ i, τ i ∈ absDef_314 g) → artinGaloisDef_132 (matrixLinearDef_486 τ) = φ ℝ fun i => artinGaloisDef_132 (τ i)) ∧
  ∀ γ : Fin j → IsMultiplicativeSpectrumPoint g, ∃ γ' : IsMultiplicativeSpectrumPoint (j * g), ∀ τ : Fin j → ArtinGaloisNs1088 g, (∀ i, τ i ∈ absDef_314 g) →
    arithmeticAction γ'.1 (matrixLinearDef_486 τ) = matrixLinearDef_486 fun i => arithmeticAction (γ i).1 (τ i)
def TensorLiouvilleNs96 : Prop := ∀ g j (𝔩 : Lie g) τ₀ (p : Fin j → ArtinGaloisNs1088 g), ArtinGaloisNs1668 𝔩 τ₀ → (∀ i, p i ∈ submoduleAbsDef 𝔩 τ₀) →
  sd (matrixLinearDef_486 p) ≤ 4 * g ^ 2 + ∑ i, Module.finrank ℂ ↥(slice 𝔩 (p i) ⊓ slice (submoduleDef_14 (p i)) (p i))
def IsMatrixLinearLePred112 : Prop := ∀ g j M (V : Set (ArtinGaloisNs1088 g)) (p : Fin j → ArtinGaloisNs1088 g) (k : ℕ), ConvexMeasureSitesNs g M → Sub M V → (∀ i, p i ∈ V) →
  (∀ 𝔩 τ, ArtinGaloisNs1668 𝔩 τ → V ⊆ abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (submoduleAbsDef 𝔩 τ) → k ≤ finrankDef_12 𝔩 τ) →
  (∀ τ : Fin j → ArtinGaloisNs1088 g, (∀ i, τ i ∈ V) → matrixLinearDef_486 τ ∈ matrixLinearDef_428 M (matrixLinearDef_486 p)) → j * k ≤ sd (matrixLinearDef_486 p)
def PolynomialRingsNs1888 : Prop := ∀ g j M (W : Fin j → Set (ArtinGaloisNs1088 g)) (K : Subfield ℂ), ConvexMeasureSitesNs g M → ConvexMeasureSitesNs (j * g) M → Countable K → IsAlgClosed K →
  (∀ i, Sub M (W i)) → ∃ p : Fin j → ArtinGaloisNs1088 g, (∀ i, p i ∈ W i ∧ W i ⊆ F.core_arithmetic_eq_lem_236 (absDef_314 g) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M) K (p i)) ∧
    (∀ τ : Fin j → ArtinGaloisNs1088 g, (∀ i, τ i ∈ W i) → matrixLinearDef_486 τ ∈ F.core_arithmetic_eq_lem_236 (absDef_314 (j * g)) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M) K (matrixLinearDef_486 p)) ∧
    ∑ i, matrixLinearDef_510 M (W i) ≤ matrixLinearDef_510 M (F.core_arithmetic_eq_lem_236 (absDef_314 (j * g)) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M) K (matrixLinearDef_486 p))
def PolynomialRingsNs1500 : Prop := ∀ g M ω R (W : Set (ArtinGaloisNs1088 g)), ConvexMeasureSitesNs g M → ContainsSpecialLinear R → M ^ (2 * g) ≤ R → ω ≤ R → Sub M W →
  IsMvpolyPolyExistsPred94 Set.univ M (matrixLinearDef_510 M W) ω W → IsMvpolyPolyAbsExistsPred30 Set.univ M (E 1 R) W
def PolynomialRingsNs954 : Prop := ∀ g j M μ δ ω R (V : Set (ArtinGaloisNs1088 g)), ConvexMeasureSitesNs g M → ConvexMeasureSitesNs (j * g) M → ContainsSpecialLinear R → M ^ (2 * (j * g)) ≤ R → ω ≤ R →
  μ + 4 * g ^ 2 < j → Sub M V → IsNcardAbsLePred38 ComplexAnalyticNs62 (j * g) M δ ω →
  IsMvpolyPolyExistsPred94 ComplexAnalyticNs62 M (μ + j * matrixLinearDef_510 M V) δ (matrixLinearDef_486 '' {τ : Fin j → ArtinGaloisNs1088 g | ∀ i, τ i ∈ V}) → CoreArithmeticNs2354 M (E 2 R) V
def IsMatrixLinearEqPred1506 : Prop := MatrixLinearNs1632 → TensorLiouvilleNs96 → IsMatrixLinearLePred112 → PolynomialRingsNs1888 → PolynomialRingsNs1500 → PolynomialRingsNs954
def MatrixLinearNs1452 : Prop := ∀ (K : Subfield ℂ) (S : Set ℂ) (c r e : ℕ), (∀ T : Finset ℂ, T.card ≤ r → PolynomialRingsNs712 K T 1 r) ∧ (PolynomialRingsNs712 K S c r →
  (∀ S' ⊆ S, PolynomialRingsNs712 K S' c r) ∧
  (∀ T : Finset ℂ, (∀ y ∈ T, ∃ P : Polynomial ℂ, P ≠ 0 ∧ P.natDegree ≤ e ∧ P.eval y = 0 ∧
      ∀ k, P.coeff k ∈ Submodule.span K (insert 1 S) ^ e) → PolynomialRingsNs712 K (S ∪ T) (c * ((e + 1) ^ (r + 1)) ^ T.card) r) ∧
  (∀ T : Finset ℂ, (∀ y ∈ T, y ^ 4 ∈ Submodule.span K (insert 1 S) ^ e * Submodule.span K (T : Set ℂ)) →
    PolynomialRingsNs712 K (S ∪ T) (c * 4 ^ T.card * (e + 1) ^ r) r) ∧
  ∀ y : Fin (r + 1) → ℂ, (∀ i, y i ∈ Submodule.span K (insert 1 S) ^ e) → ∃ P : MvPolynomial (Fin (r + 1)) K, P ≠ 0 ∧
    P.totalDegree ≤ (r + 1) * (c * ((r + 1) * e + 1) ^ r) ∧ aeval y P = 0)
def CoreArithmeticNs1416 : Prop := ∀ g M M', 0 < M' → 2 ∣ M → M ∣ M' → (∀ c : MatrixLinearNs1568 g M, ∃ c' : MatrixLinearNs1568 g M', ∀ τ, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c = matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M' τ c') ∧
  ∀ x : MatrixLinearNs1568 g M', ∃ (k : (artinGaloisDef_1040 g → Fin 2) → ℕ) (a : (artinGaloisDef_1040 g → Fin 2) → MatrixLinearNs1568 g M') (b : (artinGaloisDef_1040 g → Fin 2) → MatrixLinearNs1568 g M), ∀ τ ∈ absDef_314 g,
    2 ^ g * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M' τ x ^ 4 = ∑ m, hasDerivDef_8 M' ^ k m * (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M' τ (a m) * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ (b m) ^ 3)
def CoreArithmeticNs2850 : Prop := ∀ g M M' (V : Set (ArtinGaloisNs1088 g)), ConvexMeasureSitesNs g M → ConvexMeasureSitesNs g M' → M ∣ M' → Sub M V → ∃ V', Sub M' V' ∧
  abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) V' = V ∧ matrixLinearDef_510 M' V' = matrixLinearDef_510 M V ∧ polynomial_rings_prop_lem_664 M' V' = polynomial_rings_prop_lem_664 M V
def IsMatrixLinearEqPred1588 : Prop := CoreArithmeticNs1416 → CoreArithmeticNs2850
def IsMatrixLinearEqPred366 : Prop := MatrixLinearNs1632 → IsMatrixLinearLePred112
def IsMatrixLinearEqPred1058 : Prop := MatrixLinearNs1632 → TensorLiouvilleNs96
def IsMatrixLinearEqPred454 : Prop := MatrixLinearNs1632 → PolynomialRingsNs1888
def core_arithmetic_le_lem_90 (g M e : ℕ) : ℕ := M ^ (2 * g) * (e + 1) ^ (M ^ (2 * g) + 2)
def MatrixLinearNs1244 : Prop := ∀ g j M M' e R (V V' : Set (ArtinGaloisNs1088 g)), ConvexMeasureSitesNs g M → ConvexMeasureSitesNs g M' → ConvexMeasureSitesNs (j * g) M' → M ∣ M' → ContainsSpecialLinear R → j ≤ R → M' ≤ R →
  M' ^ (2 * g) ≤ R → core_arithmetic_le_lem_90 g M e ≤ R → Sub M V → Sub M' V' → abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) V' = V → IsMvpolyPolyExistsPred94 Set.univ M (matrixLinearDef_510 M V) e V →
  IsMvpolyPolyExistsPred94 ComplexAnalyticNs62 M' (core_arithmetic_le_lem_90 g M e + j * matrixLinearDef_510 M V) (E 1 R) (matrixLinearDef_486 '' {τ : Fin j → ArtinGaloisNs1088 g | ∀ i, τ i ∈ V'})
def IsMatrixLinearEqPred1844 : Prop := MatrixLinearNs1632 → PolynomialRingsNs1888 → MatrixLinearNs1452 → CoreArithmeticNs1416 → MatrixLinearNs1244
def MatrixLinearNs2428 : Prop := ∀ g M M' e R (V V' : Set (ArtinGaloisNs1088 g)), ConvexMeasureSitesNs g M → ConvexMeasureSitesNs g M' → M ∣ M' → ContainsSpecialLinear R → M' ≤ R → M' ^ (2 * g) ≤ R → e ≤ R →
  Sub M V → Sub M' V' → abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) V' = V → polynomial_rings_prop_lem_664 M' V' = polynomial_rings_prop_lem_664 M V → IsMvpolyPolyExistsPred94 Set.univ M (matrixLinearDef_510 M V) e V → CoreArithmeticNs2354 M' R V' →
  CoreArithmeticNs2354 M (E 1 R) V
def IsMatrixLinearEqPred290 : Prop := MatrixLinearNs1452 → CoreArithmeticNs1416 → CoreArithmeticNs2850 → MatrixLinearNs2428
def ArtinGaloisNs3128 : Prop := ∀ g M b (f : ℕ → ℕ), ConvexMeasureSitesNs g M → PolynomialRingsNs962 g M b → ContainsSpecialLinear b → M ^ (2 * g) ≤ b → Monotone f → (∀ x, x ≤ f x) →
  (∀ e (V : Set (ArtinGaloisNs1088 g)), Sub M V → IsMvpolyPolyExistsPred94 Set.univ M (matrixLinearDef_510 M V) (e : ℕ) V → CoreArithmeticNs2354 M (f e) V) →
  ∀ δ, IsNcardAbsLePred38 Set.univ g M δ ((fun e => E 1 (f e))^[b + 2] (δ + b + 1))
def IsMatrixLinearLtPred68 : Prop := (∀ g M δ, 0 < M → core_arithmetic_eq_of_matrix_lem_476 g ∣ M → ConvexMeasureSitesNs g M ∧ PolynomialRingsNs962 g M (ackermannBound M) ∧ IsNcardAbsLePred38 ComplexAnalyticNs62 g M δ (towerBound g M δ 1)) ∧
  ∀ g M (C : ℕ → ℕ), ConvexMeasureSitesNs g M → (∀ δ, IsNcardAbsLePred38 Set.univ g M δ (C δ)) → OptimalBound g M fun δ => C δ ^ 2
def IsMatrixLinearEqPred862 : Prop := PolynomialRingsNs954 → CoreArithmeticNs2850 → MatrixLinearNs1244 → MatrixLinearNs2428 → ArtinGaloisNs3128 → IsMatrixLinearLtPred68 → EffectiveBound

end CoreArithmeticNs1418.U
