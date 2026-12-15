module
public import Proofs.ArtinGalois.LogCotangentMatrixLinearNs708

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField MvPolynomial

def MatrixLinearNs902 : Prop := ∀ (S : MatrixLinearNs708) (m : ℕ), m ≠ 0 → {p : S.G.CoreArithmeticNs62 S.E | m • p = 0}.Finite

def ArtinGaloisNs1264 : Prop :=
  ∀ (S : MatrixLinearNs708) (H : AddSubgroup (S.G.CoreArithmeticNs62 S.E)), (∀ p : S.G.CoreArithmeticNs62 S.E, S.IsMvpolyPolyEqZeroPred46 H p → p ∈ H) →
    ∃ H₀, S.PolynomialRingsNs1150 H₀ H

def PolynomialRingsNs1484 : Prop :=
  ∀ (S : MatrixLinearNs708) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.CoreArithmeticNs62 K),
    S.CoreArithmeticNs18 P → (∀ p : S.G.CoreArithmeticNs62 S.E, S.IsMvpolyPolyEqZeroPred46 (S.artinGaloisDef_1462 P) p → p ∈ S.artinGaloisDef_1462 P) ∧
      ∀ (A : Set (S.G.CoreArithmeticNs62 S.E)) (U : Finset (S.G.CoreArithmeticNs62 S.E)), S.IsMvpolyPolyEqZeroPred34 P A → (∀ u ∈ U, u ∉ S.artinGaloisDef_1462 P) →
        S.IsMvpolyPolyEqZeroPred34 P {p ∈ A | ∀ u ∈ U, p + u ∉ S.abelianHeightsDef_224 P}

def MatrixLinearNs1926 : Prop :=
  ∀ (S : MatrixLinearNs708) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (P : S.G.CoreArithmeticNs62 K)
    (δ : S.G.CoreArithmeticNs62 L), S.CoreArithmeticNs18 P → S.CoreArithmeticNs3258 P δ → ∀ c ∈ S.abelianHeightsDef_224 δ, ∀ c' ∈ S.abelianHeightsDef_224 δ, c - c' ∈ S.artinGaloisDef_1462 P

def MatrixLinearNs1694 : Prop :=
  ∀ (S : MatrixLinearNs708) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (P : S.G.CoreArithmeticNs62 K)
    (δ : S.G.CoreArithmeticNs62 L), S.CoreArithmeticNs18 P → S.IsMvpolyPolyEqZeroPred46 (S.artinGaloisDef_1462 P) δ → S.CoreArithmeticNs3258 P δ

def ArtinGaloisNs1248 : Prop :=
  ∀ (S : MatrixLinearNs708) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.CoreArithmeticNs62 K),
    ∃ F : IntermediateField S.k S.E, FiniteDimensional S.k F ∧
      (∀ τ ∈ F.fixingSubgroup, ∀ p, p ∈ S.abelianHeightsDef_224 P ↔ S.arithmeticAction τ p ∈ S.abelianHeightsDef_224 P) ∧
      ∀ A A' : Set (S.G.CoreArithmeticNs62 S.E), S.IsMvpolyPolyEqZeroPred46 A P → (∀ p ∈ A, ∃ τ ∈ F.fixingSubgroup, S.arithmeticAction τ p ∈ A') →
        S.IsMvpolyPolyEqZeroPred46 A' P

def ArtinGaloisStruct92 : Prop :=
  ∀ (S : MatrixLinearNs708) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.CoreArithmeticNs62 K),
    S.CoreArithmeticNs18 P → ∀ S₀ G₀, S.PolynomialRingsNs1150 S₀ (S.artinGaloisDef_1462 P) → S.PolynomialRingsNs1150 G₀ ⊤ →
    ∀ (o : Fin (S.r + 1)) (e : Fin (S.r + 1) → S.E), S.ω.IsAbelianHeightsEqZeroPred8 o e → (0 : S.G.CoreArithmeticNs62 S.E).ConvexMeasureNs74 e →
    ∃ (n : ℕ) (f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E), n ≠ 0 ∧ (∀ l, eval e (f l) = e l) ∧
      ∀ p ∈ G₀, ∀ x, p.ConvexMeasureNs74 x → x o = 1 → eval x (f o) ≠ 0 → ∃ p' : S.G.CoreArithmeticNs62 S.E, p'.ConvexMeasureNs74 (fun l => eval x (f l)) ∧
        p' - n • p ∈ S₀ ∧ ∀ s ∈ S₀, ∀ y, (p + s).ConvexMeasureNs74 y → y o = 1 → eval y (f o) ≠ 0 → p'.ConvexMeasureNs74 fun l => eval y (f l)

def ArtinGaloisNs266 : Prop := MvpolyPolyStruct258 → ArtinGaloisNs700 → ConvexMeasureNs80 → MatrixLinearNs1926 → MatrixLinearNs1694 → ArtinGaloisStruct92

def ArtinGaloisNs2518 : Prop :=
  ∀ (S : MatrixLinearNs708) (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (n p : ℕ) (η : Fin n → S.G.CoreArithmeticNs62 L) (lam : Fin p → Fin S.ω.g → S.E),
    let w := fun (D : Derivation S.E L L) (i : Fin n × Fin p) => ∑ a, lam i.2 a • S.artinGaloisDef_1510 D (η i.1) a
    ∃ Y : Finset L, (∀ s : L ≃+* L, (∀ D, ∃ D', (fun i => s (w D i)) = w D') → ∀ y ∈ Y, s y = y) ∧
      ∀ μ : Fin n × Fin p → S.E,
        (∀ v : Fin n × Fin p → S.E, (∃ D, w D = fun i => algebraMap S.E L (v i)) → ∑ i, μ i * v i = 0) →
        ∃ (N : ℕ) (t y : Fin N → L),
          (∀ j, IsAlgebraic (IntermediateField.adjoin S.E (Y : Set L)) (t j) ∧
            IsAlgebraic (IntermediateField.adjoin S.E (Y : Set L)) (y j)) ∧
          ∀ D, ∑ i, μ i • w D i = ∑ j, t j * D (y j)

def IsSurjIffPred4 : Prop :=
  ∀ (S : MatrixLinearNs708) (I : Type) (𝒰 : Ultrafilter I), ∃ (L : Type) (_ : Field L) (_ : Algebra S.k L) (_ : Algebra S.E L)
    (_ : IsScalarTower S.k S.E L) (g : (I → S.E) →ₐ[S.E] L) (γ : (I → S.G.CoreArithmeticNs62 S.E) →+ S.G.CoreArithmeticNs62 L),
    Function.Surjective g ∧ (∀ a, g a = 0 ↔ ∀ᶠ i in (𝒰 : Filter I), a i = 0) ∧
    (∀ (t : I → S.G.CoreArithmeticNs62 S.E) (x : I → Fin (S.r + 1) → S.E), (∀ᶠ i in (𝒰 : Filter I), (t i).ConvexMeasureNs74 (x i)) →
      (γ t).ConvexMeasureNs74 fun l => g fun i => x i l) ∧
    (∀ t, ∀ᶠ i in (𝒰 : Filter I), t i ∈ S.abelianHeightsDef_224 (γ t)) ∧
    ∀ σ : S.E ≃ₐ[S.k] S.E, ∃ s : L ≃ₐ[S.k] L, (∀ a, s (g a) = g fun i => σ (a i)) ∧
      ∀ t, S.G.map S.homogeneous (s : L →ₐ[S.k] L) (γ t) = γ fun i => S.arithmeticAction σ (t i)

def SubmoduleMatrixStruct4 : Prop :=
  ∀ (E : Type) [Field E] [CharZero E] [IsAlgClosed E] (s : E ≃+* E), (∀ a, ∃ j : ℕ, j ≠ 0 ∧ (s ^ j) a = a) →
    ∀ (n : Type) [Fintype n] [DecidableEq n] (A : Matrix n n ℚ), IsUnit A → ∃ j : ℕ, j ≠ 0 ∧
      ∀ T : Submodule E (n → E), (∀ v ∈ T, ∃ u ∈ T, (fun i => s (v i)) = (A.map (algebraMap ℚ E)).mulVec u) →
        ∀ v ∈ T, ((A ^ j).map (algebraMap ℚ E)).mulVec v ∈ T

def IsPolyAbsExistsPred2 : Prop :=
  ∀ (S : MatrixLinearNs708) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.CoreArithmeticNs62 K),
    S.CoreArithmeticNs18 P → ∃ F : IntermediateField S.k S.E, FiniteDimensional S.k F ∧ ∀ σ ∈ F.fixingSubgroup,
      ∀ Φ : Polynomial ℤ, Φ ≠ 0 → ∀ A, S.IsMvpolyPolyEqZeroPred34 P A → (∀ t ∈ A, Polynomial.aeval (S.arithmeticAction σ) Φ t ∈ S.artinGaloisDef_1462 P) →
        ∃ (j : ℕ) (c : S.G.CoreArithmeticNs62 S.E), j ≠ 0 ∧ S.IsMvpolyPolyEqZeroPred34 P {t ∈ A | (S.arithmeticAction σ ^ j) t - t - c ∈ S.artinGaloisDef_1462 P}

def TensorLiouvilleNs90 : Prop :=
  ArtinGaloisNs1248 → MatrixLinearNs1926 → MatrixLinearNs1694 → ArtinGaloisNs2518 → IsSurjIffPred4 → SubmoduleMatrixStruct4 → IsPolyAbsExistsPred2

def IsArtinGaloisLePred112 (R : ℕ) : Prop :=
  ∀ (S : MatrixLinearNs708) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.CoreArithmeticNs62 K),
    S.CoreArithmeticNs18 P → ∀ S₀ ≤ S.artinGaloisDef_1462 P, MatrixLinearNs18 S₀ → ∀ F : IntermediateField S.k S.E, FiniteDimensional S.k F →
    ∀ (T : Finset S.E) (A : Set (S.G.CoreArithmeticNs62 S.E)), S.IsMvpolyPolyEqZeroPred34 P A →
      (∀ x ∈ A, (∀ τ ∈ F.fixingSubgroup, S.arithmeticAction τ (R • x) - R • x ∈ S₀) ∧
        ∀ O : ValuationSubring S.E, (∀ t ∈ T, t ∈ O) → S.Integral O (R • x)) → S.CoreArithmeticNs3258 P P

def ArtinGaloisNs1372 : Prop :=
  MvpolyPolyStruct258 → MvpolyPolyStruct138 → MatrixLinearNs418 → MvpolyPolyStruct102 → ArtinGaloisNs1248 → IsArtinGaloisLePred112 1

def MatrixLinearNs286 : Prop := IsArtinGaloisLePred112 1 → ∀ R, R ≠ 0 → IsArtinGaloisLePred112 R

end Corollaries.LogCotangent
