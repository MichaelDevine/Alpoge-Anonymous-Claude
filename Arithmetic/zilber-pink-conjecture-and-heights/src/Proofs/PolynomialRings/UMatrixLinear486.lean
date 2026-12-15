import Proofs.PolynomialRings.PureShimuraBoundsArtinGaloisNs818

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.U
open PureShimura PureShimura.PolynomialRingsNs280 Matrix MvPolynomial
open CoreArithmeticNs1418 (PolynomialRingsNs2300 PolynomialRingsNs232)
open ArtinGaloisNs298 (ArtinGaloisNs3186)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218)

section
variable {D E : PolynomialRingsNs280} {j : ℕ} (e : Fin j × Fin D.n ≃ Fin E.n) {κ : Type}
def matrixLinearDef_486 {R : Type} (p : Fin j → IsPolynomialRingsEqPred490 D.n R) : IsPolynomialRingsEqPred490 E.n R := fun k => p (e.symm k).1 (e.symm k).2
def PolynomialRingsNs922 : Prop := (∀ (R : Type) [CommRing R] x y, ad E.L R (matrixLinearDef_486 e x) *ᵥ matrixLinearDef_486 e y = matrixLinearDef_486 e fun i => ad D.L R (x i) *ᵥ y i) ∧
  (∀ p, matrixLinearDef_486 e p ∈ E.X ↔ ∀ i, p i ∈ D.X) ∧ E.y₀ = matrixLinearDef_486 e fun _ => D.y₀
def sumDef_8 (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) (z : IsPolynomialRingsEqPred490 E.n ℝ) (c : Fin j → κ) : ℂ := ∏ i, θ (fun a => z (e (i, a))) (c i)
variable (D) (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ)
abbrev LinearRecurrenceNs128 (W : Set (IsPolynomialRingsEqPred490 D.n ℝ)) : Prop := MatrixLinearNs2372.F.Subvariety D.X (polynomial_rings_iff_lem_218 θ) W
abbrev matrixLinearDef_510 (W : Set (IsPolynomialRingsEqPred490 D.n ℝ)) : ℕ := MatrixLinearNs2372.F.dim D.X (polynomial_rings_iff_lem_218 θ) W
abbrev polynomial_rings_prop_lem_664 (W : Set (IsPolynomialRingsEqPred490 D.n ℝ)) : ℤ := MatrixLinearNs2372.F.defect D.X (polynomial_rings_iff_lem_218 θ) D.PolynomialRingsNs272 W
def CoreArithmeticNs2354 (d : ℕ) (V : Set (IsPolynomialRingsEqPred490 D.n ℝ)) : Prop := ∃ Θ : MvPolynomial κ ℂ, PolynomialRingsNs232 Set.univ d Θ ∧
  (∃ y ∈ V, eval (θ y) Θ ≠ 0) ∧ ∀ W, LinearRecurrenceNs128 D θ W → W ⊆ V → polynomial_rings_prop_lem_664 D θ W < polynomial_rings_prop_lem_664 D θ V → ∀ y ∈ W, eval (θ y) Θ = 0
def IsMvpolyPolyExistsPred126 (f : ℕ → ℕ) : Prop := ∀ d V, LinearRecurrenceNs128 D θ V → ArtinGaloisNs3186 θ (matrixLinearDef_510 D θ V) d V → CoreArithmeticNs2354 D θ (f d) V
end
def ComplexAnalyticNs62 : Set ℂ := Set.range (Rat.cast : ℚ → ℂ)
def core_arithmetic_le_lem_90 (n d : ℕ) : ℕ := n * (d + 1) ^ (n + 1)
def IsSubmoduleLtPred2 (P : ∀ (D E : PolynomialRingsNs280) (j : ℕ) (_ : Fin j × Fin D.n ≃ Fin E.n) (_ : D.LinearRecurrenceNs6), Prop) : Prop :=
  ∀ D E j e C, PolynomialRingsNs922 e → P D E j e C

def ArtinGaloisNs444 : Prop := ∀ (D : PolynomialRingsNs280) j, ∃ (E : PolynomialRingsNs280) (e : Fin j × Fin D.n ≃ Fin E.n), PolynomialRingsNs922 e ∧ ∀ R, ArtinGaloisNs818 D R → j ≤ R → ArtinGaloisNs818 E (R * R)
def IsPolynomialRingsIffPred18 : Prop := IsSubmoduleLtPred2 fun D E _ e C => (∃ 𝒯, MatrixLinearNs2372.F.ArtinGaloisNs80 E.X (sumDef_8 e (C.θ 3)) 𝒯) ∧ MatrixLinearNs2372.F.IsMvpolyPolySubmoduleEqZeroPred (sumDef_8 e (C.θ 3)) MatrixLinearNs2372.F.AlgebraicNumbers E.X ∧
  (∀ W, MatrixLinearNs806.ConvexMeasureGenNs E 3 W ↔ MatrixLinearNs2372.F.Closed2 E.X (polynomial_rings_iff_lem_218 (sumDef_8 e (C.θ 3))) W) ∧
  ∀ p q, matrixLinearDef_486 e q ∈ abelian_heights_le_lem_94 (E.core_arithmetic_eq_of_matrix_lem_476 3) {matrixLinearDef_486 e p} ↔ ∀ i, q i ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) {p i}
def TensorLiouvilleNs96 : Prop := IsSubmoduleLtPred2 fun D E j e _ => ∀ U y₀ (p : Fin j → IsPolynomialRingsEqPred490 D.n ℝ), D.ArtinGaloisNs1668 U y₀ → (∀ i, p i ∈ D.submoduleAbsDef U y₀) →
  E.sd (matrixLinearDef_486 e p) ≤ D.n + ∑ i, Module.finrank ℂ ↥(D.slice U (p i) ⊓ D.slice (D.submoduleDef_14 (p i)) (p i))
def IsMatrixLinearLePred112 : Prop := IsSubmoduleLtPred2 fun D E j e C => ∀ V (p : Fin j → IsPolynomialRingsEqPred490 D.n ℝ) (k : ℕ), LinearRecurrenceNs128 D (C.θ 3) V → (∀ i, p i ∈ V) →
  (∀ U y, D.ArtinGaloisNs1668 U y → V ⊆ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) (D.submoduleAbsDef U y) → k ≤ D.finrankDef_12 U y) →
  (∀ q : Fin j → IsPolynomialRingsEqPred490 D.n ℝ, (∀ i, q i ∈ V) → matrixLinearDef_486 e q ∈ E.matrixLinearDef_428 (matrixLinearDef_486 e p)) → j * k ≤ E.sd (matrixLinearDef_486 e p)
def PolynomialRingsNs1888 : Prop := IsSubmoduleLtPred2 fun D E j e C => ∀ (W : Fin j → Set (IsPolynomialRingsEqPred490 D.n ℝ)) (K : Subfield ℂ), Countable K → IsAlgClosed K →
  (∀ i, LinearRecurrenceNs128 D (C.θ 3) (W i)) → ∃ p : Fin j → IsPolynomialRingsEqPred490 D.n ℝ, (∀ i, p i ∈ W i ∧ W i ⊆ MatrixLinearNs2372.F.core_arithmetic_eq_lem_236 D.X (C.θ 3) K (p i)) ∧
    (∀ q : Fin j → IsPolynomialRingsEqPred490 D.n ℝ, (∀ i, q i ∈ W i) → matrixLinearDef_486 e q ∈ MatrixLinearNs2372.F.core_arithmetic_eq_lem_236 E.X (sumDef_8 e (C.θ 3)) K (matrixLinearDef_486 e p)) ∧
    ∑ i, matrixLinearDef_510 D (C.θ 3) (W i) ≤ matrixLinearDef_510 E (sumDef_8 e (C.θ 3)) (MatrixLinearNs2372.F.core_arithmetic_eq_lem_236 E.X (sumDef_8 e (C.θ 3)) K (matrixLinearDef_486 e p))
def MatrixLinearNs1244 : Prop := ∀ (κ : Type) [Fintype κ] v d j R, ContainsSpecialLinear R → Fintype.card κ ≤ R → d ≤ R → j ≤ R →
  ∀ c : Fin (core_arithmetic_le_lem_90 (Fintype.card κ) d + j * v + 2) → Fin j → κ, ∃ P : MvPolynomial _ ℂ, P ≠ 0 ∧ PolynomialRingsNs232 ComplexAnalyticNs62 (A 1 R) P ∧
    ∀ (B : Type) (X : Set B) (θ : B → κ → ℂ) 𝒯 V, MatrixLinearNs2372.F.ArtinGaloisNs80 X θ 𝒯 → MatrixLinearNs2372.F.Subvariety X (polynomial_rings_iff_lem_218 θ) V → MatrixLinearNs2372.F.dim X (polynomial_rings_iff_lem_218 θ) V = v →
      ArtinGaloisNs3186 θ v d V → ∀ p : Fin j → B, (∀ i, p i ∈ V) → eval (fun l => ∏ i, θ (p i) (c l i)) P = 0
def PolynomialRingsNs954 : Prop := IsSubmoduleLtPred2 fun D E j e C => ∀ μ R V Z, ContainsSpecialLinear R → C.r 3 ^ j ≤ R → μ + D.n < j → LinearRecurrenceNs128 D (C.θ 3) V →
  MatrixLinearNs2372.F.Closed2 E.X (polynomial_rings_iff_lem_218 (sumDef_8 e (C.θ 3))) Z → (∀ q : Fin j → IsPolynomialRingsEqPred490 D.n ℝ, (∀ i, q i ∈ V) → matrixLinearDef_486 e q ∈ Z) →
  (∀ W ⊆ Z, LinearRecurrenceNs128 E (sumDef_8 e (C.θ 3)) W → matrixLinearDef_510 E (sumDef_8 e (C.θ 3)) W ≤ μ + j * matrixLinearDef_510 D (C.θ 3) V) →
  IsMvpolyPolyNcardExistsPred8 E (sumDef_8 e (C.θ 3)) Set.univ R Z → CoreArithmeticNs2354 D (C.θ 3) (A 1 R) V
def ArtinGaloisNs3128 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) b f, ContainsSpecialLinear b → C.r 3 ≤ b → ArtinGaloisNs3186 (C.θ 3) (matrixLinearDef_510 D (C.θ 3) D.X) b D.X → Monotone f →
  (∀ x, A 1 x ≤ f x) → IsMvpolyPolyExistsPred126 D (C.θ 3) f → ∀ δ V, PolynomialRingsNs2300 D.X (C.θ 3) Set.univ δ V →
    IsMvpolyPolyNcardExistsPred8 D (C.θ 3) Set.univ (f^[3 * b + 9] (δ + b) : ℕ) V
def IsMatrixLinearLtPred70 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) b (c : ℕ → ℕ), ContainsSpecialLinear b → D.n ≤ b → C.r 3 ≤ b → (∃ k ≤ b, MatrixLinearNs826.ComplexAnalyticNs18 3 k (C.θ 3)) → Monotone c →
  (∀ δ V, PolynomialRingsNs2300 D.X (C.θ 3) Set.univ δ V → IsMvpolyPolyNcardExistsPred8 D (C.θ 3) Set.univ (c δ) V) → ∀ J ∈ matrix_linear_nonempty_lem_12 D.L, D.y₀ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D.L J →
  ∀ Γ, WittSubspaceNs16 D.L J Γ b → OptimalBound D.L J Γ fun δ => A 1 (c (A 1 (δ + b)) + b)
def IsPolynomialRingsExistsPred284 : Prop := ZilberPink → ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6), ∃ f, Monotone f ∧ (∀ x, A 1 x ≤ f x) ∧ IsMvpolyPolyExistsPred126 D (C.θ 3) f
def IsPolynomialRingsEqPred1220 : Prop := ArtinGaloisNs444 → IsPolynomialRingsIffPred18 → MatrixLinearNs1244 → PolynomialRingsNs954 → IsPolynomialRingsExistsPred284
def ArtinGaloisStruct82 : Prop := IsPolynomialRingsExistsPred284 → ArtinGaloisNs3128 → IsMatrixLinearLtPred70 → ZilberPink → IsArtinGaloisExistsPred176
def IsPolynomialRingsEqPred1066 : Prop := ∀ F S, ConvexMeasureSitesNs2 F S → ∀ D R, ArtinGaloisNs818 D R → IsMvpolyPolyExistsPred126 D ((S.C D).θ 3) fun d => IsCombinatoricsGraphLePred60 F (d + R)
def IsPolynomialRingsEqPred1488 : Prop := ArtinGaloisNs444 → IsPolynomialRingsIffPred18 → MatrixLinearNs1244 → PolynomialRingsNs954 → IsArtinGaloisEqPred1432 → IsAbsExistsPred94 → IsPolynomialRingsEqPred1066
def IsMatrixLinearEqPred862 : Prop := IsPolynomialRingsEqPred1066 → ArtinGaloisNs3128 → IsMatrixLinearLtPred70 → ∀ F S, ConvexMeasureSitesNs2 F S → EffectiveBound

end PureShimuraBounds.U
