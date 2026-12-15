import Proofs.MatrixLinear.BinaryPolynomialMatrixLinearStruct116
import Proofs.MatrixLinear.EAlgClosureLoc10
import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinearNs1490

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomial
open Matrix Complex
open Lie (matrix_linear_le_of_matrix_lem_2)
open E (AlgClosureLoc10 CoreArithmeticNs92 MatrixLinearNs2246)

structure CoreArithmeticNs226 (l : ℕ) [Fact l.Prime] where
  j : ℚ_[l] →+* ℂ
  O : ValuationSubring ℂ
  int : ∀ a, j a ∈ O ↔ ‖a‖ ≤ 1
  alg : ∀ z : ℂ, IsAlgebraic j.fieldRange z
def MatrixLinearNs2860 {l : ℕ} [Fact l.Prime] {ι : Type} (u : ℕ → Matrix ι ι ℤ) (g : Matrix ι ι ℚ_[l]) : Prop :=
  ∀ k a b, ‖g a b - u (l ^ k) a b‖ ≤ ((l : ℝ) ^ k)⁻¹
def ArtinGaloisNs1938 (r : ℕ) (a : ℂ) : Prop := ∀ (q : ℕ) (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ), q.Prime → ¬ q ∣ r →
  O.valuation (q : ℂ) < 1 → (∀ b ∈ O, IsAlgebraic ℚ b → O.valuation (σ b - b) < 1) → σ a = a
section
variable {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) (k : AlgClosureLoc10) (y : IsPolynomialRingsEqPred490 D.n ℝ) {l : ℕ} [Fact l.Prime] (P : CoreArithmeticNs226 l)
def submoduleDef_176 : MatrixLinearNs1520 D.n := D.submoduleDef_14 y ⊓ D.cen (D.submoduleDef_14 y)
def tensorLiouvilleDef_12 : CoreArithmeticNs3798 D.n ℂ := Submodule.span ℂ {z | ∃ u g x, CoreArithmeticNs92 C k y u ∧ MatrixLinearNs2860 u g ∧ MatrixLinearNs1324 g (ad D.L ℚ_[l] x) ∧ z = P.j ∘ x}
def matrixLinearDef_1370 : CoreArithmeticNs3798 D.n ℂ := core_arithmetic_le_lem (D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y)) ⊓ (tensorLiouvilleDef_12 C k y P ⊔ core_arithmetic_le_lem (submoduleDef_176 y))
variable (U : MatrixLinearNs1520 D.n)
def PolynomialRingsNs272 {m : ℕ} (σ : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] CoreArithmeticNs1920 m ℂ) : Prop := ∀ x ∈ core_arithmetic_le_lem U, (∀ x' ∈ core_arithmetic_le_lem U, σ (matrix_linear_le_of_matrix_lem_2 D.L ℂ x x') = σ x * σ x' - σ x' * σ x) ∧
  (D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ x = x ∨ D.pm y *ᵥ x = x → ∀ τ : ℂ ≃+* ℂ, σ (τ ∘ x) ^ 2 = 0)
def CoreArithmeticNs518 (𝔢 : MatrixLinearNs1520 D.n) : Prop := MatrixLinearNs2246 D 𝔢 y ∧ D.CoreArithmeticNs236 U y ∧ 𝔢 ⊔ U = D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y) ∧ 𝔢 ≤ D.cen U ∧
  ∃ (m : ℕ) (σ : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] CoreArithmeticNs1920 m ℂ), PolynomialRingsNs272 y U σ ∧ Set.InjOn σ (core_arithmetic_le_lem U)
variable {g : ℕ} (ρ : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] MatrixLinearNs2372.AbelianHeightsNs14 g ℚ)
def ext (R : Type) [Field R] [CharZero R] (x : IsPolynomialRingsEqPred490 D.n R) : MatrixLinearNs2372.AbelianHeightsNs14 g R := ∑ i, x i • (ρ (Pi.single i 1)).map Rat.cast
structure CoreArithmeticNs1252 (τ : MatrixLinearNs2372.ArtinGaloisNs1088 g) (i : MatrixLinearNs2372.AbelianHeightsNs14 g ℚ) : Prop where
  re : Real D U ρ y τ
  im : i * i = -1 ∧ MatrixLinearNs2372.PolynomialRingsNs660 i ∧ ∀ x ∈ U, i * ρ x = ρ x * i
  un : ∀ m (σ : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] CoreArithmeticNs1920 m ℂ), PolynomialRingsNs272 y U σ → ∀ ε : ℤˣ, ∀ p : FreeAlgebra ℂ U, (1 + (ε • I) • i.map Rat.cast) *
    FreeAlgebra.lift ℂ (fun x : U => (ρ x).map (Rat.cast : ℚ → ℂ)) p = 0 → FreeAlgebra.lift ℂ (fun x : U => σ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x))) p = 0
  artinGaloisDef_132 : ∀ a ∈ matrixLinearDef_666 U, y - a ∈ matrixLinearDef_666 (D.cen U) → MatrixLinearNs2372.artinGaloisDef_132 τ ∈ Algebra.adjoin ℝ {ext ρ ℝ a, MatrixLinearNs2372.toR i}
def IsMvpolyPolyPropPred34 (r : ℕ) : Prop := 0 < r ∧ ∀ A ∈ Algebra.adjoin ℚ (ρ '' U), (∀ x ∈ U, A * ρ x = ρ x * A) →
  ∀ a ∈ spectrum ℂ (A.map (Rat.cast : ℚ → ℂ)), ArtinGaloisNs1938 r a
def WittSubspaceMainNs (u : ℕ → CoreArithmeticNs1920 D.n ℤ) (v : ℕ → MatrixLinearNs2372.AbelianHeightsNs14 g ℤ) : Prop := ∃ d : ℕ, 0 < d ∧ ∀ N : ℕ, 0 < N → ∀ a b (A B : MatrixLinearNs2372.AbelianHeightsNs14 g ℤ),
  submoduleDef_248 a ∈ U → submoduleDef_248 b ∈ U → (∀ i, ((d * N : ℕ) : ℤ) ∣ (u (d * N) *ᵥ a - b) i) → MatrixLinearNs2372.combinatoricsGraphDef_32 A = (d : ℚ) • ρ (submoduleDef_248 a) →
    MatrixLinearNs2372.combinatoricsGraphDef_32 B = (d : ℚ) • ρ (submoduleDef_248 b) → MatrixLinearNs2372.TensorLiouvilleNs68 N (v N * A) (B * v N)
end
variable (S : WittSubspaceNs1120)
def IsMatrixLinearPropPred30 (Q : ∀ (D : PolynomialRingsNs280) (_ : IsPolynomialRingsEqPred490 D.n ℝ) (_ : AlgClosureLoc10) (l : ℕ) [Fact l.Prime], CoreArithmeticNs226 l → Prop) : Prop :=
  ∀ (D : PolynomialRingsNs280) y k (l : ℕ) [Fact l.Prime] (P : CoreArithmeticNs226 l), (S.C D).ArtinGaloisNs846 k y → Q D y k l P
def ArtinGaloisNs1088 (Q : ∀ D : PolynomialRingsNs280, IsPolynomialRingsEqPred490 D.n ℝ → AlgClosureLoc10 → ℝ → Prop) : Prop := ∀ D U₀, Top.ArtinGaloisNs1640 D U₀ → ∃ c : ℕ, ∀ y ∈ matrixLinearDef_666 U₀, ∀ k η,
  (S.C D).ArtinGaloisNs846 k y → (S.C D).PolynomialRingsNs56 k y η → Q D y k ((Module.finrank ℚ k + η + 2) ^ c)
def ComplexAnalyticNs174 {D : PolynomialRingsNs280} (y : IsPolynomialRingsEqPred490 D.n ℝ) (V : CoreArithmeticNs3798 D.n ℂ) : Prop := V ≤ core_arithmetic_le_lem (D.submoduleDef_14 y) ∧ ∀ (s : ℕ) (m : Fin s → ℤ) (w : Fin s → IsPolynomialRingsEqPred490 D.n ℂ)
  (ω : Fin s → IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] ℂ), (∀ i, w i ≠ 0 ∧ ∀ z ∈ core_arithmetic_le_lem (submoduleDef_176 y), matrix_linear_le_of_matrix_lem_2 D.L ℂ z (w i) = ω i z • w i) →
    (∀ z ∈ core_arithmetic_le_lem (submoduleDef_176 y) ⊓ (V ⊔ core_arithmetic_le_lem (D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y))), ∑ i, m i * ω i z = 0) → ∀ z ∈ core_arithmetic_le_lem (submoduleDef_176 y), ∑ i, m i * ω i z = 0

def IsMatrixLinearEqPred140 : Prop := IsMatrixLinearPropPred30 S fun D y k _ _ P => Top.IsMvpolyPolyMvpolyExistsPred18 D → D.CombinatoricsGraphNs366 y → ComplexAnalyticNs174 y (tensorLiouvilleDef_12 (S.C D) k y P)

def IsValIffPred16 : Prop := ∀ (l : ℕ) [Fact l.Prime], Nonempty (CoreArithmeticNs226 l) ∧ ∀ (P : CoreArithmeticNs226 l) (τ : ℂ ≃+* ℂ), ∃ v : PolynomialRingsNs1684.ArtinGaloisNs2550 l,
  ∀ a, v.ν (τ (P.j a)) = ‖a‖
def IsCompactCardNormExistsPred : Prop := ∀ D : PolynomialRingsNs280, ∃ c : ℕ, ∀ y ∈ D.X, (∃ 𝔢 U, CoreArithmeticNs518 y U 𝔢) ∧ D.submoduleDef_14 y = submoduleDef_176 y ⊔ D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y) ∧
  core_arithmetic_le_lem (submoduleDef_176 y) ≤ Submodule.span ℂ {z ∈ core_arithmetic_le_lem (submoduleDef_176 y) | MatrixLinearNs2588 c (ad D.L ℂ z)} ∧ ∀ 𝔢 U, CoreArithmeticNs518 y U 𝔢 → LinearRecurrenceNs62 D.L (core_arithmetic_le_lem 𝔢) ∧ LinearRecurrenceNs62 D.L (core_arithmetic_le_lem U) ∧
    ∀ N N' N'', D.SchemesCurvesNs30 (submoduleDef_176 y) N → D.SchemesCurvesNs30 𝔢 N' → D.SchemesCurvesNs30 U N'' → D.CoreArithmeticNs2664 y (N * N' * N'')
def MatrixLinearNs986 : Prop := ∀ D : PolynomialRingsNs280, ∃ c : ℕ, ∀ y U 𝔢, CoreArithmeticNs518 (D := D) y U 𝔢 → ∃ g ≤ c, ∃ ρ, ∃ (τ : MatrixLinearNs2372.ArtinGaloisNs1088 g), ∃ i r, CoreArithmeticNs1252 y U ρ τ i ∧ IsMvpolyPolyPropPred34 U ρ r
def Over {g : ℕ} (k : AlgClosureLoc10) (τ : MatrixLinearNs2372.ArtinGaloisNs1088 g) : Prop := FiniteDimensional ℚ k ∧ ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) →
  ∃ v, MatrixLinearNs2372.SchemesCurvesNs244 σ τ τ v
def IsSubmoduleAbsProdEventuallyPred : Prop := ∀ g, ∃ c : ℕ, ∀ (k : AlgClosureLoc10) (τ : MatrixLinearNs2372.ArtinGaloisNs1088 g) (𝔩 : MatrixLinearNs2372.Lie g), Over k τ → MatrixLinearNs2372.CoreArithmeticNs236 𝔩 τ → 𝔩 ≤ MatrixLinearNs2372.submoduleDef_14 τ →
  ∃ b : ℕ, b ≤ (Module.finrank ℚ k + 2) ^ c ∧ MatrixLinearNs2372.SchemesCurvesNs30 (𝔩 : Set (MatrixLinearNs2372.AbelianHeightsNs14 g ℚ)) b ∧ ∀ A, MatrixLinearNs2372.combinatoricsGraphDef_32 A ∈ 𝔩 → ∀ N, 0 < N →
    ∃ B ∈ AddSubgroup.closure {w | ∃ σ v, (∀ a ∈ k, σ a = a) ∧ MatrixLinearNs2372.SchemesCurvesNs244 σ τ τ v ∧ MatrixLinearNs2372.TensorLiouvilleNs68 3 (v 3) 1 ∧ w = v N},
      MatrixLinearNs2372.TensorLiouvilleNs68 N (b • A) B
def IsFinrankCardExistsPred12 : Prop := ∀ (D : PolynomialRingsNs280) g, ∃ c : ℕ, ∀ y k U N ρ (τ : MatrixLinearNs2372.ArtinGaloisNs1088 g) i r, (S.C D).ArtinGaloisNs846 k y → CoreArithmeticNs1252 y U ρ τ i → IsMvpolyPolyPropPred34 U ρ r → D.SchemesCurvesNs30 U N →
  ∃ g' ≤ c, ∃ ρ', ∃ (τ' : MatrixLinearNs2372.ArtinGaloisNs1088 g'), ∃ i', ∃ k' : AlgClosureLoc10, CoreArithmeticNs1252 y U ρ' τ' i' ∧ k ≤ k' ∧ FiniteDimensional ℚ k' ∧
    Module.finrank ℚ k' ≤ Module.finrank ℚ k * c ^ N.primeFactors.card * (r + 2) ^ c ∧
    (∀ a, submoduleDef_248 a ∈ U → ∃ A, MatrixLinearNs2372.combinatoricsGraphDef_32 A = (c.factorial : ℚ) • ρ' (submoduleDef_248 a)) ∧ ∀ σ u, (∀ a ∈ k', σ a = a) →
      (S.C D).SchemesCurvesNs244 σ y y u → ∃ v, MatrixLinearNs2372.SchemesCurvesNs244 σ τ' τ' v ∧ MatrixLinearNs2372.TensorLiouvilleNs68 3 (v 3) 1 ∧ WittSubspaceMainNs U ρ' u v
def IsMatrixLinearLePred12 : Prop := IsMatrixLinearPropPred30 S fun D y k _ _ P => ComplexAnalyticNs174 y (tensorLiouvilleDef_12 (S.C D) k y P) ∧ Lie.Sub D.L (tensorLiouvilleDef_12 (S.C D) k y P) ∧
  ∀ k', k ≤ k' → FiniteDimensional ℚ k' → tensorLiouvilleDef_12 (S.C D) k' y P = tensorLiouvilleDef_12 (S.C D) k y P
def PolynomialRingsNs1888 : Prop := IsMatrixLinearPropPred30 S fun D y k _ _ P => ∀ U 𝔢, CoreArithmeticNs518 y U 𝔢 → let 𝔰 := matrixLinearDef_1370 (S.C D) k y P
  LinearRecurrenceNs62 D.L 𝔰 ∧ 𝔰 ≤ tensorLiouvilleDef_12 (S.C D) k y P ∧ (∀ a, ConvexMeasureCellNs6 D.L a (core_arithmetic_le_lem (submoduleDef_176 y) ⊔ core_arithmetic_le_lem 𝔢 ⊔ 𝔰) → ConvexMeasureCellNs6 D.L a (core_arithmetic_le_lem U)) ∧
    ∀ m (σ : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] CoreArithmeticNs1920 m ℂ), PolynomialRingsNs272 y U σ → ∀ x ∈ core_arithmetic_le_lem U, σ x ∈ Algebra.adjoin ℂ (σ '' ↑(core_arithmetic_le_lem U ⊓ (𝔰 ⊔ core_arithmetic_le_lem 𝔢)))
def IsFinrankNcardAbsLePred8 : Prop := ArtinGaloisNs1088 S fun D y k X => ∀ p₀, ∃ (p b : ℕ) (s : Set ℂ), p.Prime ∧ p ≠ p₀ ∧ 0 < b ∧ (p * b : ℝ) ≤ X ∧
  (∀ a ∈ s, IsAlgebraic ℚ a ∧ ArtinGaloisNs1938 b a) ∧ ∀ (l : ℕ) [Fact l.Prime] (P : CoreArithmeticNs226 l), l ≠ p → ∃ e,
    WittSubspaceNs24 D.L P.O b (core_arithmetic_le_lem (submoduleDef_176 y)) (matrixLinearDef_1370 (S.C D) k y P) e ∧ ∀ χ i j, e χ i j ∈ Subfield.closure (Set.range P.j ∪ s)
def IsPolyDiscrFinrankExistsPred2 : Prop := ArtinGaloisNs1088 S fun _ y _ X => ∀ U 𝔢 g ρ (τ : MatrixLinearNs2372.ArtinGaloisNs1088 g), CoreArithmeticNs518 y U 𝔢 → Real _ U ρ y τ → ∃ r : ℕ, IsMvpolyPolyPropPred34 U ρ r ∧ (r : ℝ) ≤ X
def IsFinrankNcardValLePred : Prop := ArtinGaloisNs1088 S fun D y _ X => ∃ N, D.SchemesCurvesNs30 (submoduleDef_176 y) N ∧ (N : ℝ) ≤ X
def IsMatrixLinearExistsPred560 : Prop := ArtinGaloisNs1088 S fun D y _ X => ∀ U 𝔢, CoreArithmeticNs518 y U 𝔢 → ∃ N, D.SchemesCurvesNs30 U N ∧ (N : ℝ) ≤ X

def IsMatrixLinearEqPred1776 : Prop := IsSubmoduleEqPred → IsDiffCardNormEqZeroPred → IsZetaLseriesExistsPred → MatrixLinearNs806.IsMatrixLinearEqPred1416 → IsFinrankCardExistsPred12 S
def IsMatrixLinearEqPred54 : Prop := IsPolynomialRingsEqPred1598 → IsFinrankExistsPred106 → IsZetaLseriesExistsPred2 → IsMatrixLinearEqPred1402 → MatrixLinearNs806.IsMatrixLinearEqPred1416 → Top.IsArtinGaloisExistsPred26 → IsMatrixLinearEqPred140 S → IsMatrixLinearLePred12 S
def IsMatrixLinearEqPred454 : Prop := IsSubmoduleEqPred → IsSubmoduleDerivAbsExistsPred2 → FinrankStruct108 → IsPolynomialRingsEqPred1598 → IsValIffPred16 → IsCompactCardNormExistsPred → MatrixLinearNs986 → IsSubmoduleAbsProdEventuallyPred → IsZetaLseriesExistsPred → MatrixLinearNs806.IsMatrixLinearExistsPred538 → CoreArithmeticNs1450.IsMvpolyPolySubmoduleExistsPred24 S → E.IsFinrankSubmoduleAbsLePred S → IsFinrankCardExistsPred12 S →
  IsMatrixLinearLePred12 S → PolynomialRingsNs1888 S
def IsMatrixLinearEqPred1774 : Prop := IsPolynomialRingsEqPred1598 → E.PolynomialRingsMapsNs → E.IsMatrixPrimeExistsPred6 → CoreArithmeticNs1450.IsPrimeExistsPred156 → E.IsDiscrPrimeValExistsPred S → E.IsDiscrFinrankLogExistsPred14 S → E.IsAbelianHeightsLtPred4 S → E.IsFinrankNcardValLePred S → IsCompactCardNormExistsPred → IsMatrixLinearLePred12 S → PolynomialRingsNs1888 S → IsFinrankNcardAbsLePred8 S
def IsMatrixLinearEqPred438 : Prop := IsSubmoduleEqPred → IsValIffPred16 → PolynomialRingsNs1888 S → IsFinrankNcardAbsLePred8 S → IsPolyDiscrFinrankExistsPred2 S
def IsLinearRecurrenceEqPred48 : Prop := IsValIffPred16 → IsCompactCardNormExistsPred → IsFinrankNcardAbsLePred8 S → IsFinrankNcardValLePred S
def IsMatrixLinearEqPred1860 : Prop := IsValIffPred16 → IsCompactCardNormExistsPred → MatrixLinearNs986 → IsSubmoduleAbsProdEventuallyPred → IsCompactNormExistsPred → MatrixLinearNs806.IsMatrixLinearEqPred1416 → E.artinGaloisDef_1054 S → IsFinrankCardExistsPred12 S → PolynomialRingsNs1888 S → IsFinrankNcardAbsLePred8 S → IsPolyDiscrFinrankExistsPred2 S → IsMatrixLinearExistsPred560 S
def IsArtinGaloisEqPred1950 : Prop := IsCompactCardNormExistsPred → E.artinGaloisDef_1054 S → IsFinrankNcardValLePred S → IsMatrixLinearExistsPred560 S → Top.IsArtinGaloisEqPred986 S

end PureShimura.BinaryPolynomial
