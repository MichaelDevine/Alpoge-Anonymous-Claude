import Proofs.MatrixLinear.PureShimuraMatrixMatrixSum
import Proofs.ArtinGalois.MatrixLinearNs2372Closed2

set_option autoImplicit false
noncomputable section
namespace PureShimura
open Matrix Complex MvPolynomial
open MatrixLinearNs2372 (ConvexMeasureNs1122 ConvexMeasureNs412 IsMvpolyPolyMatrixExistsPred142 artinGaloisDef_934 ex)

abbrev IsPolynomialRingsEqPred490 (n : ℕ) (R : Type) := Fin n → R
abbrev CoreArithmeticNs1920 (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
abbrev MatrixLinearNs1520 (n : ℕ) := Submodule ℚ (IsPolynomialRingsEqPred490 n ℚ)
abbrev matrixLinearDef_768 (n : ℕ) := GL (Fin n) ℤ
structure PolynomialRingsNs280 where
  n : ℕ
  L : MatrixMatrixSumStruct n
  y₀ : IsPolynomialRingsEqPred490 n ℝ
  mem : y₀ ∈ matrix_linear_nonempty_lem_12 L
section
variable {n n' : ℕ}
def matrix_linear_prop_of_prime_lem_26 (x : IsPolynomialRingsEqPred490 n ℚ) : IsPolynomialRingsEqPred490 n ℝ := fun i => x i
def submoduleDef_248 (x : IsPolynomialRingsEqPred490 n ℤ) : IsPolynomialRingsEqPred490 n ℚ := fun i => x i
def mvpoly_poly_eq_lem_10 (y : IsPolynomialRingsEqPred490 n ℝ) : IsPolynomialRingsEqPred490 n ℂ := fun i => y i
def matrixLinearDef_666 (U : MatrixLinearNs1520 n) : Submodule ℝ (IsPolynomialRingsEqPred490 n ℝ) := Submodule.span ℝ (matrix_linear_prop_of_prime_lem_26 '' (U : Set (IsPolynomialRingsEqPred490 n ℚ)))
def MatrixLinearNs774 (N : ℕ) (A B : Matrix (Fin n') (Fin n) ℤ) : Prop := ∀ i j, (N : ℤ) ∣ (A - B) i j
def abelian_heights_le_lem_94 (Γ : Subgroup (matrixLinearDef_768 n)) (S : Set (IsPolynomialRingsEqPred490 n ℝ)) : Set (IsPolynomialRingsEqPred490 n ℝ) := {y | ∃ γ ∈ Γ, ∃ y' ∈ S, y = arithmeticAction γ y'}
def CoreArithmeticNs2200 (u₁ : ℕ → CoreArithmeticNs1920 n ℤ) (tensorLiouvilleDef_56 : ℕ → CoreArithmeticNs1920 n' ℤ) (α β : Matrix (Fin n') (Fin n) ℚ) : Prop :=
  ∃ (d : ℕ) (A B : Matrix (Fin n') (Fin n) ℤ), 0 < d ∧ A.map (Int.cast : ℤ → ℚ) = (d : ℚ) • α ∧
    B.map (Int.cast : ℤ → ℚ) = (d : ℚ) • β ∧ ∀ N, 0 < N → MatrixLinearNs774 N (tensorLiouvilleDef_56 N * A) (B * u₁ N)
def CombinatoricsGraphNs26 (u : ℕ → CoreArithmeticNs1920 n ℤ) (U U' : MatrixLinearNs1520 n) : Prop :=
  ∀ N : ℕ, 0 < N → ∀ a, submoduleDef_248 a ∈ U → ∃ b, submoduleDef_248 b ∈ U' ∧ ∀ i, (N : ℤ) ∣ (u N *ᵥ a - b) i
end

namespace PolynomialRingsNs280
variable (D : PolynomialRingsNs280)
abbrev X : Set (IsPolynomialRingsEqPred490 D.n ℝ) := matrix_linear_prop_of_mvpoly_poly_lem_2 D.L D.y₀
def Sub (U : MatrixLinearNs1520 D.n) : Prop := ∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' ∈ U
def ArtinGaloisNs1668 (U : MatrixLinearNs1520 D.n) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := y ∈ D.X ∧ D.Sub U ∧ ∀ x ∈ U, ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 x ∈ matrixLinearDef_666 U
def ConvexMeasureNs1540 (U : MatrixLinearNs1520 D.n) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := y ∈ D.X ∧ D.Sub U ∧ y ∈ matrixLinearDef_666 U
def submoduleAbsDef (U : MatrixLinearNs1520 D.n) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Set (IsPolynomialRingsEqPred490 D.n ℝ) := {y' ∈ D.X | y' - y ∈ matrixLinearDef_666 U}
def pp (y : IsPolynomialRingsEqPred490 D.n ℝ) : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ) := LinearMap.range (ad D.L ℝ y).mulVecLin
def finrankDef_12 (U : MatrixLinearNs1520 D.n) (y : IsPolynomialRingsEqPred490 D.n ℝ) : ℕ := Module.finrank ℝ ↥(matrixLinearDef_666 U ⊓ D.pp y) / 2
def CoreArithmeticNs236 (U : MatrixLinearNs1520 D.n) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := D.ArtinGaloisNs1668 U y ∧ ∀ U', D.Sub U' → matrixLinearDef_666 U ⊓ D.pp y ≤ matrixLinearDef_666 U' → U ≤ U'
def submoduleDef_14 (y : IsPolynomialRingsEqPred490 D.n ℝ) : MatrixLinearNs1520 D.n := sInf {U | D.Sub U ∧ y ∈ matrixLinearDef_666 U}
def sd (y : IsPolynomialRingsEqPred490 D.n ℝ) : ℕ := D.finrankDef_12 (D.submoduleDef_14 y) y
def SchemesCurvesNs30 (U : MatrixLinearNs1520 D.n) (N : ℕ) : Prop := 0 < N ∧ ∀ a, ∃ b, submoduleDef_248 b ∈ U ∧
  ∀ x ∈ U, ((N : ℚ) • submoduleDef_248 a - submoduleDef_248 b) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ x = 0
def core_arithmetic_eq_of_matrix_lem_476 (M : ℕ) : Subgroup (matrixLinearDef_768 D.n) := Subgroup.closure {γ | IsMatrixLinearEqPred634 D.L D.y₀ γ ∧ MatrixLinearNs774 M γ.1 1}
def exp_norm_exists_lem_6 (y : IsPolynomialRingsEqPred490 D.n ℝ) : CoreArithmeticNs1920 D.n ℝ := -(matrix_linear_mem_lem_2370 D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2))
def artinGaloisDef_152 (y : IsPolynomialRingsEqPred490 D.n ℝ) : CoreArithmeticNs1920 D.n ℂ := ad D.L ℂ (mvpoly_poly_eq_lem_10 y)
def pm (y : IsPolynomialRingsEqPred490 D.n ℝ) : CoreArithmeticNs1920 D.n ℂ := (2 : ℂ)⁻¹ • (I • D.artinGaloisDef_152 y - D.artinGaloisDef_152 y ^ 2)
def mvpoly_poly_coeff_ne_zero_lem (y : IsPolynomialRingsEqPred490 D.n ℝ) : CoreArithmeticNs1920 D.n ℂ := -((2 : ℂ)⁻¹ • (I • D.artinGaloisDef_152 y + D.artinGaloisDef_152 y ^ 2))
def co (y₁ y : IsPolynomialRingsEqPred490 D.n ℝ) : IsPolynomialRingsEqPred490 D.n ℂ :=
  I • ((D.pm y * D.pm y₁ + (1 - D.pm y) * (1 - D.pm y₁))⁻¹ *ᵥ (D.pm y *ᵥ mvpoly_poly_eq_lem_10 y₁))
def e2 (Z : IsPolynomialRingsEqPred490 D.n ℂ) : CoreArithmeticNs1920 D.n ℂ := 1 + ad D.L ℂ Z + (2 : ℂ)⁻¹ • ad D.L ℂ Z ^ 2
def SchemesCurvesNs116 (Z : IsPolynomialRingsEqPred490 D.n ℂ) (x y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop :=
  y ∈ D.X ∧ D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ (mvpoly_poly_eq_lem_10 y - D.e2 Z *ᵥ mvpoly_poly_eq_lem_10 x) = mvpoly_poly_eq_lem_10 y - D.e2 Z *ᵥ mvpoly_poly_eq_lem_10 x
def ComplexAnalyticNs154 (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) : Prop :=
  ∃ φ : IsPolynomialRingsEqPred490 D.n ℂ → ℂ, DifferentiableOn ℂ φ (D.co D.y₀ '' D.X) ∧ ∀ y ∈ D.X, f y = φ (D.co D.y₀ y)
def ArtinGaloisNs2220 (y : ℂ → IsPolynomialRingsEqPred490 D.n ℝ) : Prop := MatrixLinearNs2372.ComplexAnalyticNs154 (fun t => D.co D.y₀ (y t)) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ D.X) ∧
  ∃ t ∈ Metric.ball (0 : ℂ) 1, y t ≠ y 0
def WittSubspacePointsNs4 (v : CoreArithmeticNs1920 D.n ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := D.pm y * v * (1 - D.pm y) = 0 ∧ (1 - D.mvpoly_poly_coeff_ne_zero_lem y) * v * D.mvpoly_poly_coeff_ne_zero_lem y = 0
def IsNormAbsExistsPred8 : Set (IsPolynomialRingsEqPred490 D.n ℝ → ℂ) := {f | D.ComplexAnalyticNs154 f ∧ ∃ (C : ℝ) (k : ℕ), ∀ y ∈ D.X, ‖f y‖ ≤ C * (1 + ‖y‖) ^ k}
def detDef_26 (g : CoreArithmeticNs1920 D.n ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : ℂ := (D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * g * D.e2 (D.co D.y₀ y) * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ + (1 - D.mvpoly_poly_coeff_ne_zero_lem D.y₀)).det
def ArtinGaloisNs1316 (M k : ℕ) (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) : Prop := f ∈ D.IsNormAbsExistsPred8 ∧
  ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∀ y ∈ D.X, f (arithmeticAction γ y) = D.detDef_26 (γ.1.map (Int.cast : ℤ → ℂ)) y ^ k * f y
def Hom (D' : PolynomialRingsNs280) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop :=
  (∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) ∧ ∀ y ∈ D.X, α.map (Rat.cast : ℚ → ℝ) *ᵥ y ∈ D'.X
def MatrixLinearNs62 (D' : PolynomialRingsNs280) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop := α.rank = D.n ∧ D.n = D'.n ∧ D.Hom D' α

structure MatrixLinearNs1498 where
  m : ℕ
  N : Fin m → IsPolynomialRingsEqPred490 D.n ℤ
  K : Set (IsPolynomialRingsEqPred490 D.n ℝ)
  matrix_linear_exists_lem_198 : IsCompact K ∧ K ⊆ D.X
  ind : LinearIndependent ℤ N
  polynomialRingsDef_124 : ∀ i j k, ad D.L ℤ (N i) *ᵥ N j = 0 ∧ ad D.L ℤ (N i) * ad D.L ℤ (N j) * ad D.L ℤ (N k) = 0
  pos : ∀ z : Fin m → ℂ, (∀ j, 0 ≤ (z j).im) → ∀ x ∈ D.X, ∃ y, D.SchemesCurvesNs116 (∑ j, z j • fun i => (N j i : ℂ)) x y
  IsMvpolyPolyCardExistsPred10 : ∃ B : ℝ, ∀ t : Fin m → ℝ, (∀ j, 0 ≤ t j) → ∀ x ∈ K, ∀ y,
    D.SchemesCurvesNs116 (∑ j, (I * t j) • fun i => (N j i : ℂ)) x y → ‖y + ∑ j, (t j / 2) • fun i => (N j i : ℝ)‖ ≤ B
variable {D}
def MatrixLinearNs1498.sumDef_266 (c : D.MatrixLinearNs1498) (z : Fin c.m → ℂ) : IsPolynomialRingsEqPred490 D.n ℂ := ∑ j, z j • fun i => (c.N j i : ℂ)
def MatrixLinearNs1498.set (c : D.MatrixLinearNs1498) : Set (IsPolynomialRingsEqPred490 D.n ℝ) :=
  {y | ∃ t : Fin c.m → ℝ, (∀ j, 0 ≤ t j) ∧ ∃ x ∈ c.K, D.SchemesCurvesNs116 (c.sumDef_266 fun j => I * t j) x y}
def MatrixLinearNs1498.Ext (c : D.MatrixLinearNs1498) (M : ℕ) {κ : Type} [Fintype κ] (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) (𝒯 : Finset (Finset κ))
    (Θ : (Fin c.m → ℂ) × IsPolynomialRingsEqPred490 D.n ℂ → κ → ℂ) : Prop :=
  AnalyticOnNhd ℂ Θ (Metric.closedBall 0 1 ×ˢ (D.co D.y₀ '' c.K)) ∧
    (∀ p ∈ Metric.closedBall (0 : Fin c.m → ℂ) 1 ×ˢ (D.co D.y₀ '' c.K), ∀ T ∈ 𝒯, (∃ j, p.1 j = 0) → ∏ i ∈ T, Θ p i = 0) ∧
    ∃ η : ℝ, 0 < η ∧ ∀ x₀ ∈ c.K, ∀ᶠ x in nhdsWithin x₀ D.X, ∀ z y, (∀ j, -η < (z j).im) → D.SchemesCurvesNs116 (c.sumDef_266 z) x y →
      ConvexMeasureNs1122 (Θ (fun j => ex (z j / (2 * M)), D.co D.y₀ x)) (θ y)
variable (D)
structure Base (M : ℕ) {κ : Type} [Fintype κ] (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) (𝒯 : Finset (Finset κ)) : Prop where
  artin_galois_prop_lem_1672 : ∀ i, (fun y => θ y i) ∈ D.IsNormAbsExistsPred8
  full : ∃ k, 0 < k ∧ ∀ j f, D.ArtinGaloisNs1316 M (k * j) f ↔
    ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = eval (θ y) P
  model : MatrixLinearNs2372.F.ArtinGaloisNs80 D.X θ 𝒯
  sep : ∀ y ∈ D.X, ∀ y' ∈ D.X, ConvexMeasureNs1122 (θ y) (θ y') ↔ ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, y' = arithmeticAction γ y
  core_arithmetic_eq_lem_19028 : ∀ y, D.ArtinGaloisNs2220 y → ∀ s : ℂ, (∀ i, deriv (fun t => θ (y t) i) 0 = s * θ (y 0) i) →
    ∀ i, deriv (fun t => D.co D.y₀ (y t) i) 0 = 0
  ext : ∀ c : D.MatrixLinearNs1498, ∃ Θ, c.Ext M θ 𝒯 Θ
  low : ∃ 𝒞 : Set D.MatrixLinearNs1498, 𝒞.Finite ∧ (∀ y ∈ D.X, ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∃ c ∈ 𝒞, arithmeticAction γ y ∈ c.set) ∧
    ∀ c ∈ 𝒞, ∃ Θ, c.Ext M θ 𝒯 Θ ∧ ∀ p ∈ Metric.closedBall 0 1 ×ˢ (D.co D.y₀ '' c.K), Θ p ≠ 0
abbrev MatrixLinearNs2044 := (ℂ ≃+* ℂ) → IsPolynomialRingsEqPred490 D.n ℝ → IsPolynomialRingsEqPred490 D.n ℝ → (ℕ → CoreArithmeticNs1920 D.n ℤ) → Prop
structure LinearRecurrenceNs6 where
  r : ℕ → ℕ
  θ : ∀ M, IsPolynomialRingsEqPred490 D.n ℝ → Fin (r M) → ℂ
  𝒯 : ∀ M, Finset (Finset (Fin (r M)))
  ζ : ℕ → ℂ
  SchemesCurvesNs244 : D.MatrixLinearNs2044
  base : ∀ M, 0 < M → 3 ∣ M → D.Base M (θ M) (𝒯 M) ∧ IsAlgebraic ℚ (ζ M)
  wf : ∀ σ y y' u, SchemesCurvesNs244 σ y y' u → y ∈ D.X ∧ y' ∈ D.X ∧ MatrixLinearNs774 3 (u 3) 1 ∧
    (∀ N N', 0 < N' → N ∣ N' → MatrixLinearNs774 N (u N) (u N')) ∧ ∀ N : ℕ, 0 < N → ∀ a,
      MatrixLinearNs774 N (u N * ad D.L ℤ a) (ad D.L ℤ (u N *ᵥ a) * u N) ∧
        ((∀ x ∈ D.X, ad D.L ℝ x *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a) = 0) → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - a) i)
  ex : ∀ M σ, 0 < M → 3 ∣ M → σ (ζ M) = ζ M → (∀ y ∈ D.X, ∃ y' u, SchemesCurvesNs244 σ y y' u ∧ MatrixLinearNs774 M (u M) 1) ∧
    ∀ y y' u, SchemesCurvesNs244 σ y y' u → MatrixLinearNs774 M (u M) 1 → MatrixLinearNs2372.F.ArtinGaloisNs4 D.X (θ M) σ y y'
  one : ∀ y ∈ D.X, ∀ y' u, SchemesCurvesNs244 (RingEquiv.refl ℂ) y y' u ↔
    ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, y' = arithmeticAction γ y ∧ ∀ N, 0 < N → MatrixLinearNs774 N (u N) γ.1
  inv : ∀ σ y y' u, SchemesCurvesNs244 σ y y' u → ∃ u', SchemesCurvesNs244 σ.symm y' y u' ∧ ∀ N, 0 < N → MatrixLinearNs774 N (u' N * u N) 1
  mul : ∀ σ σ' y y' y'' u u', SchemesCurvesNs244 σ y y' u → SchemesCurvesNs244 σ' y' y'' u' → SchemesCurvesNs244 (σ.trans σ') y y'' fun N => u' N * u N
  lin : ∀ M σ y y' u, 0 < M → 3 ∣ M → SchemesCurvesNs244 σ y y' u → ∃ A : Matrix (Fin (r M)) (Fin (r M)) ℂ, A.det ≠ 0 ∧
    ∀ x ∈ D.X, (∃ x' v, SchemesCurvesNs244 σ x x' v ∧ MatrixLinearNs774 M (v M) (u M)) ∧
      ∀ x' v, SchemesCurvesNs244 σ x x' v → MatrixLinearNs774 M (v M) (u M) → ConvexMeasureNs1122 (fun i => σ (θ M x i)) (A *ᵥ θ M x')
end PolynomialRingsNs280

structure WittSubspaceNs1120 where
  C : ∀ D : PolynomialRingsNs280, D.LinearRecurrenceNs6

end PureShimura
