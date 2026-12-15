import Proofs.SchemesCurves.CoreArithmeticNs2522WittSubspaceNs1084
import Proofs.CoreArithmetic.CoreArithmeticNs2522DiscrFinrankMatrix
import Proofs.TorusFourier.CoreArithmeticNs2522TorusFourierNs6

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix SchemesCurvesGaloisNs4 Height

def ArtinGaloisNs2078 (B : ℝ) (z : ℂ) : Prop := ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ) (x : L),
  i x = z ∧ logHeight₁ x ≤ B * Module.finrank ℚ L

structure CombinatoricsGraphNs30 (g k : ℕ) (C : Type) [AddCommGroup C] (Γ : Subgroup (RingAut ℂ)) where
  Ω : Matrix (Fin g) (Fin g) ℂ
  map : V (Fin g) →+ C
  action : Γ →* Module.End ℤ C
  absDef_314 : MatrixLinearNs1282 Ω
  ne_zero : k ≠ 0
  surjective : Function.Surjective map
  integral : ∀ a, map a = 0 → ∃ l, a = polynomial_rings_ne_zero_of_matrix_abs_lem l
  exponent : ∀ l, map (k • polynomial_rings_ne_zero_of_matrix_abs_lem l) = 0
  conjugate : ∀ σ : Γ, ∃ F, ComplexAnalyticNs154 Ω 1 F ∧ (∀ l, map l = 0 → mvpoly_poly_eq_lem_4 1 (16 • l) F = F) ∧ ∀ n : ℕ, n ≠ 0 →
    ∃ (U : V (Fin g) →ₗ[ℝ] V (Fin g)) (d : ℂ), ∀ a, map (n • a) = 0 → action σ (map a) = map (U a) ∧
      σ.1 (CoreArithmeticNs1748 Ω (4 • a)) = d * F (4 • U a) ∧
        ∀ b, map (n • b) = 0 → σ.1 (ex (16 * sym a b)) = ex (16 * sym (U a) (U b))

namespace CombinatoricsGraphNs30
variable {g k : ℕ} {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} (X : CombinatoricsGraphNs30 g k C Γ)

def CoreArithmeticNs218 (F : V (Fin g) → ℂ) : Prop := ComplexAnalyticNs154 X.Ω 1 F ∧ ∀ l, X.map l = 0 → mvpoly_poly_eq_lem_4 1 (16 • l) F = F

def MatrixLinearNs944 (σ : Γ) (F F' : V (Fin g) → ℂ) : Prop := ∀ (n : ℕ) a a', n ≠ 0 → X.map (n ^ 2 • a) = 0 →
  X.action σ (X.map a) = X.map a' → σ.1 (F ((16 * n) • a)) = F' ((16 * n) • a')

open Classical in
noncomputable def matrix_linear_prop_lem_16 (b : MatrixLinearNs1568 (Fin g) (16 * k)) : V (Fin g) → ℂ :=
  if TorusFourierNs6 X.map.ker ((16 : ℝ) • IsConvexMeasureExistsPred2 b) then mvpoly_poly_eq_lem_4 1 (IsConvexMeasureExistsPred2 b) (CoreArithmeticNs1748 X.Ω) else 0

structure CombinatoricsGraphNs2 (M B : ℕ) (ω : ℂ) : Prop where
  low : ArtinGaloisNs2078 B ω
  orbit : (Set.range fun σ : Γ => σ.1 ω).encard ≤ B
  fixed : ∀ σ : Γ, σ.1 ω = ω → ∀ y, (16 * M) ^ 2 • y = 0 → X.action σ y = y

structure MatrixLinearNs2268 (M B : ℕ) (F : V (Fin g) → ℂ) : Prop where
  core_arithmetic_prop_lem_1492 : ∀ (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (F x)
  low : ∀ x, X.map (M • x) = 0 → ArtinGaloisNs2078 B (F x)

structure SchemesCurvesNs554 {ι : Type} (ψ : ι → V (Fin g) → ℂ) : Prop where
  isTheta : ∀ i, X.CoreArithmeticNs218 (ψ i)
  matrix_linear_eq_lem_2868 : ∀ σ i, X.MatrixLinearNs944 σ (ψ i) (ψ i)
  matrix_linear_eq_zero_of_matrix_sum_lem : ∀ b, X.matrix_linear_prop_lem_16 b ∈ Submodule.span ℂ (Set.range ψ)

structure IsModel {ι : Type} [Fintype ι] (ψ : ι → V (Fin g) → ℂ) (f : (Fin g → ℂ) → ι → ℂ)
    (Λ : AddSubgroup (Fin g → ℂ)) : Prop where
  embeds : ComplexAnalyticNs28 f Λ
  mem_iff : ∀ a, convex_measure_exists_lem_240 X.Ω a ∈ Λ ↔ X.map a = 0
  value : ∀ a, ∃ c : ℂ, c ≠ 0 ∧ f (convex_measure_exists_lem_240 X.Ω a) = c • fun i => ψ i (16 • a)

end CombinatoricsGraphNs30

def abelianHeightsDef_662 (B B' : ℕ) : ℕ := B * (B * B + B' + 1)

def SchemesCurvesNs684.AbelianHeightsNs8 {K : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {g k : ℕ} (F : SchemesCurvesNs684 A e g)
    (X : CombinatoricsGraphNs30 g k (ArtinGaloisNs1088 A (e.comp (algebraMap K AlgebraicNumbers))) (ConvexMeasureConeNs2 (e '' K))) : Prop :=
  (∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ ∀ a, X.map a = F.exp (N *ᵥ convex_measure_exists_lem_240 X.Ω a)) ∧
    ∀ σ P, (X.action σ P).artinGaloisDef_16 = CategoryTheory.CategoryStruct.comp (specMap (σ.1 : ℂ →+* ℂ)) P.artinGaloisDef_16

variable (β : ℕ → ℕ)

def CoreArithmeticNs150 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, IsDiscrFinrankMatrixLePred (β n) n fun {_ _ _ g} F =>
  ∃ X : CombinatoricsGraphNs30 g (H n).factorial _ _, F.AbelianHeightsNs8 X

def IsComputableExistsPred204 : Prop := ∃ H : ℕ → ℕ → ℕ, Computable₂ H ∧ ∀ n t, IsDiscrFinrankMatrixLePred (β n) n fun {_ _ _ g} F =>
  ∀ k M (X : CombinatoricsGraphNs30 g k _ _), M ≠ 0 → M ≤ t → 16 * k ∣ M → F.AbelianHeightsNs8 X → ∃ c ω : ℂ, c ≠ 0 ∧
    X.CombinatoricsGraphNs2 M (H n t) ω ∧ ∀ b, X.MatrixLinearNs2268 M (H n t) (c • X.matrix_linear_prop_lem_16 b) ∧
      ∀ σ : RingAut ℂ, σ ω = ω → ∀ x, X.map (M • x) = 0 → σ (c * X.matrix_linear_prop_lem_16 b x) = c * X.matrix_linear_prop_lem_16 b x

end CoreArithmeticNs2522
