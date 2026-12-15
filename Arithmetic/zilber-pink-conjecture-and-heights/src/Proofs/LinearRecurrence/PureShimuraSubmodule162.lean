import Proofs.ZetaLSeries.PureShimuraPolynomialRingsNs6
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearExists

set_option autoImplicit false
noncomputable section
namespace PureShimura
open Matrix Complex MvPolynomial
open MatrixLinearNs2372 (ConvexMeasureNs1122 ConvexMeasureNs412 IsMvpolyPolyMatrixExistsPred142 artinGaloisDef_934 ex)
open PolynomialRingsNs280

def submoduleDef_162 {n : ℕ} (γ : matrixLinearDef_768 n) : CoreArithmeticNs1920 n ℚ := γ.1.map (Int.cast : ℤ → ℚ)
def core_arithmetic_le_lem {n : ℕ} (U : MatrixLinearNs1520 n) : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ) := Submodule.span ℂ ((fun x => mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x)) '' (U : Set (IsPolynomialRingsEqPred490 n ℚ)))
def submoduleMatrixMatrixDef_2 {n n' : ℕ} (α : Matrix (Fin n') (Fin n) ℚ) : Matrix (Fin n') (Fin n) ℝ := α.map (Rat.cast : ℚ → ℝ)
namespace PolynomialRingsNs280
variable (D : PolynomialRingsNs280)
def cen (U : MatrixLinearNs1520 D.n) : MatrixLinearNs1520 D.n := ⨅ x ∈ U, LinearMap.ker (ad D.L ℚ x).mulVecLin
def deriv_sum_eq_of_coeff_lem (U : MatrixLinearNs1520 D.n) : MatrixLinearNs1520 D.n := Submodule.span ℚ {z | ∃ x ∈ U, ∃ x' ∈ U, z = ad D.L ℚ x *ᵥ x'}
def slice (U : MatrixLinearNs1520 D.n) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Submodule ℂ (IsPolynomialRingsEqPred490 D.n ℂ) := core_arithmetic_le_lem U ⊓ LinearMap.range (D.pm y).mulVecLin
def MatrixLinearNs80 (U : MatrixLinearNs1520 D.n) (N : ℕ) (v : CoreArithmeticNs1920 D.n ℤ) : Prop := 0 < N ∧ ∀ a, submoduleDef_248 (v *ᵥ a) ∈ U ∧
  ∀ x ∈ U, ((N : ℚ) • submoduleDef_248 a - submoduleDef_248 (v *ᵥ a)) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ x = 0
def CombinatoricsGraphNs366 (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := y ∈ D.X ∧ D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y) = ⊥
def IsAbsExistsPred210 (S K : Set (IsPolynomialRingsEqPred490 D.n ℝ)) : Set (Set (IsPolynomialRingsEqPred490 D.n ℝ)) :=
  {Y | (∃ γ, IsMatrixLinearEqPred634 D.L D.y₀ γ ∧ Y = arithmeticAction γ '' S) ∧ (Y ∩ K).Nonempty}
def GeneralPosition (S : Set (IsPolynomialRingsEqPred490 D.n ℝ)) (x : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := x ∈ S ∧ ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, arithmeticAction γ x ∈ S → arithmeticAction γ '' S = S
def IsMvpolyPolyEqZeroPred22 (B : Set (IsPolynomialRingsEqPred490 D.n ℝ)) : Prop :=
  ∀ f f', D.ComplexAnalyticNs154 f → D.ComplexAnalyticNs154 f' → (∀ y ∈ B, f y * f' y = 0) → (∀ y ∈ B, f y = 0) ∨ ∀ y ∈ B, f' y = 0
def CoreArithmeticNs206 (B : Set (IsPolynomialRingsEqPred490 D.n ℝ)) (U : MatrixLinearNs1520 D.n) : Prop := ∀ x ∈ U, ∃ (m : ℕ) (c : Fin m → ℚ) (γ : Fin m → matrixLinearDef_768 D.n),
  (∀ i, γ i ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 ∧ ∀ y ∈ B, arithmeticAction (γ i) y ∈ B) ∧ ad D.L ℚ x = ∑ i, c i • (submoduleDef_162 (γ i) - 1)
variable {D} (C : D.LinearRecurrenceNs6)
def LinearRecurrenceNs6.IsMatrixLinearExistsPred124 (σ : ℂ ≃+* ℂ) (u : ℕ → CoreArithmeticNs1920 D.n ℤ) (N : ℕ) (x x' : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := ∃ v, C.SchemesCurvesNs244 σ x x' v ∧ MatrixLinearNs774 N (v N) (u N)
def LinearRecurrenceNs6.IsMatrixLinearExistsPred466 (σ : ℂ ≃+* ℂ) (u : ℕ → CoreArithmeticNs1920 D.n ℤ) (B S : Set (IsPolynomialRingsEqPred490 D.n ℝ)) : Prop :=
  ∀ N, 0 < N → ∀ x ∈ B, ∃ x' ∈ S, C.IsMatrixLinearExistsPred124 σ u N x x'
end PolynomialRingsNs280
namespace F
def CanonicalHeights : Prop := ∀ (D : PolynomialRingsNs280) (M : ℕ), (∀ γ, γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M ↔ IsMatrixLinearEqPred634 D.L D.y₀ γ ∧ MatrixLinearNs774 M γ.1 1) ∧
  ∀ γ, IsMatrixLinearEqPred634 D.L D.y₀ γ → D.MatrixLinearNs62 D (submoduleDef_162 γ)
def MatrixLinearNs992 : Prop := ∀ (D : PolynomialRingsNs280) U y, D.ArtinGaloisNs1668 U y → (∃ N, D.SchemesCurvesNs30 U N) ∧ (∀ N, D.SchemesCurvesNs30 U N ↔ ∃ v, D.MatrixLinearNs80 U N v) ∧
  (∃ a ∈ matrixLinearDef_666 U, y - a ∈ matrixLinearDef_666 (D.cen U)) ∧ D.ArtinGaloisNs1668 (D.cen U) y ∧ D.ConvexMeasureNs1540 (D.submoduleDef_14 y) y ∧
  (∀ x ∈ D.X, x ∈ D.submoduleAbsDef U y ↔ D.co y x ∈ D.slice U y) ∧ Module.finrank ℂ (D.slice U y) = D.finrankDef_12 U y ∧ D.IsMvpolyPolyEqZeroPred22 (D.submoduleAbsDef U y) ∧
  ∀ N v, D.MatrixLinearNs80 U N v → ∀ x ∈ D.X, D.WittSubspacePointsNs4 (v.map (Int.cast : ℤ → ℂ)) x ↔ D.ArtinGaloisNs1668 U x
def MatrixLinearNs2856 : Prop := ∀ (D : PolynomialRingsNs280) U y, D.ArtinGaloisNs1668 U y → (∀ x ∈ D.submoduleAbsDef U y, D.ArtinGaloisNs1668 U x ∧ D.finrankDef_12 U x = D.finrankDef_12 U y) ∧
  (∀ U', D.ArtinGaloisNs1668 U' y → D.submoduleAbsDef U y ⊆ D.submoduleAbsDef U' y → D.finrankDef_12 U y ≤ D.finrankDef_12 U' y ∧ (D.finrankDef_12 U' y ≤ D.finrankDef_12 U y → D.submoduleAbsDef U y = D.submoduleAbsDef U' y)) ∧
  ∀ (O : Set (IsPolynomialRingsEqPred490 D.n ℝ)) (𝒳 : Set (Set (IsPolynomialRingsEqPred490 D.n ℝ))), IsOpen O → y ∈ O → 𝒳.Finite →
    (∀ S ∈ 𝒳, ∃ U' y', D.ArtinGaloisNs1668 U' y' ∧ S = D.submoduleAbsDef U' y') → O ∩ D.submoduleAbsDef U y ⊆ ⋃₀ 𝒳 → ∃ S ∈ 𝒳, D.submoduleAbsDef U y ⊆ S
def PolynomialRingsNs1912 : Prop := ∀ (D : PolynomialRingsNs280) U y, (D.ArtinGaloisNs1668 U y → ∃ U₀ ≤ U, D.CoreArithmeticNs236 U₀ y ∧ D.submoduleAbsDef U₀ y = D.submoduleAbsDef U y) ∧
  (D.CoreArithmeticNs236 U y → (∀ x ∈ D.submoduleAbsDef U y, D.CoreArithmeticNs236 U x) ∧ D.deriv_sum_eq_of_coeff_lem U = U ∧
    ∀ U' y', D.ArtinGaloisNs1668 U' y' → D.submoduleAbsDef U y ⊆ D.submoduleAbsDef U' y' → U ≤ U')
def ArtinGaloisNs2432 : Prop := ∀ (D : PolynomialRingsNs280) U y, (D.ConvexMeasureNs1540 U y → (∀ x, x ∈ D.submoduleAbsDef U y → D.ConvexMeasureNs1540 U x) ∧ D.sd y ≤ D.finrankDef_12 U y ∧
    ∀ x, D.ArtinGaloisNs1668 U x → D.finrankDef_12 U x = D.finrankDef_12 U y → x ∈ D.submoduleAbsDef U y) ∧
  (D.ArtinGaloisNs1668 U y → D.ConvexMeasureNs1540 (U ⊔ D.submoduleDef_14 y) y ∧
    D.finrankDef_12 (U ⊔ D.submoduleDef_14 y) y + Module.finrank ℂ ↥(D.slice U y ⊓ D.slice (D.submoduleDef_14 y) y) = D.sd y + D.finrankDef_12 U y)
def PolynomialRingsNs2336 : Prop := ∀ (D D' : PolynomialRingsNs280) α U y, D.MatrixLinearNs62 D' α → D.ArtinGaloisNs1668 U y → D'.ArtinGaloisNs1668 (U.map α.mulVecLin) (submoduleMatrixMatrixDef_2 α *ᵥ y) ∧
  (submoduleMatrixMatrixDef_2 α).mulVec '' D.submoduleAbsDef U y = D'.submoduleAbsDef (U.map α.mulVecLin) (submoduleMatrixMatrixDef_2 α *ᵥ y) ∧
  D'.finrankDef_12 (U.map α.mulVecLin) (submoduleMatrixMatrixDef_2 α *ᵥ y) = D.finrankDef_12 U y ∧ D'.submoduleDef_14 (submoduleMatrixMatrixDef_2 α *ᵥ y) = (D.submoduleDef_14 y).map α.mulVecLin ∧
  (D.CoreArithmeticNs236 U y → D'.CoreArithmeticNs236 (U.map α.mulVecLin) (submoduleMatrixMatrixDef_2 α *ᵥ y))
def IsAbsMemPred16 : Prop := ∀ D : PolynomialRingsNs280, {y | D.CombinatoricsGraphNs366 y}.Countable ∧ (∀ y ∈ D.X, D.CombinatoricsGraphNs366 y ↔ D.sd y = 0) ∧
  ∀ U y, D.ConvexMeasureNs1540 U y → y ∈ closure {x ∈ D.submoduleAbsDef U y | D.CombinatoricsGraphNs366 x}
def IsAbsExistsPred124 : Prop := ∀ (D : PolynomialRingsNs280) P (c : ℝ) N, 0 < c → {U | D.SchemesCurvesNs30 U N ∧ ∃ y, D.PolynomialRingsNs6 P c y ∧ D.ArtinGaloisNs1668 U y}.Finite
def IsAbsLtPred10 : Prop := ∀ (D : PolynomialRingsNs280) P (c : ℝ) U y, 0 < c → D.ArtinGaloisNs1668 U y → (D.IsAbsExistsPred210 (D.submoduleAbsDef U y) {x | D.PolynomialRingsNs6 P c x}).Finite
def IsCompactExistsPred : Prop := ∀ (D : PolynomialRingsNs280) U y, D.ArtinGaloisNs1668 U y → (∀ K ⊆ D.X, IsCompact K → (D.IsAbsExistsPred210 (D.submoduleAbsDef U y) K).Finite) ∧
  ∀ M U' y', D.ArtinGaloisNs1668 U' y' → D.submoduleAbsDef U' y' ⊆ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) (D.submoduleAbsDef U y) → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, D.submoduleAbsDef U' y' ⊆ arithmeticAction γ '' D.submoduleAbsDef U y
def IsLinearRecurrenceExistsPred8 : Prop := ∀ (D : PolynomialRingsNs280) U y (O : Set (IsPolynomialRingsEqPred490 D.n ℝ)), D.ArtinGaloisNs1668 U y → IsOpen O → (O ∩ D.submoduleAbsDef U y).Nonempty →
  ∃ x ∈ O, D.GeneralPosition (D.submoduleAbsDef U y) x
def CoreArithmeticNs100 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) σ y y' u, C.SchemesCurvesNs244 σ y y' u → ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ y'' u'',
  C.SchemesCurvesNs244 σ (arithmeticAction γ y) y'' u'' → ∃ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, y'' = arithmeticAction β y' ∧ ∀ N, 0 < N → MatrixLinearNs774 N (u'' N * γ.1) (β.1 * u N)
def SchemesCurvesNs34 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) σ y y' u M, C.SchemesCurvesNs244 σ y y' u → 0 < M → 3 ∣ M →
  MatrixLinearNs2372.F.CoreArithmeticNs262 D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 (C.θ M)) (C.IsMatrixLinearExistsPred124 σ u M)
def ArtinGaloisNs674 : Prop := ∀ (D : PolynomialRingsNs280) U y, ∀ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, D.CoreArithmeticNs236 U y → arithmeticAction β '' D.submoduleAbsDef U y = D.submoduleAbsDef U y →
  U.map (submoduleDef_162 β).mulVecLin = U ∧ ∀ z ∈ D.cen U, submoduleDef_162 β *ᵥ z = z
def MatrixLinearNs1582 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) σ y y' u U U', C.SchemesCurvesNs244 σ y y' u → CombinatoricsGraphNs26 u U U' →
  Module.finrank ℚ U ≤ Module.finrank ℚ U' ∧ (∀ h_step_hyp_4496, CombinatoricsGraphNs26 u U h_step_hyp_4496 → CombinatoricsGraphNs26 u U (U' ⊓ h_step_hyp_4496)) ∧
  CombinatoricsGraphNs26 u (D.deriv_sum_eq_of_coeff_lem U) (D.deriv_sum_eq_of_coeff_lem U') ∧ (Module.finrank ℚ U' ≤ Module.finrank ℚ U → CombinatoricsGraphNs26 u (D.cen U) (D.cen U'))
def PolynomialRingsNs1868 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) σ x' x u U y B, C.SchemesCurvesNs244 σ x' x u → D.ArtinGaloisNs1668 U y → x' ∈ B → B ⊆ D.X → D.IsMvpolyPolyEqZeroPred22 B →
  (∀ b ∈ B, ∃ z ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) (D.submoduleAbsDef U y), C.IsMatrixLinearExistsPred124 σ u 3 b z) →
    ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, x ∈ arithmeticAction γ '' D.submoduleAbsDef U y ∧ C.IsMatrixLinearExistsPred466 σ u B (arithmeticAction γ '' D.submoduleAbsDef U y)
def PolynomialRingsNs2338 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) σ x' x u U U' B, C.SchemesCurvesNs244 σ x' x u → D.CoreArithmeticNs236 U x → D.GeneralPosition (D.submoduleAbsDef U x) x →
  x' ∈ B → C.IsMatrixLinearExistsPred466 σ u B (D.submoduleAbsDef U x) → D.CoreArithmeticNs236 U' x' → D.CoreArithmeticNs206 B U' → CombinatoricsGraphNs26 u U' U
def IsMatrixLinearEqPred1664 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) σ y y' u U, C.SchemesCurvesNs244 σ y y' u → D.CoreArithmeticNs236 U y → ∃ U', D.CoreArithmeticNs236 U' y' ∧
  CombinatoricsGraphNs26 u U U' ∧ Module.finrank ℚ U' = Module.finrank ℚ U ∧ D.finrankDef_12 U' y' = D.finrankDef_12 U y ∧ C.IsMatrixLinearExistsPred466 σ u (D.submoduleAbsDef U y) (D.submoduleAbsDef U' y')
def IsLinearRecurrenceIffPred2 : Prop := ∀ (D D' : PolynomialRingsNs280), ∃ (E : PolynomialRingsNs280) (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n),
  (∀ (R : Type) [CommRing R] x x', ad E.L R (Sum.elim x x' ∘ e.symm) =
    reindex e e (fromBlocks (ad D.L R x) 0 0 (ad D'.L R x'))) ∧
  (∀ x x', Sum.elim x x' ∘ e.symm ∈ E.X ↔ x ∈ D.X ∧ x' ∈ D'.X) ∧ ∀ (C : D.LinearRecurrenceNs6) (C' : D'.LinearRecurrenceNs6), ∃ P : E.LinearRecurrenceNs6,
    ∀ σ x y u x' y' u', C.SchemesCurvesNs244 σ x y u → C'.SchemesCurvesNs244 σ x' y' u' → P.SchemesCurvesNs244 σ (Sum.elim x x' ∘ e.symm)
      (Sum.elim y y' ∘ e.symm) fun N => reindex e e (fromBlocks (u N) 0 0 (u' N))
def IsMatrixLinearExistsPred430 : Prop := ∀ (D D' : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) (C' : D'.LinearRecurrenceNs6) σ α y y' y'' u u'', D.MatrixLinearNs62 D' α → C.SchemesCurvesNs244 σ y y' u →
  C'.SchemesCurvesNs244 σ (submoduleMatrixMatrixDef_2 α *ᵥ y) y'' u'' → ∃ β, D.MatrixLinearNs62 D' β ∧ CoreArithmeticNs2200 u u'' α β ∧ y'' = submoduleMatrixMatrixDef_2 β *ᵥ y'
def IsFinrankExistsPred98 : Prop := ∀ (D : PolynomialRingsNs280) y, D.CombinatoricsGraphNs366 y → ∃ α, D.MatrixLinearNs62 D α ∧ submoduleMatrixMatrixDef_2 α *ᵥ y = y ∧
  (∀ x, α *ᵥ x = x ↔ x ∈ D.cen (D.submoduleDef_14 y)) ∧ ∃ P : Polynomial ℂ, D.artinGaloisDef_152 y = Polynomial.aeval (α.map (Rat.cast : ℚ → ℂ)) P
def IsHasDerivEventuallyPred4 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) σ α β y y' u, D.MatrixLinearNs62 D α → D.MatrixLinearNs62 D β → submoduleMatrixMatrixDef_2 α *ᵥ y = y → submoduleMatrixMatrixDef_2 β *ᵥ y' = y' →
  C.SchemesCurvesNs244 σ y y' u → CoreArithmeticNs2200 u u α β →
    (α.map (Rat.cast : ℚ → ℂ) * D.mvpoly_poly_coeff_ne_zero_lem y).charpoly.map (σ : ℂ →+* ℂ) = (β.map (Rat.cast : ℚ → ℂ) * D.mvpoly_poly_coeff_ne_zero_lem y').charpoly
def CoreArithmeticNs2540 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) σ y y' u, C.SchemesCurvesNs244 σ y y' u → D.CombinatoricsGraphNs366 y → D.CombinatoricsGraphNs366 y' ∧ CombinatoricsGraphNs26 u (D.submoduleDef_14 y) (D.submoduleDef_14 y')
def IsLinearRecurrenceIffPred8 : Prop := ∀ g, ∃ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) (ρ : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] MatrixLinearNs2372.AbelianHeightsNs14 g ℚ) (π : MatrixLinearNs2372.ArtinGaloisNs1088 g → IsPolynomialRingsEqPred490 D.n ℝ),
  (∀ A, MatrixLinearNs2372.PolynomialRingsNs660 A ↔ A ∈ LinearMap.range ρ) ∧ (∀ a, (∃ b, a = submoduleDef_248 b) ↔ ∃ B, ρ a = MatrixLinearNs2372.combinatoricsGraphDef_32 B) ∧
  (∀ τ ∈ MatrixLinearNs2372.absDef_314 g, Real D ⊤ ρ (π τ) τ) ∧ ∀ σ τ τ' v, MatrixLinearNs2372.SchemesCurvesNs244 σ τ τ' v → MatrixLinearNs2372.TensorLiouvilleNs68 3 (v 3) 1 →
    ∃ u, C.SchemesCurvesNs244 σ (π τ) (π τ') u ∧ ∀ N, 0 < N → ∀ a A B, MatrixLinearNs2372.combinatoricsGraphDef_32 A = ρ (submoduleDef_248 a) → MatrixLinearNs2372.combinatoricsGraphDef_32 B = ρ (submoduleDef_248 (u N *ᵥ a)) →
      MatrixLinearNs2372.TensorLiouvilleNs68 N (v N * A) (B * v N)
def IsAbsIffPred14 : Prop := IsZetaLseriesLtPred2 fun D M _ _ θ => M = 3 → (∀ S, D.PolynomialRingsNs272 S ↔ ∃ U y, D.ConvexMeasureNs1540 U y ∧ S = abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) (D.submoduleAbsDef U y)) ∧
  ∀ p ∈ D.X, IsLeast {S | D.PolynomialRingsNs272 S ∧ p ∈ S} (D.matrixLinearDef_428 p) ∧ MatrixLinearNs2372.F.dim D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) (D.matrixLinearDef_428 p) = D.sd p ∧
    ∀ N, D.IsMatrixLinearExistsPred94 (D.matrixLinearDef_428 p) N ↔ ∃ U, D.ConvexMeasureNs1540 U p ∧ D.finrankDef_12 U p = D.sd p ∧ D.SchemesCurvesNs30 U N
def PolynomialRingsNs120 : Prop := ∀ (D : PolynomialRingsNs280) U U' N v (y : ℂ → IsPolynomialRingsEqPred490 D.n ℝ) (w : ℂ → CoreArithmeticNs1920 D.n ℂ), D.ArtinGaloisNs2220 y → MatrixLinearNs2372.ComplexAnalyticNs154 (artinGaloisDef_934 w) → IsMvpolyPolyMatrixExistsPred142 1 (artinGaloisDef_934 w) →
  w 0 = v.map (Int.cast : ℤ → ℂ) → D.MatrixLinearNs80 U N v → D.ConvexMeasureNs1540 U (y 0) → D.ArtinGaloisNs1668 U' (y 0) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ D.submoduleAbsDef U' (y 0) ∧ D.WittSubspacePointsNs4 (w t) (y t)) →
    IsMvpolyPolyMatrixExistsPred142 (1 + Module.finrank ℂ ↥(D.slice U' (y 0) ⊓ D.slice U (y 0))) fun t => D.co D.y₀ (y t)
def MatrixLinearNs352 : Prop := IsZetaLseriesLtPred2 fun D M _ _ θ => M = 3 → ∀ V U N v (y : ℂ → IsPolynomialRingsEqPred490 D.n ℝ) (w : ℂ → CoreArithmeticNs1920 D.n ℂ),
  MatrixLinearNs2372.F.Closed2 D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) V → D.ArtinGaloisNs2220 y → MatrixLinearNs2372.ComplexAnalyticNs154 (artinGaloisDef_934 w) → IsMvpolyPolyMatrixExistsPred142 1 (artinGaloisDef_934 w) → w 0 = v.map (Int.cast : ℤ → ℂ) →
  D.MatrixLinearNs80 U N v → D.ConvexMeasureNs1540 U (y 0) → D.finrankDef_12 U (y 0) = D.sd (y 0) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ V ∧ D.WittSubspacePointsNs4 (w t) (y t)) → MatrixLinearNs2372.F.CoreArithmeticNs78 D.X θ D.matrixLinearDef_428 V (y 0)
end F

end PureShimura
