import Proofs.MatrixLinear.MatrixLinearNs1676CombinatoricsGraph26
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.CoreArithmeticNs3740MatrixLinearNs180
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676
open Matrix Complex
open W hiding IsPolynomialRingsEqPred1054 ArtinGaloisNs72 IsMatrixLinearExistsPred224 IsFinrankSubmoduleMatrixEqZeroPred IsLogCardExistsPred10 IsBijExistsPred2 IsMatrixExistsPred16 SchemesCurvesNs922 IsMatrixLinearExistsPred560 IsCardSumExistsPred8 IsLinIndepExistsPred22 IsIdealPrimeExistsPred32 ArtinGaloisStruct224 IsArtinGaloisLePred64 MatrixLinearStruct282 GaloisFinrankStruct2 NormStruct12 IsNormSumProdExistsPred IsCompactNormExistsPred
open CombinatoricsGraphNs1064 (AbelianHeightsNs314 IsAbsPropPred2 CoreArithmeticNs1730 matrixMatrixDef_4 tensorKronecker)
open CoreArithmeticNs3740 hiding IsCoprimeMemPred4 IsMeasurableAbsEqZeroPred IsMatrixLinearExistsPred560 IsLinIndepExistsPred22 IsMatrixLinearEqPred862 IsMatrixLinearExistsPred36
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14)
section
variable {D : PolynomialRingsNs280} {m : ℕ} (ρ : Fin D.n → CoreArithmeticNs1920 m ℚ) (ψ a : CoreArithmeticNs1920 m ℚ) (z : CoreArithmeticNs1920 m ℝ)
end
def IsMatrixLinearPropPred2 (h_step_hyp_11836 : ℕ) (Sₜ : PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664) (P : ℕ → ∀ (D : PolynomialRingsNs280) {m : ℕ}, (Fin D.n → CoreArithmeticNs1920 m ℚ) → CoreArithmeticNs1920 m ℚ → CoreArithmeticNs1920 m ℚ → CoreArithmeticNs1920 m ℝ → IsPolynomialRingsEqPred490 D.n ℝ → (Fin 2 → CoreArithmeticNs1920 D.n ℚ) →
    (Fin 2 → CoreArithmeticNs1920 m ℚ) → ℕ → ℚ → Prop) : Prop := ∀ n m, PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 m).core_arithmetic_eq_lem_264 (Sₜ))) h_step_hyp_11836 PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (c : ℕ) => ∀ (D : PolynomialRingsNs280) ρ ψ a z y t e X q, D.n ≤ n →
  CoreArithmeticNs3162 (m := m) ρ ψ a z y t e X q → P c D ρ ψ a z y t e X q
def MatrixLinearNs522 : Prop := ∀ D₀ m₀ ρ₀ h_eq_hyp_6376 a₀ z₀ y₀ t₀ e₀, ArtinGaloisNs2300 (D := D₀) (m := m₀) ρ₀ h_eq_hyp_6376 a₀ y₀ z₀ t₀ e₀ → MatrixLinearProductsNs ρ₀ h_eq_hyp_6376 z₀ y₀ → ∀ n, PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3752.MatrixLinearNs2588 ρ₀ h_eq_hyp_6376 a₀ y₀ z₀ t₀ e₀).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n)) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 24) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (c : ℕ) => PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3752.MatrixLinearNs2588 ρ₀ h_eq_hyp_6376 a₀ y₀ z₀ t₀ e₀).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n)) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 24) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (q : ℚ) =>
  ∀ D ι X t, IsPolynomialRingsNeZeroPred D → D.n ≤ n → IsMatrixPrimeNormExistsPred4 D₀ D ι X X → WittSubspaceNs304 D ι t₀ t → ∃ m ρ ψ a z e, CoreArithmeticNs3162 (m := m) ρ ψ a z (coreArithmeticDef_224 ι y₀) t e ((X + 2) ^ c) q ∧
    PolynomialRingsNs1332 ρ ψ a z ι ρ₀ h_eq_hyp_6376 a₀ z₀ e₀ e ((X + 2) ^ c)
theorem MatrixLinearNs522.core_arithmetic_eq_lem_15082 : MatrixLinearNs522  → IsMatrixExistsPred128  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs522.coe : Coe (MatrixLinearNs522 ) (IsMatrixExistsPred128 ) := ⟨MatrixLinearNs522.core_arithmetic_eq_lem_15082⟩
def MatrixLinearNs1546 : Prop := IsMatrixLinearPropPred2 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 48)) (Sₜ := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664.top) fun c D m ρ ψ a z _ t e X _ => (∀ h ∈ CoreArithmeticNs4008 D, ∃ A, Lift ρ ψ a h A) ∧ (∀ y ∈ D.X, MatrixLinearProductsNs ρ ψ z y) ∧
  (∀ B α i, MatrixLinearNs974 D B α → ∃ e', SchemesCurvesNs116 ρ ψ a (artin_galois_iff_lem_86 α) (e i) e' ∧ IsMatrixMatrixExistsPred24 ((X + B + 2) ^ c) e' ∧ ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3,
    matrixMatrixDef_106 γ * α * t i * α⁻¹ = α * t i * α⁻¹ * matrixMatrixDef_106 γ → SchemesCurvesNs116 ρ ψ a (artin_galois_iff_lem_86 (matrixMatrixDef_106 γ * α)) (e i) e') ∧
  ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ A : CoreArithmeticNs1920 m ℤ, A.det ≠ 0 ∧ (ψ⁻¹ * (PolynomialRingsNs1684.matrixMatrixDef_106 A)ᵀ * ψ * PolynomialRingsNs1684.matrixMatrixDef_106 A).trace ≤ (X + 2) ^ c ∧ PolynomialRingsNs1684.matrixMatrixDef_106 A * a = a * PolynomialRingsNs1684.matrixMatrixDef_106 A ∧
    ∀ x, artin_galois_iff_lem_86 (PolynomialRingsNs1684.matrixMatrixDef_106 A) * combinatoricsGraphDef_26 ρ x = combinatoricsGraphDef_26 ρ (arithmeticAction γ x) * artin_galois_iff_lem_86 (PolynomialRingsNs1684.matrixMatrixDef_106 A)
theorem MatrixLinearNs1546.core_arithmetic_eq_lem_15082 : MatrixLinearNs1546  → CoreArithmeticNs2176  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs1546.coe : Coe (MatrixLinearNs1546 ) (CoreArithmeticNs2176 ) := ⟨MatrixLinearNs1546.core_arithmetic_eq_lem_15082⟩
def IsMatrixLinearEqPred1222 : Prop := IsPolynomialRingsIffPred → MatrixLinearNs1174 → MatrixLinearNs1074 → MatrixLinearNs180 → MatrixLinearNs1016 → IsCoprimeMemPred4 → MatrixLinearNs1546
def MatrixLinearNs1032 : Prop := ∀ D₀ m₀ ρ₀ h_eq_hyp_6376 a₀ z₀ y₀ t₀ e₀, ArtinGaloisNs2300 (D := D₀) (m := m₀) ρ₀ h_eq_hyp_6376 a₀ y₀ z₀ t₀ e₀ → PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 (PureShimuraBounds.CoreArithmeticNs3752.MatrixLinearNs2588 ρ₀ h_eq_hyp_6376 a₀ y₀ z₀ t₀ e₀) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 8) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3500 fun η => η > 0 ∧ ∀ D ι X t m ρ ψ a z e q,
  IsMatrixPrimeNormExistsPred4 D₀ D ι X X → WittSubspaceNs304 D ι t₀ t → CoreArithmeticNs3162 (m := m) ρ ψ a z (coreArithmeticDef_224 ι y₀) t e X q → PolynomialRingsNs1332 ρ ψ a z ι ρ₀ h_eq_hyp_6376 a₀ z₀ e₀ e X →
  ∀ B T (α l : Fin 2 → _) (e' : Fin 2 → _) x, (∀ i, MatrixLinearNs974 D B (α i) ∧ l i * α i = α i * t i ∧ SchemesCurvesNs116 ρ ψ a (artin_galois_iff_lem_86 (α i)) (e i) (e' i)) →
    IsMatrixLinearExistsPred494 D (coreArithmeticDef_224 ι y₀) t η T l x → (e' 0).rank ≤ (e' 1 * e' 0).rank + (minpoly ℚ a).natDegree
theorem MatrixLinearNs1032.core_arithmetic_eq_lem_15082 : MatrixLinearNs1032  → IsMatrixLinearExistsPred8  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs1032.coe : Coe (MatrixLinearNs1032 ) (IsMatrixLinearExistsPred8 ) := ⟨MatrixLinearNs1032.core_arithmetic_eq_lem_15082⟩
def MatrixLinearNs734 : Prop := ∀ m, PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 m) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 16) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (c : ℕ) => ∀ (ψ a : CoreArithmeticNs1920 m ℚ) (X : ℕ) (u : Fin 2 → CoreArithmeticNs1920 m ℝ), ψᵀ = -ψ → ψ.det ≠ 0 → aᵀ * ψ + ψ * a = 0 →
  Irreducible (minpoly ℚ a) → IsMatrixMatrixExistsPred24 X ψ → IsMatrixMatrixExistsPred24 X ψ⁻¹ → IsMatrixMatrixExistsPred24 1 a → -(a * a).trace ≤ X →
  (∀ i, u i ∈ Algebra.adjoin ℝ {artin_galois_iff_lem_86 a} ∧ u i ^ 2 = -1) → (∃ Q : CoreArithmeticNs1920 m ℝ, Q.PosDef ∧ (artin_galois_iff_lem_86 a)ᵀ * Q = -(Q * artin_galois_iff_lem_86 a)) →
  ∃ g ≤ m, ∃ (τ : Fin 2 → ArtinGaloisNs1088 g) (Z : Fin 2 → Set (AbelianHeightsNs14 g ℤ)), (∀ i, τ i ∈ MatrixLinearNs2372.absDef_314 g ∧
    MatrixLinearNs2372.artinGaloisDef_132 (τ i) ∈ Submodule.span ℝ (MatrixLinearNs2372.matrixMatrixDef_80 '' Z i) ∧ ∀ A ∈ Z i, matrixDef_582 A ≤ (X + 2) ^ c ∧ MatrixLinearNs2372.PolynomialRingsNs660 A ∧ ∀ A' ∈ Z i, A * A' = A' * A) ∧
    ∀ (Q j : CoreArithmeticNs1920 m ℝ) (e : Fin 2 → CoreArithmeticNs1920 m ℚ) (B : ℕ), Q.PosDef → j * artin_galois_iff_lem_86 a = artin_galois_iff_lem_86 a * j → jᵀ * artin_galois_iff_lem_86 ψ + artin_galois_iff_lem_86 ψ * j = 0 →
      (∀ i, e i * e i = e i ∧ (e i)ᵀ * ψ = ψ * e i ∧ a * e i = e i * a ∧ IsMatrixMatrixExistsPred24 B (e i) ∧ j * artin_galois_iff_lem_86 (e i) = artin_galois_iff_lem_86 (e i) * j ∧
        j ^ 2 * artin_galois_iff_lem_86 (e i) = -artin_galois_iff_lem_86 (e i) ∧ Q * artin_galois_iff_lem_86 (e i) = artin_galois_iff_lem_86 ψ * j * artin_galois_iff_lem_86 (e i)) → (e 0).rank = (e 1).rank →
      (e 0).rank ≤ (e 1 * e 0).rank + (minpoly ℚ a).natDegree → SchemesCurvesNs588 a u j e →
      ∃ φ φ' : Matrix (Fin m ⊕ MatrixLinearNs2372.artinGaloisDef_1040 g) (Fin m ⊕ MatrixLinearNs2372.artinGaloisDef_1040 g) ℚ, AbelianHeightsNs490 ((X + B + 2) ^ c) φ ∧ φ' * φ = fromBlocks (e 0) 0 0 1 ∧
        φ = fromBlocks (e 1) 0 0 1 * φ * fromBlocks (e 0) 0 0 1 ∧ φ.map Rat.cast * fromBlocks j 0 0 (MatrixLinearNs2372.artinGaloisDef_132 (τ 0)) =
          fromBlocks j 0 0 (MatrixLinearNs2372.artinGaloisDef_132 (τ 1)) * φ.map Rat.cast ∧ ((fromBlocks ψ 0 0 (-J (Fin g) ℚ))⁻¹ * φᵀ *
            fromBlocks ψ 0 0 (-J (Fin g) ℚ) * φ).trace ≤ (X + B + 2) ^ c
theorem MatrixLinearNs734.core_arithmetic_eq_lem_15082 : MatrixLinearNs734  → IsArtinGaloisEqPred1722  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs734.coe : Coe (MatrixLinearNs734 ) (IsArtinGaloisEqPred1722 ) := ⟨MatrixLinearNs734.core_arithmetic_eq_lem_15082⟩
end PureShimura.MatrixLinearNs1676
