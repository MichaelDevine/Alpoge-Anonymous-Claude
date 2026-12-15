import Proofs.MatrixLinear.CoreArithmeticNs3740Matrix582
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.CoreArithmeticNs3740MatrixLinearNs180
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740
open Matrix Complex
open W hiding ArtinGaloisNs72 IsMatrixLinearExistsPred224 IsFinrankSubmoduleMatrixEqZeroPred IsLogCardExistsPred10 IsBijExistsPred2 IsMatrixExistsPred16 SchemesCurvesNs922 IsMatrixLinearExistsPred560 IsCardSumExistsPred8 IsLinIndepExistsPred22 IsIdealPrimeExistsPred32 ArtinGaloisStruct224 IsArtinGaloisLePred64 MatrixLinearStruct282 GaloisFinrankStruct2 NormStruct12 IsNormSumProdExistsPred IsCompactNormExistsPred
open CombinatoricsGraphNs1064 (AbelianHeightsNs314 IsAbsPropPred2 CoreArithmeticNs1730 matrixMatrixDef_4 tensorKronecker)
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 artinGaloisDef_1040 absDef_314 artinGaloisDef_132 matrix_linear_eq_zero_of_mvpoly_poly_lem_124 matrixDef_792 toR combinatoricsGraphDef_32 PolynomialRingsNs660 ConvexMeasureNs412)
open MvPolynomial
section
variable {g : ℕ}
variable (D : PolynomialRingsNs280) (l : CoreArithmeticNs1920 D.n ℚ) (r : Fin D.n → AbelianHeightsNs14 g ℚ) (τ : IsPolynomialRingsEqPred490 D.n ℝ → ArtinGaloisNs1088 g)
end
def IsDetAbsLePred4 (h_step_hyp_11836 : ℕ) (Sₜ : PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664) (P : ℕ → ℚ → ∀ (D : PolynomialRingsNs280) {g : ℕ}, CoreArithmeticNs1920 D.n ℚ → (Fin D.n → AbelianHeightsNs14 g ℚ) → (IsPolynomialRingsEqPred490 D.n ℝ → ArtinGaloisNs1088 g) → ℕ → Prop) : Prop :=
  ∀ n g q, PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 g).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 q).core_arithmetic_eq_lem_264 (Sₜ)))) h_step_hyp_11836 PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (c : ℕ) => ∀ (D : PolynomialRingsNs280) l r τ B, D.n ≤ n → IsPolynomialRingsNeZeroPred D → |(matrix_linear_mem_lem_2370 D.L ℤ).det| ≤ (B : ℕ) → ConvexMeasureNs1758 (g := g) D l r τ B q → P c q D l r τ B
def MatrixLinearNs656 : Prop := ∀ g, PureShimuraBounds.CoreArithmeticNs3752.ConvexMeasureNs412 (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 8) (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 g) fun M => (PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 g).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 M)) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 8) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun b => b > 0 ∧ MatrixLinearNs2340 g M b) ∧ ∀ δ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g, MatrixLinearNs2372.TensorLiouvilleNs68 (2 * M ^ 2) δ.1 1 → δ ∈ MatrixLinearNs2372.artin_galois_exists_of_submodule_lem g M
theorem MatrixLinearNs656.core_arithmetic_eq_lem_15082 : MatrixLinearNs656  → IsArtinGaloisIffPred26  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs656.coe : Coe (MatrixLinearNs656 ) (IsArtinGaloisIffPred26 ) := ⟨MatrixLinearNs656.core_arithmetic_eq_lem_15082⟩
def MatrixLinearNs2558 : Prop := ∀ m, PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 m) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 8) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (c : ℕ) => ∀ (ψ e : CoreArithmeticNs1920 m ℚ) g B, ψᵀ = -ψ → ψ.det ≠ 0 → IsMatrixMatrixExistsPred24 B ψ → IsMatrixMatrixExistsPred24 B ψ⁻¹ → IsMatrixMatrixExistsPred24 B e → e * e = e →
  eᵀ * ψ = ψ * e → e.rank = 2 * g → ∃ (σ : Matrix (artinGaloisDef_1040 g) (Fin m) ℚ) (σ' : Matrix (Fin m) (artinGaloisDef_1040 g) ℚ), σ * σ' = 1 ∧ σ' * σ = e ∧
    σ'ᵀ * ψ * σ' = J (Fin g) ℚ ∧ AbelianHeightsNs490 ((B + 2) ^ c) σ ∧ AbelianHeightsNs490 ((B + 2) ^ c) σ'
theorem MatrixLinearNs2558.core_arithmetic_eq_lem_15082 : MatrixLinearNs2558  → IsMvpolyPolyAbsExistsPred12  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs2558.coe : Coe (MatrixLinearNs2558 ) (IsMvpolyPolyAbsExistsPred12 ) := ⟨MatrixLinearNs2558.core_arithmetic_eq_lem_15082⟩
def MatrixLinearNs822 : Prop := ∀ m, PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 m) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 8) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (c : ℕ) => ∀ (Q A : CoreArithmeticNs1920 m ℝ) (U : Set (CoreArithmeticNs1920 m ℤ)) (B : ℕ), Q.PosDef → A ^ 3 = -A →
  A ∈ Submodule.span ℝ (MatrixLinearNs2372.matrixMatrixDef_80 '' U) → (∀ u ∈ U, (∀ i j, |u i j| ≤ B) ∧ (∀ u' ∈ U, u * u' = u' * u) ∧
    (MatrixLinearNs2372.matrixMatrixDef_80 u)ᵀ * Q = -(Q * MatrixLinearNs2372.matrixMatrixDef_80 u)) → ∃ d : ℕ, 0 < d ∧ d ≤ (B + 2) ^ c ∧ ∀ i j, CombinatoricsGraphNs186 (c * Real.log (B + 2)) (d * (I * A i j)) ∧
      ∀ σ : ℂ ≃+* ℂ, (σ (I * A i j)).re = 0
theorem MatrixLinearNs822.core_arithmetic_eq_lem_15082 : MatrixLinearNs822  → IsSubmoduleLogAbsExistsPred  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs822.coe : Coe (MatrixLinearNs822 ) (IsSubmoduleLogAbsExistsPred ) := ⟨MatrixLinearNs822.core_arithmetic_eq_lem_15082⟩
def MatrixLinearNs2704 : Prop := IsDetAbsLePred4 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 24)) (Sₜ := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664.top) fun c _ D g l r τ B => (∀ i j, ∃ f, D.ComplexAnalyticNs154 f ∧ ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), τ y i j = f y) ∧
  Set.InjOn τ (SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) ∧ ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), (∀ x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), ∃ Λ : ArtinGaloisNs1088 g, Λ.det ≠ 0 ∧
    matrixDef_792 (τ x) * (1 + ∑ k, D.co y x k • polynomial_rings_eq_of_matrix_lem_166 (r k)) = Λ * matrixDef_792 (τ y)) ∧ ∀ Z, MatrixLinearReductionNs D Z y → (∃ δ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g, ∀ i j,
      |artinGaloisDef_132 (MatrixLinearNs2372.arithmeticAction δ.1 (τ y)) i j| ≤ (B + Z + 2) ^ c) ∧ (IsMultiplicativeSpectrumPoint D Z y → ∃ U : Set (AbelianHeightsNs14 g ℤ), artinGaloisDef_132 (τ y) ∈ Submodule.span ℝ (MatrixLinearNs2372.matrixMatrixDef_80 '' U) ∧
        ∀ A ∈ U, PolynomialRingsNs660 A ∧ matrixDef_582 A ≤ (B + Z + 2) ^ c ∧ ∀ A' ∈ U, A * A' = A' * A)
theorem MatrixLinearNs2704.core_arithmetic_eq_lem_15082 : MatrixLinearNs2704  → IsSubmoduleDetAbsExistsPred  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs2704.coe : Coe (MatrixLinearNs2704 ) (IsSubmoduleDetAbsExistsPred ) := ⟨MatrixLinearNs2704.core_arithmetic_eq_lem_15082⟩
def IsMatrixLinearEqPred1356 : Prop := PureShimuraBounds.CoreArithmeticNs3752.IsArtinGaloisExistsPred504 → MatrixLinearNs1174 → MatrixLinearNs1074 → MatrixLinearNs180 → MatrixLinearNs2704
def MatrixLinearNs1986 : Prop := ∀ n g q, PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 g).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 q))) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 8) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (p : ℕ) => PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 g).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 q))) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 8) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (b : ℕ) => 0 < p ∧ 0 < b ∧ ∀ (D : PolynomialRingsNs280) l r τ B, D.n ≤ n → IsPolynomialRingsNeZeroPred D → ConvexMeasureNs1758 (g := g) D l r τ B q →
  ∃ 𝒥, D.ComplexAnalyticNs154 𝒥 ∧ ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), ‖𝒥 y‖ ^ 2 * matrixMatrixDef_4 D y ^ p = ((τ y).map im).det ^ b
theorem MatrixLinearNs1986.core_arithmetic_eq_lem_15082 : MatrixLinearNs1986  → IsAnalyticEqPred  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs1986.coe : Coe (MatrixLinearNs1986 ) (IsAnalyticEqPred ) := ⟨MatrixLinearNs1986.core_arithmetic_eq_lem_15082⟩
def MatrixLinearNs2050 : Prop := IsDetAbsLePred4 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 40)) (Sₜ := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664.top) fun c _ D g l _ τ B => l = 1 → ∀ N : ℕ, 0 < N → ∃ Γ, ConvexMeasureCellNs8 D Γ ((B + N + 2) ^ c) ∧ ∀ γ ∈ Γ, ∃ δ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g,
  MatrixLinearNs2372.TensorLiouvilleNs68 N δ.1 1 ∧ ∀ y ∈ D.X, τ (arithmeticAction γ y) = MatrixLinearNs2372.arithmeticAction δ.1 (τ y)
theorem MatrixLinearNs2050.core_arithmetic_eq_lem_15082 : MatrixLinearNs2050  → IsMatrixLinearExistsPred414  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs2050.coe : Coe (MatrixLinearNs2050 ) (IsMatrixLinearExistsPred414 ) := ⟨MatrixLinearNs2050.core_arithmetic_eq_lem_15082⟩
def MatrixLinearNs2556 : Prop := ∀ g, PureShimuraBounds.CoreArithmeticNs3752.ConvexMeasureNs412 (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 48) (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 g) fun M => ∀ (D : PolynomialRingsNs280) r τ B q p b 𝒥, IsPolynomialRingsNeZeroPred D → ConvexMeasureNs1758 (g := g) D 1 r τ B q → CoreArithmeticNs1748 D 1 τ p b 𝒥 →
  (∀ N : ℕ, 0 < N → ∀ P : MvPolynomial _ ℂ, P.IsHomogeneous (2 * b) → (fun y => 𝒥 y * eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (M * N) (τ y)) P) ∈ D.IsNormAbsExistsPred8) ∧
    ∀ Γ Y k f, ConvexMeasureCellNs8 D Γ Y → CoreArithmeticStepNs2 D Γ 1 (p * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖absMeasurableDef D τ M b 𝒥 y‖ ^ k
theorem MatrixLinearNs2556.core_arithmetic_eq_lem_15082 : MatrixLinearNs2556  → MvpolyPolyTotDegStruct32  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs2556.coe : Coe (MatrixLinearNs2556 ) (MvpolyPolyTotDegStruct32 ) := ⟨MatrixLinearNs2556.core_arithmetic_eq_lem_15082⟩
section
variable {g : ℕ} (D : PolynomialRingsNs280) (τ : IsPolynomialRingsEqPred490 D.n ℝ → ArtinGaloisNs1088 g) (M p b : ℕ) (𝒥 : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (Γ : Subgroup (matrixLinearDef_768 D.n)) (B c : ℕ)
end
end PureShimura.CoreArithmeticNs3740
