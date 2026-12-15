import Proofs.MatrixLinear.MatrixLinearNs1846NormSum14
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.CoreArithmeticNs3740DetAbsLe
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1846
open Matrix Complex MvPolynomial
open W hiding IsPolynomialRingsEqPred1054 ArtinGaloisNs72 IsMatrixLinearExistsPred224 IsFinrankSubmoduleMatrixEqZeroPred IsLogCardExistsPred10 IsBijExistsPred2 IsMatrixExistsPred16 SchemesCurvesNs922 IsMatrixLinearExistsPred560 IsCardSumExistsPred8 IsLinIndepExistsPred22 IsIdealPrimeExistsPred32 ArtinGaloisStruct224 IsArtinGaloisLePred64 MatrixLinearStruct282 GaloisFinrankStruct2 NormStruct12 IsNormSumProdExistsPred IsCompactNormExistsPred
open CombinatoricsGraphNs1064 (AbelianHeightsNs314 IsAbsPropPred2 CoreArithmeticNs1730 matrixMatrixDef_4 tensorKronecker)
open CoreArithmeticNs3740 hiding IsCoprimeMemPred4 IsMeasurableAbsEqZeroPred IsMatrixLinearExistsPred560 IsLinIndepExistsPred22 IsMatrixLinearEqPred862 IsMatrixLinearExistsPred36
open MatrixLinearNs1676 (CoreArithmeticNs1898 ArtinGaloisMemNs)
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 artinGaloisDef_1040 absDef_314 artinGaloisDef_132 matrix_linear_eq_zero_of_mvpoly_poly_lem_124 matrixDef_792 toR combinatoricsGraphDef_32 PolynomialRingsNs660 ConvexMeasureNs412)
def MatrixLinearNs2566 : Prop := ∀ g, PureShimuraBounds.CoreArithmeticNs3752.ConvexMeasureNs412 (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 8) (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 g) fun M => ∀ τ ∈ absDef_314 g, ∀ N : ℕ, 0 < N → ∃ T : Finset ℂ, T.card ≤ 8 * (M * N) ^ (4 * g + 2) ∧
  ∀ σ : ℂ ≃+* ℂ, (∀ z, z ^ (2 * (M * N) ^ 2) = 1 → σ z = z) → MatrixLinearNs2372.ConvexMeasureNs1122 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) (σ ∘ matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) → ∀ i j,
    σ (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (M * N) τ i / matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (M * N) τ j) ∈ T
theorem MatrixLinearNs2566.core_arithmetic_eq_lem_15082 : MatrixLinearNs2566  → normSumDef_14  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs2566.coe : Coe (MatrixLinearNs2566 ) (normSumDef_14 ) := ⟨MatrixLinearNs2566.core_arithmetic_eq_lem_15082⟩
section
variable {A κ : Type} (X : Set A)
end
def MatrixLinearNs362 : Prop := ∀ e, PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 e) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 8) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (c : ℕ) => ∀ (A κ : Type) [Fintype κ] (X : Set A) (a : A → ℂ) (b : A → κ → ℂ) (k Δ : ℕ) (B : ℝ),
  0 < k → 0 ≤ B → CoreArithmeticNs3798 X (fun o : Option κ => o.elim k fun _ => 1) (fun y o => o.elim (a y) (b y)) e Δ ((Δ + k + 2) ^ c) B →
  (∃ I : Fin (e + 1) → κ, CoreArithmeticNs146 X fun y => b y ∘ I) → Int X Set.univ k a b → ∃ d, d ≠ 0 ∧
    CombinatoricsGraphNs186 ((Δ + k + Fintype.card κ + B + 2) ^ c) d ∧ CombinatoricsGraphNs12 X ((Δ + k + Fintype.card κ + B + 2) ^ c) k (fun y => d * a y) b
theorem MatrixLinearNs362.core_arithmetic_eq_lem_15082 : MatrixLinearNs362  → MvpolyPolyStruct108  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs362.coe : Coe (MatrixLinearNs362 ) (MvpolyPolyStruct108 ) := ⟨MatrixLinearNs362.core_arithmetic_eq_lem_15082⟩
def MatrixLinearNs1228 : Prop := ∀ g, PureShimuraBounds.CoreArithmeticNs3752.ConvexMeasureNs412 (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 12) (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 g) fun M => PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 g).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 M)) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 12) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (c : ℕ) => ∀ τ ∈ MatrixLinearNs2372.absDef_314 g, ∀ (B : ℝ) (N : ℕ), 0 ≤ B → 0 < N → CoreArithmeticNs86 B (MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) →
  CoreArithmeticNs86 ((B + N + 2) ^ c) (MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (M * N) τ) ∧ ∀ α ∈ symplecticGroup (Fin g) ℚ, (∀ i j, (α i j).den ∣ N) →
    CoreArithmeticNs86 ((B + N + 2) ^ c) (Sum.elim (fun i => MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (MatrixLinearNs2372.artinGaloisDef_1512 α τ) i ^ 2)
      fun i => ((polynomial_rings_eq_of_matrix_lem_166 α).toBlocks₂₁ * τ + (polynomial_rings_eq_of_matrix_lem_166 α).toBlocks₂₂).det * MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i ^ 2)
theorem MatrixLinearNs1228.core_arithmetic_eq_lem_15082 : MatrixLinearNs1228  → IsDetExistsPred2  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs1228.coe : Coe (MatrixLinearNs1228 ) (IsDetExistsPred2 ) := ⟨MatrixLinearNs1228.core_arithmetic_eq_lem_15082⟩
def MatrixLinearNs1662 : Prop := ∀ g, PureShimuraBounds.CoreArithmeticNs3752.ConvexMeasureNs412 (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 16) (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 g) fun M => PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 g).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 M)) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 16) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (c : ℕ) => ∀ τ ∈ MatrixLinearNs2372.absDef_314 g, ∀ (N : ℕ) (U : Set (MatrixLinearNs2372.AbelianHeightsNs14 g ℤ)),
  (∀ A ∈ U, (∀ A' ∈ U, A * A' = A' * A) ∧ MatrixLinearNs2372.artinGaloisDef_132 τ * A.map Int.cast = A.map Int.cast * MatrixLinearNs2372.artinGaloisDef_132 τ ∧
    -(J (Fin g) ℤ * Aᵀ * J (Fin g) ℤ * A).trace ≤ N) →
  MatrixLinearNs2372.artinGaloisDef_132 τ ∈ Submodule.span ℝ ((fun A => A.map Int.cast) '' U) → CoreArithmeticNs86 ((N + 2) ^ c) (MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ)
theorem MatrixLinearNs1662.core_arithmetic_eq_lem_15082 : MatrixLinearNs1662  → IsSubmoduleExistsPred60  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs1662.coe : Coe (MatrixLinearNs1662 ) (IsSubmoduleExistsPred60 ) := ⟨MatrixLinearNs1662.core_arithmetic_eq_lem_15082⟩
def MatrixLinearNs318 : Prop := ∀ g, PureShimuraBounds.CoreArithmeticNs3752.ConvexMeasureNs412 (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 20) (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 g) fun M => PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 g).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 M)) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 20) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (c : ℕ) => ∀ τ ∈ absDef_314 g, ∀ τ' ∈ absDef_314 g, ∀ φ (N : ℕ) (B : ℝ) (Λ : ArtinGaloisNs1088 g), 0 ≤ B → MatrixLinearNs1120 N τ τ' φ →
  matrixDef_792 τ' * polynomial_rings_eq_of_matrix_lem_166 φ = Λ * matrixDef_792 τ → CoreArithmeticNs86 B (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) →
    CoreArithmeticNs86 ((B + N + 2) ^ c) (Sum.elim (fun i => matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i ^ 2) fun i => Λ.det * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ' i ^ 2)
theorem MatrixLinearNs318.core_arithmetic_eq_lem_15082 : MatrixLinearNs318  → CardStruct2  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs318.coe : Coe (MatrixLinearNs318 ) (CardStruct2 ) := ⟨MatrixLinearNs318.core_arithmetic_eq_lem_15082⟩
def MatrixLinearNs822 : Prop := ∀ m, PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 m) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 12) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (c : ℕ) => ∀ (Q A : CoreArithmeticNs1920 m ℝ) (U : Set (CoreArithmeticNs1920 m ℤ)) (B : ℕ), Q.PosDef → A ^ 3 = -A →
  A ∈ Submodule.span ℝ (MatrixLinearNs2372.matrixMatrixDef_80 '' U) → (∀ u ∈ U, (∀ i j, |u i j| ≤ B) ∧ (∀ u' ∈ U, u * u' = u' * u) ∧
    (MatrixLinearNs2372.matrixMatrixDef_80 u)ᵀ * Q = -(Q * MatrixLinearNs2372.matrixMatrixDef_80 u)) → ∃ d : ℕ, 0 < d ∧ d ≤ (B + 2) ^ c ∧ ∀ i j, CombinatoricsGraphNs186 (c * Real.log (B + 2)) (d * (I * A i j)) ∧
      ∀ σ : ℂ ≃+* ℂ, (σ (I * A i j)).re = 0
theorem MatrixLinearNs822.core_arithmetic_eq_lem_15082 : MatrixLinearNs822  → IsSubmoduleLogAbsExistsPred  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs822.coe : Coe (MatrixLinearNs822 ) (IsSubmoduleLogAbsExistsPred ) := ⟨MatrixLinearNs822.core_arithmetic_eq_lem_15082⟩
section
variable {g : ℕ} (D : PolynomialRingsNs280) (τ : IsPolynomialRingsEqPred490 D.n ℝ → ArtinGaloisNs1088 g)
variable (M p b : ℕ) (𝒥 : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (Γ : Subgroup (matrixLinearDef_768 D.n)) (B c : ℕ)
end
def MatrixLinearNs1448 : Prop := ∀ p b, IsDetAbsLePred4 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 48)) (Sₜ := (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 p).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 b)) fun c _ D _ l _ τ B => ∀ 𝒥 B₀, IsFrame D.L D.y₀ D.y₀ B₀ → CoreArithmeticNs1748 D l τ p b 𝒥 → ∃ s : ℂ, s ≠ 0 ∧
  ∀ T y, coreArithmeticDef_224 l y = y → IsMultiplicativeSpectrumPoint D T y → ∀ T' ≥ (B + T + 2) ^ c, coreArithmeticDef_2398 D τ B₀ p b (fun x => s * 𝒥 x) y T' ((T' + 2) ^ c)
theorem MatrixLinearNs1448.core_arithmetic_eq_lem_15082 : MatrixLinearNs1448  → IsMatrixLinearExistsPred276  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs1448.coe : Coe (MatrixLinearNs1448 ) (IsMatrixLinearExistsPred276 ) := ⟨MatrixLinearNs1448.core_arithmetic_eq_lem_15082⟩
def MatrixLinearNs1882 : Prop := ∀ e, PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 e) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 16) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (c : ℕ) => ∀ (A κ : Type) [Fintype κ] (X : Set A) (z : A → κ → ℂ) (Δ : ℕ) (B : ℝ), 0 ≤ B →
  CoreArithmeticNs3798 X (fun _ => 1) z e Δ ((Δ + 2) ^ c) B → IsMvpolyPolyDerivExistsPred12 X z e → ∃ (δ m : ℕ) (𝒟 : Fin m → MvPolynomial κ ℂ), δ + m ≤ (Δ + 2) ^ c ∧
    (∀ y ∈ X, ∃ j, eval (z y) (𝒟 j) ≠ 0) ∧ ∀ j, (𝒟 j).IsHomogeneous δ ∧ (∀ μ, CombinatoricsGraphNs186 ((Δ + Fintype.card κ + B + 2) ^ c) ((𝒟 j).coeff μ)) ∧
      ∀ k f i (P Q : MvPolynomial κ ℂ), Int X Set.univ k f z → P.IsHomogeneous (i + k) → Q.IsHomogeneous i → (∃ y ∈ X, eval (z y) Q ≠ 0) →
        (∀ y ∈ X, f y * eval (z y) Q = eval (z y) P) → ∃ R : MvPolynomial κ ℂ, R.IsHomogeneous (δ + k) ∧
          ∀ y ∈ X, eval (z y) Q ≠ 0 → f y * eval (z y) (𝒟 j) = eval (z y) R
theorem MatrixLinearNs1882.core_arithmetic_eq_lem_15082 : MatrixLinearNs1882  → IsValExistsPred110  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs1882.coe : Coe (MatrixLinearNs1882 ) (IsValExistsPred110 ) := ⟨MatrixLinearNs1882.core_arithmetic_eq_lem_15082⟩
def MatrixLinearNs2666 : Prop := ∀ g, PureShimuraBounds.CoreArithmeticNs3752.ConvexMeasureNs412 (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 88) (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 g) fun M => ∀ q p b c₁, 0 < b → MatrixLinearNs2340 g M b → IsMatrixLinearEqPred472 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 88)) (Sₜ := (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 g).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 M).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 q).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 p).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 b).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 c₁)))))) fun c D B _ t => ∀ r τ 𝒥 Γ k,
  ConvexMeasureNs1758 (g := g) D 1 r τ B q → CoreArithmeticNs1748 D 1 τ p b 𝒥 → ConvexMeasureCellNs8 D Γ B → MatrixLinearNs70 D τ M p b 𝒥 Γ B c₁ →
  (∀ i B' l, SchemesCurvesNs922 D B' (t i) l → PolynomialRingsNs852 D τ M p b 𝒥 Γ (B + B') c₁ l k) → PolynomialRingsNs852 D τ M p b 𝒥 Γ B c 1 k
theorem MatrixLinearNs2666.core_arithmetic_eq_lem_15082 : MatrixLinearNs2666  → IsMatrixLinearLtPred50  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs2666.coe : Coe (MatrixLinearNs2666 ) (IsMatrixLinearLtPred50 ) := ⟨MatrixLinearNs2666.core_arithmetic_eq_lem_15082⟩
def MatrixLinearNs2788 : Prop := ∀ g, PureShimuraBounds.CoreArithmeticNs3752.ConvexMeasureNs412 (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 64) (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 g) fun M => ∀ D₀ n q p b c₁, IsPolynomialRingsNeZeroPred D₀ → ContainsSpecialLinear D₀ → 0 < b → 0 < p → MatrixLinearNs2340 g M b → PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 g).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 M).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 D₀).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 q).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 p).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 b).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 c₁)))))))) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 64) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (c : ℕ) =>
  ∀ D ι r τ B 𝒥 Γ d k, IsPolynomialRingsNeZeroPred D → D.n ≤ n → IsMatrixPrimeNormExistsPred4 D₀ D ι B B → ConvexMeasureNs1758 (g := g) D 1 r τ B q → CoreArithmeticNs1748 D 1 τ p b 𝒥 → ConvexMeasureCellNs8 D Γ B → d ≤ B →
    CoreArithmeticNs82 D 1 τ (fun _ => Γ) D.X d → MatrixLinearNs70 D τ M p b 𝒥 Γ B c₁ → PolynomialRingsNs852 D τ M p b 𝒥 Γ B c 1 k
theorem MatrixLinearNs2788.core_arithmetic_eq_lem_15082 : MatrixLinearNs2788  → IsMatrixLinearExistsPred270  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs2788.coe : Coe (MatrixLinearNs2788 ) (IsMatrixLinearExistsPred270 ) := ⟨MatrixLinearNs2788.core_arithmetic_eq_lem_15082⟩
section
variable (D : PolynomialRingsNs280) (y₀ : IsPolynomialRingsEqPred490 D.n ℝ) (t : Fin 2 → CoreArithmeticNs1920 D.n ℚ) (η : ℝ) (Γ : Subgroup (matrixLinearDef_768 D.n)) (B T k : ℕ)
end
def MatrixLinearNs314 : Prop := ∀ η > 0, IsMatrixLinearEqPred472 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 80)) (Sₜ := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3500 η) fun c D X y₀ t => ∀ Γ Y B k β F, ConvexMeasureCellNs8 D Γ Y → (X + Y + k + 2) ^ c ≤ B → 0 ≤ β →
  ConvexMeasureNs1988 D y₀ t η Γ B (B ^ c) k β F → ∃ (r : ℕ) (z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) (w : ℕ) (v : _), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧
    Span D D.X (CoreArithmeticStepNs2 D Γ 1 k) z ∧ w ≤ (X + Y + k + 2) ^ c ∧ ArtinGaloisMemNs D Γ w v ∧ ∀ l y, SchemesCurvesNs922 D B (t 0) l → coreArithmeticDef_224 l y = y → IsMultiplicativeSpectrumPoint D B y → v y ≠ 0 →
      CoreArithmeticNs86 ((B + β + 2) ^ c) fun o : Option (Fin r) => o.elim (F 0 l y) (z y)
theorem MatrixLinearNs314.core_arithmetic_eq_lem_15082 : MatrixLinearNs314  → IsArtinGaloisExistsPred38  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs314.coe : Coe (MatrixLinearNs314 ) (IsArtinGaloisExistsPred38 ) := ⟨MatrixLinearNs314.core_arithmetic_eq_lem_15082⟩
def MatrixLinearNs486 : Prop := ∀ g, PureShimuraBounds.CoreArithmeticNs3752.ConvexMeasureNs412 (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 32) (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 g) fun M => ∀ n q p b c₁, PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 g).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 M).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 q).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 p).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 b).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 c₁))))))) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 32) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (c : ℕ) => ∀ (D : PolynomialRingsNs280) l l' r r' τ τ' B B₀ 𝒥 h_step_hyp_55064 γ φ y, D.n ≤ n → IsPolynomialRingsNeZeroPred D →
  |(matrix_linear_mem_lem_2370 D.L ℤ).det| ≤ (B : ℕ) → IsFrame D.L D.y₀ D.y₀ B₀ → ConvexMeasureNs1758 (g := g) D l r τ B q → ConvexMeasureNs1758 D l' r' τ' B q → γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 → coreArithmeticDef_224 l y = y →
  coreArithmeticDef_224 l' (arithmeticAction γ y) = arithmeticAction γ y → IsMultiplicativeSpectrumPoint D B y → MatrixLinearNs1120 B (τ y) (τ' (arithmeticAction γ y)) φ → 𝒥 y ≠ 0 → h_step_hyp_55064 (arithmeticAction γ y) ≠ 0 → (∀ T ≥ (B + 2) ^ c₁,
    coreArithmeticDef_2398 D τ B₀ p b 𝒥 y T ((T + 2) ^ c₁) ∧ coreArithmeticDef_2398 D τ' B₀ p b h_step_hyp_55064 (arithmeticAction γ y) T ((T + 2) ^ c₁)) →
  CoreArithmeticNs86 ((B + 2) ^ c) (Sum.elim (absMeasurableDef D τ' M b h_step_hyp_55064 (arithmeticAction γ y)) (D.detDef_26 (IsAbsPropPred2 D γ) y ^ p • absMeasurableDef D τ M b 𝒥 y))
theorem MatrixLinearNs486.core_arithmetic_eq_lem_15082 : MatrixLinearNs486  → IsDetAbsExistsPred2  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs486.coe : Coe (MatrixLinearNs486 ) (IsDetAbsExistsPred2 ) := ⟨MatrixLinearNs486.core_arithmetic_eq_lem_15082⟩
def MatrixLinearNs968 : Prop := IsMatrixLinearPropPred4 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 96)) (Sₜ := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664.top) ArtinGaloisNs842 PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs1934 (fun τ => (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 τ.1).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3500 τ.2)) (fun τ : ℕ × ℝ => 0 < τ.1 ∧ 0 < τ.2) fun c τ D X y₀ t => ∀ M k B T, 0 < M → 3 ∣ M →
  ∃ F, ConvexMeasureNs1988 D y₀ t τ.2 (D.core_arithmetic_eq_of_matrix_lem_476 M) B T (τ.1 * k) ((X + M + k + B + T + 2) ^ c) F
theorem MatrixLinearNs968.core_arithmetic_eq_lem_15082 : MatrixLinearNs968  → IsMatrixLinearExistsPred560  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs968.coe : Coe (MatrixLinearNs968 ) (IsMatrixLinearExistsPred560 ) := ⟨MatrixLinearNs968.core_arithmetic_eq_lem_15082⟩
def MatrixLinearNs1382 : Prop := IsMatrixLinearPropPred4 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 104)) (Sₜ := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664.top) ArtinGaloisNs842 PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs1934 PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 (fun w₀ : ℕ => 0 < w₀) fun c w₀ D X _ t => ∀ M w B, 0 < M → 3 ∣ M → w₀ ∣ w →
  ∃ (r : ℕ) (z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) (w' : ℕ) (v : _), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ Span D D.X (D.ArtinGaloisNs1316 M w) z ∧
    w' ≤ (X + M + w + 2) ^ c ∧ ArtinGaloisMemNs D (D.core_arithmetic_eq_of_matrix_lem_476 M) w' v ∧ ∀ l y, SchemesCurvesNs922 D B (t 0) l → coreArithmeticDef_224 l y = y → IsMultiplicativeSpectrumPoint D B y → v y ≠ 0 → z y ≠ 0 →
      CoreArithmeticNs86 ((X + M + w + B + 2) ^ c) (z y)
theorem MatrixLinearNs1382.core_arithmetic_eq_lem_15082 : MatrixLinearNs1382  → IsLinIndepExistsPred22  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs1382.coe : Coe (MatrixLinearNs1382 ) (IsLinIndepExistsPred22 ) := ⟨MatrixLinearNs1382.core_arithmetic_eq_lem_15082⟩
end PureShimura.MatrixLinearNs1846
