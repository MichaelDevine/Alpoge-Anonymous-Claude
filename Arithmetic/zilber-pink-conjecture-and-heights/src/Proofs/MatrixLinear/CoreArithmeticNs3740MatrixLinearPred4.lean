import Proofs.MatrixLinear.CoreArithmeticNs3740PolynomialRingsEq
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740
open Matrix Complex MvPolynomial
open W hiding ArtinGaloisNs72 IsMatrixLinearExistsPred224 IsFinrankSubmoduleMatrixEqZeroPred IsLogCardExistsPred10 IsBijExistsPred2 IsMatrixExistsPred16 SchemesCurvesNs922 IsMatrixLinearExistsPred560 IsCardSumExistsPred8 IsLinIndepExistsPred22 IsIdealPrimeExistsPred32 ArtinGaloisStruct224 IsArtinGaloisLePred64 MatrixLinearStruct282 GaloisFinrankStruct2 NormStruct12 IsNormSumProdExistsPred IsCompactNormExistsPred
open CombinatoricsGraphNs1064 (AbelianHeightsNs314 IsAbsPropPred2)
section
variable (D : PolynomialRingsNs280)
variable {D} {m k : ℕ} (ρ : Fin D.n → CoreArithmeticNs1920 m ℚ) (ψ a : CoreArithmeticNs1920 m ℚ)
end
section
variable (D : PolynomialRingsNs280)
end
def IsMatrixLinearPropPred4 (h_step_hyp_11836 : ℕ) (Sₜ : PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664) (R : ∀ D : PolynomialRingsNs280, IsPolynomialRingsEqPred490 D.n ℝ → (Fin 2 → CoreArithmeticNs1920 D.n ℚ) → Prop) (Z : ∀ D : PolynomialRingsNs280, IsPolynomialRingsEqPred490 D.n ℝ → (Fin 2 → CoreArithmeticNs1920 D.n ℚ) → PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664) {T : Type} (μ : T → PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664) (Q : T → Prop)
    (P : ℕ → T → ∀ D : PolynomialRingsNs280, ℕ → IsPolynomialRingsEqPred490 D.n ℝ → (Fin 2 → CoreArithmeticNs1920 D.n ℚ) → Prop) : Prop := ∀ D₀ y₀ t₀, R D₀ y₀ t₀ → ∀ n, PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 ((Z D₀ y₀ t₀).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n).core_arithmetic_eq_lem_264 (Sₜ))) h_step_hyp_11836 PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun c => PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 ((Z D₀ y₀ t₀).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n).core_arithmetic_eq_lem_264 (Sₜ))) h_step_hyp_11836 μ fun τ => Q τ ∧
  ∀ D ι X t, IsPolynomialRingsNeZeroPred D → D.n ≤ n → IsMatrixPrimeNormExistsPred4 D₀ D ι X X → WittSubspaceNs304 D ι t₀ t → P c τ D X (coreArithmeticDef_224 ι y₀) t
abbrev IsMatrixLinearEqPred472 (h_step_hyp_11836 : ℕ) (Sₜ : PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664) (P : ℕ → ∀ D : PolynomialRingsNs280, ℕ → IsPolynomialRingsEqPred490 D.n ℝ → (Fin 2 → CoreArithmeticNs1920 D.n ℚ) → Prop) : Prop :=
  IsMatrixLinearPropPred4 (h_step_hyp_11836 := h_step_hyp_11836) (Sₜ := Sₜ) CutOutInWeight PureShimuraBounds.CoreArithmeticNs3752.MatrixLinearNs332 (fun _ => .top) (fun _ : Unit => True) fun c _ => P c
def IsDetAbsLePred2 (h_step_hyp_11836 : ℕ) (Sₜ : PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664) (P : ℕ → PolynomialRingsNs280 → ℕ → Prop) : Prop := ∀ n, PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n).core_arithmetic_eq_lem_264 (Sₜ)) h_step_hyp_11836 PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (c : ℕ) => ∀ (D : PolynomialRingsNs280) (X : ℕ), D.n ≤ n → IsPolynomialRingsNeZeroPred D → |(matrix_linear_mem_lem_2370 D.L ℤ).det| ≤ X → P c D X
def MatrixLinearNs2126 : Prop := IsMatrixLinearEqPred472 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 40)) (Sₜ := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664.top) fun c D X y₀ _ => ∀ Z, ∀ h ∈ CoreArithmeticNs4008 D, MatrixLinearReductionNs D Z (h *ᵥ y₀) → ∃ α, MatrixLinearNs974 D ((X + Z + 2) ^ c) α ∧
  ∀ v, Z * euclid_norm_eq_lem_8 D (h *ᵥ y₀) ((artin_galois_iff_lem_86 α - h) *ᵥ v) ≤ euclid_norm_eq_lem_8 D y₀ v
theorem MatrixLinearNs2126.core_arithmetic_eq_lem_15082 : MatrixLinearNs2126  → IsBijExistsPred2  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs2126.coe : Coe (MatrixLinearNs2126 ) (IsBijExistsPred2 ) := ⟨MatrixLinearNs2126.core_arithmetic_eq_lem_15082⟩
def MatrixLinearNs700 : Prop := IsDetAbsLePred2 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 32)) (Sₜ := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664.top) fun c D X => ∀ (B : ℕ) (l : Fin 2 → CoreArithmeticNs1920 D.n ℚ) x, 0 < B → (∀ i, D.MatrixLinearNs62 D (l i) ∧ IsMatrixMatrixExistsPred24 B (l i) ∧
  coreArithmeticDef_224 (l i) x = x) → MatrixLinearReductionNs D B x → ∃ x', IsMultiplicativeSpectrumPoint D ((X + B + 2) ^ c) x' ∧ ConvexMeasureGenNs D (1 / B) x' x ∧ ∀ i, coreArithmeticDef_224 (l i) x' = x'
theorem MatrixLinearNs700.core_arithmetic_eq_lem_15082 : MatrixLinearNs700  → IsMatrixLinearExistsPred504  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs700.coe : Coe (MatrixLinearNs700 ) (IsMatrixLinearExistsPred504 ) := ⟨MatrixLinearNs700.core_arithmetic_eq_lem_15082⟩
def MatrixLinearNs1592 : Prop := IsDetAbsLePred2 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 24)) (Sₜ := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664.top) fun c D X => ∀ Γ Y B, ConvexMeasureCellNs8 D Γ Y → ∃ s : Finset (CoreArithmeticNs1920 D.n ℚ × IsPolynomialRingsEqPred490 D.n ℝ), s.card ≤ (X + Y + B + 2) ^ c ∧
  ∀ l x, D.MatrixLinearNs62 D l → IsMatrixMatrixExistsPred24 B l → coreArithmeticDef_224 l x = x → MatrixLinearReductionNs D B x → ∃ γ ∈ Γ, ∃ p ∈ s, p.1 * matrixMatrixDef_106 γ = matrixMatrixDef_106 γ * l ∧ coreArithmeticDef_224 p.1 p.2 = p.2 ∧
    ConvexMeasureGenNs D (1 / B) p.2 (arithmeticAction γ x)
theorem MatrixLinearNs1592.core_arithmetic_eq_lem_15082 : MatrixLinearNs1592  → TensorLiouvilleNs22  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs1592.coe : Coe (MatrixLinearNs1592 ) (TensorLiouvilleNs22 ) := ⟨MatrixLinearNs1592.core_arithmetic_eq_lem_15082⟩
def MatrixLinearNs2138 : Prop := IsDetAbsLePred2 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 32)) (Sₜ := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664.top) fun c D X => ∀ Γ Y l (B k κ : ℕ) f, ConvexMeasureCellNs8 D Γ Y → D.MatrixLinearNs62 D l → l * l = 1 → IsMatrixMatrixExistsPred24 B l → 0 < k → CoreArithmeticStepNs2 D Γ l k f →
  (∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), norm_integral_eq_of_measurable_lem D k f y ≤ 1) → ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), ¬ MatrixLinearReductionNs D ((X + Y + B + k + κ + 2) ^ c) y → norm_integral_eq_of_measurable_lem D k f y ≤ Real.exp (-κ)
theorem MatrixLinearNs2138.core_arithmetic_eq_lem_15082 : MatrixLinearNs2138  → IsMatrixExistsPred16  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs2138.coe : Coe (MatrixLinearNs2138 ) (IsMatrixExistsPred16 ) := ⟨MatrixLinearNs2138.core_arithmetic_eq_lem_15082⟩
def MatrixLinearNs954 : Prop := IsDetAbsLePred2 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 32)) (Sₜ := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664.top) fun c D X => ∀ (Z k : ℕ) y (b : ℂ) (ℓ : IsPolynomialRingsEqPred490 D.n ℂ →L[ℂ] ℂ), MatrixLinearReductionNs D Z y → (X + Z + 2) ^ c ≤ k → ‖b‖ ≤ 1 →
  (∀ v, ‖ℓ v‖ ^ 2 ≤ ‖star v ⬝ᵥ (D.exp_norm_exists_lem_6 y).map ofReal *ᵥ v‖) → ∃ f, D.ArtinGaloisNs1316 3 k f ∧ (∀ x ∈ D.X, norm_integral_eq_of_measurable_lem D k f x ≤ c) ∧
    ∀ x, ConvexMeasureGenNs D (1 / k) x y → ‖f x * D.detDef_26 (CombinatoricsGraphNs1064.tensorKronecker D y) x ^ k / √(CombinatoricsGraphNs1064.matrixMatrixDef_4 D y ^ k) - b - ℓ (D.co y x)‖ ≤ 1 / k ^ 3
theorem MatrixLinearNs954.core_arithmetic_eq_lem_15082 : MatrixLinearNs954  → MatrixLinearSpanNs2  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs954.coe : Coe (MatrixLinearNs954 ) (MatrixLinearSpanNs2 ) := ⟨MatrixLinearNs954.core_arithmetic_eq_lem_15082⟩
def MatrixLinearNs288 : Prop := IsDetAbsLePred2 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 40)) (Sₜ := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664.top) fun c D X => ∀ M, 0 < M → 3 ∣ M → ∃ w r, 0 < w ∧ w ≤ (X + M + 2) ^ c ∧ ∃ z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ,
  (∀ i, D.ArtinGaloisNs1316 M w (z · i)) ∧ ∀ k f, D.ArtinGaloisNs1316 M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k
theorem MatrixLinearNs288.core_arithmetic_eq_lem_15082 : MatrixLinearNs288  → IsTensorLiouvilleExistsPred30  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs288.coe : Coe (MatrixLinearNs288 ) (IsTensorLiouvilleExistsPred30 ) := ⟨MatrixLinearNs288.core_arithmetic_eq_lem_15082⟩
def MatrixLinearNs578 : Prop := IsDetAbsLePred2 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 16)) (Sₜ := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664.top) fun c D _ => ∀ M w (s : IsPolynomialRingsEqPred490 D.n ℝ → Fin (deriv_eq_zero_lem D + 1) → ℂ), 0 < M → 3 ∣ M → 0 < w → (∀ i, D.ArtinGaloisNs1316 M w (s · i)) →
  (∀ k f, D.ArtinGaloisNs1316 M (w * k) f → Int D.X Set.univ k f s) → ∀ k, c * w ≤ k → ∀ y ∈ D.X, ∀ g, D.ComplexAnalyticNs154 g → ∃ f, D.ArtinGaloisNs1316 M k f ∧ AbelianHeightsNs314 D k f ∧
    f y = g y ∧ (∀ v, D.pm D.y₀ *ᵥ v = v → matrix_eq_lem_36 D v f y = matrix_eq_lem_36 D v g y) ∧
    ∀ x ∈ D.X, MatrixLinearNs2372.ConvexMeasureNs1122 (s x) (s y) → f x = 0 ∨ ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, x = arithmeticAction γ y
theorem MatrixLinearNs578.core_arithmetic_eq_lem_15082 : MatrixLinearNs578  → IsMvpolyPolyAbsExistsPred4  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs578.coe : Coe (MatrixLinearNs578 ) (IsMvpolyPolyAbsExistsPred4 ) := ⟨MatrixLinearNs578.core_arithmetic_eq_lem_15082⟩
def MatrixLinearNs2684 : Prop := ∀ D₀, IsPolynomialRingsNeZeroPred D₀ → ∀ n, PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 D₀).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n)) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 48) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (c : ℕ) => ∀ D ι X Γ Y k j (f : Fin j → IsPolynomialRingsEqPred490 D.n ℝ → ℂ), IsPolynomialRingsNeZeroPred D → D.n ≤ n → IsMatrixPrimeNormExistsPred4 D₀ D ι X X →
  ConvexMeasureCellNs8 D Γ Y → (∀ i, CoreArithmeticStepNs2 D Γ 1 k (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) → j ≤ (X + 2) ^ c * Y * (k + 1) ^ deriv_eq_zero_lem D
theorem MatrixLinearNs2684.core_arithmetic_eq_lem_15082 : MatrixLinearNs2684  → IsCardExistsPred108  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs2684.coe : Coe (MatrixLinearNs2684 ) (IsCardExistsPred108 ) := ⟨MatrixLinearNs2684.core_arithmetic_eq_lem_15082⟩
def MatrixLinearNs2600 : Prop := ∀ w₀, 0 < w₀ → IsMatrixLinearEqPred472 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 56)) (Sₜ := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 w₀) fun c D X _ _ => ∀ M, 0 < M → 3 ∣ M → ∃ w, w₀ ∣ w ∧ ∀ r (z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ),
  LinearIndependent ℂ (fun i (y : D.X) => z y i) → Span D D.X (D.ArtinGaloisNs1316 M w) z → CoreArithmeticNs40 D M w z ((X + M + 2) ^ c)
theorem MatrixLinearNs2600.core_arithmetic_eq_lem_15082 : MatrixLinearNs2600  → ArtinGaloisStruct224  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs2600.coe : Coe (MatrixLinearNs2600 ) (ArtinGaloisStruct224 ) := ⟨MatrixLinearNs2600.core_arithmetic_eq_lem_15082⟩
def MatrixLinearNs1258 : Prop := IsMatrixLinearEqPred472 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 56)) (Sₜ := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664.top) fun c D X _ t => ∀ Γ Y k B f, ConvexMeasureCellNs8 D Γ Y → (X + Y + k + 2) ^ c ≤ B → CoreArithmeticStepNs2 D Γ 1 k f →
  (∀ l y, SchemesCurvesNs922 D B (t 0) l → coreArithmeticDef_224 l y = y → IsMultiplicativeSpectrumPoint D B y → f y = 0) → ∀ y ∈ D.X, f y = 0
theorem MatrixLinearNs1258.core_arithmetic_eq_lem_15082 : MatrixLinearNs1258  → IsExpNormExistsPred6  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs1258.coe : Coe (MatrixLinearNs1258 ) (IsExpNormExistsPred6 ) := ⟨MatrixLinearNs1258.core_arithmetic_eq_lem_15082⟩
def MatrixLinearNs594 : Prop := IsDetAbsLePred2 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 56)) (Sₜ := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664.top) fun c D X => ∀ Γ Y k f, ConvexMeasureCellNs8 D Γ Y → CoreArithmeticStepNs2 D Γ 1 k f → (∀ y, IsMultiplicativeSpectrumPoint D ((X + Y + k + 2) ^ c) y → f y = 0) →
  ∀ y ∈ D.X, f y = 0
theorem MatrixLinearNs594.core_arithmetic_eq_lem_15082 : MatrixLinearNs594  → IsMatrixLinearEqZeroPred4  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs594.coe : Coe (MatrixLinearNs594 ) (IsMatrixLinearEqZeroPred4 ) := ⟨MatrixLinearNs594.core_arithmetic_eq_lem_15082⟩
def MatrixLinearNs906 : Prop := ∀ m, PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 m) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 8) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (c : ℕ) => PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 m) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 8) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (r : ℕ) => 0 < r ∧ ∀ (β : CoreArithmeticNs1920 m ℤ) (N : ℕ), (∀ x ∈ spectrum ℂ (β.map (Int.cast : ℤ → ℂ)), x.im = 0 ∧
  0 < x.re ∧ x.re ≤ N) → ∃ (T : CoreArithmeticNs1920 r (Polynomial ℤ)) (q : ℕ), 0 < q ∧ q ≤ (N + 2) ^ c ∧ Tᵀ = T ∧
    (∀ i j, (T i j).natDegree ≤ c ∧ ∀ s, |(T i j).coeff s| ≤ (N + 2) ^ c) ∧
    (T * T).map (Polynomial.aeval β) = diagonal fun _ => q ^ 2 • β
theorem MatrixLinearNs906.core_arithmetic_eq_lem_15082 : MatrixLinearNs906  → IsPolyCoeffNatDegExistsPred10  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs906.coe : Coe (MatrixLinearNs906 ) (IsPolyCoeffNatDegExistsPred10 ) := ⟨MatrixLinearNs906.core_arithmetic_eq_lem_15082⟩
def MatrixLinearNs1318 : Prop := ∀ n, PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 48) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (c : ℕ) => ∀ (D D' : PolynomialRingsNs280) (X : ℕ), D.n ≤ n → IsPolynomialRingsNeZeroPred D → IsPolynomialRingsNeZeroPred D' → |(matrix_linear_mem_lem_2370 D'.L ℤ).det| ≤ X →
  ∃ (𝓓 : Finset (Σ E : PolynomialRingsNs280, Matrix (Fin E.n) (Fin D'.n) ℚ)) (q e : ℕ), 𝓓.card ≤ n ∧ 0 < q ∧ q ≤ (X + 2) ^ c ∧ 0 < e ∧ e ≤ n ∧
    (∀ α N, IsMatrixPrimeNormExistsPred4 D' D α N X → (∀ i k, (α i k).den ∣ N) → ∃ p ∈ 𝓓, ∃ η, p.1.MatrixLinearNs62 D η ∧ α = η * p.2 ∧ ∀ i k, (η i k).den ∣ q * N) ∧
    ∀ p ∈ 𝓓, IsPolynomialRingsNeZeroPred p.1 ∧ p.1.n = D.n ∧ IsMatrixPrimeNormExistsPred4 D' p.1 p.2 1 ((X + 2) ^ c) ∧ (∀ t' t B l' y, WittSubspaceNs304 p.1 p.2 t' t → SchemesCurvesNs922 D' B (t' 0) l' →
      coreArithmeticDef_224 l' y = y → IsMultiplicativeSpectrumPoint D' B y → ∃ l, SchemesCurvesNs922 p.1 ((X + B + 2) ^ c) (t 0) l ∧ coreArithmeticDef_224 l (coreArithmeticDef_224 p.2 y) = coreArithmeticDef_224 p.2 y ∧
        IsMultiplicativeSpectrumPoint p.1 ((X + B + 2) ^ c) (coreArithmeticDef_224 p.2 y)) ∧ ∃ j, D'.ComplexAnalyticNs154 j ∧ ∀ M w r (z : _ → Fin r → ℂ) Δ, CoreArithmeticNs40 p.1 M w z Δ →
        (∀ i, D'.ArtinGaloisNs1316 M (e * w) fun y => j y ^ w * z (coreArithmeticDef_224 p.2 y) i) ∧ ∀ M' k f, 0 < M' → D'.ArtinGaloisNs1316 M' (e * w * k) f →
          Int D'.X Set.univ k f fun y => j y ^ w • z (coreArithmeticDef_224 p.2 y)
theorem MatrixLinearNs1318.core_arithmetic_eq_lem_15082 : MatrixLinearNs1318  → IsIdealPrimeExistsPred32  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs1318.coe : Coe (MatrixLinearNs1318 ) (IsIdealPrimeExistsPred32 ) := ⟨MatrixLinearNs1318.core_arithmetic_eq_lem_15082⟩
end PureShimura.CoreArithmeticNs3740
