import Proofs.MatrixLinear.CoreArithmeticNs3740CardIff18
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.CoreArithmeticNs3740MatrixLinearLe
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
open Metric Filter Topology
def MatrixLinearNs180 : Prop := ∀ n, PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 8) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (c : ℕ) => ∀ (B : ℕ) (R : Set (IsPolynomialRingsEqPred490 n ℤ)), (∀ r ∈ R, ∀ i, |r i| ≤ B) → ∃ v : Fin n → IsPolynomialRingsEqPred490 n ℤ,
  (∀ j, (∀ i, |v j i| ≤ (B + 2) ^ c) ∧ ∀ r ∈ R, r ⬝ᵥ v j = 0) ∧ (∀ x : IsPolynomialRingsEqPred490 n ℝ, (∀ r ∈ R, card_iff_lem_18 r ⬝ᵥ x = 0) →
    x ∈ Submodule.span ℝ (Set.range fun j => card_iff_lem_18 (v j))) ∧ ∀ K : CoreArithmeticNs1920 n ℤ, (∀ i j, |K i j| ≤ B) → Kᵀ = K →
    (∀ x, (∀ r ∈ R, r ⬝ᵥ x = 0) → (∀ j, x ⬝ᵥ K *ᵥ v j = 0) → x = 0) → ∃ N : ℕ, 0 < N ∧ N ≤ (B + 2) ^ c ∧
      ∀ a : IsPolynomialRingsEqPred490 n ℤ, ∃ b, (∀ r ∈ R, r ⬝ᵥ b = 0) ∧ ∀ j, (N • a - b) ⬝ᵥ K *ᵥ v j = 0
theorem MatrixLinearNs180.core_arithmetic_eq_lem_15082 : MatrixLinearNs180  → CardStruct10  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs180.coe : Coe (MatrixLinearNs180 ) (CardStruct10 ) := ⟨MatrixLinearNs180.core_arithmetic_eq_lem_15082⟩
def MatrixLinearNs152 : Prop := IsMatrixLinearLePred152 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 8)) (Sₜ := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664.top) fun c D => ∀ x ∈ D.X, ∀ v, c * derivDef_10 D x v ≤ 1 → ∃ x' ∈ D.X, derivDef_10 D x x' ≤ c * derivDef_10 D x v ∧
  (∀ y ∈ D.X, ad D.L ℝ v *ᵥ y = 0 ↔ y = x') ∧ ∀ w, ad D.L ℝ v *ᵥ w = 0 → ad D.L ℝ x' *ᵥ w = 0
theorem MatrixLinearNs152.core_arithmetic_eq_lem_15082 : MatrixLinearNs152  → MvpolyPolyCoeffStruct26  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs152.coe : Coe (MatrixLinearNs152 ) (MvpolyPolyCoeffStruct26 ) := ⟨MatrixLinearNs152.core_arithmetic_eq_lem_15082⟩
def IsMatrixLinearEqPred456 : Prop := MatrixLinearNs1174 → MatrixLinearNs1074 → MatrixLinearNs180 → MatrixLinearNs152 → MatrixLinearNs700
def IsMatrixLinearEqPred660 : Prop := MatrixLinearNs1174 → MatrixLinearNs1074 → MatrixLinearNs1592
def MatrixLinearNs2198 : Prop := ∀ (ι : Type) [Fintype ι], PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 (Fintype.card ι)) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 8) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (c₀ : ℕ) => ∀ C : ℕ, PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 (Fintype.card ι)).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 C)) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 8) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (e : Fin c₀ → ℕ) => ∀ (τ : ℝ) (l : ι → ℝ), 0 < τ →
  ∃ (s : Fin c₀) (a : ι → ℤ) (φ : ι → ℝ), 0 < e s ∧ (∀ i, |l i - φ i| ≤ e s * τ) ∧ ∀ m : ι → ℤ, ∑ i, |m i| ≤ 4 →
    (∑ i, m i * a i = 0 → ∑ i, m i * φ i = 0) ∧ (0 < ∑ i, m i * a i → C * e s * τ ≤ ∑ i, m i * φ i)
theorem MatrixLinearNs2198.core_arithmetic_eq_lem_15082 : MatrixLinearNs2198  → AbsSumStruct12  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs2198.coe : Coe (MatrixLinearNs2198 ) (AbsSumStruct12 ) := ⟨MatrixLinearNs2198.core_arithmetic_eq_lem_15082⟩
def MatrixLinearNs1356 : Prop := ∀ n, PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 24) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (c₀ : ℕ) => ∀ C : ℕ, IsDetAbsLePred2 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 24)) (Sₜ := (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 C)) fun c D X => D.n ≤ n → ∃ 𝒯 : Finset ℕ, 𝒯.card ≤ c₀ ∧ ∀ y ∈ D.X, ∃ T ∈ 𝒯,
  X + 2 ≤ T ∧ T ≤ (X + 2) ^ c ∧ ∃ y₁ h, MatrixLinearNs1282 D T C y y₁ h
theorem MatrixLinearNs1356.core_arithmetic_eq_lem_15082 : MatrixLinearNs1356  → IsCardExistsPred132  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs1356.coe : Coe (MatrixLinearNs1356 ) (IsCardExistsPred132 ) := ⟨MatrixLinearNs1356.core_arithmetic_eq_lem_15082⟩
def IsMatrixLinearEqPred1634 : Prop := MatrixLinearNs1174 → MatrixLinearNs2198 → MatrixLinearNs1356
def MatrixLinearNs1252 : Prop := IsMatrixLinearLePred152 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 8)) (Sₜ := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664.top) fun c D => ∀ T C y y₁ h t, c ≤ C → MatrixLinearNs1282 D T C y y₁ h → CoreArithmeticNs1730 D (artin_galois_iff_lem_86 t) → IsMatrixMatrixExistsPred24 T t → coreArithmeticDef_224 t y = y → coreArithmeticDef_224 t h = h
theorem MatrixLinearNs1252.core_arithmetic_eq_lem_15082 : MatrixLinearNs1252  → IsMatrixLinearLePred136  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs1252.coe : Coe (MatrixLinearNs1252 ) (IsMatrixLinearLePred136 ) := ⟨MatrixLinearNs1252.core_arithmetic_eq_lem_15082⟩
def MatrixLinearNs1898 : Prop := IsMatrixLinearLePred152 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 8)) (Sₜ := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664.top) fun c D => ∀ T C y y₁ h s τ κ, 0 < C → MatrixLinearNs1282 D T C y y₁ h → Lie.ArtinGaloisNs1316 D.L y₁ h (s := s) τ κ →
  (∀ j, C * Real.log T ≤ τ j) ∧ (∀ μ : ℝ, ∃ S : Set (IsPolynomialRingsEqPred490 D.n ℤ), (∀ v ∈ S, euclid_norm_eq_lem_8 D y₁ (card_iff_lem_18 v) ≤ T ^ c) ∧
    ⨆ ν ≥ μ, Module.End.eigenspace (ad D.L ℝ (∑ j, κ j)).mulVecLin ν = Submodule.span ℝ (card_iff_lem_18 '' S)) ∧
  (∃ b : D.MatrixLinearNs1498, CombinatoricsGraphNs1064.SubmoduleStruct68 b y₁ (∑ j, κ j) ∧ ∀ j, euclid_norm_eq_lem_8 D y₁ (card_iff_lem_18 (b.N j)) ≤ T ^ c) ∧ ∀ t, 0 < s → CoreArithmeticNs1730 D (artin_galois_iff_lem_86 t) → t * t = 1 → IsMatrixMatrixExistsPred24 T t →
    coreArithmeticDef_224 t y₁ = y₁ → coreArithmeticDef_224 t h = h → ∃ (a : D.MatrixLinearNs1498) (j : Fin a.m), coreArithmeticDef_224 t (card_iff_lem_18 (a.N j)) = card_iff_lem_18 (a.N j) ∧ T ^ C * euclid_norm_eq_lem_8 D y (card_iff_lem_18 (a.N j)) ≤ T ^ c
theorem MatrixLinearNs1898.core_arithmetic_eq_lem_15082 : MatrixLinearNs1898  → IsSubmoduleLogSumExistsPred  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs1898.coe : Coe (MatrixLinearNs1898 ) (IsSubmoduleLogSumExistsPred ) := ⟨MatrixLinearNs1898.core_arithmetic_eq_lem_15082⟩
def MatrixLinearNs1016 : Prop := IsDetAbsLePred2 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 32)) (Sₜ := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664.top) fun c D X => ∀ B l y, D.MatrixLinearNs62 D l → IsMatrixMatrixExistsPred24 B l → y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l) → ∃ y₁ ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l),
  MatrixLinearReductionNs D ((X + B + 2) ^ c) y₁ ∧ ∀ Z, MatrixLinearReductionNs D Z y → derivDef_10 D y₁ y ≤ (X + B + Z + 2) ^ c
theorem MatrixLinearNs1016.core_arithmetic_eq_lem_15082 : MatrixLinearNs1016  → IsMatrixLinearExistsPred208  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs1016.coe : Coe (MatrixLinearNs1016 ) (IsMatrixLinearExistsPred208 ) := ⟨MatrixLinearNs1016.core_arithmetic_eq_lem_15082⟩
def IsMatrixLinearEqPred572 : Prop := MatrixLinearNs1174 → MatrixLinearNs1356 → MatrixLinearNs1252 → MatrixLinearNs1016
def MatrixLinearNs432 : Prop := IsMatrixLinearLePred152 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 8)) (Sₜ := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664.top) fun c D => ∀ (a : D.MatrixLinearNs1498) (j : Fin a.m) (s : ℝ), ∀ y ∈ D.X, 0 < s → c * s ^ 2 * euclid_norm_eq_lem_8 D y (card_iff_lem_18 (a.N j)) ≤ 1 →
  ∃ (β : ℂ → IsPolynomialRingsEqPred490 D.n ℝ) (p : ℝ → ℝ), Tendsto p atTop atTop ∧ 1 / 2 ≤ p (-s) ∧
    (∀ f, D.ComplexAnalyticNs154 f → DifferentiableOn ℂ (fun z => f (β z)) {z | -2 * s < z.im}) ∧ ∀ z : ℂ, -2 * s < z.im →
      D.SchemesCurvesNs116 (a.sumDef_266 (Pi.single j z)) y (β z) ∧ matrixMatrixDef_4 D (β z) * ‖D.detDef_26 (D.e2 (a.sumDef_266 (Pi.single j z))) y‖ ^ 2 = p z.im * matrixMatrixDef_4 D y
theorem MatrixLinearNs432.core_arithmetic_eq_lem_15082 : MatrixLinearNs432  → IsPolynomialRingsFrequentlyPred  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs432.coe : Coe (MatrixLinearNs432 ) (IsPolynomialRingsFrequentlyPred ) := ⟨MatrixLinearNs432.core_arithmetic_eq_lem_15082⟩
def IsMatrixLinearEqPred114 : Prop := ArtinGaloisNs3102 → MatrixLinearNs1356 → MatrixLinearNs1252 → MatrixLinearNs1898 → IsDiffOnDiffTendstoLePred → MatrixLinearNs432 → MatrixLinearNs2138
def MatrixLinearNs1218 : Prop := IsMatrixLinearLePred152 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 8)) (Sₜ := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664.top) fun c D => ∀ M a k h (C : ℝ), 0 < M → 3 ∣ M → D.ComplexAnalyticNs154 h → (∀ y ∈ D.X, ‖h y‖ ≤ C * (1 + ‖y‖) ^ a) →
  c * (a + 1) ≤ k → D.ArtinGaloisNs1316 M k (AbelianHeightsNs16.sumDef_340 D (D.core_arithmetic_eq_of_matrix_lem_476 M) k h) ∧ AbelianHeightsNs314 D k (AbelianHeightsNs16.sumDef_340 D (D.core_arithmetic_eq_of_matrix_lem_476 M) k h) ∧ ∀ y ∈ D.X, ∀ v, D.pm D.y₀ *ᵥ v = v →
    HasSum (fun γ : D.core_arithmetic_eq_of_matrix_lem_476 M => matrix_eq_lem_36 D v (CombinatoricsGraphNs1064.idealIdealDef D γ.1 k h) y) (matrix_eq_lem_36 D v (AbelianHeightsNs16.sumDef_340 D (D.core_arithmetic_eq_of_matrix_lem_476 M) k h) y)
theorem MatrixLinearNs1218.core_arithmetic_eq_lem_15082 : MatrixLinearNs1218  → IsHasSumNormLePred2  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs1218.coe : Coe (MatrixLinearNs1218 ) (IsHasSumNormLePred2 ) := ⟨MatrixLinearNs1218.core_arithmetic_eq_lem_15082⟩
def MatrixLinearNs170 : Prop := ∀ D₀, IsPolynomialRingsNeZeroPred D₀ → ∀ n, PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 D₀).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n)) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 40) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (c : ℕ) => ∀ D ι X k j (f : Fin j → IsPolynomialRingsEqPred490 D.n ℝ → ℂ), IsPolynomialRingsNeZeroPred D → D.n ≤ n → IsMatrixPrimeNormExistsPred4 D₀ D ι X X →
  (∀ i, D.ArtinGaloisNs1316 3 k (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) → j ^ 2 ≤ (X + 2) ^ c * (k + 1) ^ (2 * deriv_eq_zero_lem D + 1)
theorem MatrixLinearNs170.core_arithmetic_eq_lem_15082 : MatrixLinearNs170  → IsLinIndepExistsPred12  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixLinearNs170.coe : Coe (MatrixLinearNs170 ) (IsLinIndepExistsPred12 ) := ⟨MatrixLinearNs170.core_arithmetic_eq_lem_15082⟩
def IsMatrixLinearEqPred234 : Prop := ArtinGaloisNs3102 → ArtinGaloisStruct496 → IsPolynomialRingsIffPred → MatrixLinearNs1174 → MatrixLinearNs936 → IsArtinGaloisExistsPred328 → MatrixLinearNs1016 → MatrixLinearNs2138 → WittSubspaceNs386 → MatrixLinearNs954 → MatrixLinearNs1592 → MatrixLinearNs170
end PureShimura.CoreArithmeticNs3740
