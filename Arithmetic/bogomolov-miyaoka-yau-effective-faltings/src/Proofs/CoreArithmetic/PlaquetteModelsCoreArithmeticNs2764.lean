module

public import Proofs.CoreArithmetic.PlaquetteModelsSumEq1448
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmetic32
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticEq
public import Proofs.TensorLiouville.PlaquetteModelsConvexMeasureLt
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs228
import Proofs.CoreArithmetic.CoreArithmeticNs2342CoreArithmetic2208
import Proofs.CoreArithmetic.CoreArithmeticNs2342CoreArithmeticEq

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

structure CoreArithmeticNs2764 (𝓛 : CoreArithmeticNs1872) (V : Val) (MatrixLinearNs718 : Frame) (p : CoreArithmeticNs3738)
    (y k₀ k₁ r h h₀ x h_step_hyp_31174 c₁ c m submodule_eq_lem_196 g m₁ m₃ b w coreArithmeticDef_2286 : ℕ) : Prop where
  hr : r = 1 + k₀ + (𝓛.H + 1) * k₁ + 1 + (𝓛.H + 1) * p.tensor_liouville_eq_lem
  hh : h = h₀ * 2 ^ 𝓛.T + 1
  H0 : MatrixLinearNs718.H 0 = h
  H1 : MatrixLinearNs718.H (1 + k₀ + (𝓛.H + 1) * k₁) = h
  H2 : MatrixLinearNs718.H (r - 1) = h
  Hw : ∀ j, MatrixLinearNs718.H j < 2 ^ w
  ok : V.ConvexMeasureSitesNs2 MatrixLinearNs718.D 0 r
  mvpoly_poly_eq_lem_1986 : card V.IsPolynomialRingsExistsPred124 * 2 ^ V.a ≤ 2 ^ b
  polynomial_rings_eq_lem_4406 : 2 * MatrixLinearNs718.D < 2 ^ b
  cells : 𝓛.H + 1 ≤ 2 ^ 𝓛.b
  MatrixLinearNs2180 : 10 ^ 8 ≤ 𝓛.T
  matrixLinearDef_164 : 𝓛.b ≤ 𝓛.T
  x1 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.CoreArithmeticNs966 + 1) + (h_step_hyp_31174 + 1) * (card 𝓛.coreArithmeticDef_1170 + 1)) * 𝓛.T ^ 5 ≤ x
  core_arithmetic_le_lem_5742 : x ≤ 2 ^ 𝓛.T
  faces : p.S ≤ card 𝓛.MatrixLinearNs1762
  size : 20 * x * 𝓛.T ^ 4 + (𝓛.H + 1) * (p.s + card 𝓛.MatrixLinearNs1762) +
    10 ^ 4 * 2 ^ 𝓛.l * ((h_step_hyp_31174 + 𝓛.l + 𝓛.H + 2) * card 𝓛.coreArithmeticDef_1170 + (𝓛.l + 2) * card 𝓛.coreArithmeticDef_2472) ≤ coreArithmeticDef_2286
  abelianHeightsDef_260 : (10 ^ 5 * (coreArithmeticDef_2286 + 2 ^ b) * (b + 1) ^ 3 + 1) * 2 ^ (b + 𝓛.T) + MatrixLinearNs718.D < 2 ^ w
  core_arithmetic_eq_lem_23790 : 10 ^ 7 * (10 ^ 5 * (coreArithmeticDef_2286 + 2 ^ b) * (b + 1) ^ 4 + r * (𝓛.T + r + 1) * (w + r + 1) + h₀ + card 𝓛.CoreArithmeticNs226 + 𝓛.T) ≤ y
  val_fld_2226 : 3 * x * 𝓛.T ^ 2 + (𝓛.H + 1) * p.α + 𝓛.T ≤ 2 ^ (𝓛.l + 1) * 𝓛.matrix_linear_prop_lem_860
  c1 : h / MatrixLinearNs718.D + 1 ≤ c₁
  g1 : (𝓛.k₀ + card 𝓛.coreArithmeticDef_2472 * 2 ^ (𝓛.l + 1) + card 𝓛.coreArithmeticDef_1170 * 2 ^ 𝓛.l) * 2 ^ 𝓛.T ≤ g
  val_fld_146 : card 𝓛.IsMatrixLinearExistsPred280 * (card 𝓛.PolynomialRingsNs1906 * 2 ^ (𝓛.l + 1) + submodule_eq_lem_196) * 2 ^ 𝓛.T + m₃ ≤ m₁
  val_fld_3750 : (𝓛.H + 3) * (g + m₁) ≤ c
  prop_fld_1770 : (m + p.cm) * 2 ^ 𝓛.T + h / MatrixLinearNs718.D + 1 ≤ m₃
  prop_fld_1600 : (𝓛.H + 4) * (g + m₃) + MatrixLinearNs718.s ≤ h
  acc : 64 * r * 2 ^ (card 𝓛.coreArithmeticDef_1170 * 2 ^ 𝓛.l * 2 ^ 𝓛.T) ≤ 2 ^ MatrixLinearNs718.s
  wittSubspaceDef_534 : 4 * r * (2 * (MatrixLinearNs718.D * h) + 1) ^ r * 2 ^ ((𝓛.k₀ + card 𝓛.coreArithmeticDef_2472 * 2 ^ (𝓛.l + 1)) * 2 ^ 𝓛.T) *
    (h + r + card 𝓛.coreArithmeticDef_1170 * 2 ^ 𝓛.l * 2 ^ 𝓛.T + 9) < 2 ^ MatrixLinearNs718.Δ

section
open CoreArithmeticNs2342
variable {𝓛 : CoreArithmeticNs1872} {V : Val} {MatrixLinearNs718 : Frame} {p : CoreArithmeticNs3738} {y k₀ k₁ r h h₀ x h_step_hyp_31174 c₁ c m submodule_eq_lem_196 g m₁ m₃ b w coreArithmeticDef_2286 : ℕ}
  (n : CoreArithmeticNs2764 𝓛 V MatrixLinearNs718 p y k₀ k₁ r h h₀ x h_step_hyp_31174 c₁ c m submodule_eq_lem_196 g m₁ m₃ b w coreArithmeticDef_2286)
include n

private lemma CoreArithmeticNs2764.core_arithmetic_eq_lem_23788 (hψ : 𝓛.IsInjAbsLePred4) (hn : 𝓛.AbsStruct58 h_step_hyp_31174)
    {MatrixLinearNs2108 : Fin (𝓛.H + 1) → (BitHypercube 𝓛.T → 𝓛.ConvexMeasureNs1758 ⊕ Bool × 𝓛.MatrixLinearNs1762 → F) → ConvexMeasureNs1494}
    (hB : ∀ j, IsTensorLiouvilleEqPred28 (p.s + card 𝓛.MatrixLinearNs1762) p.α (MatrixLinearNs2108 j)) :
    ∃ U : (BitHypercube 𝓛.T → 𝓛.CoreArithmeticNs226 → F) → ConvexMeasureNs1494, @TensorLiouvilleNs180 Val.witt_subspace_exists_lem_2 _ _ y U ∧ ∀ CoreArithmeticInjNs2 : CoreArithmeticNs204 𝓛 x, ∃ δ : coreArithmeticDef_2208 𝓛, ∀ xl matrixLinearDef_1328,
      abs_le_lem_984 MatrixLinearNs718.H 1 (polynomial_rings_exists_lem_6 h * U (coreArithmeticDef_66 δ xl matrixLinearDef_1328)) = propIndicator (xl = matrixLinearDef_1328) / 2 +
        abs_le_lem_984 MatrixLinearNs718.H r (polynomial_rings_exists_lem_6 h * CoreArithmeticInjNs2.sum_eq_lem_32 (IsCombinatoricsGraphIffPred16 δ) (fun j z a b => MatrixLinearNs2108 j (core_arithmetic_eq_lem_224 z a b)) xl matrixLinearDef_1328) := by
  have h_eq_hyp_9108 := (core_arithmetic_prop_lem_3258 hψ hn n.cells n.MatrixLinearNs2180 n.matrixLinearDef_164 n.x1 n.core_arithmetic_le_lem_5742 MatrixLinearNs2108 hB).mono n.size le_rfl fun _ _ => rfl
  obtain ⟨Ψ, hΨ, zmodDef_48⟩ := tensor_liouville_eq_lem_118 (by rw [n.hr]; omega) (n.H0.trans n.hh) (n.H2.trans n.H0.symm) n.Hw n.abelianHeightsDef_260
    (by have := n.polynomial_rings_eq_lem_4406; omega) (tensor_liouville_prop_lem_34 n.ok n.mvpoly_poly_eq_lem_1986 n.polynomial_rings_eq_lem_4406 h_eq_hyp_9108)
  obtain ⟨U, hU, hδ⟩ := core_arithmetic_eq_lem_21226 (h₀ := h₀) (y := y) hΨ n.val_fld_2226 (by
    have h1 := n.core_arithmetic_eq_lem_23790
    have h2 := n.MatrixLinearNs2180
    rw [mul_assoc _ _ (b + 1), ← pow_succ, show 3 + 1 = 4 from rfl]
    omega)
  refine ⟨U, hU, fun CoreArithmeticInjNs2 => (hδ CoreArithmeticInjNs2).imp fun δ H xl matrixLinearDef_1328 => ?_⟩
  have h0 := tensor_liouville_eq_lem_246 (H := MatrixLinearNs718.H) (by rw [n.H0, n.hh]; omega)
  have h1 := zmodDef_48 CoreArithmeticInjNs2 (coreArithmeticDef_66 δ xl matrixLinearDef_1328)
  simp only [core_arithmetic_eq_zero_lem_44, core_arithmetic_eq_zero_lem_28, ite_true, one_ne_zero, ite_false] at h1
  rw [n.H0] at h0 h1
  rw [H, polynomial_rings_exists_lem_6, h0, Int.cast_add, h1, n.hh, pow_succ]
  by_cases q : xl = matrixLinearDef_1328
  · simp [q]; field_simp
  · simp [q]

private lemma CoreArithmeticNs2764.split {E : (𝓛.coreArithmeticDef_382 → F) → ConvexMeasureNs1494} (hψ : 𝓛.IsInjAbsLePred4) {U : (BitHypercube 𝓛.T → 𝓛.CoreArithmeticNs226 → F) → ConvexMeasureNs1494} {CoreArithmeticInjNs2 : CoreArithmeticNs204 𝓛 x}
    (H : ∀ L : (BitHypercube 𝓛.T → 𝓛.CoreArithmeticNs226 → F) → ConvexMeasureNs1494, (∀ z, WittSubspaceNs1200 0 1 (L z)) → ∑ z, norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (L z) ≤ 2 ^ c₁ →
      TensorLiouvilleNs68 (2 * k₀ / 2 ^ MatrixLinearNs718.s) (abs_le_lem_984 MatrixLinearNs718.H 1 (∑ z, L z * U z))
        (abs_le_lem_984 MatrixLinearNs718.H (1 + k₀) (∑ z, L z * ∑ κ, propIndicator (CoreArithmeticInjNs2.good κ) * (CoreArithmeticInjNs2.sum_exists_of_abs_lem κ).val E (𝓛.coreArithmeticDef_1086 z))))
    (δ : coreArithmeticDef_2208 𝓛) (xl matrixLinearDef_1328 : 𝓛.MatrixLinearNs1282) :
    TensorLiouvilleNs68 (2 * k₀ / 2 ^ MatrixLinearNs718.s) (abs_le_lem_984 MatrixLinearNs718.H 1 (polynomial_rings_exists_lem_6 h * U (coreArithmeticDef_66 δ xl matrixLinearDef_1328))) (abs_le_lem_984 MatrixLinearNs718.H (1 + k₀)
      (polynomial_rings_exists_lem_6 h * CoreArithmeticInjNs2.sum_eq_lem_32 (IsCombinatoricsGraphIffPred16 δ) (fun _ z a b => 𝓛.abelianHeightsDef_4 (prodDef_24 E) z * propIndicator (a = b)) xl matrixLinearDef_1328)) := by
  have h1 := H (fun z => propIndicator (z = coreArithmeticDef_66 δ xl matrixLinearDef_1328) * polynomial_rings_exists_lem_6 h) (fun z => (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem.mul (matrix_linear_eq_lem_2756 h)) (by
    rw [Fintype.sum_eq_single (coreArithmeticDef_66 δ xl matrixLinearDef_1328) fun z hz => by simp [hz]]
    simpa using matrix_linear_le_lem_1800 (matrix_linear_le_lem_276 MatrixLinearNs718.matrix_linear_le_lem_2436 h) n.c1)
  simp only [mul_assoc, sum_exists_lem_338] at h1
  have hl := core_arithmetic_eq_zero_lem_28 δ xl matrixLinearDef_1328 0
  have hr := core_arithmetic_eq_zero_lem_28 δ xl matrixLinearDef_1328 1
  simp only [ite_true, one_ne_zero, ite_false] at hl hr
  rw [sum_eq_lem_1448 CoreArithmeticInjNs2 hψ n.cells, core_arithmetic_eq_zero_lem_44] at h1
  change TensorLiouvilleNs68 _ _ (abs_le_lem_984 _ _ (_ * CoreArithmeticInjNs2.sum_eq_lem_32 _ _ (𝓛.det_eq_lem_278 0 _) (𝓛.det_eq_lem_278 1 _))) at h1
  rwa [hl, hr] at h1
end

open CoreArithmeticNs2342 in
theorem core_arithmetic_prop_lem_1624 {𝓛 : CoreArithmeticNs1872} {V : Val} {MatrixLinearNs718 : Frame} {p : CoreArithmeticNs3738} {y k₀ k₁ r h h₀ x h_step_hyp_31174 c₁ c m submodule_eq_lem_196 g m₁ m₃ b w coreArithmeticDef_2286 : ℕ}
    (n : CoreArithmeticNs2764 𝓛 V MatrixLinearNs718 p y k₀ k₁ r h h₀ x h_step_hyp_31174 c₁ c m submodule_eq_lem_196 g m₁ m₃ b w coreArithmeticDef_2286) {E : (𝓛.coreArithmeticDef_382 → F) → ConvexMeasureNs1494} (hψ : 𝓛.IsInjAbsLePred4)
    (hn : 𝓛.AbsStruct58 h_step_hyp_31174) (hE : ∀ z, norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (E z) ≤ 2 ^ submodule_eq_lem_196 ∧ WittSubspaceNs1200 0 (1 + k₀) (E z))
    (ncard_abs_lt_of_card_lem : ∀ f : (BitHypercube 𝓛.T → 𝓛.CoreArithmeticNs226 → F) → ConvexMeasureNs1494, @TensorLiouvilleNs180 Val.witt_subspace_exists_lem_2 _ _ y f →
      ∃ CoreArithmeticInjNs2 : CoreArithmeticNs204 𝓛 x, ∀ L : (BitHypercube 𝓛.T → 𝓛.CoreArithmeticNs226 → F) → ConvexMeasureNs1494, (∀ z, WittSubspaceNs1200 0 1 (L z)) → ∑ z, norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (L z) ≤ 2 ^ c₁ →
        TensorLiouvilleNs68 (2 * k₀ / 2 ^ MatrixLinearNs718.s) (abs_le_lem_984 MatrixLinearNs718.H 1 (∑ z, L z * f z))
          (abs_le_lem_984 MatrixLinearNs718.H (1 + k₀) (∑ z, L z * ∑ κ, propIndicator (CoreArithmeticInjNs2.good κ) * (CoreArithmeticInjNs2.sum_exists_of_abs_lem κ).val E (𝓛.coreArithmeticDef_1086 z))))
    (cells : ∀ j : Fin (𝓛.H + 1),
      IsCoreArithmeticExistsPred160 MatrixLinearNs718 𝓛 E h (1 + k₀ + j * k₁) k₁ c m (1 + k₀ + (𝓛.H + 1) * k₁ + 1) r p) : False := by
  choose mid h_weighted_homog_hyp_12 hmid h_step_hyp_29370 using cells
  have hj : ∀ (j : Fin (𝓛.H + 1)) (k : ℕ), j * k + k ≤ (𝓛.H + 1) * k := fun j k => by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k j.2
  have hr := n.hr
  choose MatrixLinearNs2108 hB h_le_hyp_1628 h_step_hyp_35530 using fun j : Fin (𝓛.H + 1) =>
    (h_step_hyp_29370 j (1 + k₀ + (𝓛.H + 1) * k₁ + 1 + j * p.tensor_liouville_eq_lem) (by omega) (by have := hj j p.tensor_liouville_eq_lem; omega)).IsWittSubspaceLtPred2 𝓛.MatrixLinearNs1762 n.faces
  obtain ⟨U, hU, hδ⟩ := n.core_arithmetic_eq_lem_23788 hψ hn hB
  obtain ⟨CoreArithmeticInjNs2, h_prod_le_hyp_18⟩ := ncard_abs_lt_of_card_lem U hU
  obtain ⟨δ, hδ⟩ := hδ CoreArithmeticInjNs2
  have g1 := n.g1
  have val_fld_146 := n.val_fld_146
  have prop_fld_1770 := n.prop_fld_1770
  have prop_fld_1600 := n.prop_fld_1600
  rw [add_mul] at g1 prop_fld_1770
  have h_le_hyp_2098 : m * 2 ^ 𝓛.T + p.cm * 2 ^ 𝓛.T ≤ m₃ := le_of_add_le_left (le_of_add_le_left prop_fld_1770)
  have hΓ : card 𝓛.MatrixLinearNs556 ≤ 2 ^ g := core_arithmetic_le_lem_6240.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hS : card 𝓛.MatrixLinearNs1282 ≤ 2 ^ g := core_arithmetic_eq_lem_24070.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hh : (𝓛.H + 3) * (g + m₃) + m₃ + MatrixLinearNs718.s ≤ h := by
    rw [show 𝓛.H + 4 = 𝓛.H + 3 + 1 from rfl, add_mul (𝓛.H + 3)] at prop_fld_1600; omega
  have h_step_hyp_4488 : ∀ j z (a b : BitHypercube 𝓛.T → 𝓛.MatrixLinearNs1762 → F), norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (mid j z * propIndicator (a = b)) ≤ 2 ^ m₃ := fun j z a b =>
    matrix_linear_le_lem_2286 (matrix_linear_le_lem_1800 (hmid j z).1 (by omega)) (TensorLiouvilleNs178.propIndicator _)
  have h_step_hyp_55602 : ∀ j z (a b : BitHypercube 𝓛.T → 𝓛.MatrixLinearNs1762 → F), WittSubspaceNs1200 0 (1 + k₀ + j.1 * k₁ + k₁) (mid j z * propIndicator (a = b)) :=
    fun j z a b => (hmid j z).2.mul (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem
  have h_eq_hyp_7170 := core_arithmetic_prop_lem_920 CoreArithmeticInjNs2 (IsCombinatoricsGraphIffPred16 δ) h (r := r) (fun j => matrix_linear_eq_lem_6142 (h_weighted_homog_hyp_12 j)) (by omega) (by omega)
    (fun j z a b => (core_arithmetic_prop_lem_2616 (fun z => (hE z).2) z).mul (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem) h_step_hyp_55602
    (fun j z a b => matrix_linear_le_lem_2286 (matrix_linear_le_lem_1800 (core_arithmetic_le_lem_578 (fun z => (hE z).1) z) (by omega)) (TensorLiouvilleNs178.propIndicator _))
    (fun j z a b => matrix_linear_le_lem_1800 (h_step_hyp_4488 j z a b) (by omega)) (by omega) hΓ hS n.val_fld_3750
  have pure := core_arithmetic_prop_lem_596 CoreArithmeticInjNs2 (IsCombinatoricsGraphIffPred16 δ) h (i := 1 + k₀ + (𝓛.H + 1) * k₁) (by omega)
    (fun j z a b => (h_step_hyp_55602 j z a b).mono le_rfl (by have := hj j k₁; omega)) h_step_hyp_4488 (by omega) hΓ hS
    (by rw [n.H1]; omega)
  have h_eq_hyp_9200 := core_arithmetic_prop_lem_920 CoreArithmeticInjNs2 (IsCombinatoricsGraphIffPred16 δ) h (r := r) (fun j => h_step_hyp_35530 j ((𝓛.H + 3) * (g + m₃)) (by omega)) (by omega)
    hr.ge (fun j z a b => (h_step_hyp_55602 j z a b).mono le_rfl (by have := hj j k₁; omega)) (fun j z a b => (h_le_hyp_1628 j _).2) h_step_hyp_4488
    (fun j z a b => matrix_linear_le_lem_1800 (h_le_hyp_1628 j _).1 (by omega)) (by omega) hΓ hS le_rfl
  rw [← hr] at h_eq_hyp_9200
  obtain ⟨A, hA, ha, hc⟩ := matrix_abs_le_lem_16 (r := r) (fun xl matrixLinearDef_1328 => hδ xl matrixLinearDef_1328 ▸ n.split hψ h_prod_le_hyp_18 δ xl matrixLinearDef_1328) h_eq_hyp_7170 pure h_eq_hyp_9200
    (by omega)
  refine matrix_linear_not_of_matrix_abs_lem (R := 4 * r * (2 * (MatrixLinearNs718.D * h) + 1) ^ r * card 𝓛.MatrixLinearNs556) core_arithmetic_eq_lem_24070 A (hA.trans ?_) ha hc n.acc
    (core_arithmetic_le_lem_6240 (𝓛 := 𝓛) ▸ n.wittSubspaceDef_534)
  have hk : (((𝓛.H + 1) * k₁ : ℕ) : ℝ) + ((𝓛.H + 1) * p.tensor_liouville_eq_lem : ℕ) ≤ 2 * r := by exact_mod_cast (by omega)
  rw [← add_mul]
  refine (mul_le_mul_of_nonneg_right hk (by unfold Frame.ρ; positivity)).trans_eq ?_
  unfold Frame.ρ
  push_cast
  ring

end
end PlacedTensorLiouville.PlaquetteModels
