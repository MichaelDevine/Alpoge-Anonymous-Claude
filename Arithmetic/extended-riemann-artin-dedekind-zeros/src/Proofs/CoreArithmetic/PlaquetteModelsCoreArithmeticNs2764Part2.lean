module

public import Proofs.CoreArithmetic.PlaquetteModelsSumEq1448Part2
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmetic32Part2
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmetic3258
public import Proofs.TensorLiouville.PlaquetteModelsConvexMeasureLtPart2
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs228Part2
import Proofs.CombinatoricsGraph.CoreArithmeticNs2342CoreArithmetic2208
import Proofs.CoreArithmetic.CoreArithmeticNs2342CoreArithmeticEqPart2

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
  core_arithmetic_eq_lem_23790 : 10 ^ 7 * (10 ^ 5 * (coreArithmeticDef_2286 + 2 ^ b) * (b + 1) ^ 4 + r * (𝓛.T + r + 1) * (w + r + 1) + h₀ +
    card 𝓛.CoreArithmeticNs226 + 𝓛.T) ≤ y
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
variable {𝓛 : CoreArithmeticNs1872} {V : Val} {MatrixLinearNs718 : Frame} {p : CoreArithmeticNs3738}
  {y k₀ k₁ r h h₀ x h_step_hyp_31174 c₁ c m submodule_eq_lem_196 g m₁ m₃ b w coreArithmeticDef_2286 : ℕ}
  (n : CoreArithmeticNs2764 𝓛 V MatrixLinearNs718 p y k₀ k₁ r h h₀ x h_step_hyp_31174 c₁ c m submodule_eq_lem_196 g m₁ m₃ b w coreArithmeticDef_2286)
include n

private lemma CoreArithmeticNs2764.core_arithmetic_eq_lem_23788 (hψ : 𝓛.IsInjAbsLePred4) (hn : 𝓛.AbsStruct58 h_step_hyp_31174)
    {MatrixLinearNs2108 : Fin (𝓛.H + 1) → (BitHypercube 𝓛.T → 𝓛.ConvexMeasureNs1758 ⊕ Bool × 𝓛.MatrixLinearNs1762 → F) → ConvexMeasureNs1494}
    (hB : ∀ j, IsTensorLiouvilleEqPred28 (p.s + card 𝓛.MatrixLinearNs1762) p.α (MatrixLinearNs2108 j)) :
    ∃ U : (BitHypercube 𝓛.T → 𝓛.CoreArithmeticNs226 → F) → ConvexMeasureNs1494, @TensorLiouvilleNs180 Val.witt_subspace_exists_lem_2 _ _ y U ∧ ∀ CoreArithmeticInjNs2 : CoreArithmeticNs204 𝓛 x, ∃ δ : coreArithmeticDef_2208 𝓛, ∀ xl matrixLinearDef_1328,
      abs_le_lem_984 MatrixLinearNs718.H 1 (polynomial_rings_exists_lem_6 h * U (coreArithmeticDef_66 δ xl matrixLinearDef_1328)) = propIndicator (xl = matrixLinearDef_1328) / 2 +
        abs_le_lem_984 MatrixLinearNs718.H r (polynomial_rings_exists_lem_6 h * CoreArithmeticInjNs2.sum_eq_lem_32 (IsCombinatoricsGraphIffPred16 δ) (fun j z a b => MatrixLinearNs2108 j (core_arithmetic_eq_lem_224 z a b)) xl matrixLinearDef_1328) := by
  obtain ⟨Ψ, hΨ, h_eq_hyp_3796⟩ := tensor_liouville_eq_lem_118 (H := MatrixLinearNs718.H) (h₀ := h₀) (w := w) (by rw [n.hr]; omega)
    (n.H0.trans n.hh) (n.H2.trans n.H0.symm) n.Hw n.abelianHeightsDef_260 (by have := n.polynomial_rings_eq_lem_4406; omega)
    (tensor_liouville_prop_lem_34 n.ok n.mvpoly_poly_eq_lem_1986 n.polynomial_rings_eq_lem_4406 ((core_arithmetic_prop_lem_3258 (c := h_step_hyp_31174) hψ hn n.cells n.MatrixLinearNs2180 n.matrixLinearDef_164 n.x1 n.core_arithmetic_le_lem_5742 MatrixLinearNs2108 hB).mono
      n.size le_rfl fun _ _ => rfl))
  obtain ⟨U, hU, combinatoricsGraphDef_120⟩ := core_arithmetic_eq_lem_21226 (h₀ := h₀) (y := y) hΨ n.val_fld_2226
    (by
      have := n.core_arithmetic_eq_lem_23790; have := n.MatrixLinearNs2180
      rw [show 10 ^ 5 * (coreArithmeticDef_2286 + 2 ^ b) * (b + 1) ^ 3 * (b + 1) =
        10 ^ 5 * (coreArithmeticDef_2286 + 2 ^ b) * (b + 1) ^ 4 by ring]
      omega)
  refine ⟨U, hU, fun CoreArithmeticInjNs2 => ?_⟩
  obtain ⟨δ, hδ⟩ := combinatoricsGraphDef_120 CoreArithmeticInjNs2
  refine ⟨δ, fun xl matrixLinearDef_1328 => ?_⟩
  have hs : polynomial_rings_exists_lem_6 h = tensorLiouvilleDef_130 (Finsupp.single 0 (MatrixLinearNs718.H 0 : ℤ)) := by rw [n.H0]; rfl
  rw [hδ, hs, tensor_liouville_eq_lem_246 (by rw [n.H0, n.hh]; omega), ← hs]
  push_cast
  rw [h_eq_hyp_3796, core_arithmetic_eq_zero_lem_28, core_arithmetic_eq_zero_lem_28, if_pos rfl, if_neg one_ne_zero, core_arithmetic_eq_zero_lem_44, ← hs, n.H0, n.hh,
    pow_succ]
  by_cases hx : xl = matrixLinearDef_1328 <;> simp [hx] <;> field_simp <;> ring

private lemma CoreArithmeticNs2764.split {E : (𝓛.coreArithmeticDef_382 → F) → ConvexMeasureNs1494} (hψ : 𝓛.IsInjAbsLePred4) {U : (BitHypercube 𝓛.T → 𝓛.CoreArithmeticNs226 → F) → ConvexMeasureNs1494}
    {CoreArithmeticInjNs2 : CoreArithmeticNs204 𝓛 x}
    (H : ∀ L : (BitHypercube 𝓛.T → 𝓛.CoreArithmeticNs226 → F) → ConvexMeasureNs1494, (∀ z, WittSubspaceNs1200 0 1 (L z)) → ∑ z, norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (L z) ≤ 2 ^ c₁ →
      TensorLiouvilleNs68 (2 * k₀ / 2 ^ MatrixLinearNs718.s) (abs_le_lem_984 MatrixLinearNs718.H 1 (∑ z, L z * U z))
        (abs_le_lem_984 MatrixLinearNs718.H (1 + k₀) (∑ z, L z * ∑ κ, propIndicator (CoreArithmeticInjNs2.good κ) * (CoreArithmeticInjNs2.sum_exists_of_abs_lem κ).val E (𝓛.coreArithmeticDef_1086 z))))
    (δ : coreArithmeticDef_2208 𝓛) (xl matrixLinearDef_1328 : 𝓛.MatrixLinearNs1282) :
    TensorLiouvilleNs68 (2 * k₀ / 2 ^ MatrixLinearNs718.s) (abs_le_lem_984 MatrixLinearNs718.H 1 (polynomial_rings_exists_lem_6 h * U (coreArithmeticDef_66 δ xl matrixLinearDef_1328))) (abs_le_lem_984 MatrixLinearNs718.H (1 + k₀)
      (polynomial_rings_exists_lem_6 h * CoreArithmeticInjNs2.sum_eq_lem_32 (IsCombinatoricsGraphIffPred16 δ) (fun _ z a b => 𝓛.abelianHeightsDef_4 (prodDef_24 E) z * propIndicator (a = b)) xl matrixLinearDef_1328)) := by
  have hL := H (fun z => propIndicator (z = coreArithmeticDef_66 δ xl matrixLinearDef_1328) * polynomial_rings_exists_lem_6 h)
    (fun z => (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem.mul (matrix_linear_eq_lem_2756 h))
    (by
      rw [Finset.sum_eq_single (coreArithmeticDef_66 δ xl matrixLinearDef_1328) (fun z _ hz => by simp [core_arithmetic_eq_zero_lem_742 hz]) (by simp)]
      simpa using matrix_linear_le_lem_1800 (matrix_linear_le_lem_276 MatrixLinearNs718.matrix_linear_le_lem_2436 h) n.c1)
  simp only [mul_assoc, sum_exists_lem_338] at hL
  rw [sum_eq_lem_1448 CoreArithmeticInjNs2 hψ n.cells E] at hL
  have e (s : F) : (fun g p => 𝓛.coreArithmeticDef_1086 (coreArithmeticDef_66 δ xl matrixLinearDef_1328) (g, .inl p.1) (Fin.cons s p.2)) =
      if s = 0 then xl else matrixLinearDef_1328 := core_arithmetic_eq_zero_lem_28 δ xl matrixLinearDef_1328 s
  rwa [e, e, if_pos rfl, if_neg one_ne_zero] at hL
end

open CoreArithmeticNs2342 in
theorem core_arithmetic_prop_lem_1624 {𝓛 : CoreArithmeticNs1872} {V : Val} {MatrixLinearNs718 : Frame} {p : CoreArithmeticNs3738}
    {y k₀ k₁ r h h₀ x h_step_hyp_31174 c₁ c m submodule_eq_lem_196 g m₁ m₃ b w coreArithmeticDef_2286 : ℕ}
    (n : CoreArithmeticNs2764 𝓛 V MatrixLinearNs718 p y k₀ k₁ r h h₀ x h_step_hyp_31174 c₁ c m submodule_eq_lem_196 g m₁ m₃ b w coreArithmeticDef_2286) {E : (𝓛.coreArithmeticDef_382 → F) → ConvexMeasureNs1494}
    (hψ : 𝓛.IsInjAbsLePred4)
    (hn : 𝓛.AbsStruct58 h_step_hyp_31174) (hE : ∀ z, norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (E z) ≤ 2 ^ submodule_eq_lem_196 ∧ WittSubspaceNs1200 0 (1 + k₀) (E z))
    (ncard_abs_lt_of_card_lem : ∀ f : (BitHypercube 𝓛.T → 𝓛.CoreArithmeticNs226 → F) → ConvexMeasureNs1494, @TensorLiouvilleNs180 Val.witt_subspace_exists_lem_2 _ _ y f →
      ∃ CoreArithmeticInjNs2 : CoreArithmeticNs204 𝓛 x, ∀ L : (BitHypercube 𝓛.T → 𝓛.CoreArithmeticNs226 → F) → ConvexMeasureNs1494, (∀ z, WittSubspaceNs1200 0 1 (L z)) →
        ∑ z, norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (L z) ≤ 2 ^ c₁ →
        TensorLiouvilleNs68 (2 * k₀ / 2 ^ MatrixLinearNs718.s) (abs_le_lem_984 MatrixLinearNs718.H 1 (∑ z, L z * f z))
          (abs_le_lem_984 MatrixLinearNs718.H (1 + k₀) (∑ z, L z * ∑ κ, propIndicator (CoreArithmeticInjNs2.good κ) * (CoreArithmeticInjNs2.sum_exists_of_abs_lem κ).val E (𝓛.coreArithmeticDef_1086 z))))
    (cells : ∀ j : Fin (𝓛.H + 1),
      IsCoreArithmeticExistsPred160 MatrixLinearNs718 𝓛 E h (1 + k₀ + j * k₁) k₁ c m (1 + k₀ + (𝓛.H + 1) * k₁ + 1) r p) : False := by
  unfold IsCoreArithmeticExistsPred160 at cells
  choose mid hR hM hB using cells
  have hj (j : Fin (𝓛.H + 1)) k : j * k + k ≤ (𝓛.H + 1) * k := by nlinarith [j.2]
  have := n.prop_fld_1770; have := n.val_fld_146; have := n.prop_fld_1600; have := Nat.zero_le (h / MatrixLinearNs718.D); have := n.hr
  have h_ne_zero_hyp_872 := fun j : Fin (𝓛.H + 1) => (hB j (1 + k₀ + (𝓛.H + 1) * k₁ + 1 + j * p.tensor_liouville_eq_lem)
    (Nat.le_add_right _ _) (by have := hj j p.tensor_liouville_eq_lem; omega)).IsWittSubspaceLtPred2 𝓛.MatrixLinearNs1762 n.faces
  choose MatrixLinearNs2108 h_step_hyp_42998 h_le_hyp_1628 h_subset_hyp_210 using h_ne_zero_hyp_872
  obtain ⟨U, hU, h_mem_hyp_2146⟩ := n.core_arithmetic_eq_lem_23788 hψ hn h_step_hyp_42998
  obtain ⟨CoreArithmeticInjNs2, h_prod_le_hyp_18⟩ := ncard_abs_lt_of_card_lem U hU
  obtain ⟨δ, hδ⟩ := h_mem_hyp_2146 CoreArithmeticInjNs2
  have hT := Nat.mul_le_mul (Nat.le_add_right m p.cm) (le_refl (2 ^ 𝓛.T))
  have hT' := Nat.mul_le_mul (Nat.le_add_left p.cm m) (le_refl (2 ^ 𝓛.T))
  have complex_analytic_lt_lem_12 : (𝓛.H + 4) * (g + m₃) = (𝓛.H + 3) * (g + m₃) + (g + m₃) := by ring
  have hg : card 𝓛.MatrixLinearNs556 ≤ 2 ^ g :=
    core_arithmetic_le_lem_6240 ▸ Nat.pow_le_pow_right two_pos
      ((Nat.mul_le_mul (Nat.le_add_right _ _) le_rfl).trans n.g1)
  have hS : card 𝓛.MatrixLinearNs1282 ≤ 2 ^ g :=
    core_arithmetic_eq_lem_24070 ▸ Nat.pow_le_pow_right two_pos
      ((Nat.mul_le_mul (Nat.le_add_left _ _) le_rfl).trans n.g1)
  have nm : ∀ k, m * 2 ^ 𝓛.T ≤ k → ∀ j z (a b : BitHypercube 𝓛.T → 𝓛.MatrixLinearNs1762 → F),
      norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (mid j z * propIndicator (a = b)) ≤ 2 ^ k := fun k hk j z a b =>
    matrix_linear_le_lem_2286 (matrix_linear_le_lem_1800 (hM j z).1 hk) (TensorLiouvilleNs178.propIndicator _)
  obtain ⟨A, h_step_hyp_28524, h_log_hyp_526, h_step_hyp_34548⟩ := matrix_abs_le_lem_16 (r := r)
    (fun xl matrixLinearDef_1328 => by have := n.split hψ h_prod_le_hyp_18 δ xl matrixLinearDef_1328; rwa [hδ, n.hr] at this)
    (core_arithmetic_prop_lem_920 CoreArithmeticInjNs2 (IsCombinatoricsGraphIffPred16 δ) h (r := r) (fun j => matrix_linear_eq_lem_6142 (hR j)) (by omega) (by omega)
      (fun j z a b => (core_arithmetic_prop_lem_2616 (fun z => (hE z).2) z).mul (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem)
      (fun j z a b => (hM j z).2.mul (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem)
      (fun j z a b => matrix_linear_le_lem_2286 (matrix_linear_le_lem_1800 (core_arithmetic_le_lem_578 (fun z => (hE z).1) z) (by omega))
        (TensorLiouvilleNs178.propIndicator _)) (nm _ (by omega)) (by omega) hg hS n.val_fld_3750)
    (core_arithmetic_prop_lem_596 CoreArithmeticInjNs2 (IsCombinatoricsGraphIffPred16 δ) h (by omega)
      (fun j z a b => ((hM j z).2.mono le_rfl (by have := hj j k₁; omega)).mul (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem)
      (nm m₃ (by omega)) (by omega) hg hS (by rw [n.H1]; omega))
    (core_arithmetic_prop_lem_920 CoreArithmeticInjNs2 (IsCombinatoricsGraphIffPred16 δ) h (fun j => h_subset_hyp_210 j ((𝓛.H + 3) * (g + m₃)) (by omega)) (by omega) n.hr.ge
      (fun j z a b => ((hM j z).2.mono le_rfl (by have := hj j k₁; omega)).mul (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem)
      (fun j z a b => (h_le_hyp_1628 j _).2)
      (nm m₃ (by omega))
      (fun j z a b => matrix_linear_le_lem_1800 (h_le_hyp_1628 j _).1 (by omega)) (by omega) hg hS le_rfl)
    (by omega)
  refine matrix_linear_not_of_matrix_abs_lem core_arithmetic_eq_lem_24070 A (h_step_hyp_28524.trans ?_) h_log_hyp_526 h_step_hyp_34548 n.acc n.wittSubspaceDef_534
  unfold Frame.ρ; rw [← add_mul]
  refine (mul_le_mul_of_nonneg_right (c := 2 * (r : ℝ)) (by norm_cast; omega)
    (by positivity)).trans (le_of_eq ?_)
  rw [core_arithmetic_le_lem_6240]; push_cast; ring
end
end PlacedTensorLiouville.PlaquetteModels
