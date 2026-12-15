module

public import Proofs.CombinatoricsGraph.PlaquetteModelsCombinatoricsGraph322
import Proofs.CoreArithmetic.CoreArithmeticNs3254CoreArithmeticEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs3254CoreArithmeticNe
import Proofs.CoreArithmetic.CoreArithmeticNs3254CoreArithmeticEq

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
variable [Val]

abbrev convexMeasureDef_52 (J WittSubspaceNs754 : Type) (x w : ℕ) := J × ((Bool ⊕ WittSubspaceNs754) ⊕ CoreArithmeticNs1946 x w) ⊕ Bool × J × CoreArithmeticNs1946 x w

def PolynomialRingsNs2242 (D i : ℕ) (p : TensorLiouvilleNs32) (x w s C : ℕ) : Prop := ∀ (J WittSubspaceNs754 : Type) [Fintype J] [Fintype WittSubspaceNs754] (N k τ : ℕ),
  card J ≤ N → N ≤ 2 ^ k → card WittSubspaceNs754 ≤ τ → 2 * k ≤ τ → C * (τ + 1) ≤ w →
  ∃ (A₁ A₂ J' CoreArithmeticNs2402 MatrixLinearNs1586 : Type) (_ : Fintype A₁) (_ : Fintype A₂) (_ : Fintype J') (_ : Fintype CoreArithmeticNs2402) (_ : Fintype MatrixLinearNs1586)
    (F₁ : (convexMeasureDef_52 J WittSubspaceNs754 x w → F) → (A₁ → F) → ConvexMeasureNs1494) (PolynomialRingsNs2010 : ((convexMeasureDef_52 J WittSubspaceNs754 x w ⊕ A₁) ⊕ A₂ → F) → ConvexMeasureNs1494)
    (r : ((convexMeasureDef_52 J WittSubspaceNs754 x w ⊕ A₁) ⊕ A₂ → F) → J' × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F)
    (f₁ : Bool → CoreArithmeticNs2402 → A₁) (f₂ : Bool → CoreArithmeticNs2402 → A₂) (nm : ((convexMeasureDef_52 J WittSubspaceNs754 x w ⊕ A₁) ⊕ A₂ → F) → MatrixLinearNs1586 → F),
    card A₁ + card A₂ ≤ C * N * w ∧ card J' ≤ 100 * (x + 2) ^ 2 * N ∧ card CoreArithmeticNs2402 ≤ C * N ∧ card MatrixLinearNs1586 ≤ C * N * (τ + 1) ∧
    TensorLiouvilleNs122 (C * N * (s + w)) PolynomialRingsNs2010 ∧ (∀ z, WittSubspaceNs1200 i (i + 2) (PolynomialRingsNs2010 z) ∧ norm_integral_eq_of_measurable_lem D (PolynomialRingsNs2010 z) ≤ 2 ^ (C * N * (s + w))) ∧
    (∀ j, LinearRecurrenceNs152 (r · j)) ∧
    ConvexMeasureNs88 D i p N (C * N * w) (fun z : convexMeasureDef_52 J WittSubspaceNs754 x w → F => CoreArithmeticInjNs2 (fun j => z (.inl j)) *
      propIndicator (∀ j, z (.inr (false, j)) = z (.inr (true, j)))) F₁ (fun _ a c => wt fun j => a (f₁ c j)) ∧
    ConvexMeasureNs88 D (i + 1) p (C * N) (C * N * (s + w)) (fun z : (convexMeasureDef_52 J WittSubspaceNs754 x w → F) × (A₁ → F) => F₁ z.1 z.2)
      (fun z a => PolynomialRingsNs2010 (Sum.elim (Sum.elim z.1 z.2) a) * CoreArithmeticInjNs2 (r (Sum.elim (Sum.elim z.1 z.2) a)))
      (fun _ a c => wt fun j => a (f₂ c j)) ∧
    (∀ z z', nm z = nm z' → (∀ j, r z (j, .inl (.inl true)) = r z' (j, .inl (.inl true))) ∧
      ∀ c j, z (.inl (.inr (f₁ c j))) = z' (.inl (.inr (f₁ c j))) ∧ z (.inr (f₂ c j)) = z' (.inr (f₂ c j))) ∧
    ∀ ν, ∃ b : Bool → ℝ, (∀ h, CutOutInWeight (Sum.elim (fun _ => false) fun q : Bool × J × CoreArithmeticNs1946 x w => q.1 == h) (b h)
        fun z : convexMeasureDef_52 J WittSubspaceNs754 x w → F => ∑ a₁, ∑ a₂, propIndicator (nm (Sum.elim (Sum.elim z a₁) a₂) = ν) *
          (PolynomialRingsNs2010 (Sum.elim (Sum.elim z a₁) a₂) * CoreArithmeticInjNs2 (r (Sum.elim (Sum.elim z a₁) a₂)))) ∧
      ∀ z, nm z = ν → PolynomialRingsNs2010 z * CoreArithmeticInjNs2 (r z) ≠ 0 → b false + b true ≤ 2 * (card J * (x * w)) + 9 * N * w -
        wt (fun j => r z (j, .inl (.inl true))) * w / 4 + 2 * (x + 2) * w *
          ∑ c, (wt (fun j => z (.inl (.inr (f₁ c j)))) + wt fun j => z (.inr (f₂ c j)) : ℕ)

open CoreArithmeticNs3254 in
theorem core_arithmetic_exists_lem_202 (x C₁ : ℕ) : ∃ C, ∀ (V : Val) (D i : ℕ) (p : TensorLiouvilleNs32) (w s : ℕ), IsCoreArithmeticExistsPred264 D i p x w s →
    (∀ x' ≤ x + 1, ArtinGaloisNs3102 D (i + 1) p (x + 1) x' w s (2 * (x + 2)) C₁) → PolynomialRingsNs2242 D i p x w s C := by
  refine ⟨2000 * (x + 2) ^ 2 * (C₁ + 1),
    fun V D i p w s ⟨A, r1, r2, matrix_linear_le_lem_238, matrix_linear_le_lem_1950, val_fld_864, prop_fld_2136⟩ tr J WittSubspaceNs754 _ _ N k τ matrix_eq_zero_lem_168 hN hT hk hw => ?_⟩
  have q := core_arithmetic_le_lem_6322 (x := x)
  have c1 : 3 * x + 8 + C₁ ≤ 2000 * (x + 2) ^ 2 * (C₁ + 1) := by nlinarith [Nat.mul_le_mul_right C₁ q]
  have c2 : 100 * (x + 2) ^ 2 ≤ 2000 * (x + 2) ^ 2 * (C₁ + 1) := by nlinarith [Nat.zero_le ((x + 2) ^ 2 * C₁)]
  have n1 := matrix_linear_le_lem_2 (C₁ := C₁) (s := s) (x := x) (w := w) matrix_eq_zero_lem_168
  have polynomial_rings_not_lem_24 := exp_norm_le_of_coeff_deg_lem (C₁ := C₁) (s := s) (x := x) (w := w) matrix_eq_zero_lem_168
  generalize 2000 * (x + 2) ^ 2 * (C₁ + 1) = C at *
  have abelianHeightsDef_260 : C + τ ≤ w := by nlinarith [Nat.mul_le_mul_right τ (show 1 ≤ C by omega)]
  choose PolynomialRingsNs2010 t1 t2 matrix_linear_le_lem_2088 using fun c : Fin (x + 2) => tr c (Nat.le_of_lt_succ c.2) J WittSubspaceNs754 N k τ matrix_eq_zero_lem_168 hN hT hk
    ((Nat.mul_le_mul_right _ (by omega)).trans hw)
  obtain ⟨measurableDef_2⟩ := Function.Embedding.nonempty_of_card_le (α := WittSubspaceNs754) (β := Fin (τ + C₁)) (by simp; omega)
  obtain ⟨em⟩ := Function.Embedding.nonempty_of_card_le (α := MatrixLinearNs2044 x) (β := Fin w) (by simp; omega)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := (Option (PolynomialRingsNs1248 x) ⊕ combinatoricsGraphDef_198 x) ⊕ Fin (τ + C₁))
    (β := Fin (τ + C)) (by simp; omega)
  have prod_eq_of_matrix_sum_lem : IsSumEqPred10 PolynomialRingsNs2010 (N * w / (2 * (x + 2))) := fun κ c v α => ((matrix_linear_le_lem_2088 κ c v).2.2.2 α).mono (le_of_eq (by
    simp only [wittSubspaceDef_534]; push_cast; ring))
  refine ⟨CombinatoricsGraphNs6 J x w, MatrixLinearNs2 J (Fin (τ + C₁)) x w, CombinatoricsGraphNs80 J x, CoreArithmeticNs2402 J x, MatrixLinearNs1586 J WittSubspaceNs754 x, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, coreArithmeticDef_2528 A, matrixDef_200 A PolynomialRingsNs2010, core_arithmetic_le_lem_14 measurableDef_2 em e, fun c j => .inr (c, j), fun c j => .inr (c, j),
    fun z q => z (coreArithmeticDef_582 q), (core_arithmetic_le_lem_3948 matrix_eq_zero_lem_168 (by omega) (by omega)).trans (by gcongr), core_arithmetic_le_lem_4530 matrix_eq_zero_lem_168,
    (card_le_lem_1148 matrix_eq_zero_lem_168).trans (Nat.mul_le_mul_right _ (by omega)), (core_arithmetic_le_lem_2198 matrix_eq_zero_lem_168 hT).trans (by gcongr),
    tensor_liouville_eq_lem_548 (core_arithmetic_prop_lem_1246 r1 t1) (n1 (by omega)), fun z => (core_arithmetic_le_lem_6648 r2 t2 z).imp_right fun h =>
      h.trans (pow_le_pow_right₀ one_le_two polynomial_rings_not_lem_24.1), core_arithmetic_eq_lem_2738 measurableDef_2 em e, (core_arithmetic_eq_lem_17364 matrix_linear_le_lem_238 matrix_linear_le_lem_1950 val_fld_864).mono matrix_eq_zero_lem_168 (Nat.zero_le _),
    (core_arithmetic_eq_lem_10628 PolynomialRingsNs2010 measurableDef_2 em e matrix_linear_le_lem_1950 r2 fun κ c v => (matrix_linear_le_lem_2088 κ c v).1).mono ?_ polynomial_rings_not_lem_24.2, core_arithmetic_eq_lem_500 measurableDef_2 em e, fun ν =>
    ⟨_, sum_eq_lem_1898 PolynomialRingsNs2010 measurableDef_2 em e matrix_linear_le_lem_238 matrix_linear_le_lem_1950 prop_fld_2136 prod_eq_of_matrix_sum_lem (fun κ c v => (matrix_linear_le_lem_2088 κ c v).2.2.1) ν, fun z hz h => ?_⟩⟩
  · rw [core_arithmetic_eq_lem_16060, ← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  · subst hz
    have := sum_le_lem_1294 measurableDef_2 em e matrix_linear_le_lem_1950 (fun κ c v => (matrix_linear_le_lem_2088 κ c v).2.1) matrix_eq_zero_lem_168 h
    rw [Fintype.sum_bool, add_comm] at this
    exact this

end
end PlacedTensorLiouville.PlaquetteModels
