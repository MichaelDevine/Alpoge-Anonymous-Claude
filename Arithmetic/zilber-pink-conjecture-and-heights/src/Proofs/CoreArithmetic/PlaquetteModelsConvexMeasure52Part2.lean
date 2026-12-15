module

public import Proofs.CombinatoricsGraph.PlaquetteModelsCombinatoricsGraph322Part2
import Proofs.CoreArithmetic.CoreArithmeticNs3254CoreArithmeticEqPart4
import Proofs.CoreArithmetic.CoreArithmeticNs3254CoreArithmeticNePart2
import Proofs.CoreArithmetic.CoreArithmeticNs3254CoreArithmeticEqPart3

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

def PolynomialRingsNs2242 (D i : ℕ) (p : TensorLiouvilleNs32) (x w s C : ℕ) : Prop :=
  ∀ (J WittSubspaceNs754 : Type) [Fintype J] [Fintype WittSubspaceNs754] (N k τ : ℕ),
  card J ≤ N → N ≤ 2 ^ k → card WittSubspaceNs754 ≤ τ → 2 * k ≤ τ → C * (τ + 1) ≤ w →
  ∃ (A₁ A₂ J' CoreArithmeticNs2402 MatrixLinearNs1586 : Type) (_ : Fintype A₁) (_ : Fintype A₂) (_ : Fintype J') (_ : Fintype CoreArithmeticNs2402)
    (_ : Fintype MatrixLinearNs1586)
    (F₁ : (convexMeasureDef_52 J WittSubspaceNs754 x w → F) → (A₁ → F) → ConvexMeasureNs1494) (PolynomialRingsNs2010 : ((convexMeasureDef_52 J WittSubspaceNs754 x w ⊕ A₁) ⊕ A₂ → F) → ConvexMeasureNs1494)
    (r : ((convexMeasureDef_52 J WittSubspaceNs754 x w ⊕ A₁) ⊕ A₂ → F) → J' × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F)
    (f₁ : Bool → CoreArithmeticNs2402 → A₁) (f₂ : Bool → CoreArithmeticNs2402 → A₂) (nm : ((convexMeasureDef_52 J WittSubspaceNs754 x w ⊕ A₁) ⊕ A₂ → F) → MatrixLinearNs1586 → F),
    card A₁ + card A₂ ≤ C * N * w ∧ card J' ≤ 100 * (x + 2) ^ 2 * N ∧
    card CoreArithmeticNs2402 ≤ C * N ∧ card MatrixLinearNs1586 ≤ C * N * (τ + 1) ∧
    TensorLiouvilleNs122 (C * N * (s + w)) PolynomialRingsNs2010 ∧ (∀ z, WittSubspaceNs1200 i (i + 2) (PolynomialRingsNs2010 z) ∧ norm_integral_eq_of_measurable_lem D (PolynomialRingsNs2010 z) ≤ 2 ^ (C * N * (s + w))) ∧
    (∀ j, LinearRecurrenceNs152 (r · j)) ∧
    ConvexMeasureNs88 D i p N (C * N * w) (fun z : convexMeasureDef_52 J WittSubspaceNs754 x w → F => CoreArithmeticInjNs2 (fun j => z (.inl j)) *
      propIndicator (∀ j, z (.inr (false, j)) = z (.inr (true, j)))) F₁
      (fun _ a c => wt fun j => a (f₁ c j)) ∧
    ConvexMeasureNs88 D (i + 1) p (C * N) (C * N * (s + w)) (fun z : (convexMeasureDef_52 J WittSubspaceNs754 x w → F) × (A₁ → F) => F₁ z.1 z.2)
      (fun z a => PolynomialRingsNs2010 (Sum.elim (Sum.elim z.1 z.2) a) * CoreArithmeticInjNs2 (r (Sum.elim (Sum.elim z.1 z.2) a)))
      (fun _ a c => wt fun j => a (f₂ c j)) ∧
    (∀ z z', nm z = nm z' → (∀ j, r z (j, .inl (.inl true)) = r z' (j, .inl (.inl true))) ∧
      ∀ c j, z (.inl (.inr (f₁ c j))) = z' (.inl (.inr (f₁ c j))) ∧
        z (.inr (f₂ c j)) = z' (.inr (f₂ c j))) ∧
    ∀ ν, ∃ b : Bool → ℝ, (∀ h, CutOutInWeight (Sum.elim (fun _ => false) fun q : Bool × J × CoreArithmeticNs1946 x w => q.1 == h)
        (b h)
        fun z : convexMeasureDef_52 J WittSubspaceNs754 x w → F => ∑ a₁, ∑ a₂, propIndicator (nm (Sum.elim (Sum.elim z a₁) a₂) = ν) *
          (PolynomialRingsNs2010 (Sum.elim (Sum.elim z a₁) a₂) * CoreArithmeticInjNs2 (r (Sum.elim (Sum.elim z a₁) a₂)))) ∧
      ∀ z, nm z = ν → PolynomialRingsNs2010 z * CoreArithmeticInjNs2 (r z) ≠ 0 → b false + b true ≤ 2 * (card J * (x * w)) + 9 * N * w -
        wt (fun j => r z (j, .inl (.inl true))) * w / 4 + 2 * (x + 2) * w *
          ∑ c, (wt (fun j => z (.inl (.inr (f₁ c j)))) + wt fun j => z (.inr (f₂ c j)) : ℕ)

open CoreArithmeticNs3254 in
theorem core_arithmetic_exists_lem_202 (x C₁ : ℕ) : ∃ C, ∀ (V : Val) (D i : ℕ) (p : TensorLiouvilleNs32) (w s : ℕ), IsCoreArithmeticExistsPred264 D i p x w s →
    (∀ x' ≤ x + 1, ArtinGaloisNs3102 D (i + 1) p (x + 1) x' w s (2 * (x + 2)) C₁) → PolynomialRingsNs2242 D i p x w s C := by
  refine ⟨2000 * (x + 2) ^ 2 * (C₁ + 1),
    fun V D i p w s hR hT J WittSubspaceNs754 _ _ N k τ matrix_eq_zero_lem_168 h_le_hyp_9864 h_step_hyp_13734 h_step_hyp_41374 hw => ?_⟩
  have val_fld_5610 : 3 * x + 8 + C₁ ≤ 2000 * (x + 2) ^ 2 * (C₁ + 1) := by
    nlinarith [Nat.zero_le (x ^ 2 * C₁), Nat.zero_le (x * C₁)]
  have val_fld_1540 : 100 * (x + 2) ^ 2 ≤ 2000 * (x + 2) ^ 2 * (C₁ + 1) := by
    nlinarith [Nat.zero_le ((x + 2) ^ 2 * C₁)]
  set C := 2000 * (x + 2) ^ 2 * (C₁ + 1)
  have val_fld_1626 : 5 * (x + 2) ≤ C := by nlinarith [core_arithmetic_le_lem_6322 (x := x)]
  have core_arithmetic_exists_lem_718 : C + τ ≤ w := by nlinarith [Nat.le_mul_of_pos_left τ (show 0 < C by omega)]
  have h_dvd_hyp_30 : 3 * x + 7 ≤ w := by omega
  obtain ⟨A, h_step_hyp_33864, hA, h0, h1, h2, h3⟩ := hR
  choose PolynomialRingsNs2010 hpc log_height_finrank_log_le_lem_8 hc using fun κ : Fin (x + 2) => hT κ (Nat.le_of_lt_succ κ.2) J WittSubspaceNs754 N k τ matrix_eq_zero_lem_168 h_le_hyp_9864
    h_step_hyp_13734 h_step_hyp_41374 ((Nat.mul_le_mul_right (τ + 1) (by omega : C₁ ≤ C)).trans hw)
  have h_step_hyp_5954 : IsSumEqPred10 PolynomialRingsNs2010 (N * w / (2 * (x + 2)) : ℝ) := fun κ c v α =>
    ((hc κ c v).2.2.2 α).mono (by push_cast [wittSubspaceDef_534]; linarith)
  obtain ⟨measurableDef_2⟩ : Nonempty (WittSubspaceNs754 ↪ Fin (τ + C₁)) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨em⟩ : Nonempty (MatrixLinearNs2044 x ↪ Fin w) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨e⟩ : Nonempty ((Option (PolynomialRingsNs1248 x) ⊕ combinatoricsGraphDef_198 x) ⊕ Fin (τ + C₁) ↪ Fin (τ + C)) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  refine ⟨CombinatoricsGraphNs6 J x w, MatrixLinearNs2 J _ x w, CombinatoricsGraphNs80 J x, CoreArithmeticNs2402 J x, MatrixLinearNs1586 J WittSubspaceNs754 x, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, coreArithmeticDef_2528 A, matrixDef_200 A PolynomialRingsNs2010, core_arithmetic_le_lem_14 measurableDef_2 em e, (.inr <| Prod.mk · ·),
    (.inr <| Prod.mk · ·), fun z q => z (coreArithmeticDef_582 q), (core_arithmetic_le_lem_3948 matrix_eq_zero_lem_168 h_dvd_hyp_30 (by omega)).trans (by gcongr),
    core_arithmetic_le_lem_4530 matrix_eq_zero_lem_168, (card_le_lem_1148 matrix_eq_zero_lem_168).trans (by gcongr), (core_arithmetic_le_lem_2198 matrix_eq_zero_lem_168 h_step_hyp_13734).trans (by gcongr),
    tensor_liouville_eq_lem_548 (core_arithmetic_prop_lem_1246 h_step_hyp_33864 hpc) (matrix_linear_le_lem_2 matrix_eq_zero_lem_168 h_dvd_hyp_30), fun z => (core_arithmetic_le_lem_6648 hA log_height_finrank_log_le_lem_8 z).imp_right
      (·.trans (pow_le_pow_right₀ one_le_two (exp_norm_le_of_coeff_deg_lem matrix_eq_zero_lem_168).1)),
    core_arithmetic_eq_lem_2738 measurableDef_2 em e, (core_arithmetic_eq_lem_17364 h0 h1 h2).mono matrix_eq_zero_lem_168 (Nat.zero_le _), (core_arithmetic_eq_lem_10628 PolynomialRingsNs2010 measurableDef_2 em e h1 hA
      fun κ c v => (hc κ c v).1).mono (by rw [core_arithmetic_eq_lem_16060]; nlinarith) (exp_norm_le_of_coeff_deg_lem matrix_eq_zero_lem_168).2,
    core_arithmetic_eq_lem_500 measurableDef_2 em e, fun ν => ⟨_,
      fun h => sum_eq_lem_1898 PolynomialRingsNs2010 measurableDef_2 em e h0 h1 h3 h_step_hyp_5954 (fun κ c v => (hc κ c v).2.2.1) ν h,
      fun z hz coeff_ne_zero_of_val_lem => ?_⟩⟩
  subst hz
  have hb := sum_le_lem_1294 measurableDef_2 em e h1 (fun κ c v => (hc κ c v).2.1) matrix_eq_zero_lem_168 coeff_ne_zero_of_val_lem
  rw [Fintype.sum_bool] at hb
  exact (add_comm _ _).trans_le hb

end
end PlacedTensorLiouville.PlaquetteModels
