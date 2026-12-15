module

public import Proofs.CoreArithmetic.PlaquetteModelsMatrixLinearEqPart3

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

def IsCoreArithmeticEqPred2872 {R : Type} (a : Bool ⊕ R → F) (s : tensorLiouvilleDef_140) : Prop := ∀ c, a (.inl c) = propIndicator (s = some c)
def core_arithmetic_eq_lem_15176 {R : Type} (a : Bool ⊕ R → F) : ℕ := wt fun c => a (.inl c)

def IsCoreArithmeticExistsPred20 (D i : ℕ) (p : TensorLiouvilleNs32) (x x' w s : ℕ) : Prop :=
  ∃ A : Bool → (((Bool ⊕ Fin (2 * x + 1)) ⊕ (Bool ⊕ Fin (2 * x + 1)) × Fin w) ⊕ Bool × CoreArithmeticNs1946 x' w → F) → ConvexMeasureNs1494,
  (∀ b, TensorLiouvilleNs122 s (A b)) ∧ (∀ b y, WittSubspaceNs1200 i (i + 1) (A b y) ∧ norm_integral_eq_of_measurable_lem D (A b y) ≤ 2 ^ (2 * s)) ∧
  (∀ b a θ y, A b (Sum.elim (Sum.elim a θ) y) ≠ 0 → (∀ j k, a j = 0 → θ (j, k) = 0) ∧ core_arithmetic_eq_lem_15176 a ≤ 1) ∧
  (∀ y : Bool × Bool × CoreArithmeticNs1946 x' w → F, CoreArithmeticNs1322 D i p (∀ b k, y (b, false, k) = y (!b, true, k)) fun t =>
    ∑ a, propIndicator (IsCoreArithmeticEqPred2872 a t) * ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))) ∧
  ∀ a, CutOutInWeight (fun q : Bool × Bool × CoreArithmeticNs1946 x' w => q.2.1) (2 * (x' * w) + 4 * w - wt a * w + (2 * x + 2) * w * core_arithmetic_eq_lem_15176 a)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))

abbrev PolynomialRingsNs1658 (x w : ℕ) := Bool × Σ c : Fin (x + 2), CoreArithmeticNs1946 c w
def IsCoreArithmeticExistsPred264 (D i : ℕ) (p : TensorLiouvilleNs32) (x w s : ℕ) : Prop :=
  ∃ A : Bool → ((((Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2)) ⊕ (Bool ⊕ Fin (x + 1)) × Fin w) ⊕
    (CoreArithmeticNs1946 x w ⊕ PolynomialRingsNs1658 x w) ⊕ Bool × CoreArithmeticNs1946 x w → F) → ConvexMeasureNs1494,
  (∀ b, TensorLiouvilleNs122 s (A b)) ∧ (∀ b y, WittSubspaceNs1200 i (i + 1) (A b y) ∧ norm_integral_eq_of_measurable_lem D (A b y) ≤ 2 ^ (2 * s)) ∧
  (∀ u y t t', A true (Sum.elim u (Sum.elim y t)) = A true (Sum.elim u (Sum.elim y t'))) ∧
  (∀ b a m θ y σ t, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim y σ) t)) ≠ 0 →
    (∀ j k, a j = 0 → θ (j, k) = 0) ∧ (∀ h c k, m (h, c) = 0 → σ (h, ⟨c, k⟩) = 0) ∧
    (∀ h, wt (fun c => m (h, c)) ≤ 1) ∧ core_arithmetic_eq_lem_15176 a ≤ 1 ∧ wt a ≤ 1 + (x + 1) * core_arithmetic_eq_lem_15176 a) ∧
  (∀ (y : Bool → CoreArithmeticNs1946 x w → F) t, CoreArithmeticNs1322 D i p (y false = y true ∧ ∀ k, t (false, k) = t (true, k)) fun st =>
    ∑ a, propIndicator (IsCoreArithmeticEqPred2872 a st) * ∑ m, ∑ θ, ∑ σ,
      ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim (y b) σ) t))) ∧
  ∀ h a m, CutOutInWeight (Sum.elim (fun q : Bool × (CoreArithmeticNs1946 x w ⊕ PolynomialRingsNs1658 x w) => q.2.elim (fun _ => false) fun r => !q.1 && r.1 == h)
      fun q : Bool × CoreArithmeticNs1946 x w => q.1 == h)
    (x * w - ∑ c : Fin (x + 2), (if m (h, c) = 1 then (c.1 * w : ℝ) else 0) + 2 * w)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ)
      (Sum.elim (fun q => y (.inl (b, q))) fun q => y (.inr q)))

end
end PlacedTensorLiouville.PlaquetteModels
