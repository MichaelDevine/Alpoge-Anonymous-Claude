module

public import Proofs.TensorLiouville.PlaquetteModelsValuesWittSubspaceNs122Part2
public import Proofs.CoreArithmetic.PlaquetteModelsAbsLe2132Part2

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

abbrev CoreArithmeticNs1946 (x w : ℕ) := Fin x × Fin w
def tensorLiouvilleDef_30 (v : Fin 4) (b : Bool) : Fin 4 := cond b (![2, 3, 3, 2] v) (![0, 0, 1, 1] v)

def tensorLiouvilleDef_104 {x w : ℕ} (A : Fin (x + 1) → Fin 4 → (Fin w ⊕ CoreArithmeticNs1946 x w ⊕ Bool × CoreArithmeticNs1946 (x + 1) w → F) → ConvexMeasureNs1494)
    (G : Bool → (Fin 4 × CoreArithmeticNs1946 x w → F) → ConvexMeasureNs1494) (X : Fin 4 × CoreArithmeticNs1946 x w → F) (s : tensorLiouvilleDef_140) : ConvexMeasureNs1494 :=
  s.elim (∑ c, ∑ θ : Fin w → F, ∑ u : Fin 4 → CoreArithmeticNs1946 (x + 1) w → F,
    ∏ v, A c v (Sum.elim θ (Sum.elim (fun j => X (v, j)) fun p => u (tensorLiouvilleDef_30 v p.1) p.2))) fun b => G b X

def CoreArithmeticNs2110 [Val] (D i : ℕ) (p : TensorLiouvilleNs32) (x w s : ℕ) : Prop :=
  ∃ (A : Fin (x + 1) → Fin 4 → (Fin w ⊕ CoreArithmeticNs1946 x w ⊕ Bool × CoreArithmeticNs1946 (x + 1) w → F) → ConvexMeasureNs1494)
    (G : Bool → (Fin 4 × CoreArithmeticNs1946 x w → F) → ConvexMeasureNs1494), (∀ c v, TensorLiouvilleNs122 s (A c v)) ∧ (∀ b, TensorLiouvilleNs122 s (G b)) ∧
    (∀ c v y, WittSubspaceNs1200 i (i + 1) (A c v y) ∧ norm_integral_eq_of_measurable_lem D (A c v y) ≤ 2 ^ (2 * s)) ∧
    (∀ b y, norm_integral_eq_of_measurable_lem D (G b y) ≤ 2 ^ (2 * s)) ∧
    (∀ c c' v v' y y', A c v y ≠ 0 → A c' v' y' ≠ 0 → (∀ k, y (.inl k) = y' (.inl k)) → c = c') ∧
    (∀ c v y, A c v y ≠ 0 → ∀ b j, (j.1.1 < c.1 ↔ b = true) → y (.inr (.inr (b, j))) = 0) ∧
    ∀ X, CoreArithmeticNs1322 D i p ((∀ j, X (0, j) = X (2, j)) ∧ ∀ j, X (1, j) = X (3, j)) (tensorLiouvilleDef_104 A G X)

def tensorLiouvilleDef_116 (K x C C' β w : ℕ) : TensorLiouvilleNs32 := ⟨C * w / 32, (C + β) * x * w, C' * w / 32, K * w * matrixLinearDef_900 w⟩

def IsAbsLePred90 (x K C C' β n : ℕ) (φ : (Fin (8 * n + 8) → F) → SignType × ℤ) : Prop :=
  (∀ v, |(φ v).2| ≤ ((C + C' + β) * n : ℕ)) ∧ ∀ (V : Val) (D i w x' : ℕ), V.ConvexMeasureNs74 i φ → (C + C' + β) * n ≤ D →
    n ∣ w → 48 * n ≤ w → x' ≤ x → CoreArithmeticNs2110 D i (tensorLiouvilleDef_116 K x C C' β w) x' w (K * w * matrixLinearDef_900 w)

end
end PlacedTensorLiouville.PlaquetteModels
