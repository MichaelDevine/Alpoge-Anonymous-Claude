module
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart12
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart50
import Proofs.ConvexMeasure.Chain2ConvexMeasure1676Part3
import Proofs.ConvexMeasure.Chain2PrimeCardPart4

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n C₀ : ℕ} (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem convex_measure_prop_lem_1532 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ConvexMeasureNs1472 d n C₀ j a c → CoreArithmeticNs6 d n C₀ j a' C' :=
  Chain2.IsCoreArithmeticEqPred2 hA h₀ hj a'
theorem convex_measure_prop_lem_1390 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, CoreArithmeticNs6 d n C₀ j a c → CoreArithmeticNs128 d n C₀ j a' C' :=
  Chain2.primeCardDef hA h₀ hj a'
theorem convex_measure_prop_lem_550 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ,
      CoreArithmeticNs128 d n C₀ j a c → ConvexMeasureNs1472 d n C₀ j a c → WittSubspaceNs66 d n C₀ j a' C' :=
  Chain2.card_prod_ne_zero_lem hA h₀ hj a'
theorem convex_measure_prop_lem_1400 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, WittSubspaceNs66 d n C₀ j a c → ConvexMeasureNs1472 d n C₀ (j + 1) a' C' :=
  Chain2.zmod_exists_lem_60 hA h₀ hj a'
set_option linter.unusedSectionVars false in
theorem convex_measure_eq_lem_3770 (a : ℕ) : ConvexMeasureNs1472 d n C₀ 0 a 0 :=
  Chain2.convex_measure_eq_zero_lem_510 hA a

end PlacedTensorLiouville.MatrixLinearNs370
