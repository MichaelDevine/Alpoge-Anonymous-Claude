module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmeticEqPart2
public import Proofs.TensorLiouville.PlacedTensorLiouvilleExtPart2
import Proofs.CoreArithmetic.OrderDualCoreArithmeticExistsPart2

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]
variable {O : TensorLiouvilleNs156} [Nonempty V]

theorem CoreArithmeticNs2010.sum_prop_lem_48 {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type}
    [∀ i v, Fintype (W i v)]
    {S : ι → (∀ v, X v) → ℚ} {T : ∀ i, (∀ v, W i v) → ℚ} (hT : ∀ i, Integral (T i) ∧ T i ≠ 0)
    (h : ∀ i, CoreArithmeticNs2010 O (S i) (T i)) : CoreArithmeticNs2010 O (∑ i, S i) (sum_eq_of_has_deriv_lem T) :=
  OrderDual.sum_prop_lem_74 hT h

theorem LogPlacedTensorCost.TensorLiouvilleNs16.le' {P : Type} {F : LogPlacedTensorCost P} (hF : F.TensorLiouvilleNs16 O) {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0) (h : CoreArithmeticNs2010 O S T) (y : V → P) :
    F.val (core_arithmetic_eq_lem_4396 S y) ≤ F.val (core_arithmetic_eq_lem_4396 T y) := by
  by_cases hS : S = 0
  · rw [hS, F.zero]
    exact F.tensor_liouville_le_lem_6 _
  obtain ⟨q, hq, hI⟩ := core_arithmetic_lt_lem_66 S
  have hq' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [← F.smul hq' S y]
  exact hF.le hT h0 (h.abs_eq_lem_10 _) hI (smul_ne_zero hq' hS) y

theorem CoreArithmeticNs2010.core_arithmetic_prop_lem_2846 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ F : LogPlacedTensorCost V, F.TensorLiouvilleNs16 O → F.val (core_arithmetic_eq_lem_4396 S id) ≤ F.val (core_arithmetic_eq_lem_4396 T id)) : CoreArithmeticNs2010 O S T := by
  inhabit V
  exact OrderDual.core_arithmetic_prop_lem_1946 hT h0 h

end PlacedTensorLiouville
