import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticStruct360
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights Arithmetic2.E

variable {B σ : Type} [Fintype B] [DecidableEq σ]

theorem core_arithmetic_eq_lem_14954 (top bot : B → σ) (c : B → ℤ) (Z : σ → convexMeasureDef_52) (hc : ∀ β, c β = 0) :
    matrix_linear_exists_lem_20 (sumDef_428 top bot c) Z = Z := by
  funext α ω
  simp [matrix_linear_exists_lem_20, sumDef_428, hc]

theorem core_arithmetic_eq_lem_14262 (Z : σ → convexMeasureDef_52) (α γ : σ) : convexMeasureDef_476 Z α γ 1 0 = Z := by
  funext β ω
  by_cases h : β = α
  · subst h
    simp [convexMeasureDef_476]
  · simp [convexMeasureDef_476, Function.update_apply, h]

theorem core_arithmetic_eq_lem_3210 (top bot : B → σ) (hs : CoreArithmeticNs82 top bot) (c : B → ℤ) (Z : σ → convexMeasureDef_52) (β : B) :
    matrix_linear_exists_lem_20 (sumDef_428 top bot c) Z (bot β) = Z (bot β) := by
  funext ω
  simp only [matrix_linear_exists_lem_20, sumDef_428]
  rw [Finset.sum_eq_zero fun β' _ => if_neg (hs.2 β' β), add_zero]

theorem core_arithmetic_mem_lem_412 [DecidableEq B] (top bot : B → σ) (hs : CoreArithmeticNs82 top bot) (c : B → ℤ) (Z : σ → convexMeasureDef_52) {b : B}
    {s : Finset B} (hb : b ∉ s) :
    matrix_linear_exists_lem_20 (sumDef_428 top bot fun β => if β ∈ insert b s then c β else 0) Z =
      convexMeasureDef_476 (matrix_linear_exists_lem_20 (sumDef_428 top bot fun β => if β ∈ s then c β else 0) Z) (top b) (bot b) 1 (c b) := by
  funext α ω
  by_cases hα : α = top b
  · subst hα
    simp only [convexMeasureDef_476, Function.update_self]
    rw [core_arithmetic_eq_lem_3210 top bot hs]
    simp only [matrix_linear_exists_lem_20, sumDef_428]
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b) fun β _ hβ => if_neg (hs.1.ne hβ),
      Finset.sum_eq_single_of_mem b (Finset.mem_univ b) fun β _ hβ => if_neg (hs.1.ne hβ)]
    simp [hb]
  · simp only [convexMeasureDef_476, Function.update_of_ne hα]
    simp only [matrix_linear_exists_lem_20, sumDef_428]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases hβ : top β = α
    · have coeff_ne_zero_of_val_lem : β ≠ b := fun h => hα (h ▸ hβ.symm)
      simp [hβ, coeff_ne_zero_of_val_lem]
    · simp [hβ]

theorem core_arithmetic_mem_lem_668 [DecidableEq B] (c : B → ℤ) : (fun β => if β ∈ (Finset.univ : Finset B) then c β else 0) = c := by
  funext β
  simp

end Arithmetic2.E.CoreArithmeticNs3364
