import Proofs.CoreArithmetic.LinearRecurrenceNs130EchelonDerivEq10
import Proofs.MatrixLinear.LinearRecurrenceNs130SumEq2240

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : Plane k d}

private theorem LinearRecurrenceNs4.lin_indep_eq_lem_56 (hb : LinearRecurrenceNs4 φ b) (T : ℂ) :
    LinearIndependent ℂ fun (x : matrix_linear_nonempty_lem_12 φ T) (a : Fin k) => x.1 (b a) := by
  have hli := (linearIndependent_algHom_toLinearMap ℂ A ℂ).comp _ (Subtype.val_injective (p := (· ∈ matrix_linear_nonempty_lem_12 φ T)))
  rw [linearIndependent_iff'] at hli ⊢
  refine fun s l hl => hli s l (LinearMap.ext fun y => ?_)
  obtain ⟨q, hq⟩ := (hb y).exists
  have h1 : ∀ a, ∑ x ∈ s, l x * x.1 (b a) = 0 := fun a => by simpa using congrFun hl a
  have h2 : ∀ x : matrix_linear_nonempty_lem_12 φ T, x.1 y = ∑ a, (q a).eval T * x.1 (b a) := fun x => by rw [hq, sum_eq_lem_2240 x.2]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Function.comp_apply, AlgHom.toLinearMap_apply, smul_eq_mul,
    LinearMap.zero_apply, h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  simp only [mul_left_comm _ ((q a).eval T)]
  rw [← Finset.mul_sum, h1, mul_zero]

theorem LinearRecurrenceNs4.convex_measure_eq_lem_1568 (hb : LinearRecurrenceNs4 φ b) (T : ℂ) : (matrix_linear_nonempty_lem_12 φ T).Finite :=
  (hb.lin_indep_eq_lem_56 T).finite

theorem LinearRecurrenceNs4.ncard_le_lem_74 (hb : LinearRecurrenceNs4 φ b) (T : ℂ) : (matrix_linear_nonempty_lem_12 φ T).ncard ≤ k := by
  have := (hb.convex_measure_eq_lem_1568 T).fintype
  have h := (hb.lin_indep_eq_lem_56 T).fintype_card_le_finrank
  rwa [Module.finrank_fin_fun, ← Nat.card_eq_fintype_card] at h

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
