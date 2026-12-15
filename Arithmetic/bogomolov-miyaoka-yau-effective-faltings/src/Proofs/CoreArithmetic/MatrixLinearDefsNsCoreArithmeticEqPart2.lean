import Proofs.WittSubspace.MatrixLinearDefsNsWittSubspaceStruct270

noncomputable section

open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.MatrixLinearDefsNs
open Genus (CoreArithmeticEchelonNs2 ConvexMeasureNs78)

theorem core_arithmetic_eq_lem_12280 : WittSubspaceStruct270 := by
  intro E _ S k u hu hS
  let v : HahnSeries ℤ S :=
    { coeff := fun n => ⟨u.coeff n, hS n⟩
      isPWO_support' := u.isPWO_support.mono fun n hn => by
        simp only [Function.mem_support, ne_eq] at hn ⊢
        intro h
        exact hn (Subtype.ext h) }
  have hvu : v.map S.subtype = u := by ext n; rfl
  have hv1 : v.coeff (-(k : ℤ)) = 1 := Subtype.ext hu.1
  have abs_sum_le_lem_246 : v ≠ 0 := fun h => by
    have := congrArg (fun w : HahnSeries ℤ S => w.coeff (-(k : ℤ))) h
    simp [hv1] at this
  have h_step_hyp_30152 : v.order = -(k : ℤ) := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by simp [hv1])) ?_
    exact not_lt.1 fun h => abs_sum_le_lem_246 (HahnSeries.coeff_order_eq_zero.1 (Subtype.ext (hu.2 _ h)))
  have hunit : IsUnit v := by
    rw [HahnSeries.isUnit_iff, HahnSeries.leadingCoeff_eq, h_step_hyp_30152, hv1]
    exact isUnit_one
  obtain ⟨w, hw⟩ := hunit.exists_right_inv
  have hinv : u⁻¹ = w.map S.subtype := by
    rw [← hvu]
    refine inv_eq_of_mul_eq_one_right ?_
    refine (HahnSeries.map_mul (S.subtype : S →ₙ+* E) (x := v) (y := w)).symm.trans ?_
    rw [hw]
    exact HahnSeries.map_one S.subtype.toMonoidWithZeroHom
  intro n
  rw [hinv]
  exact (w.coeff n).2

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.MatrixLinearDefsNs
