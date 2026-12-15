import Proofs.MatrixLinear.LinearRecurrenceNs130SumEqSubmodule

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

variable {g k : ℕ} {C : CoreArithmeticNs2430 ℂ g}

private def matrixLinearDef_736 (C : CoreArithmeticNs2430 ℂ g) (j : ℕ) : C.ring := ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩

private theorem matrix_linear_exists_lem_904 (hC : C.CoreArithmeticModelNs) {j : ℕ} (hj : j ∈ C.card_le_of_prime_lem_16) : matrixLinearDef_736 C j = 0 :=
  Subtype.ext (hC.zero j hj)

theorem sum_exists_lem (cl : LinearRecurrenceNs64) (hC : C.CoreArithmeticModelNs) :
    ∃ e : Module.Basis {j : ℕ // j ∉ C.card_le_of_prime_lem_16} ℂ C.ring, ∀ j, (e j).1 = C.f j := by
  have hli : LinearIndependent ℂ fun j : {j : ℕ // j ∉ C.card_le_of_prime_lem_16} => matrixLinearDef_736 C j := by
    refine linearIndependent_iff'.2 fun s c h i hi => ?_
    have h' := congrArg (fun y : C.ring => y.1.coeff (-(i.1 : ℤ))) h
    simp only [AddSubmonoidClass.coe_finsetSum, core_arithmetic_mem_lem_12, HahnSeries.coeff_sum, HahnSeries.coeff_smul,
      matrixLinearDef_736, ZeroMemClass.coe_zero, HahnSeries.coeff_zero] at h'
    rw [Finset.sum_eq_single_of_mem i hi] at h'
    · simpa [hC.mvpoly_poly_submodule_exists_lem_28 _ i.2 _ i.2] using h'
    · intro j _ hj
      rw [hC.mvpoly_poly_submodule_exists_lem_28 _ j.2 _ i.2, ite_eq_right fun e => hj (Subtype.ext e).symm, smul_zero]
  refine ⟨Module.Basis.mk hli fun y _ => ?_, fun j => by rw [Module.Basis.mk_apply]; rfl⟩
  obtain ⟨m, hm⟩ := core_arithmetic_iff_lem_604 y.1
  have hy : y = ∑ j ∈ Finset.range (m + 1), y.1.coeff (-(j : ℤ)) • matrixLinearDef_736 C j := Subtype.ext (by
    simpa only [AddSubmonoidClass.coe_finsetSum, core_arithmetic_mem_lem_12, matrixLinearDef_736] using (cl g ℂ C hC).2.1 y.1 y.2 m hm)
  rw [hy]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  by_cases hj : j ∈ C.card_le_of_prime_lem_16
  · rw [matrix_linear_exists_lem_904 hC hj]
    exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩

theorem submodule_eq_lem_16 (cl : LinearRecurrenceNs64) (convexMeasureDef_662 : IsSubmoduleCoeffIffPred2) (hC : C.CoreArithmeticModelNs)
    (e : Module.Basis {j : ℕ // j ∉ C.card_le_of_prime_lem_16} ℂ C.ring) (he : ∀ j, (e j).1 = C.f j) (A' : Subalgebra ℂ C.ring) {δ : ℕ}
    (hδ : Module.rank ℂ (C.ring ⧸ Subalgebra.toSubmodule A') = δ) (hk : 0 < k) (h_le_hyp_6670 : 2 * (g + δ) ≤ k) :
    Subalgebra.toSubmodule A' ⊔ Submodule.span ℂ (e '' ((Finset.range k).subtype (· ∉ C.card_le_of_prime_lem_16))) = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨y', hy', a, h⟩ := sum_eq_of_submodule_lem_28 cl convexMeasureDef_662 hC A' hδ hk h_le_hyp_6670 y
  have hy : y = y' + ∑ j, a j • matrixLinearDef_736 C j := Subtype.ext (by
    simpa only [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, core_arithmetic_mem_lem_12, matrixLinearDef_736] using h)
  rw [hy]
  refine Submodule.add_mem_sup hy' (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_)
  by_cases hj : j.1 ∈ C.card_le_of_prime_lem_16
  · rw [matrix_linear_exists_lem_904 hC hj]
    exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨⟨j, hj⟩, by simp, Subtype.ext (he _)⟩

theorem sum_prop_lem_64 (cl : LinearRecurrenceNs64) (hC : C.CoreArithmeticModelNs) (e : Module.Basis {j : ℕ // j ∉ C.card_le_of_prime_lem_16} ℂ C.ring)
    (he : ∀ j, (e j).1 = C.f j) (hk : 2 * g ≤ k) (hk' : k ∉ C.card_le_of_prime_lem_16)
    (a : ((Finset.range k).subtype (· ∉ C.card_le_of_prime_lem_16)) → ℂ) :
    CoreArithmeticEchelonNs2 k (e ⟨k, hk'⟩ + ∑ i : ((Finset.range k).subtype (· ∉ C.card_le_of_prime_lem_16)), a i • e i : C.ring).1 := by
  have hf : CoreArithmeticEchelonNs2 k (C.f k) := (((cl g ℂ C hC).2.2.2.1 k hk _).2 ⟨0, by simp [shift]⟩).2
  simp only [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, core_arithmetic_mem_lem_12, he]
  refine hf.coeff_ne_zero_lem_2 (CoreArithmeticEchelonNs4.core_arithmetic_prop_lem_8 fun i _ => CoreArithmeticEchelonNs4.smul _ fun n hn => ?_)
  have hi : i.1.1 < k := Finset.mem_range.1 (Finset.mem_subtype.1 i.2)
  exact (cl g ℂ C hC).2.2.1 _ n (by omega) (by omega)

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
