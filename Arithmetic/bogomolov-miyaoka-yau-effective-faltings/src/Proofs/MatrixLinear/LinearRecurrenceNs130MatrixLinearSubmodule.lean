import Proofs.MatrixLinear.LinearRecurrenceNs130Coeff16

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

theorem CoreArithmeticEchelonNs.matrix_linear_prop_of_submodule_lem_74 {A A' : Subalgebra ℂ ℂ⸨X⸩} {γ δ : ℕ} (h : CoreArithmeticEchelonNs A γ) (hle : A' ≤ A)
    (hδ : Module.rank ℂ (A ⧸ Subalgebra.toSubmodule (A'.comap A.val)) = δ) : CoreArithmeticEchelonNs A' (γ + δ) := by
  refine ⟨fun y hy => h.1 y (hle hy), ?_⟩
  have hr := abs_exists_of_submodule_lem (coreArithmeticDef_2080 A) (Subalgebra.toSubmodule (A'.comap A.val)) fun y hy => by
    rw [show y = 0 from Subtype.ext (h.polynomial_rings_eq_zero_lem_8 y.2 hy)]
    exact Submodule.zero_mem _
  have hA : {j : ℕ | ∃ y, CoreArithmeticEchelonNs2 j (coreArithmeticDef_2080 A y)} = {j : ℕ | ∀ y ∈ A, y.order ≠ -j}ᶜ := by
    ext j
    rw [mem_compl_iff, mem_ofPred_eq, mem_ofPred_eq, abs_iff_lem_132, not_not]
    exact ⟨fun ⟨y, hy⟩ => ⟨y.1, y.2, hy⟩, fun ⟨y, hy, hm⟩ => ⟨⟨y, hy⟩, hm⟩⟩
  have hA' : {j : ℕ | ∃ y ∈ Subalgebra.toSubmodule (A'.comap A.val), CoreArithmeticEchelonNs2 j (coreArithmeticDef_2080 A y)} =
      {j : ℕ | ∀ y ∈ A', y.order ≠ -j}ᶜ := by
    ext j
    rw [mem_compl_iff, mem_ofPred_eq, mem_ofPred_eq, abs_iff_lem_132, not_not]
    exact ⟨fun ⟨y, hy, hm⟩ => ⟨y.1, hy, hm⟩, fun ⟨y, hy, hm⟩ => ⟨⟨y, hle hy⟩, hy, hm⟩⟩
  rw [hδ, hA, hA', compl_sdiff_compl] at hr
  have hsub : {j : ℕ | ∀ y ∈ A, y.order ≠ -j} ⊆ {j : ℕ | ∀ y ∈ A', y.order ≠ -j} := fun j hj y hy => hj y (hle hy)
  rw [← encard_sdiff_add_encard_of_subset hsub, h.2, ← toENat_cardinalMk, ← hr, map_natCast,
    Nat.cast_add, add_comm]

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
