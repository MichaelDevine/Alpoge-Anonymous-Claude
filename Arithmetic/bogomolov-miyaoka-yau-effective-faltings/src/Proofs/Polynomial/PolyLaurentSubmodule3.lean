import Proofs.Polynomial.PolyLaurentSubmodule9

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

theorem AuxNs923.of_laurent_subalgebra_lem_5 {A A' : Subalgebra ℂ ℂ⸨X⸩} {γ δ : ℕ} (h : AuxNs923 A γ) (hle : A' ≤ A)
    (hδ : Module.rank ℂ (A ⧸ Subalgebra.toSubmodule (A'.comap A.val)) = δ) : AuxNs923 A' (γ + δ) := by
  refine ⟨fun y hy => h.1 y (hle hy), ?_⟩
  have hr := complex_mem_of_laurent_submodule_lem (laurentLinearMapSubalgebraDef A) (Subalgebra.toSubmodule (A'.comap A.val)) fun y hy => by
    rw [show y = 0 from Subtype.ext (h.aux_eq_zero_lem_13 y.2 hy)]
    exact Submodule.zero_mem _
  have hA : {j : ℕ | ∃ y, AuxNs2916 j (laurentLinearMapSubalgebraDef A y)} = {j : ℕ | ∀ y ∈ A, y.order ≠ -j}ᶜ := by
    ext j
    rw [mem_compl_iff, mem_ofPred_eq, mem_ofPred_eq, aux_iff_lem_1233, not_not]
    exact ⟨fun ⟨y, hy⟩ => ⟨y.1, y.2, hy⟩, fun ⟨y, hy, hm⟩ => ⟨⟨y, hy⟩, hm⟩⟩
  have hA' : {j : ℕ | ∃ y ∈ Subalgebra.toSubmodule (A'.comap A.val), AuxNs2916 j (laurentLinearMapSubalgebraDef A y)} =
      {j : ℕ | ∀ y ∈ A', y.order ≠ -j}ᶜ := by
    ext j
    rw [mem_compl_iff, mem_ofPred_eq, mem_ofPred_eq, aux_iff_lem_1233, not_not]
    exact ⟨fun ⟨y, hy, hm⟩ => ⟨y.1, hy, hm⟩, fun ⟨y, hy, hm⟩ => ⟨⟨y, hle hy⟩, hy, hm⟩⟩
  rw [hδ, hA, hA', compl_sdiff_compl] at hr
  have hsub : {j : ℕ | ∀ y ∈ A, y.order ≠ -j} ⊆ {j : ℕ | ∀ y ∈ A', y.order ≠ -j} := fun j hj y hy => hj y (hle hy)
  rw [← encard_sdiff_add_encard_of_subset hsub, h.2, ← toENat_cardinalMk, ← hr, map_natCast,
    Nat.cast_add, add_comm]

end aux_sym_5167.aux_sym_7962.AuxNs5282
