import Proofs.MvPolynomial.MvpolySubmodulePrime21
import Proofs.WittVector.WittMvpolyFinrankLt
import Proofs.WittVector.WittMvpolyLinearMapEq

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {K : Type} [Field K]

theorem finrank_finset_le_of_submodule_lem_3 {b : Submodule K (aux_sym_5392 p dep K N)} {F : AuxStruct4 K dep} {z : aux_sym_3628 p ι K} {θ : ℝ}
    (hF : ev K dep z F ≠ 0) (hb : ∀ Q ∈ submoduleDef_41 p dep K 1 θ, F * Q ∈ aux_sym_8427 p dep K N b) :
    (Module.finrank K (submoduleDef_41 p dep K 1 θ) : ℝ) ≤
        finrankSubmoduleDef_10 (aux_decl_558 p dep K N (submoduleComapDef dep K z (aux_sym_5845 Finset.univ) θ)) b := by
  have hF0 : F ≠ 0 := by
    rintro rfl
    simp at hF
  have hinj : Function.Injective (LinearMap.mulLeft K F) := fun a b h => mul_left_cancel₀ hF0 h
  have h1 : aux_sym_5845 (Finset.univ : Finset ι) = 1 := by
    funext l
    simp [aux_sym_5845]
  have := finrank_le_of_submodule_lem_7 (a := aux_decl_558 p dep K N (submoduleComapDef dep K z (aux_sym_5845 Finset.univ) θ)) (b := b)
    (M := (submoduleDef_41 p dep K 1 θ).map (LinearMap.mulLeft K F))
        (by rintro _ ⟨Q, hQ, rfl⟩; exact hb Q hQ) (by
      rw [eq_of_submodule_lem_11, h1, Submodule.disjoint_def]
      rintro _ ⟨Q, hQ, rfl⟩ ⟨h2, -⟩
      have h3 : aux_sym_79 dep K z Q ∈ submoduleDef_80 p dep K 1 θ := aux_mem_lem_1140 hF h2
      have h4 := aux_mem_lem_2768 (fun _ => zero_le_one) z hQ
      have h5 : aux_sym_79 dep K z Q = 0 := by
        by_contra aux_sym_10106
        obtain ⟨a, ha⟩ := support_nonempty.2 aux_sym_10106
        exact lt_asymm (aux_iff_lem_549.1 h3 a ha) (aux_iff_lem_1151.1 h4 a ha)
      have h7 := aux_eq_lem_2881 (-z) z Q
      rw [h5, map_zero, neg_add_cancel, aux_eq_lem_9178] at h7
      simp [show Q = 0 from h7])
  rw [← (Submodule.equivMapOfInjective _ hinj _).finrank_eq] at this
  rw [finrankSubmoduleDef_10, le_sub_iff_add_le]
  exact_mod_cast this
end

end aux_sym_5167.aux_sym_10514
