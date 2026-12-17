import Proofs.Valuation.ValuationDerivationPoly2
import Proofs.Valuation.ValuationDerivationSubmoduleMem

namespace aux_sym_5167.AuxNs6291.AuxNs417

open Module TensorProduct
open scoped NNReal Classical

theorem aux_lem_32063 : auxDef_10286 := by
  intro hC hSt hK aux_sym_10652 aux_sym_9857 h_step_45528 h_step_35481 k F _ _ _ _ X hg Q h_step_4889 Δ hΔ
  have gen : ∀ (o : aux_sym_9762 k F) (m : ℤ) (i : ℕ), m ≤ 4 * aux_sym_2928 k F - 4 →
      ∀ s ∈ box (aux_sym_2217 k (.single o m)) (aux_sym_2217 k (.single o m)) ⊓ aux_sym_7754 X.D i, s ≠ 0 → Δ.aux_sym_61 (Q.ι s) = i →
        Q.aux_sym_311 Δ 12 12 i := by
    intro o m i hm s hs hs0 h_step_26621 P'
    rcases Q.aux_sym_7738 P' with ⟨P, hP⟩ | h_step_13865
    · obtain ⟨s', hs', aux_sym_8036, he⟩ :=
        h_step_45528 k F X hg Q (.single o m) i (by rw [finsupp_eq_lem_38]; exact hm) s hs hs0 P' P hP
      obtain ⟨hKP, hnm, -⟩ := (hK k F X hg Q).1 P' P hP
      have h_step_22529 : Δ ≠ P' := fun h => hnm (h ▸ hΔ.1)
      refine ⟨s', hs', aux_sym_8036, ?_⟩
      simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.neg_apply, Finsupp.single_apply, if_neg h_step_22529,
        hKP, smul_eq_mul, neg_zero, add_zero]
      exact he
    · obtain ⟨-, h2, h3⟩ := h_step_35481 k F X hg Q h_step_4889 Δ hΔ o m i hm s hs hs0 P' h_step_13865
      have hK0 := ((hK k F X hg Q).2 P' h_step_13865).1
      by_cases h_step_22529 : P' = Δ
      · obtain ⟨s', hs', aux_sym_8036, he⟩ := h2
        refine ⟨s', hs', aux_sym_8036, ?_⟩
        rw [h_step_22529] at he hK0 ⊢
        simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.neg_apply, Finsupp.single_eq_same, hK0,
          smul_zero, zero_add, he, h_step_26621]
        ring
      · obtain ⟨s', hs', aux_sym_8036, he⟩ := h3 h_step_22529
        refine ⟨s', hs', aux_sym_8036, ?_⟩
        simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.neg_apply, Finsupp.single_apply,
          if_neg (Ne.symm h_step_22529), hK0, smul_zero, neg_zero, add_zero, he]
  obtain ⟨o⟩ : Nonempty (aux_sym_9762 k F) := by
    have := hC.fld_2430 k F
    exact inferInstance
  have h_step_35943 : Q.ι ((1 : F) ⊗ₜ[k] (1 : F)) = 1 := by
    rw [AuxNs161.alg_hom_eq_lem_187, map_one, map_one, map_one, one_mul]
  have h1 : (1 : F) ∈ aux_sym_2217 k (.single o 0) := by
    rw [Finsupp.single_zero]
    simpa using alg_hom_mem_lem_73 hC.aux_sym_3971 hC.fld_124 (F := F) (1 : k)
  have hne1 : (1 : F) ⊗ₜ[k] (1 : F) ≠ 0 := fun h => by
    have := congrArg Q.ι h
    rw [h_step_35943, map_zero] at this
    exact one_ne_zero this
  refine ⟨gen o 0 0 (by omega) _ (Submodule.mem_inf.2 ⟨mem_of_submodule_lem_48 h1 h1, by rw [aux_lem_30857]; trivial⟩) hne1
    (by rw [h_step_35943, Δ.aux_lem_603 hC.aux_sym_7194]; rfl), fun j hj => ?_⟩
  obtain ⟨s, hs, hs0⟩ := hSt k F X j (.single o (4 * aux_sym_2928 k F - 4)) hj (by rw [finsupp_eq_lem_38])
  have hinj := (aux_sym_10652 k F X hg Q).1
  have h_step_49950 : Q.ι s ≠ 0 := fun h => hs0 (hinj (by rw [h, map_zero]))
  have h_step_17180 := ((aux_sym_9857 k F X hg Q Δ hΔ j).1 s).1 (Submodule.mem_inf.1 hs).2
  have hj0 : (j : ℤ) ≤ Δ.aux_sym_61 (Q.ι s) := (Δ.aux_iff_lem_967 h_step_49950).1 h_step_17180
  obtain ⟨⟨h0, aux_sym_10106⟩, -, -⟩ := h_step_35481 k F X hg Q h_step_4889 Δ hΔ o (4 * aux_sym_2928 k F - 4) j le_rfl s hs hs0 Δ hΔ.1
  have aux_sym_1391 : ((Δ.aux_sym_61 (Q.ι s)).toNat : ℤ) = Δ.aux_sym_61 (Q.ι s) := Int.toNat_of_nonneg h0
  refine ⟨(Δ.aux_sym_61 (Q.ι s)).toNat, by omega, by omega, gen o _ _ le_rfl s
    (Submodule.mem_inf.2 ⟨(Submodule.mem_inf.1 hs).1, ((aux_sym_9857 k F X hg Q Δ hΔ _).1 s).2 (Or.inr aux_sym_1391.le)⟩) hs0
    aux_sym_1391.symm⟩

end aux_sym_5167.AuxNs6291.AuxNs417
