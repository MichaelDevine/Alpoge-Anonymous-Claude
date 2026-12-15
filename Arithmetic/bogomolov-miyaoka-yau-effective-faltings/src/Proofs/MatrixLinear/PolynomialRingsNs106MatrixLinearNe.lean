import Proofs.MatrixLinear.PolynomialRingsNs106PolynomialRingsNs74
import Proofs.MatrixLinear.PolynomialRingsNs106LinearMatrixLinearMem

namespace Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106

open Module TensorProduct
open scoped NNReal Classical

theorem matrix_linear_ne_zero_lem_836 : IsMatrixLinearEqPred1426 := by
  intro hC hSt hK val_fld_6544 prop_fld_2140 h_step_hyp_51402 h_le_hyp_9956 k F _ _ _ _ X hg Q h_step_hyp_5570 Δ hΔ
  have gen : ∀ (o : Place k F) (m : ℤ) (i : ℕ), m ≤ 4 * genus k F - 4 →
      ∀ s ∈ box (matrixDef_200 k (.single o m)) (matrixDef_200 k (.single o m)) ⊓ matrix_det_eq_lem_252 X.D i, s ≠ 0 → Δ.nat_deg_exists_lem (Q.ι s) = i →
        Q.WittSubspaceNs64 Δ 12 12 i := by
    intro o m i hm s hs hs0 h_step_hyp_30152 P'
    rcases Q.card_le_lem_860 P' with ⟨P, hP⟩ | h_exists_hyp_124
    · obtain ⟨s', hs', coeff_ne_zero_of_val_lem, he⟩ :=
        h_step_hyp_51402 k F X hg Q (.single o m) i (by rw [polynomial_rings_eq_lem_1690]; exact hm) s hs hs0 P' P hP
      obtain ⟨hKP, hnm, -⟩ := (hK k F X hg Q).1 P' P hP
      have h_step_hyp_25468 : Δ ≠ P' := fun h => hnm (h ▸ hΔ.1)
      refine ⟨s', hs', coeff_ne_zero_of_val_lem, ?_⟩
      simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.neg_apply, Finsupp.single_apply, if_neg h_step_hyp_25468,
        hKP, smul_eq_mul, neg_zero, add_zero]
      exact he
    · obtain ⟨-, h2, h3⟩ := h_le_hyp_9956 k F X hg Q h_step_hyp_5570 Δ hΔ o m i hm s hs hs0 P' h_exists_hyp_124
      have hK0 := ((hK k F X hg Q).2 P' h_exists_hyp_124).1
      by_cases h_step_hyp_25468 : P' = Δ
      · obtain ⟨s', hs', coeff_ne_zero_of_val_lem, he⟩ := h2
        refine ⟨s', hs', coeff_ne_zero_of_val_lem, ?_⟩
        rw [h_step_hyp_25468] at he hK0 ⊢
        simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.neg_apply, Finsupp.single_eq_same, hK0,
          smul_zero, zero_add, he, h_step_hyp_30152]
        ring
      · obtain ⟨s', hs', coeff_ne_zero_of_val_lem, he⟩ := h3 h_step_hyp_25468
        refine ⟨s', hs', coeff_ne_zero_of_val_lem, ?_⟩
        simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.neg_apply, Finsupp.single_apply,
          if_neg (Ne.symm h_step_hyp_25468), hK0, smul_zero, neg_zero, add_zero, he]
  obtain ⟨o⟩ : Nonempty (Place k F) := by
    have := hC.val_fld_5518 k F
    exact inferInstance
  have h_le_hyp_10096 : Q.ι ((1 : F) ⊗ₜ[k] (1 : F)) = 1 := by
    rw [MatrixLinearLinearNs.matrix_linear_eq_lem_6696, map_one, map_one, map_one, one_mul]
  have h1 : (1 : F) ∈ matrixDef_200 k (.single o 0) := by
    rw [Finsupp.single_zero]
    simpa using matrix_linear_mem_lem_2804 hC.val_fld_2362 hC.val_fld_270 (F := F) (1 : k)
  have hne1 : (1 : F) ⊗ₜ[k] (1 : F) ≠ 0 := fun h => by
    have := congrArg Q.ι h
    rw [h_le_hyp_10096, map_zero] at this
    exact one_ne_zero this
  refine ⟨gen o 0 0 (by omega) _ (Submodule.mem_inf.2 ⟨matrix_linear_mem_of_submodule_lem_96 h1 h1, by rw [polynomial_rings_le_of_mvpoly_poly_lem_182]; trivial⟩) hne1
    (by rw [h_le_hyp_10096, Δ.artin_galois_eq_zero_lem_10 hC.val_eq_lem_308]; rfl), fun j hj => ?_⟩
  obtain ⟨s, hs, hs0⟩ := hSt k F X j (.single o (4 * genus k F - 4)) hj (by rw [polynomial_rings_eq_lem_1690])
  have hinj := (val_fld_6544 k F X hg Q).1
  have h_lt_hyp_2068 : Q.ι s ≠ 0 := fun h => hs0 (hinj (by rw [h, map_zero]))
  have h_mem_hyp_1406 := ((prop_fld_2140 k F X hg Q Δ hΔ j).1 s).1 (Submodule.mem_inf.1 hs).2
  have hj0 : (j : ℤ) ≤ Δ.nat_deg_exists_lem (Q.ι s) := (Δ.matrix_linear_iff_lem_570 h_lt_hyp_2068).1 h_mem_hyp_1406
  obtain ⟨⟨h0, core_arithmetic_eq_lem_23628⟩, -, -⟩ := h_le_hyp_9956 k F X hg Q h_step_hyp_5570 Δ hΔ o (4 * genus k F - 4) j le_rfl s hs hs0 Δ hΔ.1
  have prop_fld_236 : ((Δ.nat_deg_exists_lem (Q.ι s)).toNat : ℤ) = Δ.nat_deg_exists_lem (Q.ι s) := Int.toNat_of_nonneg h0
  refine ⟨(Δ.nat_deg_exists_lem (Q.ι s)).toNat, by omega, by omega, gen o _ _ le_rfl s
    (Submodule.mem_inf.2 ⟨(Submodule.mem_inf.1 hs).1, ((prop_fld_2140 k F X hg Q Δ hΔ _).1 s).2 (Or.inr prop_fld_236.le)⟩) hs0
    prop_fld_236.symm⟩

end Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106
