import Proofs.MatrixLinear.PolynomialRingsNs106PolynomialRingsNs74
import Proofs.MatrixLinear.PolynomialRingsNs106LinearMatrixLinearMem

namespace Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106

open Module TensorProduct
open scoped NNReal Classical

theorem matrix_linear_eq_lem_7762 : IsMatrixLinearEqPred844 := by
  intro hC hK k F _ _ _ _ X hg Q
  have hfac : ∀ s, Q.ι s = Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k Q.Φ Q.G) Q.j
      (LinearMap.rTensor F Q.i.toLinearMap s) := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul u q => simp [MatrixLinearLinearNs.matrix_linear_eq_lem_6696]
    | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]
  have h_inj_hyp_112 : Function.Injective Q.i.toLinearMap := Q.i.toRingHom.injective
  have log_height_finrank_eq_zero_of_mvpoly_poly_lem := Module.Flat.rTensor_preserves_injective_linearMap (M := F) Q.i.toLinearMap h_inj_hyp_112
  have hinj : Function.Injective Q.ι := fun s t h => log_height_finrank_eq_zero_of_mvpoly_poly_lem (Q.inj (by rw [← hfac, ← hfac]; exact h))
  have h_lt_hyp_1456 : ∀ n : ℤ, ∀ q ∈ X.R n 0, Q.j q ∈ Q.Y.R n 0 := by
    intro n q hq
    have hq' : q ∈ matrixDef_200 k (n • X.K + 0) := hq
    have h1 := (hC.val_fld_2362 k F _ _).1 hq'
    show Q.j q ∈ matrixDef_200 Q.Φ (n • Q.Y.K + 0)
    refine (hC.val_fld_2362 Q.Φ Q.G _ _).2 fun P' => ?_
    rcases Q.card_le_lem_860 P' with ⟨P, hP⟩ | h_exists_hyp_124
    · have hKP := ((hK k F X hg Q).1 P' P hP).1
      have := h1 P
      simp only [Finsupp.smul_apply, add_zero,
        smul_eq_mul, hKP] at this ⊢
      by_cases polynomial_rings_eq_lem_1442 : q = 0
      · left; rw [polynomial_rings_eq_lem_1442, map_zero]
      · right
        rw [hP q]
        exact this.resolve_left polynomial_rings_eq_lem_1442
    · have hK0 := ((hK k F X hg Q).2 P' h_exists_hyp_124).1
      simp only [Finsupp.smul_apply, add_zero,
        smul_eq_mul, hK0, mul_zero, neg_zero]
      exact h_exists_hyp_124 q
  refine ⟨hinj, fun n s hs => ?_, fun n hn => ?_⟩
  · refine matrix_linear_prop_of_submodule_lem_96 (p := fun s => Q.ι s ∈ Q.Y.R n 0) (fun u _ q hq => ?_) (fun s t h1 h2 => ?_) hs
    · rw [MatrixLinearLinearNs.matrix_linear_eq_lem_6696, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (h_lt_hyp_1456 n q hq)
    · rw [map_add]
      exact Submodule.add_mem _ h1 h2
  · have hW : FiniteDimensional k (X.R n 0) := hC.val_fld_3990 k F _
    set combinatoricsGraphDef_180 := Module.finBasis k (X.R n 0) with h_step_hyp_63144
    set v : Fin (finrank k (X.R n 0)) → F := fun l => (combinatoricsGraphDef_180 l : F) with h_step_hyp_52626
    have core_arithmetic_eq_lem_15176 : LinearIndependent k v := combinatoricsGraphDef_180.linearIndependent.map' (X.R n 0).subtype (Submodule.ker_subtype _)
    have hind : LinearIndependent Q.Φ (fun l => Q.j (v l)) := by
      rw [Fintype.linearIndependent_iff]
      intro g h_ne_zero_hyp_186 l
      have h1 := Module.Flat.linearIndependent_one_tmul (S := Q.Φ) core_arithmetic_eq_lem_15176
      rw [Fintype.linearIndependent_iff] at h1
      refine h1 g ?_ l
      apply Q.inj
      rw [map_zero, ← h_ne_zero_hyp_186, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, Algebra.TensorProduct.productMap_apply_tmul,
        IsScalarTower.coe_toAlgHom', Algebra.smul_def]
    have h_mem_hyp_2074 : Submodule.span Q.Φ (Q.j '' X.R n 0) = Submodule.span Q.Φ (Set.range fun l => Q.j (v l)) := by
      refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
      · rintro _ ⟨q, hq, rfl⟩
        have e1 := congrArg Subtype.val (combinatoricsGraphDef_180.sum_repr ⟨q, hq⟩)
        simp only [Submodule.coe_sum, Submodule.coe_smul] at e1
        rw [← e1, map_sum]
        refine Submodule.sum_mem _ fun l _ => ?_
        rw [map_smul]
        exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
      · rintro _ ⟨l, rfl⟩
        exact ⟨v l, (combinatoricsGraphDef_180 l).2, rfl⟩
    have hfr : finrank Q.Φ (Submodule.span Q.Φ (Set.range fun l => Q.j (v l))) = finrank k (X.R n 0) := by
      rw [finrank_span_eq_card hind, Fintype.card_fin]
    have hle : Submodule.span Q.Φ (Q.j '' X.R n 0) ≤ Q.Y.R n 0 :=
      Submodule.span_le.2 (by rintro _ ⟨q, hq, rfl⟩; exact h_lt_hyp_1456 n q hq)
    have h_finite_hyp_36 : FiniteDimensional Q.Φ (Q.Y.R n 0) := hC.val_fld_3990 Q.Φ Q.G _
    have h_ne_zero_hyp_186 : (2 : ℤ) ≤ genus k F := by exact_mod_cast hg
    have hnz : (2 : ℤ) ≤ n := hn
    have d1 : (n • Q.Y.K + 0).deg_ne_lem = n * (2 * genus k F - 2) := by
      rw [add_zero, matrix_linear_eq_lem_10116, hC.val_fld_2456 Q.Φ Q.G Q.Y, Q.finrank_mem_lem_8]
    have d2 : (n • X.K + 0).deg_ne_lem = n * (2 * genus k F - 2) := by
      rw [add_zero, matrix_linear_eq_lem_10116, hC.val_fld_2456 k F X]
    have h1 : (finrank Q.Φ (Q.Y.R n 0) : ℤ) = n * (2 * genus k F - 2) + 1 - genus k F := by
      have := hC.val_fld_3828 Q.Φ Q.G (n • Q.Y.K + 0) (by rw [d1, Q.finrank_mem_lem_8]; nlinarith)
      rw [d1, Q.finrank_mem_lem_8] at this
      exact this
    have h2 : (finrank k (X.R n 0) : ℤ) = n * (2 * genus k F - 2) + 1 - genus k F := by
      have := hC.val_fld_3828 k F (n • X.K + 0) (by rw [d2]; nlinarith)
      rw [d2] at this
      exact this
    refine (Submodule.eq_of_le_of_finrank_le hle ?_).symm
    rw [h_mem_hyp_2074, hfr]
    have : (finrank Q.Φ (Q.Y.R n 0) : ℤ) = finrank k (X.R n 0) := by rw [h1, h2]
    exact_mod_cast this.le

end Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106
