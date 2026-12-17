import Proofs.Valuation.ValuationDerivationPoly2
import Proofs.Valuation.ValuationDerivationSubmoduleMem

namespace aux_sym_5167.AuxNs6291.AuxNs417

open Module TensorProduct
open scoped NNReal Classical

theorem aux_lem_18283 : auxDef_6158 := by
  intro hC hK k F _ _ _ _ X hg Q
  have hfac : ∀ s, Q.ι s = Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k Q.Φ Q.G) Q.j
      (LinearMap.rTensor F Q.i.toLinearMap s) := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul u q => simp [AuxNs161.alg_hom_eq_lem_187]
    | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]
  have h_step_17598 : Function.Injective Q.i.toLinearMap := Q.i.toRingHom.injective
  have aux_sym_1417 := Module.Flat.rTensor_preserves_injective_linearMap (M := F) Q.i.toLinearMap h_step_17598
  have hinj : Function.Injective Q.ι := fun s t h => aux_sym_1417 (Q.inj (by rw [← hfac, ← hfac]; exact h))
  have h_step_35353 : ∀ n : ℤ, ∀ q ∈ X.R n 0, Q.j q ∈ Q.Y.R n 0 := by
    intro n q hq
    have hq' : q ∈ aux_sym_2217 k (n • X.K + 0) := hq
    have h1 := (hC.aux_sym_3971 k F _ _).1 hq'
    show Q.j q ∈ aux_sym_2217 Q.Φ (n • Q.Y.K + 0)
    refine (hC.aux_sym_3971 Q.Φ Q.G _ _).2 fun P' => ?_
    rcases Q.aux_sym_7738 P' with ⟨P, hP⟩ | h_step_13865
    · have hKP := ((hK k F X hg Q).1 P' P hP).1
      have := h1 P
      simp only [Finsupp.smul_apply, add_zero,
        smul_eq_mul, hKP] at this ⊢
      by_cases aux_sym_2439 : q = 0
      · left; rw [aux_sym_2439, map_zero]
      · right
        rw [hP q]
        exact this.resolve_left aux_sym_2439
    · have hK0 := ((hK k F X hg Q).2 P' h_step_13865).1
      simp only [Finsupp.smul_apply, add_zero,
        smul_eq_mul, hK0, mul_zero, neg_zero]
      exact h_step_13865 q
  refine ⟨hinj, fun n s hs => ?_, fun n hn => ?_⟩
  · refine of_submodule_lem_39 (p := fun s => Q.ι s ∈ Q.Y.R n 0) (fun u _ q hq => ?_) (fun s t h1 h2 => ?_) hs
    · rw [AuxNs161.alg_hom_eq_lem_187, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (h_step_35353 n q hq)
    · rw [map_add]
      exact Submodule.add_mem _ h1 h2
  · have hW : FiniteDimensional k (X.R n 0) := hC.fld_1753 k F _
    set aux_sym_2422 := Module.finBasis k (X.R n 0) with h_step_55926
    set v : Fin (finrank k (X.R n 0)) → F := fun l => (aux_sym_2422 l : F) with h_step_46596
    have aux_sym_6589 : LinearIndependent k v := aux_sym_2422.linearIndependent.map' (X.R n 0).subtype (Submodule.ker_subtype _)
    have hind : LinearIndependent Q.Φ (fun l => Q.j (v l)) := by
      rw [Fintype.linearIndependent_iff]
      intro g h_step_5611 l
      have h1 := Module.Flat.linearIndependent_one_tmul (S := Q.Φ) aux_sym_6589
      rw [Fintype.linearIndependent_iff] at h1
      refine h1 g ?_ l
      apply Q.inj
      rw [map_zero, ← h_step_5611, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, Algebra.TensorProduct.productMap_apply_tmul,
        IsScalarTower.coe_toAlgHom', Algebra.smul_def]
    have h_step_26873 : Submodule.span Q.Φ (Q.j '' X.R n 0) = Submodule.span Q.Φ (Set.range fun l => Q.j (v l)) := by
      refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
      · rintro _ ⟨q, hq, rfl⟩
        have e1 := congrArg Subtype.val (aux_sym_2422.sum_repr ⟨q, hq⟩)
        simp only [Submodule.coe_sum, Submodule.coe_smul] at e1
        rw [← e1, map_sum]
        refine Submodule.sum_mem _ fun l _ => ?_
        rw [map_smul]
        exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
      · rintro _ ⟨l, rfl⟩
        exact ⟨v l, (aux_sym_2422 l).2, rfl⟩
    have hfr : finrank Q.Φ (Submodule.span Q.Φ (Set.range fun l => Q.j (v l))) = finrank k (X.R n 0) := by
      rw [finrank_span_eq_card hind, Fintype.card_fin]
    have hle : Submodule.span Q.Φ (Q.j '' X.R n 0) ≤ Q.Y.R n 0 :=
      Submodule.span_le.2 (by rintro _ ⟨q, hq, rfl⟩; exact h_step_35353 n q hq)
    have h_step_10042 : FiniteDimensional Q.Φ (Q.Y.R n 0) := hC.fld_1753 Q.Φ Q.G _
    have h_step_5611 : (2 : ℤ) ≤ aux_sym_2928 k F := by exact_mod_cast hg
    have hnz : (2 : ℤ) ≤ n := hn
    have d1 : (n • Q.Y.K + 0).aux_sym_377 = n * (2 * aux_sym_2928 k F - 2) := by
      rw [add_zero, aux_eq_lem_11932, hC.fld_1093 Q.Φ Q.G Q.Y, Q.aux_sym_9579]
    have d2 : (n • X.K + 0).aux_sym_377 = n * (2 * aux_sym_2928 k F - 2) := by
      rw [add_zero, aux_eq_lem_11932, hC.fld_1093 k F X]
    have h1 : (finrank Q.Φ (Q.Y.R n 0) : ℤ) = n * (2 * aux_sym_2928 k F - 2) + 1 - aux_sym_2928 k F := by
      have := hC.fld_1690 Q.Φ Q.G (n • Q.Y.K + 0) (by rw [d1, Q.aux_sym_9579]; nlinarith)
      rw [d1, Q.aux_sym_9579] at this
      exact this
    have h2 : (finrank k (X.R n 0) : ℤ) = n * (2 * aux_sym_2928 k F - 2) + 1 - aux_sym_2928 k F := by
      have := hC.fld_1690 k F (n • X.K + 0) (by rw [d2]; nlinarith)
      rw [d2] at this
      exact this
    refine (Submodule.eq_of_le_of_finrank_le hle ?_).symm
    rw [h_step_26873, hfr]
    have : (finrank Q.Φ (Q.Y.R n 0) : ℤ) = finrank k (X.R n 0) := by rw [h1, h2]
    exact_mod_cast this.le

end aux_sym_5167.AuxNs6291.AuxNs417
