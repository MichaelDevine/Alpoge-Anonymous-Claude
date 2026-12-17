import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe5
set_option autoImplicit false

namespace AuxNs6005.AuxNs6154
end AuxNs6005.AuxNs6154
namespace AuxNs3345.AuxNs6154
open AuxNs6005 AuxNs6005.AuxNs6154
variable [AuxNs51]
open MvPolynomial aux_sym_10583 AuxNs AuxNs5267 AuxNs3482
attribute [local irreducible] AuxNs3482.aux_sym_8248
noncomputable section

theorem aux_sym_2907 : auxDef_12123 := fun M κ δ D k G ok => by
  classical
  obtain ⟨s, s1, s2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := AuxStruct153 M aux_sym_7787) {P ∈ D.I | P.totalDegree ≤ k}).1
    (IsNoetherian.noetherian _)
  have l := ok.le
  have t2 := D.two
  choose h d e using fun i => aux_sym_5167.AuxNs395.aux_lem_7117 aux_sym_7787 (Fin (M + 1)) (Option (Fin (M + 1)) ⊕ s) k
    (Sum.elim (fun o => o.elim (X i - 1) D.F) Subtype.val) (by
      rintro ((_ | j) | P)
      · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega)) (totalDegree_one.trans_le k.zero_le))
      · exact (D.aux_sym_2222 j).totalDegree_le.trans (by omega)
      · exact (s1 P.2).2) fun y => by_contra fun z => by
      obtain ⟨x, rfl⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := aux_sym_7787) (K := AlgebraicClosure aux_sym_7787)).2.comp_left y
      simp only [aeval_algebraMap_apply, map_ne_zero, not_exists, not_not] at z
      have := z (.inl none)
      rw [D.nd x (ok.cut x fun P a b => (Submodule.span_le (p := aux_sym_407 aux_sym_7787 x)).2 (fun Q c => z (.inr ⟨Q, c⟩))
        (s2.le (Submodule.subset_span ⟨a, b⟩))) (funext fun j => z (.inl (some j)))] at this
      simp at this
  obtain ⟨t, ht⟩ : ∃ t, t = aux_sym_5167.AuxNs333.auxDef_1055 (Fintype.card (Fin (M + 1))) k := ⟨_, rfl⟩
  rw [← ht] at d
  obtain ⟨L, _, _, _, x, hx⟩ := aux_sym_10583.D.aux_sym_296 D.prime
  refine ⟨t, ?_, fun i j => if x i = 0 then 0 else ∑ m ∈ Finset.range (t + 1), X i ^ (t - m) * homogeneousComponent m (h i (.inl (some j))),
    fun i => ?_⟩
  · have a := aux_sym_8093 (a := M) (x := k) 0
    have b := aux_le_lem_4708 0 k
    rw [ht, Fintype.card_fin]
    exact aux_decl_769 5 0 ((((Le.aux_decl_256 a).add Le.aux_sym_373).add Le.aux_sym_373).mul (((Le.aux_decl_256 b).add Le.aux_sym_373).pow (((Le.aux_decl_256 a).add Le.aux_sym_373).add Le.aux_sym_373)))
  have hm : ∀ j, (∑ m ∈ Finset.range (t + 1), X i ^ (t - m) * homogeneousComponent m (h i (.inl (some j)))).IsHomogeneous t := fun j =>
    IsHomogeneous.sum _ _ _ fun m a => (Nat.sub_add_cancel (Finset.mem_range_succ_iff.1 a)).subst
      ((isHomogeneous_X_pow i _).mul (homogeneousComponent_isHomogeneous m _))
  rw [← hx]
  by_cases z : x i = 0
  · simp only [if_pos z, zero_mul, Finset.sum_const_zero, sub_zero]
    exact ⟨Ideal.pow_mem_of_mem _ ((aeval_X x i).trans z) _ (by omega), fun _ => isHomogeneous_zero _ _ _⟩
  simp only [if_neg z]
  refine ⟨?_, hm⟩
  have w : ((x i)⁻¹ • x) i = 1 := inv_mul_cancel₀ z
  have u := congrArg (aeval ((x i)⁻¹ • x)) (e i)
  have v : ∀ P : s, aeval ((x i)⁻¹ • x) P.1 = 0 := fun P => aux_sym_9861.aux_le_lem_1979 D.hom hx.ge _ (s1 P.2).1
  have c : ∀ P : AuxStruct153 M aux_sym_7787, P.totalDegree ≤ t → ∑ m ∈ Finset.range (t + 1), aeval ((x i)⁻¹ • x) (homogeneousComponent m P) =
      aeval ((x i)⁻¹ • x) P := fun P b => by
    rw [← map_sum, ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ b)) fun m _ q => homogeneousComponent_eq_zero _ _
      (not_le.1 (mt Finset.mem_range_succ_iff.2 q)), sum_homogeneousComponent]
  show aeval x _ = 0
  rw [← smul_inv_smul₀ z x, AuxNs.aeval_eq_lem_68 ((isHomogeneous_X_pow i _).sub (IsHomogeneous.sum _ _ _ fun j _ => (hm j).mul (D.aux_sym_2222 j)))]
  refine mul_eq_zero_of_right _ ?_
  simp only [Fintype.sum_sum_type, Fintype.sum_option, map_add, map_sum, map_mul, map_sub, map_one, Sum.elim_inl, Sum.elim_inr,
    Option.elim, aeval_X, w, v, sub_self, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero] at u
  simp only [map_sub, map_pow, map_sum, map_mul, aeval_X, w, one_pow, one_mul, c _ (d _ _), sub_eq_zero]
  exact u.symm

end
end AuxNs3345.AuxNs6154
