import Proofs.Valuation.ValuationMatrixDet
import Proofs.Valuation.ValuationAlgHomNnrealNeZero
import Proofs.Valuation.ValuationAlgHomNnreal4

namespace aux_sym_5167.AuxNs6291.AuxNs6143

open Module AuxNs253
open scoped Classical NNReal

theorem aux_lem_23426 : auxDef_3126 := by
  intro cl k F _ _ _ _ E Z γ c hγ hd
  have reg : ∀ P ∈ Z, ∀ q : aux_sym_2217 k E, P.aux_decl_218 0 (q.1 * γ P) := fun P h q => by
    simpa using P.aux_sym_1014 cl.aux_sym_7194 ((cl.aux_sym_3971 _ _ _ _).1 q.2 P) (Or.inr (hγ P h).2.ge)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : aux_sym_2217 k E →ₗ[k] Z → k, ∀ q P, Φ q P = P.1.val (q * γ P) := ⟨
    { toFun := fun q P => P.1.val (q * γ P)
      map_add' := fun q q' => funext fun P => by
        simpa [add_mul] using P.1.aux_lem_530 cl.aux_sym_7194 cl.aux_sym_3120 cl.fld_124 cl.aux_sym_7926 (reg P P.2 q) (reg P P.2 q')
      map_smul' := fun a q => funext fun P => by simpa using P.1.aux_lem_119 cl a (reg P P.2 q) }, fun _ _ => rfl⟩
  have dg : AuxNs84.aux_sym_377 (E - ∑ x ∈ Z, Finsupp.single x 1) = E.aux_sym_377 - Z.card := by
    rw [AuxNs84.aux_lem_22815, AuxNs84.aux_sym_377.eq_1 (∑ x ∈ Z, _), Finsupp.sum_finsetSum_index (by simp) (by simp) |>.symm]
    simp
  have := cl.fld_1753 k F E
  have := cl.fld_1753 k F (E - ∑ x ∈ Z, Finsupp.single x 1)
  have e1 := Φ.finrank_range_add_finrank_ker
  have e2 := Submodule.finrank_mono (show (LinearMap.ker Φ).map (aux_sym_2217 k E).subtype ≤
      aux_sym_2217 k (E - ∑ x ∈ Z, Finsupp.single x 1) by
    rintro _ ⟨q, hq, rfl⟩
    refine (cl.aux_sym_3971 _ _ _ _).2 fun P => ?_
    rw [Finsupp.sub_apply, finsupp_sum_eq_of_finset_lem]
    split_ifs with h
    · refine (eq_or_ne q.1 0).imp_right fun q0 => ?_
      have := (P.aux_iff_lem_8 cl (reg P h q)).1 ((hΦ q ⟨P, h⟩).symm.trans (congrFun (LinearMap.mem_ker.1 hq) _))
      rw [P.aux_iff_lem_967 (mul_ne_zero q0 (hγ P h).1), cl.aux_sym_7194 k F P _ _ q0 (hγ P h).1, (hγ P h).2] at this
      change _ ≤ P.aux_sym_61 q.1
      omega
    · simpa using (cl.aux_sym_3971 _ _ _ _).1 q.2 P)
  rw [Submodule.finrank_map_subtype_eq] at e2
  have aux_sym_7858 := cl.fld_1690 k F E (by omega)
  have aux_sym_755 := cl.fld_1690 k F (E - ∑ x ∈ Z, Finsupp.single x 1) (by omega)
  have aux_sym_6595 := (LinearMap.range Φ).finrank_le
  obtain ⟨q, hq⟩ := LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (S := LinearMap.range Φ) (by
    rw [finrank_pi, Fintype.card_coe] at aux_sym_6595 ⊢
    omega)) fun P => c P
  exact ⟨q, q.2, fun P h => (hΦ q ⟨P, h⟩).symm.trans (congrFun hq _)⟩

end aux_sym_5167.AuxNs6291.AuxNs6143
