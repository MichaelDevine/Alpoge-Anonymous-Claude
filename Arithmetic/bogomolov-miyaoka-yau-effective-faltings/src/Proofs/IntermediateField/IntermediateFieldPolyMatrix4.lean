import Proofs.General.AuxDefs32
import Proofs.IntermediateField.IntermediateFieldValuationPolyMem4

noncomputable section
namespace aux_sym_5167.AuxNs99
open aux_sym_6463.V IsLocalRing Polynomial IntermediateField Module AuxNs4087

theorem aux_lem_17535 (h : AuxStruct152) : Frame := by
  intro K L _ _ _ _ _ _ W hW f hf
  classical
  have cl := h.closure K L W hW f hf
  haveI : Fintype (aux_decl_481 W f) := cl.1.fintype
  haveI : FiniteDimensional K⟮f⟯ L := aux_lem_9664 hf
  obtain ⟨Λ⟩ := aux_nonempty_lem_33 h hW hf
  have hcard := aux_lem_335 h hW hf Λ
  let h_step_31829 := Basis.mk (aux_lem_150 h hW hf Λ) (submodule_lem h hW hf Λ).ge
  let e := Fintype.equivFinOfCardEq hcard
  let β := h_step_31829.reindex e
  have hβ : ∀ a, β a = Λ.b (e.symm a) := fun a => by simp [β, h_step_31829]
  have h_step_22145 : ∀ a, β a ∈ aux_sym_2147 W.toSubring f := fun a => hβ a ▸ Λ.mem _
  have aux_sym_8282 : ∀ x, (∀ V ∈ aux_decl_481 W f, x ∈ V.V) → ∀ a, ∀ V ∈ aux_decl_481 W f, (β.repr x a : L) ∈ V.V := by
    intro x hx a V hV
    rw [Basis.repr_reindex_apply]
    have ex : ∑ i, (h_step_31829.repr x i : L) * Λ.b i = x := by
      conv_rhs => rw [← h_step_31829.sum_repr x]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, IntermediateField.algebraMap_apply, Basis.mk_apply]
    exact aux_sym_313 h hW hf Λ (a := fun i => (h_step_31829.repr x i : L)) (fun i => (h_step_31829.repr x i).2)
      (fun V hV => by rw [ex]; exact hx V hV) _ V hV
  refine ⟨?_, coeff_lt_lem_5 h hW hf, ?_⟩
  · rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype, ← hcard, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun V _ => by rw [Fintype.card_fin, Λ.rank]
  choose p hp hpW using fun a a' => cl.2.2.2.2.2.1 _ (mul_mem (h_step_22145 a) (h_step_22145 a'))
  let P : Matrix (Fin (finrank K⟮f⟯ L)) (Fin (finrank K⟮f⟯ L)) K[X] := Matrix.of p
  have aux_sym_6395 : aeval f P.det = ((Matrix.of fun a c => Algebra.trace K⟮f⟯ L (β a * β c)).det : L) := by
    rw [AlgHom.map_det, ← IntermediateField.algebraMap_apply, RingHom.map_det]
    congr 1
    refine Matrix.ext fun a c => ?_
    simp only [AlgHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      IntermediateField.algebraMap_apply, P]
    exact (hp a c).symm
  obtain ⟨aux_sym_1489, hV0⟩ := cl.2.1
  have u := matrix_det_eq_lem_39 h hW hf β h_step_22145 aux_sym_8282 aux_sym_1489 hV0
  rw [← aux_sym_6395] at u
  have hW' := (aux_sym_10512 h hW hV0 _).1 ((aux_sym_1489.V.valuation_le_one_iff _).1 u.le)
  obtain ⟨i, hi⟩ : ∃ i, ¬ W.valuation (P.det.coeff i) < 1 := by
    by_contra hc
    push_neg at hc
    exact ((coeff_aeval_iff_of_poly_lem_2 h hW hf hV0 hW').2 hc).ne u
  have v1 : W.valuation (P.det.coeff i) = 1 :=
    le_antisymm ((W.valuation_le_one_iff _).2 (hW' i)) (not_lt.1 hi)
  have c0 : P.det.coeff i ≠ 0 := fun z => by rw [z, map_zero] at v1; exact zero_ne_one v1
  exact ⟨β, P, i, h_step_22145, fun a a' => hp a a', ⟨c0, (aux_iff_lem_1960 W c0).1 v1⟩, aux_sym_8282⟩

end aux_sym_5167.AuxNs99
