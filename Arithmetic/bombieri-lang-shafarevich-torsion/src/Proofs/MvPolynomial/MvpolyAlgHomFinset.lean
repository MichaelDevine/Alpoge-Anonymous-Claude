import Proofs.IntermediateField.IntermediateFieldMvpolyPoly44
import Proofs.IntermediateField.IntermediateFieldMvpolyIdealLe7
import Proofs.IntermediateField.IntermediateFieldRingHomAlgHom2

noncomputable section

open MvPolynomial

namespace aux_sym_4033

theorem aux_lem_31738 : derivationMvpolyMatrixDef_4 → intermediateFieldMvpolyAlgHomDef_7 → mvpolySubringFinsetDef := fun aux_sym_6682 st n d d3 Ω _ _ _ T => by
  classical
  obtain ⟨F, _, _, _, T', j, fg, aux_sym_7117, hj⟩ := aux_sym_8878.field T
  obtain ⟨S, s1, s2, aux_sym_7098⟩ := aux_sym_8796.AuxNs334 (Φ := fun P u => ∃ s : Finset (MvPolynomial (Fin n) Ω), ∀ y : finsetDef_141 n d → F,
    (∀ O : ValuationSubring F, (∀ c ∈ T', c ∈ O) → AuxNs6688 O (aux_decl_791 y)) → (∀ Q ∈ P, aeval y Q = 0) → aeval y u ≠ 0 →
      ∃ h : GL (Fin n) Ω, subst h.val (map (algebraMap F Ω) (aux_decl_791 y)) ∈ s) fun K _ _ x t => (st n d K x d3 t).imp fun u h => ⟨h.1, h.2 F Ω T' fg⟩
  choose! s hs using s2
  refine ⟨s1.toFinset.biUnion s, fun G hG aux_sym_10448 => ?_⟩
  obtain ⟨y, e⟩ : ∃ y : finsetDef_141 n d → F, aux_decl_791 y = map j G := ⟨_, aux_sym_8796.aux_sym_198 (hG.map j)⟩
  obtain ⟨q, aux_sym_3042, a, a'⟩ := aux_sym_7098 F y
  obtain ⟨γ, h⟩ := hs q aux_sym_3042 y (fun O hO => (hj O hO).elim fun i aux_sym_1143 =>
    ⟨map i G, by rw [map_map, aux_sym_1143, e], ((aux_sym_6682 n _ G).2.2.2.2.2.1 _ i).2.2.2.2 aux_sym_10448⟩) a a'
  rw [e, map_map, aux_sym_7117] at h
  exact ⟨γ, Finset.mem_biUnion.2 ⟨q, s1.mem_toFinset.2 aux_sym_3042, h⟩⟩

end aux_sym_4033
