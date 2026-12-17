import Proofs.Polynomial.PolyMatrixSubmodule6
import Proofs.Polynomial.PolyLinearMapAlgHomEq
set_option autoImplicit false

namespace aux_sym_7646.aux_sym_8701

theorem aux_lem_8556 : algHomComplexListDef := by
  intro A _ _ n T
  obtain ⟨aux_sym_1850, st, re⟩ := AuxNs76.aux_decl_114 n (aux_sym_118 n) fun _ => rfl
  have s : ∀ T : A, aux_sym_178 n T = Polynomial.aeval T (AuxNs76.aux_sym_251 n (aux_sym_118 n)) := fun T => AuxNs76.aux_eq_lem_7846 T
  refine ⟨fun T' X h => ⟨fun k => AuxNs76.aux_lem_4 h _, ?_⟩, fun R T' a b c d => ?_,
    fun g => AuxNs76.aux_sym_8186 aux_sym_1850 st g (fun k => aux_sym_297 n k T) (aux_sym_178 n T) (fun _ => rfl) (s T), fun V _ _ ρ k v l h => ⟨fun j _ => ?_, ?_⟩⟩
  · rw [s, s]
    exact AuxNs76.aux_lem_4 h _
  · rw [s, s]
    exact AuxNs76.rel re R a b c d
  · refine (AuxNs76.aux_sym_7358 ρ h _).trans ?_
    rw [AuxNs76.ev aux_sym_1850 j l, ite_smul, one_smul, zero_smul]
  · rw [s, AuxNs76.aux_sym_7358 ρ h, AuxNs76.aux_eq_lem_16546 aux_sym_1850 l]

end aux_sym_7646.aux_sym_8701
