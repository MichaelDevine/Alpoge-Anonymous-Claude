import Proofs.IntermediateField.IntermediateFieldMvpolyComplex3
import Proofs.MvPolynomial.MvpolyIdealLocalization5
import Proofs.MvPolynomial.MvpolySubmoduleIdeal

set_option autoImplicit false
namespace AuxNs2186.AuxNs2720
open MvPolynomial
theorem aux_lem_11424 (dom : aux_sym_10601.A.AuxNs3028) (K : aux_sym_4970.AuxStruct245.AuxStruct41) (aux_sym_6360 : aux_sym_4970.AuxStruct245.auxDef_13449) (exs : aux_sym_4970.AuxNs378.auxDef_5456) (aux_sym_9101 : aux_sym_4970.complexEvalDef_4) (aux_sym_1460 : aux_sym_4970.idealComplexEventuallyDef_2) : AuxNs2186.auxDef_9742 := by
  obtain ⟨L⟩ := aux_sym_6360
  refine (aux_sym_9710.AuxNs2720.computable_le_lem_5 K exs L dom aux_sym_9101 aux_sym_1460 fun _ _ _ _ => aux_sym_4970.MvpolySubmoduleNs9.eventually_filter_lem_10).imp fun g h => ⟨h.1, fun σ ι κ _ _ α π q w l hq hw => ?_⟩
  cases isEmpty_or_nonempty κ
  · exact fun x hx P hP => hx P (by rw [eq_C_of_isEmpty P, totalDegree_C]; exact Nat.zero_le _) hP
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := ι) (β := Fin σ) (by rw [Fintype.card_fin]; omega)
  obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le (α := κ) (β := Fin σ) (by rw [Fintype.card_fin]; omega)
  exact aux_sym_9710.AuxNs2720.aux_sym_27 f s _ (Function.leftInverse_invFun s.injective) π q w (h.2 _ _ le_rfl α _ _ _ (fun a => (totalDegree_rename_le _ _).trans (hq a))
    ((totalDegree_rename_le _ _).trans hw))
end AuxNs2186.AuxNs2720
