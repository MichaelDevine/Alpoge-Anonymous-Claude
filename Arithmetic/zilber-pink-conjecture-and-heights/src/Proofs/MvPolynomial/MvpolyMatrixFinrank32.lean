import Proofs.NumberField.NumberFieldMvpolyMatrix124

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.Z.aux_sym_1601
open Matrix MvPolynomial Filter Topology aux_sym_6671.H
open aux_sym_9078.F (aux_sym_4014 aux_sym_138)
open aux_sym_2832 (AuxNs6773)
open aux_sym_2832.aux_sym_7288 (complexDef_631 finrankLogDef_3)
open Module (finrank)
theorem aux_lem_22399 : Countable aux_sym_4014 := ((Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h).to_subtype
theorem aux_lem_1026 {s : Set ℂ} {F : Subfield ℂ} (hs : s ⊆ F) {t : ℂ} (h : IsAlgebraic (Algebra.adjoin ℚ s) t) : IsAlgebraic F t := by
  have q : ∀ q : ℚ, algebraMap ℚ ℂ q ∈ F := fun q => by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem F q
  have le : Algebra.adjoin ℚ s ≤ (F.toIntermediateField q).toSubalgebra := Algebra.adjoin_le hs
  exact h.ringHom_of_comp_eq ((algebraMap (Algebra.adjoin ℚ s) ℂ).codRestrict F fun a => le a.2) (RingHom.id ℂ)
    (fun a b e => Subtype.ext (congrArg (fun x : F => (x : ℂ)) e)) (RingHom.ext fun _ => rfl)

end aux_sym_6671.Z.aux_sym_1601
