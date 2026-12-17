module

public import Proofs.Matrix.MatrixFilterNorm2
public import Proofs.Matrix.MatrixFilterEnnrealEq
import Proofs.Matrix.MatrixEnnrealNnreal7

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65
variable {r : aux_sym_9784 (aux_sym_1917 auxDef_9505) (aux_sym_1917 auxDef_9505)}

open AuxNs5675 in
theorem eq_of_finset_lem_422 (h : AuxNs2687 r) {ρ : AuxNs2179 r} (m : AuxStruct305 ρ) {I I' : Finset auxDef_9505} (hd : Disjoint I I')
    (w : MatrixFinsetStruct r I I') {ι κ : Type} [Fintype ι] [Fintype κ] (S : m.W.N.Sub ι) (T : m.W.N.Sub κ)
    (hS : AuxNs362 (finsetDef_67 aux_sym_1917.AuxNs423 m.F I) ι S) (hT : AuxNs362 (finsetDef_67 aux_sym_1917.AuxNs423 m.F I') κ T) :
    aux_sym_3844.aux_sym_6360 (M := m.W.N) (S.aux_decl_828 T) = aux_sym_3844.aux_sym_6360 S * aux_sym_3844.aux_sym_6360 T := by
  obtain ⟨ρ'⟩ := w.r.aux_nonempty_lem_31
  obtain ⟨W⟩ : Nonempty (AuxNs6111 ρ' (w.A.pc aux_sym_1917.aux_sym_256, w.B.pc aux_sym_1917.aux_sym_256) (w.A.pr aux_sym_1917.aux_sym_256, w.B.pr aux_sym_1917.aux_sym_256)) :=
    aux_lem_6461 _ _ _ le_sup_right (by rw [ρ'.M.aux_eq_lem_15046, ρ'.aux_lem_32056]; exact ENNReal.ofReal_ne_top)
  have L := aux_sym_307 ρ ρ'
  obtain ⟨S', aux_sym_5370, _, _, U, hU, aux_sym_5059⟩ := aux_eq_lem_14969 W m h hS
  obtain ⟨T', eT, _, _, U', hU', aux_sym_3610⟩ := aux_eq_lem_1135 W m h hT
  exact (L.aux_sym_9251 (L.aux_decl_828 aux_sym_5370 eT)).trans ((aux_eq_lem_7249 W hU hU' aux_sym_5059 aux_sym_3610).trans
    (congrArg₂ (· * ·) (L.aux_sym_9251 aux_sym_5370).symm (L.aux_sym_9251 eT).symm))

theorem aux_lem_30262 (h : AuxNs2687 r) {ρ : AuxNs2179 r} (m : AuxStruct305 ρ)
    (w : ∀ I I', Disjoint I I' → Nonempty (MatrixFinsetStruct r I I')) : AuxNs2568 aux_sym_1917.AuxNs423 m.F :=
  fun I I' hd _ _ _ _ S T hS hT => (w I I' hd).elim fun w =>
    aux_eq_lem_1699 _ _ (fun S T hS hT => eq_of_finset_lem_422 h m hd w S T hS hT) S T hS hT

end aux_sym_4249.AuxNs65
