module

public import Proofs.Matrix.MatrixFilterEnnreal2
public import Proofs.Matrix.MatrixFilterEnnrealEq4
import Proofs.Matrix.MatrixEnnrealNnreal18

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65
variable {r : aux_sym_9784 (aux_sym_1917 auxDef_9505) (aux_sym_1917 auxDef_9505)}

open AuxNs5675 in
theorem eq_of_finset_lem_422 (h : AuxNs2687 r) {ρ : AuxNs2179 r} (m : AuxStruct305 ρ) {I I' : Finset auxDef_9505}
    (hd : Disjoint I I') (w : MatrixFinsetStruct r I I') {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : m.W.N.Sub ι) (T : m.W.N.Sub κ)
    (hS : AuxNs362 (finsetDef_67 aux_sym_1917.AuxNs423 m.F I) ι S) (hT : AuxNs362 (finsetDef_67 aux_sym_1917.AuxNs423 m.F I') κ T) :
    aux_sym_3844.aux_sym_6360 (M := m.W.N) (S.aux_decl_828 T) = aux_sym_3844.aux_sym_6360 S * aux_sym_3844.aux_sym_6360 T := by
  obtain ⟨ρ'⟩ := AuxNs1445.aux_nonempty_lem_31 w.r
  have L := aux_sym_307 (w := w) ρ ρ'
  have hfin (a b) : ρ'.M.rel (ρ'.U a ⊔ ρ'.K b) (ρ'.K b) ≠ ⊤ := by
    have := ρ'.M.rel_map 1 (ρ'.U a) (ρ'.K b); simp_all [AuxNs2179.aux_lem_32056]
  obtain ⟨W⟩ := aux_lem_6461 _ _ _ L.le' (hfin _ _)
  obtain ⟨S', aux_sym_10652, _, _, U, hU, hS'⟩ := aux_eq_lem_14969 W m h hS
  obtain ⟨T', h_step_23329, _, _, U', hU', hT'⟩ := aux_eq_lem_1135 W m h hT
  rw [L.aux_sym_9251 (L.aux_decl_828 aux_sym_10652 h_step_23329), L.aux_sym_9251 aux_sym_10652, L.aux_sym_9251 h_step_23329, aux_eq_lem_7249 W hU hU' hS' hT']

theorem aux_lem_30262 (h : AuxNs2687 r) {ρ : AuxNs2179 r} (m : AuxStruct305 ρ)
    (w : ∀ I I', Disjoint I I' → Nonempty (MatrixFinsetStruct r I I')) : AuxNs2568 aux_sym_1917.AuxNs423 m.F :=
  fun I I' hd => aux_eq_lem_1699 _ _ (eq_of_finset_lem_422 h m hd (w I I' hd).some)

end aux_sym_4249.AuxNs65
