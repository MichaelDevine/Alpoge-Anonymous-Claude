import Proofs.NumberField.NumberFieldFinrankLog12

namespace aux_sym_5167.AuxNs1036
open aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs108

namespace AuxNs5209

private noncomputable def auxDef_4 (d : ℕ) : AuxNs455 (Fin d) 0 :=
  AuxNs455.mk Empty Empty.elim d (Function.Embedding.refl _) (fun _ => 0) Fin.elim0

private theorem finset_mem_lem_20 (d : ℕ) (i : Fin d) :
    i ∈ Finset.map (auxDef_4 d).e Finset.univ := by
  simp only [auxDef_4, Finset.mem_map]
  exact ⟨i, Finset.mem_univ i, rfl⟩

private theorem aux_lem_28031 (d : ℕ) : (auxDef_4 d).AuxNs32 0 := by
  refine ⟨(Fintype.card_eq_zero : Fintype.card Empty = 0).le, fun _ => ?_, fun i => Fin.elim0 i⟩
  simp [auxDef_4, aux_sym_388]

private theorem eq_of_number_field_lem_65 (k : Type) [Field k] [NumberField k] (c : Empty → k) :
    aux_decl_136 c = 1 := by
  simp [aux_decl_136]

private theorem aux_lem_29177 (k : Type) [Field k] (d : ℕ) (c : (auxDef_4 d).γ → k)
    (a : Fin d → k) : auxDef_13735 (auxDef_4 d) c a := by
  refine ⟨fun i hi => absurd (finset_mem_lem_20 d i) hi, fun v aux_sym_6589 _ => funext fun l => aux_sym_6589 l (finset_mem_lem_20 d l)⟩

end AuxNs5209

open AuxNs5209 in
theorem aux_lem_32647 : AuxNs5209 := fun k _ _ d =>
  ⟨auxDef_4 d, Empty.elim, rfl, aux_lem_28031 d, eq_of_number_field_lem_65 k _, aux_lem_29177 k d _⟩

end aux_sym_5167.AuxNs1036
