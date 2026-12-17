module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly41
public import Proofs.Scheme.SchemeSheafNumberField2

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs973
open NumberField Module TopologicalSpace aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs416 AuxNs4790

theorem aux_sym_4372 {k : Type} [Field k] [NumberField k] {V : AuxNs4790 k} {q s : ℕ} (𝒜 : V.AuxStruct20 q s)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.AuxStruct13 F) (hP : ∃ i, P.pt ∈ (𝒜.U i).1) (w : aux_sym_9762 F) :
    ∃ i, 𝒜.auxDef_13083 P w i := by
  classical
  obtain ⟨i, hi, aux_sym_2099⟩ := Finset.exists_min_image (Finset.univ.filter fun i => P.pt ∈ (𝒜.U i).1)
    (fun i => Finset.univ.fold max 1 fun j => w.norm (P.aux_sym_42 (𝒜.t i j)))
    (by obtain ⟨i, h⟩ := hP; exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩)
  refine ⟨i, (Finset.mem_filter.1 hi).2, fun i' hi' B hB hb j => ?_⟩
  have h1 : w.norm (P.aux_sym_42 (𝒜.t i j)) ≤ Finset.univ.fold max 1 fun j => w.norm (P.aux_sym_42 (𝒜.t i j)) :=
    (Finset.le_fold_max _).2 (Or.inr ⟨j, Finset.mem_univ _, le_rfl⟩)
  have h2 := aux_sym_2099 i' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi'⟩)
  have h3 : (Finset.univ.fold max 1 fun j => w.norm (P.aux_sym_42 (𝒜.t i' j))) ≤ B :=
    (Finset.fold_max_le _).2 ⟨hB, fun j _ => hb j⟩
  linarith

end aux_sym_5167.AuxNs416.AuxNs973
