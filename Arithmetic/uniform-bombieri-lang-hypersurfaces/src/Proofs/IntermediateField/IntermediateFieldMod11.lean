import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly119
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyLe11
import Proofs.Submodule.SubmoduleAlgHomFilterNeZero
set_option autoImplicit false

namespace AuxNs2186.AuxNs4258.C
open Set AuxNs2186.C
theorem aux_sym_3328 : AuxNs2186.C.auxDef_10035 := by
  intro F K _ _ _ _ fg σ _ _ y D aux_sym_4243 ι κ _ Θ b f m h
  obtain ⟨Z₀, aux_sym_5944⟩ := id fg
  obtain ⟨M, x, q, X, u, h1, h2, h3⟩ := aux_sym_9017.SubmoduleAlgHomNs4.aux_decl_61 (F := F) (α := {S : Set K // S.Finite}) (fun O _ _ _ s => aux_sym_9017.AuxNs1749.prod_le_of_finset_lem_28 O s) (fun u => ∀ A, u.1 ⊆ A → aux_sym_2428 D Θ b m f A)
    (fun u => u.1) (fun u => u.2) (fun O o => by
      rcases h O o with a | ⟨ε, l, g, B, a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912⟩
      · exact ⟨⟨_, finite_range f⟩, fun _ => .inl, a⟩
      refine ⟨⟨_, (((finite_range fun i => l ^ B * g i).union (finite_range fun i => l ^ B / g i)).union
        (((finite_range f).insert 1).image (· / (ε * aux_sym_6083 D g / Θ) ^ m))).insert l⟩, fun A s => .inr ⟨ε, l, g, B, a1, a2, s (.inl rfl), aux_sym_6438,
          fun i => ⟨s (.inr (.inl (.inl ⟨i, rfl⟩))), s (.inr (.inl (.inr ⟨i, rfl⟩)))⟩, fun a v => s (.inr (.inr ⟨a, v, rfl⟩))⟩, ?_⟩
      exact insert_subset a3 (union_subset (union_subset (range_subset_iff.2 fun i => (aux_sym_6135 i).1) (range_subset_iff.2 fun i => (aux_sym_6135 i).2)) (image_subset_iff.2 aux_sym_1912))) Z₀.finite_toSet
  refine ⟨M, x, h1 (.inl rfl), top_le_iff.1 (aux_sym_5944.ge.trans (IntermediateField.adjoin.mono _ _ _ ((subset_insert _ _).trans h1))), q, X, fun i => ?_, h3⟩
  obtain ⟨c, x0, t⟩ := h2 i
  exact ⟨x0, mul_one (X i) ▸ t 1 (.inl rfl), c _ fun a v => ⟨_, t a (.inr v), mul_div_cancel_left₀ a x0⟩⟩
end AuxNs2186.AuxNs4258.C
