import Proofs.Finset.FinsetListOption

noncomputable section
namespace aux_sym_5167.E.AuxNs3967.aux_sym_8188
open aux_sym_4249
open aux_sym_4249.AuxNs4096 (aux_sym_7815 AuxStruct286)

theorem eval_le_of_list_lem (T : aux_sym_5167.AuxNs4834) (s : AuxStruct286) {𝔏 : Type} [Lattice 𝔏] (val : aux_sym_6738 T → 𝔏)
    (b : Bool) (x₀ : aux_sym_7815 (aux_sym_5167.AuxNs4792 T.ι T.V)) (l : List (aux_sym_7815 (aux_sym_5167.AuxNs4792 T.ι T.V))) :
    (up T s b x₀).eval val ≤ (up T s b (aux_sym_7815.listDef_3 x₀ l)).eval val ∧
      ∀ x ∈ l, (up T s b x).eval val ≤ (up T s b (aux_sym_7815.listDef_3 x₀ l)).eval val := by
  simp only [up, aux_sym_7815.eval_eq_lem_132]
  exact (aux_sym_7815.eval_iff_of_list_lem_2 _).1 (le_refl _)

theorem aux_lem_18170 : evalDef_13 := by
  intro T s 𝔏 _ val r
  obtain ⟨h₀, hl⟩ := eval_le_of_list_lem T s val false (.atom (.c r.ω r.γ))
    (r.pl.map fun f => f.P ⊓ .atom (.t T.o {f.ϖ} (f.g + r.θ)))
  refine ⟨h₀, fun f hf => ?_⟩
  exact hl _ (List.mem_map.2 ⟨f, hf, rfl⟩)

end aux_sym_5167.E.AuxNs3967.aux_sym_8188
