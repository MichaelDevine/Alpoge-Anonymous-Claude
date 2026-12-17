import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly36
import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrankEq3
set_option autoImplicit false

theorem aux_sym_3085.P.aux_sym_6360 (he : aux_sym_3085.auxDef_260) : aux_sym_3085.auxDef_1208 := by
  intro ι κ μ _ _ _ x y z Δ a b C h_step_1397 hy hz C0 h
  obtain ⟨F, _, hF⟩ := aux_sym_3085.P.aux_sym_5128.aux_sym_4696 (insert Δ (Set.range x ∪ Set.range y ∪ Set.range z))
    ((((Set.finite_range x).union (Set.finite_range y)).union (Set.finite_range z)).insert Δ)
  obtain ⟨x, rfl⟩ : ∃ x' : ι → F, x = algebraMap F aux_sym_3085.Q ∘ x' := ⟨fun i => ⟨x i, hF _ (Or.inr (Or.inl (Or.inl ⟨i, rfl⟩)))⟩, rfl⟩
  obtain ⟨y, rfl⟩ : ∃ y' : κ → F, y = algebraMap F aux_sym_3085.Q ∘ y' := ⟨fun i => ⟨y i, hF _ (Or.inr (Or.inl (Or.inr ⟨i, rfl⟩)))⟩, rfl⟩
  obtain ⟨z, rfl⟩ : ∃ z' : μ → F, z = algebraMap F aux_sym_3085.Q ∘ z' := ⟨fun i => ⟨z i, hF _ (Or.inr (Or.inr ⟨i, rfl⟩))⟩, rfl⟩
  obtain ⟨Δ, rfl⟩ : ∃ d : F, Δ = algebraMap F aux_sym_3085.Q d := ⟨⟨Δ, hF _ (Or.inl rfl)⟩, rfl⟩
  rw [he ι F _ x, he κ F _ y, he μ F _ z]
  exact aux_sym_3085.P.aux_sym_5128.aux_decl_21 (L := aux_sym_3085.Q) x a b C (fun e => h_step_1397 (by rw [e, map_zero])) (fun e => hy (by rw [e]; exact funext fun _ => map_zero _))
    (fun e => hz (by rw [e]; exact funext fun _ => map_zero _)) C0 h
