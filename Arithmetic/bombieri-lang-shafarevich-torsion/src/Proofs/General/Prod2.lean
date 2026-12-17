import Proofs.NumberField.NumberFieldMatrixFinrankDefs
import Proofs.Submodule.FinrankSubmoduleComplexIff
import Proofs.Matrix.MatrixSubmoduleLinearMapNe
set_option autoImplicit false

theorem aux_sym_3085.P.aux_sym_3407 (aux_sym_10405 : aux_sym_3085.auxDef_13684) (hul : aux_sym_3085.auxDef_7185) (sub : aux_sym_3085.auxDef_6731) (aux_sym_9845 : aux_sym_3085.auxDef_3369) (aux_sym_5630 : aux_sym_3085.auxDef_5391) : aux_sym_3085.auxDef_6583 := by
  intro g I G _ _ e Λ u H ϑ x f L s g' Λ' u' H' h_step_43419 Γ aux_sym_1945 f' den aux_sym_8706
  obtain ⟨Λ₂, aux_sym_2424, H₂, bs, aux_sym_4960, hp⟩ := aux_sym_10405 g I G e Λ u H ϑ x f g' I G e Λ' u' H' h_step_43419 _ f' rfl
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : AddSubgroup (G × G), (Δ : Set (G × G)) = aux_sym_3085.aux_sym_92 Γ 0 := ⟨Γ.map ((AddMonoidHom.id G).prod (AddMonoidHom.id G)),
    congrArg (· '' (Γ : Set G)) (funext fun a => congrArg (Prod.mk a) (add_zero a).symm)⟩
  have m : ∀ a ∈ Γ, (a, a) ∈ Δ := fun a q => hΔ.ge ⟨a, q, congrArg (Prod.mk a) (add_zero a)⟩
  obtain ⟨U, n, n0, aux_sym_638, hU⟩ := hul _ _ e Λ₂ aux_sym_2424 bs _ H₂ _ Δ aux_sym_4960
  obtain ⟨L', h_step_17205⟩ := (aux_sym_5630 I G x L s aux_sym_1945).1
  obtain ⟨Y, hY⟩ := (aux_sym_9845 _ _ _ L' h_step_17205).1 Δ
  obtain ⟨b, hb⟩ := aux_sym_3085.P.aux_sym_6047.aux_decl_33 Λ f.base.aux_sym_5846.1 f.base.aux_sym_5846.2
  obtain ⟨b', hb'⟩ := aux_sym_3085.P.aux_sym_6047.aux_decl_33 Λ' f'.base.aux_sym_5846.1 f'.base.aux_sym_5846.2
  exact aux_sym_3085.P.MatrixSubmoduleNs16.aux_sym_38 b hb b' hb' f.base.aux_sym_1139 f'.base.aux_sym_1139 f.base.ker.1 f'.base.ker f'.base.tor hp Γ Y (fun a q => hY.ge fun _ _ h => h _ (m a q))
    (fun c q => aux_sym_8706 c ((congrArg (aux_sym_3085.aux_decl_224 (aux_sym_3085.aux_sym_4166 x s)) hΔ).le (hY.le q))) U n0 aux_sym_638 (fun z p q v => hY.ge ((hU z p q).1 v)) (fun z a q v => (hU z _ v).2 (m a q))
    fun V r d => sub g G e Λ u f.base I H ϑ x V n f.aux_sym_6746 f.ne f.val f.inj n0 r fun c j p h => den c j p fun a q => h a (d a q)
