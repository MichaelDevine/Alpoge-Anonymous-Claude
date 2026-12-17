import Proofs.NumberField.NumberFieldMatrixFinrankDefs
import Proofs.Matrix.MatrixSubmoduleLinearMapEq7
set_option autoImplicit false

open Matrix aux_sym_3085.P.AuxNs199 in
theorem aux_sym_3085.P.aux_sym_369 (hk : aux_sym_3085.aux_sym_7685) (aux_sym_5355 : aux_sym_3085.auxDef_229) (cn : aux_sym_3085.complexDef_83) (aux_sym_8744 : aux_sym_3085.auxDef_6583) (aux_sym_4960 : aux_sym_3085.matrixComplexDef_72) (aux_sym_7073 : aux_sym_3085.auxDef_8536) (aux_sym_4826 : aux_sym_3085.auxDef_5482) : aux_sym_3085.auxDef_388 := by
  intro ι T D _ _ _ k R β x ξ τ m e g Λ u H ϑ W ρ J Γ s F aux_sym_3409 cp aux_sym_7167 aux_sym_4350 aux_sym_7136 de st aux_sym_8706
  obtain ⟨L, G, eq, -⟩ := aux_sym_5355 ι T D k R β x ξ τ m
  obtain ⟨g', Λ', u', H', h_step_43419, F₀⟩ := cn ι T D k R β x ξ τ m (e.comp s.toRingHom)
  have F' : aux_decl_960 e Λ' u' H' h_step_43419 fun a => s ∘ x a := ⟨F₀.base, F₀.aux_sym_6746, F₀.ne, F₀.val, F₀.inj, fun z c η o => F₀.all z c (s.symm ∘ η)
    (o.trans (congrArg (c • ·) (funext fun i => congrArg e (s.apply_symm_apply (η i)).symm)))⟩
  obtain ⟨N, n1, aux_sym_6544⟩ := aux_sym_8744 g ι T e Λ u H ϑ x F L s g' Λ' u' H' h_step_43419 Γ eq.aux_sym_8728 F' de aux_sym_8706
  obtain ⟨f, f1, f2⟩ := aux_sym_4960.1 g ι T e Λ u H ϑ x F g' ι T e Λ' u' H' h_step_43419 _ F' rfl N n1
  have aux_sym_2616 : ∀ a ∈ Γ, f a = a := fun a o => (F.base.aux_sym_1139 a).elim fun z p => aux_sym_1626 F'.base (f1 z a p) (aux_sym_6544 z a o p)
  have e1 : Nᴴ * H' * N = H := aux_sym_7073 g ι T e Λ u H ϑ x F W ρ ι _ _ Γ aux_sym_3409 f2 de st
    ((aux_sym_4826 ι T D k R β x ξ τ m).subset fun a o => ⟨aux_sym_7136 a o.1, o.2⟩)
    (aux_eq_lem_14310 Γ fun a o => ((hk ι ι (x (f a)) (x a)).2.2.1 s.toRingHom).trans (congrArg (fun b => ht (x b)) (aux_sym_2616 a o)))
  have c1 := aux_sym_4076 F₀.base F₀.aux_sym_6746 F₀.ne F₀.val J aux_sym_7167 aux_sym_4350
  have d1 := aux_sym_3635 N F₀.aux_sym_6746.diff
  choose M hM using fun i => cp (fun z => h_step_43419 (N *ᵥ z) i) (differentiable_pi.1 d1 i) fun l o z => by
    rw [← e1, aux_sym_7649, aux_sym_7649]
    exact (congrArg (fun w => h_step_43419 w i) (mulVec_add N z l)).trans (congrFun (c1 _ (n1 l o) _) i)
  obtain ⟨P, hP⟩ := aux_sym_378 F.base F.aux_sym_6746 F.ne F.val (y := fun a => s ∘ x (f a)) d1 (fun z => F₀.ne _) (fun z a p => F'.val _ _ (f1 z a p)) (Matrix.of M)
    fun z => funext fun i => hM i z
  refine ⟨P, fun a o => ?_⟩
  have := hP a
  rwa [aux_sym_2616 a o] at this
