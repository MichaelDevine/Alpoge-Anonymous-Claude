import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly113

noncomputable section

namespace aux_sym_5167.AuxNs4873

open MvPolynomial V.aux_sym_7037 AuxNs5459 AuxNs3700 AuxNs5128

theorem AuxNs5465 : AuxNs5128 := by
  intro h_step_4500 hPG h_step_45393 G h_step_42658 g M E hMg hE F _ _ σ θ hθ y hy h_step_49023
  rcases aux_sym_8432 h_step_4500 h_step_42658 hMg hE σ hθ hy with hle | ⟨k, _, η, b, hk, h_step_20871, h_step_37309, aux_sym_446, hgen⟩
  · exact hle
  exfalso
  obtain ⟨-, h_step_37309⟩ := h_step_37309
  let h_step_53260 : k := ⟨σ θ, hk⟩
  have h_step_38448 : ∀ x : Fin (M + 1) → ℂ, x ≠ 0 → (∀ a (f : MvPolynomial (Fin (M + 1)) k),
      f.IsHomogeneous a → aeval η f = 0 → aeval x f = 0) → x ∈ zerosAt_2 (σ θ) E := by
    intro x hx0 hx
    refine ⟨hx0, fun P hP => ?_⟩
    obtain ⟨a, ha⟩ := hE P hP
    have h1 := hx a (auxDef_12246 h_step_53260 P) (of_mvpoly_option_lem_17 h_step_53260 ha.1) (by rw [alg_hom_aeval_eq_of_mvpoly_lem_13]; exact h_step_37309 P hP)
    rw [alg_hom_aeval_eq_of_mvpoly_lem_13] at h1
    exact h1
  refine hgen ?_
  rcases h_step_49023 with h_step_55487 | ⟨s, a, h, aux_sym_4336, aux_sym_1515, h_step_30116⟩
  · exact h_step_45393 k (M + 1) _ η b h_step_55487 h_step_20871 h_step_38448
  · refine hPG k (M + 1) _ {x | aux_sym_42 (σ θ) x h = 0} η b a (auxDef_12246 h_step_53260 h) h_step_30116 h_step_20871 h_step_38448
      (of_mvpoly_option_lem_17 h_step_53260 aux_sym_4336.1) (fun x hx => by rw [alg_hom_aeval_eq_of_mvpoly_lem_13]; exact hx) fun h0 => aux_sym_1515 ?_
    have h1 := aux_sym_446 a (auxDef_12246 h_step_53260 h) (of_mvpoly_option_lem_17 h_step_53260 aux_sym_4336.1) h0
    rw [alg_hom_aeval_eq_of_mvpoly_lem_13] at h1
    refine (map_eq_zero σ).mp ((aeval_eq_of_mvpoly_ring_hom_lem_11 σ _ h).trans (Eq.trans ?_ h1))
    refine congrArg (fun f => aeval f h) (funext fun o => ?_)
    cases o <;> rfl

end aux_sym_5167.AuxNs4873
