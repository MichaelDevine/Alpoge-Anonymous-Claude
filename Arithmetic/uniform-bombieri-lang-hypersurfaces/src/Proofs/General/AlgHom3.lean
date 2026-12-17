import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly22
import Proofs.Derivation.DerivationFinrankSubmoduleEq
import Proofs.Submodule.TraceSubmoduleAlgHom2

set_option autoImplicit false
namespace aux_sym_9017
theorem aux_sym_35 : auxDef_10392 := by
  intro p k Ω R τ κ _ _ _ _ _ _ _ _ _ _ _ _ _ t y D₀ D C pp f₀ f c E V K ρ J aux_sym_3082 r h_step_8056 aux_sym_6202 ch cl ld
  have := Fact.mk pp
  have := charP_of_injective_algebraMap (algebraMap k R).injective p
  have := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  obtain ⟨C₀, c₀⟩ := AuxNs5267.aux_sym_2504.aux_sym_646 p k Ω τ t D₀ pp f₀
  have := f₀.sep
  have e : ∀ i j, D i (algebraMap Ω R (t j)) = if i = .inl j then 1 else 0 := fun i j => f.dual i (.inl j)
  obtain ⟨h2, h3, h4, h5, aux_sym_10106⟩ := aux_sym_4831.hyp rfl rfl c.lin c.mon f.dual c.gen c₀.gen fun a b =>
    ⟨D₀ a b, ((AuxNs5267.aux_sym_2504.J.aux_decl_49 f₀.dual (IsScalarTower.toAlgHom k Ω R) (D (.inl a)) b).trans (by simp [e])).symm⟩
  obtain ⟨F, n, a, b⟩ := aux_sym_4831.aux_sym_35 c.lin h2 h3 (fun a => D (.inl a)) h4 h5 aux_sym_10106 aux_sym_3082 r h_step_8056 aux_sym_6202 ch cl ((aux_sym_4831.lead c.lin).1 ld)
  exact ⟨F, n, a, fun i => ⟨(b i).1, (b i).2.1, (b i).2.2.1, ⟨(b i).2.2.2.1.1, (aux_sym_4831.lead c.lin).2 (b i).2.2.2.1.2⟩, (b i).2.2.2.2⟩⟩
end aux_sym_9017
