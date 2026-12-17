import Proofs.IntermediateField.IntermediateFieldFinrankSubmodule15
import Proofs.Derivation.DerivationFinrankSubmodule4
import Proofs.Submodule.TraceSubmoduleAlgHom2

set_option autoImplicit false
namespace AuxNs2028.AuxNs6253
open aux_sym_9017
theorem aux_sym_3421 : AuxNs2028.auxDef_2040 := by
  intro p k Ω R τ κ _ _ _ _ _ _ _ _ _ _ _ _ _ t y D₀ D C pp f₀ f c
  refine ⟨fun η aux_sym_5940 => ?_, fun W V K ρ J aux_sym_3082 r h_step_8056 ch cl => ?_⟩
  · obtain ⟨h, e⟩ := c.gen η
    obtain ⟨β, hβ⟩ : ∃ β, h β ≠ 0 := by
      by_contra! z
      exact aux_sym_5940 (e.trans (Finset.sum_eq_zero fun α _ => by rw [z, zero_pow pp.ne_zero, zero_mul]))
    have := c.aux_decl_4 h β
    rw [← e] at this
    refine ⟨∏ l, t l ^ (β (.inl l)).rev.1, fun i => (β (.inr i)).rev, fun z => hβ (this.symm.trans (Eq.trans (congrArg C ?_) z))⟩
    simp only [Fintype.prod_sum_type, Algebra.smul_def, map_prod, map_pow, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    ring
  have := Fact.mk pp
  have := charP_of_injective_algebraMap (algebraMap k R).injective p
  have := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  obtain ⟨C₀, c₀⟩ := AuxNs5267.aux_sym_2504.aux_sym_646 p k Ω τ t D₀ pp f₀
  have := f₀.sep
  have e : ∀ i j, D i (algebraMap Ω R (t j)) = if i = .inl j then 1 else 0 := fun i j => f.dual i (.inl j)
  obtain ⟨-, -, h4, h5, aux_sym_10106⟩ := aux_sym_4831.hyp rfl rfl c.lin c.mon f.dual c.gen c₀.gen fun a b =>
    ⟨D₀ a b, ((AuxNs5267.aux_sym_2504.J.aux_decl_49 f₀.dual (IsScalarTower.toAlgHom k Ω R) (D (.inl a)) b).trans (by simp [e])).symm⟩
  obtain ⟨n, l, h⟩ := stop c.lin (fun a => D (.inl a)) h4 h5 aux_sym_10106 aux_sym_3082 r h_step_8056 ch cl
  exact ⟨n, l, aux_sym_4831.aux_sym_1926 c.lin _, fun _ ⟨g, m, e⟩ => e ▸ cl n l g m, fun g m => ⟨g, m, rfl⟩, (aux_sym_4831.lead c.lin).2 h⟩
end AuxNs2028.AuxNs6253
