import Proofs.MvPolynomial.MvpolyPolyMatrix254
import Proofs.NumberField.NumberFieldPadicSubmoduleEq
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank9

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs5964
open IntermediateField E.AuxNs4533 AuxNs2424.AuxNs4533

theorem ext {K : Type} [Field K] [NumberField K] (ι ρ : K →+* ℂ) : ∃ σ : ℂ ≃+* ℂ, ∀ a, σ (ι a) = ρ a := by
  haveI : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  obtain ⟨s, hs⟩ := (aux_sym_9078.F.aux_lem_3728 ι.fieldRange ι.rangeRestrictFieldEquiv.surjective.countable).1
    (ρ.comp ι.rangeRestrictFieldEquiv.symm.toRingHom)
  exact ⟨s, fun a => (hs (ι.rangeRestrictFieldEquiv a)).trans (congrArg ρ (ι.rangeRestrictFieldEquiv.symm_apply_apply a))⟩

theorem aux_lem_2095 (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] {a : ℂ} (h : ∀ σ : ℂ ≃+* ℂ, (∀ b ∈ k, σ b = b) → σ a = a) :
    a ∈ k := by
  have i : IsIntegral k a := IsAlgebraic.isIntegral ((aux_sym_9078.F.aux_lem_26161 aux_sym_9078.F.aux_lem_3728 k.toSubfield
    (Module.finBasis ℚ k).equivFun.injective.countable).2.1 a ((Set.countable_singleton a).mono fun _ ⟨σ, f, e⟩ => e.trans (h σ f)))
  have := adjoin.finiteDimensional i
  have : NumberField k := {}
  have : NumberField k⟮a⟯ := .of_module_finite k _
  have u : ∀ ρ : k⟮a⟯ →ₐ[k] ℂ, ρ (AdjoinSimple.gen k a) = a := fun ρ => by
    obtain ⟨σ, e⟩ := ext (algebraMap k⟮a⟯ ℂ) ρ.toRingHom
    exact (e _).symm.trans (h σ fun b m => (e (algebraMap k _ ⟨b, m⟩)).trans (ρ.commutes _))
  have c : Module.finrank k k⟮a⟯ ≤ 1 := (AlgHom.card k k⟮a⟯ ℂ).symm.trans_le (Fintype.card_le_one_iff.2 fun ρ ρ' =>
    (adjoin.powerBasis i).algHom_ext ((u ρ).trans (u ρ').symm))
  obtain ⟨b, rfl⟩ := mem_bot.1 (finrank_adjoin_simple_eq_one_iff.1 (c.antisymm Module.finrank_pos))
  exact b.2

theorem aux_lem_19754 {p : ℕ} (hp : p.Prime) : ∃ v : aux_sym_7836.AuxNs5604 p, AuxNs2424.aux_sym_7783 v := by
  haveI := Fact.mk hp
  have h0 : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap', Padic.norm_p]
  obtain ⟨φ, hφ⟩ := aux_lem_24980 p
  obtain ⟨Φ, -, h_step_50368, h_step_15663⟩ := AuxNs2424.AuxNs4533.ext p φ hφ
  obtain ⟨j⟩ := aux_sym_369 p
  refine ⟨⟨(NormedField.toAbsoluteValue _).comp (f := j.toRingHom) j.injective, j.trans (Φ.trans j.symm),
    fun a b => ?_, ⟨hp, (congrArg norm ((map_natCast j p).trans (map_natCast (co p) p).symm)).trans ((norm_eq_lem_118 p _).trans h0)⟩,
    fun a => ⟨?_, fun h => ?_⟩⟩, ⟨inferInstance, j, fun _ => rfl⟩⟩
  · exact (congrArg norm (map_add j a b)).trans_le (IsUltrametricDist.norm_add_le_max _ _)
  · exact (congrArg norm (j.apply_symm_apply _)).trans (h_step_50368 _)
  · show ‖j (j.symm (Φ (j a)) - a ^ p)‖ < 1
    rw [map_sub, map_pow, j.apply_symm_apply]
    exact h_step_15663 _ h

end aux_sym_6671.AuxNs5964
