import Proofs.IntermediateField.IntermediateFieldMvpolyAevalIff

set_option autoImplicit false

open MvPolynomial aux_sym_4033

namespace aux_sym_7646.D

attribute [local irreducible] finsetSumDef_19 aux_sym_6299 sumDef_192

theorem aux_lt_lem_1151 : AuxStruct216 → intermediateFieldAlgHomCoeffDef → auxDef_7014 → ∀ a b, 0 < a → 0 < b → mvpolyAlgHomCoeffDef a b := by
  intro o fib aux_sym_5862 a b ha hb s N n d t E _ _ x ψ top aux_sym_3431 aux_sym_1573
  obtain ⟨𝒯, fin, hT⟩ := aux_sym_6390.aux_sym_10633 x ψ
  obtain ⟨p, m, τ, π, g, aux_sym_5436, h_step_47251, ga, fr⟩ := fib s N n d a b E (sumDef_192 x) 𝒯 ha hb aux_sym_3431 fin
    fun T q O aux_sym_7136 l => ⟨_, 1, aux_sym_1573 O ((hT O aux_sym_7136).1 ⟨T, q, l⟩), (o.aux_sym_6299 _ _ _ _).1.symm⟩
  exact ⟨p, τ, g, aux_sym_5862 E _ t p m x ψ τ π top aux_sym_5436 h_step_47251 fun O aux_sym_7136 => by simpa only [hT O aux_sym_7136, aux_sym_8606] using fr O aux_sym_7136,
    fun α => aux_sym_6390.aux_decl_319 _ _ _ _ (ga α)⟩

end aux_sym_7646.D
