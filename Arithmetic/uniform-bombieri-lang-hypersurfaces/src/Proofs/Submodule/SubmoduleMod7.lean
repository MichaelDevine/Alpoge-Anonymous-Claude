import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly119
import Proofs.IntermediateField.IntermediateFieldValuationDerivation52
set_option autoImplicit false

namespace AuxNs2186.AuxNs4050.C
theorem aux_sym_5818 (aux_sym_2136 : AuxNs2186.C.sumDef_68) (aux_sym_10958 : AuxNs2186.C.auxDef_12463) (aux_sym_7077 : AuxNs2186.C.algHomDef_21) (aux_sym_10921 : AuxNs2186.C.auxDef_8799) (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_3308 : aux_sym_9017.ringHomAlgHomProdDef) : AuxNs2186.C.auxDef_7142 := by
  intro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E aux_sym_4243 aux_sym_5862 aux_sym_9634 μ c m0 al
  obtain ⟨𝒱, I, aux_sym_6568, un, hU⟩ := aux_sym_10958 k K M σ z D y E aux_sym_4243 aux_sym_5862 aux_sym_9634 μ
  have rr := (aux_sym_10921 k K aux_sym_4243.fg σ z D aux_sym_4243).1 μ
  have := (aux_sym_6568 I (.inl rfl)).1.1
  obtain ⟨m, l, p, q, r⟩ := aux_sym_216 (R := AuxNs2186.C.aux_sym_6930 D μ) aux_sym_4243 aux_sym_9634 aux_sym_7649 aux_sym_3308 (fun O h => (aux_sym_6568 O (.inr h)).2)
    (fun a g => ⟨fun h => ((hU a _).1 (Submodule.subset_span ⟨a, le_rfl, g, h, rfl⟩)).1, fun h => (aux_decl_198 un _).elim fun n w => aux_decl_365 (aux_decl_309 aux_sym_4243 aux_sym_9634) ((hU n _).2 ⟨h, w⟩)⟩)
    (fun w h g a => (aux_sym_7077 k K M σ z D y E aux_sym_4243 aux_sym_5862 aux_sym_9634 w h).1 g ((rr w).2.2.1 m0 g a)) (aux_sym_2136 k M aux_sym_9634.fg _) al
  exact ⟨m, l, (rr m).2.2.2 p q r⟩
end AuxNs2186.AuxNs4050.C
