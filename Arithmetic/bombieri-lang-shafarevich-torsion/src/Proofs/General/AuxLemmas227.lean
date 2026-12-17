import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly5
import Proofs.Derivation.DerivationMatrixDetMem2

set_option autoImplicit false
namespace aux_sym_4033
open AuxNs3085
theorem aux_lem_28368 : intermediateFieldDerivationAlgHomDef_6 → auxDef_3446 := by
  intro aux_sym_1508 k K L J _ _ _ _ _ _ _ _ _ _ p m O Z τ O' s m0 h
  choose q z c M hz hc hD hs using fun j => (h j).2.2
  obtain ⟨ρ, r, e, t, h1, h2, h3⟩ := aux_sym_288 m0 O O' s q (fun i => ev k (z i.1 i.2) (z i.1 i.2)) (fun a => ev k (τ a) 1) c M
    (fun j x hx => ValuationSubring.mem_comap.1 ((h j).1.ge hx)) (fun j => (h j).2.1) hc (fun D j b => by
      obtain ⟨D', e⟩ := ((aux_sym_1508 k L).2.2 K).1 D
      simpa only [aux_sym_4299, e, div_one, map_div₀] using hD j D' b) hs
  exact ⟨ρ, ⟨r, fun l => z (e l).1 (e l).2, t, fun l => hz _ _, fun D a => (div_one _).symm.trans (h1 D a), h2⟩, h3⟩
end aux_sym_4033
