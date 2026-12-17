import Proofs.General.AuxDefs4
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq16

set_option autoImplicit false
noncomputable section

namespace aux_sym_7646

theorem AuxNs4394 : AuxStruct3 → AuxStruct32 → AuxNs153 := by
  intro o u k L _ _ _ _ hfg σ _ _ z D hD M s hM
  obtain ⟨L', _, _, _, _, ω, hf, hω⟩ := IntermediateFieldMvpolyNs40.aux_sym_196 k L M s hM
  choose D' hD' using fun i => ((o.aux_sym_7306 k L').2.2 L).1 (D i)
  refine ⟨L', inferInstance, inferInstance, inferInstance, inferInstance, D', ω, hf, hω, hD', fun h hh O hO => ?_⟩
  obtain ⟨v, aux_sym_6589, hle⟩ := u.aux_sym_8626 k L hfg σ z D hD M hM _ hh (O.comap (algebraMap L L')) fun c => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hO c
  refine ⟨fun i => algebraMap L L' (v i), aux_sym_6589, ?_⟩
  have h1 : (Matrix.of fun a b => D' a (algebraMap L L' (v b))).det = algebraMap L L' (AuxNs5267.aux_sym_2504.J.aux_sym_7980 D v) := by
    rw [AuxNs5267.aux_sym_2504.J.aux_sym_7980, RingHom.map_det]
    congr 1
    ext a b
    exact hD' a (v b)
  rw [h1]
  exact IntermediateFieldMvpolyNs40.up (algebraMap L L') O hM (by rw [mul_pow, hω, map_mul, map_pow]) hle

end aux_sym_7646
