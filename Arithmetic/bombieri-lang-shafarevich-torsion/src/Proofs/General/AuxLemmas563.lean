import Proofs.Measure.MeasurableMeasureIntegral20
import Proofs.LinearMap.DetLinearMapComplexEq

namespace aux_sym_7646.aux_sym_8701

theorem aux_lem_7690 : AuxStruct12 → complexDef_125 := by
  intro C n Z₀ B _ _ _ O Z Φ μ 𝓢 m t
  obtain ⟨a1, -, -, -, aux_sym_6135, -⟩ := C.D1 n Z₀
  obtain ⟨aux_sym_8407, -, aux_sym_5404, aux_sym_9087, -⟩ := C.D1 n (Z t)
  refine ⟨fun z => aux_sym_6135 _ fun x hx => ?_, fun v z => ?_, fun a v w z => ?_⟩
  · obtain ⟨D, c₀, c, φ, L, h1, h2⟩ := m.loc x t t.2
    obtain ⟨aux_sym_1323, aux_sym_1492, -⟩ := aux_sym_9087 (c t) _ (aux_sym_8407 _ (L.aux_sym_5811 t)).1 (aux_sym_8407 _ ((Z t).aux_sym_5811 z)).1 (Φ t x) ⟨(DetLinearMapNs.aux_sym_7325 L t h1 h2).1, (DetLinearMapNs.aux_decl_34 _ _ _).1 hx⟩
    exact ⟨c₀, (a1 _ L.fld_224).1, h1, DetLinearMapNs.aux_sym_3635 L t h1 h2 aux_sym_1323 aux_sym_1492⟩
  · obtain ⟨x, rfl⟩ := (Φ t).surjective z
    obtain ⟨D, c₀, c, φ, L, h1, h2⟩ := m.loc x t t.2
    exact ⟨c t, DetLinearMapNs.aux_decl_159 L t h1 h2 v⟩
  · obtain ⟨x, rfl⟩ := (Φ t).surjective z
    obtain ⟨D, c₀, c, φ, L, h1, h2⟩ := m.loc x t t.2
    have p := (c t).map_source (DetLinearMapNs.aux_sym_7325 L t h1 h2).1
    exact DetLinearMapNs.aux_sym_378 L t h1 h2 ((aux_sym_8407 _ (L.aux_sym_5811 t)).2 _ p).1 (aux_sym_5404 _ (aux_sym_8407 _ (L.aux_sym_5811 t)).1 _ p).1 a v w

end aux_sym_7646.aux_sym_8701
