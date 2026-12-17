import Proofs.Scheme.SchemeSheafNumberFieldIff
noncomputable section
namespace aux_sym_5167.AuxNs6225.aux_sym_956.AuxNs3286
open CategoryTheory AlgebraicGeometry AuxNs2369

def auxDef_5801 : Prop := schemeNumberFieldDef_2 fun {E A} _ _ _ _ C _ {𝒳} f i =>
  ∀ y, (f y).asIdeal = ⊥ → (f.stalkMap y).hom.FormallySmooth

theorem reduce (aux_sym_6199 : AuxStruct205) (hint : Integral) (hgen : auxDef_5801) : auxDef_9041 := by
  intro E A _ _ _ _ _ _ C _ _ 𝒳 f i hm U δ hc y hy
  obtain ⟨hI, e, -, he, -, -, -⟩ := hint E A C 𝒳 f i hm
  have key := aux_sym_7565 aux_sym_6199 C f e he U δ hc y hy
  exact ⟨key, fun h0 => key.mp (hgen E A C 𝒳 f i hm y h0)⟩

end aux_sym_5167.AuxNs6225.aux_sym_956.AuxNs3286
