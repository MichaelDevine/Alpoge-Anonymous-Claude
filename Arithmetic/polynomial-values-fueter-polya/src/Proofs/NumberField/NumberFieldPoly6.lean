module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly97

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157

def numberFieldPolyDef_12 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : AuxNs143 F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (O : aux_decl_252 F K), AuxNs302 𝓑 P₀ y g H →
    AuxNs5089 𝓑 y H O → ∀ l (k : ℕ), ht (aux_sym_42 O (𝓑.D^[k] (𝓑.dual l)) / k.factorial) ≤ G (g + k) * (1 + H)

def auxDef_5717 : Prop := AuxNs1781 → ∀ G G' : ℕ → ℕ, Lift G G' → auxDef_8623 G → numberFieldPolyDef_12 G'

def auxDef_10077 : Prop := AuxNs1781 → ∀ G G' : ℕ → ℕ, Lift G G' → auxDef_8623 G → numberFieldPolyDef_12 G →
  numberFieldPolyCardDef_3 G'

end AuxNs3019.AuxNs6255
