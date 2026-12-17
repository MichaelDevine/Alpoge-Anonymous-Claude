module
public import Proofs.Valuation.ValuationLocalRingRingHom

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104.AuxNs4065
open Dual
open scoped NNReal

def intermediateFieldSubfieldDef : Prop := ∀ (κ : Type) [Field κ] (K K' : Subfield κ) (g : ℕ) (T U : Fin g → κ), K ≤ K' →
  AlgebraicIndependent K U → AlgebraicIndependent K' T →
    (∀ j, IsAlgebraic (IntermediateField.adjoin K (Set.range T)) (U j)) → AlgebraicIndependent K' U

def valuationRingHomSubfieldDef_2 : Prop := ∀ (Φ Ω : Type) [Field Φ] [Field Ω] [Algebra aux_sym_7787 Φ] (l : Φ →+* Ω)
  (w : Valuation Ω ℝ≥0) (S : Set Φ), (∀ y ∈ S, w (l y) ≤ 1) → AuxNs5502 (w.comap l) Set.univ S →
    ∀ x, w (l x) ≤ 1 → AuxNs6310.aux_decl_974 w (l x) ∈ Subfield.closure (AuxNs6310.aux_decl_974 w '' (l '' S))

end aux_sym_5167.aux_sym_6953.AuxNs4104.AuxNs4065
