module
public import Proofs.General.AuxLemmas259

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
namespace AuxNs632
open NumberField
open scoped NNReal

def numberFieldValuationRingHomDef_2 : Prop := AuxNs1853 → AuxNs3762 → numberFieldRingHomDef_7 fun L K F _ _ _ _ _ _ a ψ =>
  ∀ (g : ℕ) (s : aux_sym_3292) (v : Valuation F ℝ≥0) (T : Fin g → F) (S : Finset F), AuxNs3083 s v → AuxNs146 aux_sym_7787 T →
    ∃ (L' K' : Type) (_ : Field L') (_ : NumberField L') (_ : Field K') (_ : Algebra L' K') (_ : Algebra K K')
      (b : L →+* L') (a' : L' →+* aux_sym_7787) (ψ' : K' →+* F),
      IsCompositumInternal b (algebraMap L K) (algebraMap L' K') (algebraMap K K') ∧ a'.comp b = a ∧ AuxNs3603 a' ψ' ∧
        ψ'.comp (algebraMap K K') = ψ ∧ (S : Set F) ⊆ Set.range ψ' ∧ ∀ x : K', ∃ c : L', v (ψ' x) = s.v (a' c)

end AuxNs632
end aux_sym_5167.aux_sym_6953.Dual
