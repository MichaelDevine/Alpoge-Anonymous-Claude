import Proofs.IntermediateField.IntermediateFieldValuationDerivationDefs2
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10583

def aux_sym_1508 {R K ι : Type} [CommRing R] [CommRing K] [Algebra R K] (D : ι → Derivation R K K) (l : List ι) (g : K) : K :=
  l.foldr (fun i x => D i x) g

end aux_sym_10583
