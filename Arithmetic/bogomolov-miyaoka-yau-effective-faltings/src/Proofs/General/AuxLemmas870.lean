import Proofs.General.AuxLemmas912
import Proofs.MvPolynomial.MvpolyLaurentMatrixEq2
import Proofs.MvPolynomial.MvpolyPolyPowerSeriesEq3
import Proofs.Derivation.DerivationMvpolyLaurentEq
import Proofs.MvPolynomial.MvpolyLaurentMatrixEq5
import Proofs.MvPolynomial.MvpolyLaurentMatrixEq4

namespace aux_sym_5167.aux_sym_7962.AuxNs1513

theorem aux_lem_31718 : auxDef_972 := by
  intro cells δ R _ G hG
  refine ⟨AuxNs1528.laurent_eq_of_eval_lem δ G hG, fun x X ρ hX => ⟨fun y => MvpolyLaurentNs15.iff_of_laurent_lem_2 X y,
    fun R' _ φ => MvpolyLaurentNs14.of_laurent_ring_hom_lem_5 hX R' φ, fun μ Φ hΦ => MvpolyLaurentNs14.laurent_alg_hom_eq_lem_24 hX hΦ,
    fun M c G' hG' => AuxNs3344.AuxNs1996.AuxNs6284.laurent_alg_hom_eq_of_mvpoly_lem_2 G G' x X ρ hX M c hG',
    fun hR hx hg X' ρ' hX' => MvpolyLaurentNs9.laurent_alg_hom_eq_lem_38 cells hR hG hX hX' hx hg⟩⟩

end aux_sym_5167.aux_sym_7962.AuxNs1513
