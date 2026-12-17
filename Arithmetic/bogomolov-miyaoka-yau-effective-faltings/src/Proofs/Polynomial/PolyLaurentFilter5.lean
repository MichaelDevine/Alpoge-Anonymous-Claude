import Proofs.MvPolynomial.MvpolyPolyLaurentExists
import Proofs.MvPolynomial.MvpolyPolyLaurentNe
import Proofs.MvPolynomial.MvpolyPolyLaurentEq
import Proofs.Polynomial.PolyLaurentAlgHomLt

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

theorem aux_lem_24614 : auxDef_4310 := by
  intro hL hP hE hF hD hG B γ k d φ f u D β hB hk hφ hf he hN hdis
  obtain ⟨b, hb⟩ := (hF B γ k φ f hB hk hφ hf).1
  obtain ⟨Δ, x, H⟩ := mvpoly_alg_hom_exists_lem hL hF hG hB hk hφ hf he hN hb
  obtain ⟨c, hc, hg⟩ := (hD B γ k φ f hB hk hφ hf).2.2.1 D b hdis hb
  refine and_assoc.1 ⟨?_, fun p hp p' hp' aux_sym_8036 h ε hε => H.toAuxStruct170.alg_hom_complex_lt_lem_2 hp hp' aux_sym_8036 h hε⟩
  by_cases hβ : (u.F β).Separable
  · have hn := H.toAuxStruct170.aux_eq_lem_9644 hβ
    have hD0 : ¬ D.IsRoot β := fun h0 => hb.ne_zero_of_complex_lem_9 hk hn (by rw [hg β hn, h0.eq_zero, mul_zero])
    rw [hn, rootMultiplicity_eq_zero hD0, zero_add]
    exact ⟨H.of_complex_lem_66 hL hE hβ, rfl⟩
  · obtain ⟨ι, _, e, σ, r, hloc, h_step_42392⟩ := H.complex_card_exists_lem hL hE hβ
    rw [hloc.aux_eq_lem_9644 H hL.aux_sym_11016]
    exact ⟨h_step_42392, hloc.card_eq_of_poly_complex_lem H hL.aux_sym_11016 hP.fld_343 hc hg⟩

end aux_sym_5167.aux_sym_7962.AuxNs5282
