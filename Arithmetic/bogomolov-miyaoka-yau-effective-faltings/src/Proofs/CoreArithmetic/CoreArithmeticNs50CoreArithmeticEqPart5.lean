import Proofs.ArtinGalois.ArtinGaloisNs1864ArtinGaloisEq
import Proofs.ArtinGalois.ArtinGaloisNs1864ArtinGaloisCoeff

namespace Arithmetic2.CoreArithmeticNs50
open ArtinGaloisNs1864

theorem core_arithmetic_eq_lem_268 (h : CoreArithmeticStruct314) : ArtinGaloisNs8 := by
  intro K L _ _ _ _ _ _ W hW f hf
  have hb := (h.basic K L W hW).2.2.1
  have g : IsCoeffValIffPred2 W f := fun V hV => ⟨(hb V).2.1, ((hb V).2.2.2 f hV).2⟩
  have ne := artin_galois_eq_lem_7028 h.val_fld_6454 W hf
  have := ArtinGaloisNs1868.V.separable_exists_lem_6 hf
  obtain ⟨R, hR⟩ := sum_eq_lem_2034 hf g ne
  have g' : PolynomialRingsNs106 W f R := ⟨ne.imp fun V hV => ⟨hV, (hR _).2 ⟨V, hV, rfl⟩⟩, fun x => (artin_galois_iff_lem_596 hR).2⟩
  refine ⟨artin_galois_eq_lem_1304 hR, ne, core_arithmetic_eq_lem_22472 h hW f, norm_sum_le_of_compact_lem f, convex_measure_eq_of_norm_lem_20 h hW hf g', convex_measure_eq_of_norm_lem_6 h hW hf g', val_mem_lem_60 h hW hf g',
    fun V hV x hx => ?_, artin_galois_exists_lem_590 hR⟩
  obtain ⟨s, h1, h2, h3⟩ := val_exists_lem_104 hR hV hx
  exact val_exists_lem_164 g (val_mem_lem_60 h hW hf g') hV h1 h2 h3

end Arithmetic2.CoreArithmeticNs50
