module
public import Proofs.IntermediateField.IntermediateFieldPolyTrace7
public import Proofs.IntermediateField.IntermediateFieldValuationPolyEq24

@[expose] public section

noncomputable section

open AuxNs4718 Polynomial IntermediateField
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {k F : Type} [Field k] [Field F] [Algebra k F]
variable {t y : F} {G : k[X][Y]} (hG : AuxNs2547 t y G) (ht : auxDef_12956 k t)
include hG ht

theorem AuxNs2547.trace_coeff_eq_of_poly_lem (A : k[X][Y]) (j : ℕ) :
    Algebra.trace k⟮t⟯ F (aevalAeval t y A * aevalAeval t y (polyDef_83 G j) /
      aevalAeval t y (derivative G)) = aeval (AdjoinSimple.gen k t) ((A %ₘ G).coeff j) := by
  have := hG.aux_lem_142
  have := ht.2
  have h := _root_.aux_sym_5167.aux_sym_3096.trace_coeff_eq_of_poly_lem hG.aux_eq_lem_9330
    (A.map (aeval (AdjoinSimple.gen k t) : k[X] →ₐ[k] k⟮t⟯).toRingHom) j
  rw [hG.aux_eq_lem_276, eq_of_poly_ring_hom_lem_15, derivative_map, ← map_modByMonic _ hG.monic, coeff_map,
    poly_alg_hom_eq_lem_3, poly_alg_hom_eq_lem_3, poly_alg_hom_eq_lem_3] at h
  exact h

theorem AuxNs2547.poly_trace_lem_4 (A : k[X][Y]) :
    Algebra.trace k⟮t⟯ F (aevalAeval t y A / aevalAeval t y (derivative G)) =
      aeval (AdjoinSimple.gen k t) ((A %ₘ G).coeff (G.natDegree - 1)) := by
  have := hG.trace_coeff_eq_of_poly_lem ht A (G.natDegree - 1)
  rwa [poly_eq_lem_15 hG.monic hG.poly_lt_lem, map_one, mul_one] at this

theorem AuxNs2547.poly_trace_lem_5 (A : k[X][Y]) :
    Algebra.trace k⟮t⟯ F (aevalAeval t y A) =
      aeval (AdjoinSimple.gen k t) (((A * derivative G) %ₘ G).coeff (G.natDegree - 1)) := by
  rw [← hG.poly_trace_lem_4 ht, map_mul, mul_div_assoc,
    div_self (hG.aux_iff_lem_940.2 ht), mul_one]

end aux_sym_5167.aux_sym_3096
