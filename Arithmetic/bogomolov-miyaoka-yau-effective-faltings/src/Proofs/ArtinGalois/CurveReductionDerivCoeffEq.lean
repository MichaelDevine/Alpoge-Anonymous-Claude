module
public import Proofs.ArtinGalois.CurveReductionRingCoeff54
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart23

@[expose] public section

noncomputable section

open ArtinGaloisNs2170 Polynomial IntermediateField
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {k F : Type} [Field k] [Field F] [Algebra k F]
variable {t y : F} {G : k[X][Y]} (hG : ArtinGaloisNs1122 t y G) (ht : IsDerivCoeffExistsPred2 k t)
include hG ht

theorem ArtinGaloisNs1122.deriv_coeff_eq_lem_60 (A : k[X][Y]) (j : ℕ) :
    Algebra.trace k⟮t⟯ F (aevalAeval t y A * aevalAeval t y (coeffDef_54 G j) /
      aevalAeval t y (derivative G)) = aeval (AdjoinSimple.gen k t) ((A %ₘ G).coeff j) := by
  have := hG.matrix_linear_eq_lem_48
  have := ht.2
  have h := _root_.Arithmetic2.CurveReduction.deriv_coeff_eq_lem_60 hG.artin_galois_eq_lem_5842
    (A.map (aeval (AdjoinSimple.gen k t) : k[X] →ₐ[k] k⟮t⟯).toRingHom) j
  rw [hG.matrix_linear_eq_of_lin_indep_nat_deg_lem, artin_galois_eq_lem_2144, derivative_map, ← map_modByMonic _ hG.monic, coeff_map,
    artin_galois_eq_lem_234, artin_galois_eq_lem_234, artin_galois_eq_lem_234] at h
  exact h

theorem ArtinGaloisNs1122.deriv_coeff_nat_deg_eq_lem_6 (A : k[X][Y]) :
    Algebra.trace k⟮t⟯ F (aevalAeval t y A / aevalAeval t y (derivative G)) =
      aeval (AdjoinSimple.gen k t) ((A %ₘ G).coeff (G.natDegree - 1)) := by
  have := hG.deriv_coeff_eq_lem_60 ht A (G.natDegree - 1)
  rwa [nat_deg_eq_lem_14 hG.monic hG.nat_deg_lt_lem, map_one, mul_one] at this

theorem ArtinGaloisNs1122.deriv_coeff_nat_deg_eq_lem_14 (A : k[X][Y]) :
    Algebra.trace k⟮t⟯ F (aevalAeval t y A) =
      aeval (AdjoinSimple.gen k t) (((A * derivative G) %ₘ G).coeff (G.natDegree - 1)) := by
  rw [← hG.deriv_coeff_nat_deg_eq_lem_6 ht, map_mul, mul_div_assoc,
    div_self (hG.deriv_iff_lem_8.2 ht), mul_one]

end Arithmetic2.CurveReduction
