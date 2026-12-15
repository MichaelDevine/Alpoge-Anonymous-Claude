module
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticLePart10
public import Proofs.CoreArithmetic.CurveReductionCombinatoricsGraphNs782
public import Proofs.CoreArithmetic.CurveReductionCoeffMem72

@[expose] public section

noncomputable section

open NumberField Polynomial
open Arithmetic2.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {J : ℝ} {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G)
  {i b : ℕ}
include hG

theorem ArtinGaloisNs1122.core_arithmetic_le_of_deg_nat_deg_lem {x y : K} {E N : F[X][Y]} (h : ArtinGaloisNs1122 x y E)
    (hE : (coreArithmeticDef_1356 F J).CombinatoricsGraphNs350.size E ≤ G^[i] b) (hN : N.degree < E.natDegree)
    (hu : CombinatoricsGraphNs782 F J x y (G^[i] b) (aevalAeval x y N)) :
    (coreArithmeticDef_1356 F J).CombinatoricsGraphNs350.size N ≤ G^[i + 60] b := by
  obtain ⟨P, Q, hP, hQ, h_ne_zero_hyp_604, hPQ⟩ := hu
  have := h.matrix_linear_eq_lem_48
  have h_le_hyp_2016 : E.natDegree ≤ G^[i] b := (coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.nat_deg_abs_le_lem_2 hG hE
  have h_nat_deg_hyp_20 : Q.natDegree ≤ G^[i] b := (coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.nat_deg_abs_le_lem_2 hG hQ
  obtain ⟨u, v, -, -, huv, -, core_arithmetic_eq_lem_15176⟩ := (coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.deg_le_of_nat_deg_lem hG hE hQ h_le_hyp_2016 h_nat_deg_hyp_20 le_rfl le_rfl
    (Or.inl h.nat_deg_lt_lem.ne')
  have hr0 : resultant E Q E.natDegree Q.natDegree ≠ 0 := by
    intro h0
    have hn := h.nat_deg_eq_lem_178 Q le_rfl
    rw [h0, map_zero, eq_comm, Algebra.norm_eq_zero_iff] at hn
    exact h_ne_zero_hyp_604 hn
  have key : N * C (resultant E Q E.natDegree Q.natDegree) = (P * v) %ₘ E := by
    refine sub_eq_zero.1 (h.artin_galois_eq_zero_of_deg_nat_deg_lem_2 ?_ ?_)
    · refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [degree_mul_C hr0]
        exact hN
      · exact (degree_modByMonic_lt _ h.monic).trans_eq (degree_eq_natDegree h.monic.ne_zero)
    · have h_step_hyp_4904 := h.aeval_eq_zero
      have hB := congrArg (aevalAeval x y) huv
      have absDef_164 := congrArg (aevalAeval x y) (modByMonic_add_div (P * v) E)
      simp only [map_add, map_mul, map_sub, h_step_hyp_4904, zero_mul, add_zero, zero_add] at hB absDef_164 ⊢
      linear_combination (-(aevalAeval x y N)) * hB + (aevalAeval x y v) * hPQ - absDef_164
  have h_step_hyp_25710 : (coreArithmeticDef_1356 F J).CombinatoricsGraphNs350.size (P * v) ≤ G^[i + 10] b :=
    (coreArithmeticDef_1356 F J).CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hG (hG.up hP (by omega)) core_arithmetic_eq_lem_15176
  have absDef_164 : (coreArithmeticDef_1356 F J).CombinatoricsGraphNs350.size ((P * v) %ₘ E) ≤ G^[i + 18] b :=
    (coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.combinatorics_graph_le_lem_2078 hG h_step_hyp_25710 (hG.up hE (by omega))
  have hres : (coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.size (resultant E Q E.natDegree Q.natDegree) ≤ G^[i + 5] b :=
    (coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.linear_recurrence_le_lem_6 hG hE hQ h_le_hyp_2016 h_nat_deg_hyp_20
  have h_step_hyp_40776 : ∀ j, (coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.size (N.coeff j) ≤ G^[i + 35] b := fun j => by
    have hc := (coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.coeff_abs_le_of_finrank_lem hG absDef_164 j
    have hj : N.coeff j * resultant E Q E.natDegree Q.natDegree = ((P * v) %ₘ E).coeff j := by
      rw [← key, coeff_mul_C]
    exact core_arithmetic_le_lem_3066 hG hr0 hj hc (hG.up hres (by omega))
  have h_tot_deg_le_hyp_6 : N.natDegree ≤ G^[i + 35] b :=
    hG.up ((natDegree_le_of_degree_le hN.le).trans h_le_hyp_2016) (by omega)
  exact hG.up ((coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.core_arithmetic_le_of_coeff_nat_deg_lem_4 hG h_tot_deg_le_hyp_6 h_step_hyp_40776) (by omega)

end Arithmetic2.CurveReduction
