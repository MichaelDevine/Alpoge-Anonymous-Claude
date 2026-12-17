module
public import Proofs.NumberField.NumberFieldPolyLe3
public import Proofs.NumberField.NumberFieldPoly5
public import Proofs.NumberField.NumberFieldPolyLocalization

@[expose] public section

noncomputable section

open NumberField Polynomial
open aux_sym_5167.V.aux_sym_7037
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {J : ℝ} {G : ℕ → ℕ} (hG : aux_sym_8606 G)
  {i b : ℕ}
include hG

theorem AuxNs2547.le_of_poly_lem_11 {x y : K} {E N : F[X][Y]} (h : AuxNs2547 x y E)
    (hE : (auxDef_6454 F J).aux_sym_3472.size E ≤ G^[i] b) (hN : N.degree < E.natDegree)
    (hu : AuxNs4991 F J x y (G^[i] b) (aevalAeval x y N)) :
    (auxDef_6454 F J).aux_sym_3472.size N ≤ G^[i + 60] b := by
  obtain ⟨P, Q, hP, hQ, h_step_17208, hPQ⟩ := hu
  have := h.aux_lem_142
  have h_step_7437 : E.natDegree ≤ G^[i] b := (auxDef_6454 F J).aux_decl_80.poly_le_lem_3 hG hE
  have h_step_22423 : Q.natDegree ≤ G^[i] b := (auxDef_6454 F J).aux_decl_80.poly_le_lem_3 hG hQ
  obtain ⟨u, v, -, -, huv, -, aux_sym_6589⟩ := (auxDef_6454 F J).aux_decl_80.poly_le_lem_131 hG hE hQ h_step_7437 h_step_22423 le_rfl le_rfl
    (Or.inl h.poly_lt_lem.ne')
  have hr0 : resultant E Q E.natDegree Q.natDegree ≠ 0 := by
    intro h0
    have hn := h.poly_norm_lem_3 Q le_rfl
    rw [h0, map_zero, eq_comm, Algebra.norm_eq_zero_iff] at hn
    exact h_step_17208 hn
  have key : N * C (resultant E Q E.natDegree Q.natDegree) = (P * v) %ₘ E := by
    refine sub_eq_zero.1 (h.eq_zero_of_poly_lem_7 ?_ ?_)
    · refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [degree_mul_C hr0]
        exact hN
      · exact (degree_modByMonic_lt _ h.monic).trans_eq (degree_eq_natDegree h.monic.ne_zero)
    · have h_step_4308 := h.aeval_eq_zero
      have hB := congrArg (aevalAeval x y) huv
      have aux_sym_3024 := congrArg (aevalAeval x y) (modByMonic_add_div (P * v) E)
      simp only [map_add, map_mul, map_sub, h_step_4308, zero_mul, add_zero, zero_add] at hB aux_sym_3024 ⊢
      linear_combination (-(aevalAeval x y N)) * hB + (aevalAeval x y v) * hPQ - aux_sym_3024
  have h_step_22719 : (auxDef_6454 F J).aux_sym_3472.size (P * v) ≤ G^[i + 10] b :=
    (auxDef_6454 F J).aux_sym_3472.aux_sym_351 hG (hG.up hP (by omega)) aux_sym_6589
  have aux_sym_3024 : (auxDef_6454 F J).aux_sym_3472.size ((P * v) %ₘ E) ≤ G^[i + 18] b :=
    (auxDef_6454 F J).aux_decl_80.aux_le_lem_7101 hG h_step_22719 (hG.up hE (by omega))
  have hres : (auxDef_6454 F J).aux_decl_80.size (resultant E Q E.natDegree Q.natDegree) ≤ G^[i + 5] b :=
    (auxDef_6454 F J).aux_decl_80.poly_le_lem_9 hG hE hQ h_step_7437 h_step_22423
  have h_step_36023 : ∀ j, (auxDef_6454 F J).aux_decl_80.size (N.coeff j) ≤ G^[i + 35] b := fun j => by
    have hc := (auxDef_6454 F J).aux_decl_80.aux_le_lem_10105 hG aux_sym_3024 j
    have hj : N.coeff j * resultant E Q E.natDegree Q.natDegree = ((P * v) %ₘ E).coeff j := by
      rw [← key, coeff_mul_C]
    exact le_of_poly_lem_55 hG hr0 hj hc (hG.up hres (by omega))
  have h_step_3918 : N.natDegree ≤ G^[i + 35] b :=
    hG.up ((natDegree_le_of_degree_le hN.le).trans h_step_7437) (by omega)
  exact hG.up ((auxDef_6454 F J).aux_decl_80.le_of_poly_coeff_lem_19 hG h_step_3918 h_step_36023) (by omega)

end aux_sym_5167.aux_sym_3096
