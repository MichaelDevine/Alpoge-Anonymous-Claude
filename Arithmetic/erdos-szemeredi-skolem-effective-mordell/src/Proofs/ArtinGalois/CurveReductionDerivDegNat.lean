module
public import Proofs.ArtinGalois.CurveReductionNatDegEq

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [CoreArithmeticNs2252 k L]
variable {x y : L} {G : k[X][Y]}

theorem ArtinGaloisNs1122.deriv_deg_nat_deg_lt_lem_2 (h : ArtinGaloisNs1122 x y G) (hd : ArtinGaloisNs2758 G.natDegree G)
    (hx : IsDerivCoeffExistsPred2 k x) {m : ℕ} {w : L} (hw : w ∈ matrixDef_200 ((m : ℤ) • (val_iff_lem_160 k x)⁻)) :
    ∃ q : k[X][Y], q.degree < G.natDegree ∧ ArtinGaloisNs2758 (m + G.natDegree - 1) q ∧
      w * aevalAeval x y (derivative G) = aevalAeval x y q := by
  have := h.matrix_linear_eq_lem_48
  have := hx.2
  have core_arithmetic_le_lem_1142 := h.nat_deg_lt_lem
  have hx0 : x ≠ 0 := by rintro rfl; exact h.transcendental isAlgebraic_zero
  have hy := artin_galois_mem_of_nat_deg_lem_2 hx0 h.monic hd h.aeval_eq_zero
  obtain ⟨pb, hgen, hdim⟩ := h.combinatorics_graph_prop_of_finrank_sum_lem
  have artin_galois_exists_of_submodule_matrix_lem := h.matrix_linear_eq_of_lin_indep_nat_deg_lem
  have hcoeff : ∀ j : ℕ, aeval x (G.coeff j) ∈ matrixDef_200 (((G.natDegree : ℤ) - j) • (val_iff_lem_160 k x)⁻) := by
    intro j
    rcases le_or_gt j G.natDegree with hj | hj
    · have := artin_galois_mem_lem_1054 hx0 hy (coeff_eq_of_nat_deg_lem_2 (hd.coeff_nat_deg_abs_eq_zero_lem j))
      rw [aevalAeval_C] at this
      convert this using 3
      omega
    · rw [coeff_eq_zero_of_natDegree_lt hj, map_zero]
      exact zero_mem _
  have hnm : (minpoly k⟮x⟯ y).natDegree = G.natDegree := by
    rw [← hgen, pb.natDegree_minpoly, hdim]
  have hlt : (minpolyDiv k⟮x⟯ y).natDegree < G.natDegree := by
    have := natDegree_minpolyDiv_lt (Algebra.IsIntegral.isIntegral (R := k⟮x⟯) y)
    rwa [hnm] at this
  have hc : ∀ d i, G.natDegree ≤ i + d →
      (minpolyDiv k⟮x⟯ y).coeff i ∈ matrixDef_200 (((G.natDegree : ℤ) - 1 - i) • (val_iff_lem_160 k x)⁻) := by
    intro d
    induction d with
    | zero =>
      intro i hi
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact zero_mem _
    | succ d ih =>
      intro i hi
      rw [coeff_minpolyDiv, artin_galois_exists_of_submodule_matrix_lem, coeff_map]
      refine add_mem ?_ ?_
      · rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← aeval_algebraMap_apply,
          AdjoinSimple.algebraMap_gen]
        convert hcoeff (i + 1) using 3
        push_cast
        ring
      · convert artin_galois_mem_lem_690 (ih (i + 1) (by omega)) hy using 2
        rw [show ((G.natDegree : ℤ) - 1 - i) = ((G.natDegree : ℤ) - 1 - ↑(i + 1)) + 1 by
          push_cast; ring, add_smul, one_smul]
  have hmem : ∀ i : Fin pb.dim, w * (minpolyDiv k⟮x⟯ y).coeff i ∈
      matrixDef_200 (((m + G.natDegree - 1 - i : ℕ) : ℤ) • (val_iff_lem_160 k x)⁻) := by
    intro i
    convert artin_galois_mem_lem_690 hw (hc _ i (le_add_self)) using 2
    rw [← add_smul]
    congr 1
    have := i.2
    omega
  choose Q hQ h_step_hyp_57456 using fun i => poly_nat_deg_le_lem_4 hx _ _ (hmem i)
  refine ⟨∑ i : Fin pb.dim, C (Q i) * Y ^ (i : ℕ), ?_, ?_, ?_⟩
  · rw [← hdim]
    exact degree_sum_fin_lt Q
  · refine ArtinGaloisNs2758.core_arithmetic_prop_lem_8 _ fun i _ => ((coeff_eq_of_nat_deg_lem_2 (hQ i)).mul (deriv_coeff_eq_lem_78.pow (i : ℕ))).mono ?_
    have := i.2
    omega
  · have hg0 : aevalAeval x y (derivative G) ≠ 0 := h.deriv_iff_lem_8.2 hx
    have hg : aeval y (derivative (minpoly k⟮x⟯ y)) = aevalAeval x y (derivative G) := by
      rw [artin_galois_exists_of_submodule_matrix_lem, derivative_map, artin_galois_eq_lem_234]
    rw [← pb.basis.sum_repr (w * aevalAeval x y (derivative G))]
    simp only [map_sum, map_mul, aevalAeval_C, map_pow, aevalAeval_Y]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PowerBasis.coe_basis, hgen, Algebra.smul_def]
    congr 1
    rw [← pb.basis.traceDual_traceDual, Basis.traceDual_repr_apply, Algebra.traceForm_apply,
      Basis.traceDual_powerBasis_eq, hgen, hg, mul_div_assoc', mul_right_comm, mul_div_cancel_right₀ _ hg0, h_step_hyp_57456,
      ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

end Arithmetic2.CurveReduction
