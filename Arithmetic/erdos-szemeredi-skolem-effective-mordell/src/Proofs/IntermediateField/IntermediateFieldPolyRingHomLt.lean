module
public import Proofs.IntermediateField.IntermediateFieldValuationPolyEq11

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [aux_sym_6047 k L]
variable {x y : L} {G : k[X][Y]}

theorem AuxNs2547.poly_lt_lem_7 (h : AuxNs2547 x y G) (hd : AuxNs5989 G.natDegree G)
    (hx : auxDef_12956 k x) {m : ℕ} {w : L} (hw : w ∈ aux_sym_2217 ((m : ℤ) • (aux_sym_3308 k x)⁻)) :
    ∃ q : k[X][Y], q.degree < G.natDegree ∧ AuxNs5989 (m + G.natDegree - 1) q ∧
      w * aevalAeval x y (derivative G) = aevalAeval x y q := by
  have := h.aux_lem_142
  have := hx.2
  have aux_sym_1930 := h.poly_lt_lem
  have hx0 : x ≠ 0 := by rintro rfl; exact h.transcendental isAlgebraic_zero
  have hy := mem_of_poly_lem_17 hx0 h.monic hd h.aeval_eq_zero
  obtain ⟨pb, hgen, hdim⟩ := h.aux_lem_24493
  have aux_sym_2099 := h.aux_eq_lem_276
  have hcoeff : ∀ j : ℕ, aeval x (G.coeff j) ∈ aux_sym_2217 (((G.natDegree : ℤ) - j) • (aux_sym_3308 k x)⁻) := by
    intro j
    rcases le_or_gt j G.natDegree with hj | hj
    · have := mem_of_poly_lem_23 hx0 hy (of_poly_lem_21 (hd.poly_coeff_le_lem_37 j))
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
      (minpolyDiv k⟮x⟯ y).coeff i ∈ aux_sym_2217 (((G.natDegree : ℤ) - 1 - i) • (aux_sym_3308 k x)⁻) := by
    intro d
    induction d with
    | zero =>
      intro i hi
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact zero_mem _
    | succ d ih =>
      intro i hi
      rw [coeff_minpolyDiv, aux_sym_2099, coeff_map]
      refine add_mem ?_ ?_
      · rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← aeval_algebraMap_apply,
          AdjoinSimple.algebraMap_gen]
        convert hcoeff (i + 1) using 3
        push_cast
        ring
      · convert aux_mem_lem_1376 (ih (i + 1) (by omega)) hy using 2
        rw [show ((G.natDegree : ℤ) - 1 - i) = ((G.natDegree : ℤ) - 1 - ↑(i + 1)) + 1 by
          push_cast; ring, add_smul, one_smul]
  have hmem : ∀ i : Fin pb.dim, w * (minpolyDiv k⟮x⟯ y).coeff i ∈
      aux_sym_2217 (((m + G.natDegree - 1 - i : ℕ) : ℤ) • (aux_sym_3308 k x)⁻) := by
    intro i
    convert aux_mem_lem_1376 hw (hc _ i (le_add_self)) using 2
    rw [← add_smul]
    congr 1
    have := i.2
    omega
  choose Q hQ h_step_50853 using fun i => intermediate_field_poly_le_lem_2 hx _ _ (hmem i)
  refine ⟨∑ i : Fin pb.dim, C (Q i) * Y ^ (i : ℕ), ?_, ?_, ?_⟩
  · rw [← hdim]
    exact degree_sum_fin_lt Q
  · refine AuxNs5989.aux_sym_39 _ fun i _ => ((of_poly_lem_21 (hQ i)).mul (poly_lem_158.pow (i : ℕ))).mono ?_
    have := i.2
    omega
  · have hg0 : aevalAeval x y (derivative G) ≠ 0 := h.aux_iff_lem_940.2 hx
    have hg : aeval y (derivative (minpoly k⟮x⟯ y)) = aevalAeval x y (derivative G) := by
      rw [aux_sym_2099, derivative_map, poly_alg_hom_eq_lem_3]
    rw [← pb.basis.sum_repr (w * aevalAeval x y (derivative G))]
    simp only [map_sum, map_mul, aevalAeval_C, map_pow, aevalAeval_Y]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PowerBasis.coe_basis, hgen, Algebra.smul_def]
    congr 1
    rw [← pb.basis.traceDual_traceDual, Basis.traceDual_repr_apply, Algebra.traceForm_apply,
      Basis.traceDual_powerBasis_eq, hgen, hg, mul_div_assoc', mul_right_comm, mul_div_cancel_right₀ _ hg0, h_step_50853,
      ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

end aux_sym_5167.aux_sym_3096
