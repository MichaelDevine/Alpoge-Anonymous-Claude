import Proofs.MatrixLinear.PolynomialRingsNs106PolynomialRingsNs74
import Proofs.MatrixLinear.PolynomialRingsNs106LinearMatrixLinearMem

namespace Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106

open Module TensorProduct
open scoped NNReal Classical

theorem matrix_linear_eq_lem_4572 : IsMatrixLinearEqPred18 := by
  intro cl k F _ _ _ _ X
  have hM := cl.val_eq_lem_308
  have hA := cl.artinGaloisDef_482
  have hloc : ∀ (P : Place k F) n f, f ∈ core_arithmetic_eq_lem_236 P n ↔ P.suppSumProdDef n f := by
    intro P n f
    refine ⟨fun hf => ?_, fun hf => Submodule.subset_span hf⟩
    induction hf using Submodule.span_induction with
    | mem f hf => exact hf
    | zero => exact P.matrix_linear_le_lem_2294 n
    | add f g _ _ hf hg => exact hA k F P n f g hf hg
    | smul c f _ hf =>
      rw [Algebra.smul_def]
      simpa using P.matrix_linear_le_lem_176 hM (P.artin_galois_eq_lem_1500 cl.val_fld_270 c) hf
  refine ⟨hloc, fun E => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · ext f
    rw [cl.val_fld_2362, Submodule.mem_iInf]
    exact forall_congr' fun P => (hloc P _ f).symm
  · intro E' f hf f' hf'
    rw [cl.val_fld_2362] at hf hf' ⊢
    intro P
    rw [Finsupp.add_apply, neg_add]
    exact P.matrix_linear_le_lem_176 hM (hf P) (hf' P)
  · intro f
    by_cases hf : f = 0
    · simp [hf, Place.suppSumProdDef]
    · refine ((cl.val_fld_6160 k F f hf).union E.support.finite_toSet).subset ?_
      intro P hP
      simp only [Set.mem_setOf_eq] at hP
      by_contra coeff_ne_zero_of_val_lem
      simp only [Set.mem_union, Set.mem_setOf_eq, Finset.mem_coe, Finsupp.mem_support_iff, not_or,
        not_not] at coeff_ne_zero_of_val_lem
      obtain ⟨h1, h2⟩ := coeff_ne_zero_of_val_lem
      exact hP (Or.inr (by omega))
  · intro hg
    have rr := cl.val_fld_1850 k F X E
    have hpos : 0 < finrank k (matrixDef_200 k E) := by omega
    have coeff_ne_zero_of_val_lem : matrixDef_200 k E ≠ ⊥ := fun h => by
      rw [h, finrank_bot] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨f, hf, core_arithmetic_eq_zero_lem_46⟩ := Submodule.exists_mem_ne_zero_of_ne_bot coeff_ne_zero_of_val_lem
    exact ⟨f, hf, core_arithmetic_eq_zero_lem_46⟩
  · intro hg P
    have nb := cl.val_fld_6142 k F E P hg
    have : FiniteDimensional k (matrixDef_200 k (E - Finsupp.single P 1)) := cl.val_fld_3990 k F _
    have hnot : ¬ matrixDef_200 k E ≤ matrixDef_200 k (E - Finsupp.single P 1) := fun hle => by
      have := Submodule.finrank_mono hle
      omega
    obtain ⟨f, hf, hf'⟩ := SetLike.not_le_iff_exists.1 hnot
    have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := fun h => hf' (h ▸ Submodule.zero_mem _)
    refine ⟨f, hf, core_arithmetic_eq_zero_lem_46, ?_⟩
    rw [cl.val_fld_2362] at hf hf'
    obtain ⟨Q, hQ⟩ := not_forall.1 hf'
    have hQP : Q = P := by
      by_contra coeff_ne_zero_of_val_lem
      apply hQ
      simpa [Finsupp.single_apply, Ne.symm coeff_ne_zero_of_val_lem] using hf Q
    subst hQP
    have h1 := (Q.matrix_linear_iff_lem_570 core_arithmetic_eq_zero_lem_46).1 (hf Q)
    have h2 : ¬ (-((E - Finsupp.single Q 1 : SchemesCurvesNs8 k F) Q) ≤ Q.nat_deg_exists_lem f) := fun h => hQ (Or.inr h)
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same] at h2
    omega
  · intro f hf core_arithmetic_eq_zero_lem_46 T
    have log_height_le_lem_26 := cl.val_fld_6542 k F f core_arithmetic_eq_zero_lem_46
    rw [cl.val_fld_2362] at hf
    have hnn : ∀ P, 0 ≤ (core_arithmetic_eq_lem_300 k f + E) P := fun P => by
      rw [Finsupp.add_apply, supp_eq_lem cl.val_fld_6160 core_arithmetic_eq_zero_lem_46]
      have := (P.matrix_linear_iff_lem_570 core_arithmetic_eq_zero_lem_46).1 (hf P)
      omega
    have hsum : ∑ P ∈ T, (P.nat_deg_exists_lem f + E P) = ∑ P ∈ T, (core_arithmetic_eq_lem_300 k f + E) P := Finset.sum_congr rfl fun P _ => by
      rw [Finsupp.add_apply, supp_eq_lem cl.val_fld_6160 core_arithmetic_eq_zero_lem_46]
    have IsPolyCoeffNatDegLePred6 : E.deg_ne_lem = (core_arithmetic_eq_lem_300 k f + E).deg_ne_lem := by rw [witt_subspace_le_lem_1044, log_height_le_lem_26, zero_add]
    rw [hsum, IsPolyCoeffNatDegLePred6]
    calc ∑ P ∈ T, (core_arithmetic_eq_lem_300 k f + E) P = ∑ P ∈ T.filter (· ∈ (core_arithmetic_eq_lem_300 k f + E).support), (core_arithmetic_eq_lem_300 k f + E) P := by
          rw [Finset.sum_filter_of_ne]
          intro P _ h
          exact Finsupp.mem_support_iff.2 h
      _ ≤ ∑ P ∈ (core_arithmetic_eq_lem_300 k f + E).support, (core_arithmetic_eq_lem_300 k f + E) P :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun P hP => (Finset.mem_filter.1 hP).2) (fun P _ _ => hnn P)
      _ = (core_arithmetic_eq_lem_300 k f + E).deg_ne_lem := rfl
  · intro hg P h
    have hb : X.R 1 (-E) = ⊥ := cl.val_fld_1184 k F (1 • X.K + -E) (by
      rw [witt_subspace_le_lem_1044, matrix_linear_eq_lem_10116, one_mul, matrix_linear_eq_lem_5160, cl.val_fld_2456 k F X]
      omega)
    have h_sum_hyp_218 := (cl.core_arithmetic_eq_lem_1738 k F X E {P} fun _ => h).2 (by
      intro q hq
      rw [hb, Submodule.mem_bot] at hq
      subst hq
      simp [Frame.tensor_liouville_le_lem_2, Place.mvpoly_poly_tot_deg_exists_lem, Place.artin_galois_eq_zero_lem_4])
    obtain ⟨f, h1, h2⟩ := h_sum_hyp_218
    exact ⟨f, h1 P (Finset.mem_singleton_self P), fun P' hP' => h2 P' (by simpa using hP')⟩

end Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106
