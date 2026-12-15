import Proofs.CoreArithmetic.KCoreArithmeticStruct478
import Proofs.MatrixLinear.MatrixLinearNs2134PolynomialRingsLe

noncomputable section

open Submodule Set

namespace ProjectiveVarieties.K

theorem matrix_linear_eq_lem_6952 : CoreArithmeticStruct478 → FinrankSubmoduleStruct22 → Count2 := by
  intro o hH k E _ _ _ _ n r z D η hF _ polynomial_rings_eq_lem_148 matrix_eq_zero_lem_168 f
  obtain ⟨C, hC⟩ := matrix_eq_zero_lem_168
  obtain ⟨A, hA, -, hz, δ, hδ⟩ := o.schemes_curves_eq_lem_248 k E (Fin r) (range z) η hF.fg (finite_range z)
  obtain ⟨l, c, x, h1, h2⟩ := MatrixLinearNs2134.prime_val_lt_lem_2 z η A hA (fun i => hz ⟨i, rfl⟩) fun i a ha => by
    have h := (δ i ⟨a, ha⟩).2
    rw [hδ] at h
    exact h
  obtain ⟨H, h_lt_hyp_1960⟩ := hH k E n l x (by simpa using hF.tb.cardinalMk_eq_trdeg.symm)
  have hW : (1 : E) ∈ span k (range (SmoothHypersurfaces.mvpoly_poly_eq_lem x)) := subset_span ⟨0, rfl⟩
  refine MatrixLinearNs2134.matrix_linear_prop_of_matrix_lem z hF.tb.1 η polynomial_rings_eq_lem_148 (span k (range (SmoothHypersurfaces.mvpoly_poly_eq_lem z))) (span k (range (SmoothHypersurfaces.mvpoly_poly_eq_lem x))) (subset_span ⟨0, rfl⟩)
    (fun i => subset_span ⟨i.succ, rfl⟩) (z ∘ f) (fun i => subset_span ⟨(f i).succ, rfl⟩) hW
    (fg_span (finite_range _)) c H C (span_le.2 ?_) h2 h_lt_hyp_1960 hC
  rintro _ ⟨i, rfl⟩
  refine Fin.cases ?_ (fun i => h1 i) i
  exact MatrixLinearNs2134.submodule_abs_le_lem_32 hW (Nat.zero_le c) (by rw [pow_zero]; exact Submodule.one_le.1 le_rfl)

end ProjectiveVarieties.K
