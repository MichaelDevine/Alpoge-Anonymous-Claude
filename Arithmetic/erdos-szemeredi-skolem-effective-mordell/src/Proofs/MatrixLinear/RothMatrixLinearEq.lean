module
public import Proofs.WittSubspace.RothWittSubspace72
public import Proofs.MatrixLinear.RothMatrixLinear1560
public import Proofs.WittSubspace.RothDegreesSuppSumMem

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

theorem matrix_linear_eq_lem_9356 : IsMvpolyPolyPrimeLePred28 := by
  intro p _ n d k t R F A E lam s M τ _ hd hF hA h_exp_eq_hyp_8 h_le_hyp_8720 val_fld_4140 _ _ h_log_hyp_324 _ h0 h1 h2
  classical
  obtain ⟨Q, hQ, h_le_hyp_8790⟩ := witt_subspace_eq_lem_2856 p n d t R F A E hF hA h_le_hyp_8720
  obtain ⟨h_eq_hyp_134, h_step_hyp_45786⟩ := Submodule.mem_inf.1 hQ
  set Qh := ∑ a ∈ Q.support.filter (fun a => 1 ≤ deg_ne_lem p polynomialRingsDef_978 a), monomial a (Q.coeff a) with h_step_hyp_16638
  set CoreArithmeticNs2300 := ∑ a ∈ Q.support.filter (fun a => ¬ 1 ≤ deg_ne_lem p polynomialRingsDef_978 a), monomial a (Q.coeff a) with hQl
  have hsplit : Q = Qh + CoreArithmeticNs2300 := by
    rw [h_step_hyp_16638, hQl, Finset.sum_filter_add_sum_filter_not]
    exact Q.as_sum
  have h_step_hyp_18768 : ∀ (ω : Option (Fin 3) → ℝ) (P : ℝ → Prop) (a : CombinatoricsGraphNs4 (fun _ : Option (Fin 3) => n))
      (c : MatrixLinearNs370.AlgClosureLoc6 p), P (deg_ne_lem p ω a) →
      ∀ b ∈ (monomial a c : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Option (Fin 3) => n)).support, P (deg_ne_lem p ω b) := by
    intro ω P a c h b hb
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    exact h
  have h_eq_hyp_1824 : Qh ∈ submoduleAbsDef_16 p (fun _ : Option (Fin 3) => n) (MatrixLinearNs370.AlgClosureLoc6 p) (polynomialRingsDef_650 d) E := by
    rw [h_step_hyp_16638]
    exact Submodule.sum_mem _ fun a ha =>
      supp_iff_lem_32.2 (h_step_hyp_18768 _ (· = E) a _ (supp_iff_lem_32.1 h_eq_hyp_134 a (Finset.mem_filter.1 ha).1))
  have h_eq_hyp_9086 : Qh ∈ IsSubmoduleAbsLePred4 p (fun _ : Option (Fin 3) => n) (MatrixLinearNs370.AlgClosureLoc6 p) polynomialRingsDef_978 1 := by
    rw [h_step_hyp_16638]
    exact Submodule.sum_mem _ fun a ha => supp_iff_lem_72.2 (h_step_hyp_18768 _ (1 ≤ ·) a _ (Finset.mem_filter.1 ha).2)
  have h_step_hyp_4140 : CoreArithmeticNs2300 ∈ submoduleAbsDef_16 p (fun _ : Option (Fin 3) => n) (MatrixLinearNs370.AlgClosureLoc6 p) (polynomialRingsDef_650 d) E := by
    rw [hQl]
    exact Submodule.sum_mem _ fun a ha =>
      supp_iff_lem_32.2 (h_step_hyp_18768 _ (· = E) a _ (supp_iff_lem_32.1 h_eq_hyp_134 a (Finset.mem_filter.1 ha).1))
  have hlt : CoreArithmeticNs2300 ∈ IsSubmoduleAbsLePred4 p (fun _ : Option (Fin 3) => n) (MatrixLinearNs370.AlgClosureLoc6 p) polynomialRingsDef_300 t := by
    rw [hQl]
    exact Submodule.sum_mem _ fun a ha =>
      supp_iff_lem_72.2 (h_step_hyp_18768 _ ((t : ℝ) ≤ ·) a _ (supp_iff_lem_72.1 h_step_hyp_45786 a (Finset.mem_filter.1 ha).1))
  have hlg : CoreArithmeticNs2300 ∈ IsSubmoduleAbsLtPred2 p (fun _ : Option (Fin 3) => n) (MatrixLinearNs370.AlgClosureLoc6 p) polynomialRingsDef_978 1 := by
    rw [hQl]
    exact Submodule.sum_mem _ fun a ha =>
      supp_iff_lem_40.2 (h_step_hyp_18768 _ (· < 1) a _ (not_le.1 (Finset.mem_filter.1 ha).2))
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := witt_subspace_eq_lem_2390 p n d t R F CoreArithmeticNs2300 E lam s M τ hd hF val_fld_4140 h_log_hyp_324 h0 h1 h2
    (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h_step_hyp_4140, hlt⟩, hlg⟩)
  have h_step_hyp_34514 := matrix_linear_eq_lem_10040 p n d k R F Qh E hd hF h_exp_eq_hyp_8 (Submodule.mem_inf.2 ⟨h_eq_hyp_1824, h_eq_hyp_9086⟩)
  obtain ⟨h_log_le_hyp_244, h_log_le_hyp_540⟩ := Submodule.mem_inf.1 polynomial_rings_le_of_mvpoly_poly_lem_152
  obtain ⟨val_fld_1682, polynomial_rings_mem_of_mvpoly_poly_lem_170⟩ := Submodule.mem_inf.1 h_log_le_hyp_244
  refine ⟨mvpolyPolyDef_790 p n R F CoreArithmeticNs2300, Submodule.mem_inf.2 ⟨Submodule.mem_inf.2
    ⟨supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 val_fld_1682 a ha).trans h_exp_eq_hyp_8, polynomial_rings_mem_of_mvpoly_poly_lem_170⟩, h_log_le_hyp_540⟩, ?_⟩
  have e : primeDef_244 p n R A - mvpolyPolyDef_790 p n R F CoreArithmeticNs2300 = mvpolyPolyDef_790 p n R F Qh := by
    rw [← h_le_hyp_8790, hsplit, map_add]
    ring
  rw [e]
  exact h_step_hyp_34514

end Arithmetic2.Roth
