import Proofs.MatrixLinear.LMatrixLinearMemPart2

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.L
open Matrix Module

theorem matrix_linear_exists_lem_1212 (hc : Lie.IsFinrankClosedConvexExistsPred) (co : Lie.CoreArithmeticNs1244) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3436 : F.MatrixLinearNs2856) : F.PolynomialRingsNs1912 := by
  intro D
  have A : ∀ U y, D.ArtinGaloisNs1668 U y → ∃ U₀ ≤ U, D.CoreArithmeticNs236 U₀ y ∧ D.submoduleAbsDef U₀ y = D.submoduleAbsDef U y := fun U y h => by
    obtain ⟨V, h1, h2, h3⟩ : ∃ V, D.Sub V ∧ matrixLinearDef_666 U ⊓ D.pp y ≤ matrixLinearDef_666 V ∧ ∀ U', D.Sub U' → matrixLinearDef_666 U ⊓ D.pp y ≤ matrixLinearDef_666 U' → V ≤ U' :=
      ⟨sInf {U' | D.Sub U' ∧ matrixLinearDef_666 U ⊓ D.pp y ≤ matrixLinearDef_666 U'}, submodule_mem_lem_366 fun _ => And.left, fun x a => submodule_iff_lem_170.2 fun _ b => b.2 a,
        fun U' a b => sInf_le ⟨a, b⟩⟩
    have h4 := h3 U h.2.1 inf_le_left
    have h5 : D.ArtinGaloisNs1668 V y := ⟨h.1, h1, fun x a => h2 ⟨h.2.2 x (h4 a), _, rfl⟩⟩
    refine ⟨V, h4, ⟨h5, fun U' a b => h3 U' a ((le_inf h2 inf_le_right).trans b)⟩,
      Set.Subset.antisymm (fun x a => ⟨a.1, matrix_linear_iff_lem_238.2 h4 a.2⟩) fun x a => ⟨a.1, ?_⟩⟩
    obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := artinGaloisDef_50 hc co h.1 a.1
    exact (polynomial_rings_eq_lem_4406 _ (matrix_linear_iff_lem_510 h1) (matrix_linear_mem_of_submodule_lem_232 h5.2.2)).2 (h2 ⟨(polynomial_rings_eq_lem_4406 _ (matrix_linear_iff_lem_510 h.2.1) (matrix_linear_mem_of_submodule_lem_232 h.2.2)).1 a.2, mvpoly_poly_eq_lem_1986⟩)
  refine fun U y => ⟨A U y, fun t => ?_⟩
  have C : ∀ U' y', D.ArtinGaloisNs1668 U' y' → D.submoduleAbsDef U y ⊆ D.submoduleAbsDef U' y' → U ≤ U' := fun U' y' h s => by
    have m := s ⟨t.1.1, (sub_self y).symm ▸ zero_mem _⟩
    have N := matrix_linear_mem_lem_2098 t.1 ((val_fld_3436 D U' y' h).1 y m).1
    have k := ((val_fld_3436 D U y t.1).2.1 _ N fun x a => ⟨a.1, submodule_eq_lem_226.ge ⟨a.2, sub_sub_sub_cancel_right x y y' ▸
      sub_mem (s a).2 m.2⟩⟩).1
    exact t.2 U' h.2.1 ((Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (matrix_linear_iff_lem_238.2 inf_le_left)) (by
      rw [finrank_eq_lem_152 t.1, finrank_eq_lem_152 N]; omega)).ge.trans (inf_le_left.trans (matrix_linear_iff_lem_238.2 inf_le_right)))
  have d : D.deriv_sum_eq_of_coeff_lem U ≤ U := Submodule.span_le.2 fun z ⟨x, a, x', b, e⟩ => e ▸ t.1.2.1 x a x' b
  refine ⟨fun x a => ?_, d.antisymm (t.2 _ (fun x a z b => Submodule.subset_span ⟨x, d a, z, d b, rfl⟩) fun w a => ?_), C⟩
  · obtain ⟨V, h1, h2, h3⟩ := A U x ((val_fld_3436 D U y t.1).1 x a).1
    exact h1.antisymm (C V x h2.1 fun z b => h3.ge ⟨b.1, sub_sub_sub_cancel_right z x y ▸ sub_mem b.2 a.2⟩) ▸ h2
  · obtain ⟨c, c1, c2⟩ := (core_arithmetic_le_lem_6338 D U y t.1).2.2.1
    have v := matrix_linear_mem_of_submodule_lem_232 t.1.2.2 w a.1
    have e := matrix_linear_iff_lem_1038.1 c2 _ v
    rw [mulVec_sub, sub_eq_zero, matrix_eq_lem_1910, matrix_linear_eq_lem_10982 t.1.1 a.2, neg_neg] at e
    exact (congrArg (· ∈ matrixLinearDef_666 (D.deriv_sum_eq_of_coeff_lem U)) e).mpr
      (matrix_linear_mem_of_submodule_lem_100 (fun x a z b => by exact submodule_iff_lem_144 (Submodule.subset_span ⟨x, a, z, b, rfl⟩)) _ v c c1)

end PureShimura.L
