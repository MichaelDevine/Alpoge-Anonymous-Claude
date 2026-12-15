module

public import Proofs.MatrixLinear.MatrixLinearNs138ConvexMeasureNs106
public import Proofs.MatrixLinear.MatrixLinearNs138MatrixLinearNs1092

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs138
open CoreArithmeticNs170 Function Set
universe u
set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {c : M.IsAbsEqPred2} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem inj_exists_lem_56 {n : ℕ} (x : Fin n → ConvexMeasureNs106 M) (T : M.Sub (Fin n ⊕ ι)) : ∃ (g : MatrixLinearNs10 M) (y : ι → ConvexMeasureNs106 M),
    g.n = n ∧ Injective y ∧ range y ⊆ range g.coeff_nat_deg_sum_iff_lem ∧ g.sum_eq_lem_32 = pull (Sum.elim x y) T ∧
      g.pre = pull x (T.map (IsCoreArithmeticExistsPred526 R Sum.inl)) := by
  let e := Fintype.equivFin ι
  let g : MatrixLinearNs10 M := ⟨n, Fintype.card ι, T.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R (Sum.map id e)), x⟩
  refine ⟨g, g.coeff_nat_deg_sum_iff_lem ∘ e, rfl, g.inj_lt_lem_30.comp e.injective, range_comp_subset_range _ _, ?_, ?_⟩
  · rw [MatrixLinearNs10.sum_eq_lem_32, ← submodule_eq_lem_244, Sum.elim_comp_map]
    rfl
  · have h := matrix_linear_eq_of_inj_lem_10 (f := Sum.map (id : Fin n → Fin n) e) (injective_id.sumMap e.injective) T
    rw [← congrArg (Sub.map (IsCoreArithmeticExistsPred526 R Sum.inl)) h, Sub.matrix_eq_lem_46, matrix_eq_lem_2946]
    rfl

def submoduleDef_200 (c : M.IsAbsEqPred2) {α : Type} (S : M.Sub α) : Submodule R (α → ConvexMeasureNs106 M →₀ R) where
  carrier := {v | MatrixLinearNs622 c (core_arithmetic_prop_lem_12 v S)}
  zero_mem' := matrix_linear_eq_lem_6406.mono fun ω _ => convex_measure_iff_lem_6.2 (by rw [polynomial_rings_iff_lem_318]; exact zero_mem _)
  add_mem' h h' := (MatrixLinearNs622.convex_measure_prop_lem_8 h h').mono fun ω hω => convex_measure_iff_lem_6.2 (by rw [matrix_linear_eq_lem_3936]; exact add_mem hω.1 hω.2)
  smul_mem' r _ h := MatrixLinearNs622.mono h fun ω hω => convex_measure_iff_lem_6.2 (by rw [polynomial_rings_eq_of_mvpoly_poly_lem_856]; exact S.1.smul_mem r hω)

theorem matrix_linear_iff_lem_588 {α : Type} {S : M.Sub α} {v : α → ConvexMeasureNs106 M →₀ R} : v ∈ submoduleDef_200 c S ↔ MatrixLinearNs622 c (core_arithmetic_prop_lem_12 v S) := Iff.rfl

theorem submodule_matrix_eq_lem_30 (A B : M.Sub ι) : submoduleDef_200 c (A ⊓ B) = submoduleDef_200 c A ⊓ submoduleDef_200 c B :=
  Submodule.ext fun _ =>
    ⟨fun h => ⟨MatrixLinearNs622.mono h fun _ hω => hω.1, MatrixLinearNs622.mono h fun _ hω => hω.2⟩, fun h => MatrixLinearNs622.convex_measure_prop_lem_8 h.1 h.2⟩

theorem matrix_linear_eq_of_matrix_lem_1132 (t : Matrix κ ι R) (B : M.Sub κ) :
    submoduleDef_200 c (B.tensorLiouvilleDef_10 t) = (submoduleDef_200 c B).comap (arithmeticAction (ConvexMeasureNs106 M →₀ R) t) :=
  Submodule.ext fun v => by rw [Submodule.mem_comap, matrix_linear_iff_lem_588, matrix_linear_iff_lem_588, matrix_linear_eq_of_matrix_lem_524]

theorem matrix_linear_le_of_matrix_lem_38 (t : Matrix κ ι R) (A : M.Sub ι) :
    submoduleDef_200 c (A.map t) ≤ (submoduleDef_200 c A).map (arithmeticAction (ConvexMeasureNs106 M →₀ R) t) ⊔ submoduleDef_200 c (⊥ : M.Sub κ) := by
  intro v core_arithmetic_eq_lem_15176
  obtain ⟨n, x, V, rfl⟩ := matrix_exists_lem_84 v
  let T : M.Sub (Fin n ⊕ ι) := A.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R Sum.inr) ⊓ (⊥ : M.Sub κ).tensorLiouvilleDef_10 (Matrix.fromCols V (-t))
  have hT : ∀ a, a ∈ T.1 ↔ a ∘ Sum.inr ∈ A.1 ∧ arithmeticAction M.W V (a ∘ Sum.inl) - arithmeticAction M.W t (a ∘ Sum.inr) = 0 := fun a => by
    refine and_congr Sub.matrix_linear_iff_lem_450 ?_
    rw [SetLike.mem_coe, Sub.matrix_linear_iff_of_matrix_lem, matrix_eq_lem_122, polynomial_rings_eq_lem_5172, sub_eq_add_neg]
    rfl
  obtain ⟨g, y, -, -, -, sumDef_264, hpre⟩ := inj_exists_lem_56 x T
  have hg : MatrixLinearNs622 c g.pre := MatrixLinearNs622.mono core_arithmetic_eq_lem_15176 fun ω hω => by
    rw [convex_measure_iff_lem_6, matrix_linear_eq_of_matrix_lem_382, matrix_eq_lem_1180] at hω
    obtain ⟨b, hb, e⟩ := Sub.polynomial_rings_iff_lem_6.1 hω
    rw [hpre, matrix_linear_mem_lem_850]
    exact Sub.matrix_linear_iff_lem_948.2 ⟨Sum.elim (ω ∘ x) b, (hT _).2 ⟨hb, sub_eq_zero.2 e.symm⟩, rfl⟩
  have hy := sumDef_264 ▸ hg.sum_eq_lem_32
  refine Submodule.mem_sup.2 ⟨_, ⟨core_arithmetic_prop_of_inj_lem_2 R y, hy.mono fun ω hω => ?_, rfl⟩, _, hy.mono fun ω hω => ?_,
    add_sub_cancel _ _⟩
  · rw [submodule_matrix_eq_lem_6]
    exact ((hT _).1 hω).1
  · rw [convex_measure_iff_lem_6, core_arithmetic_eq_lem_15990, matrix_linear_eq_of_matrix_lem_382, matrix_linear_eq_of_matrix_lem_382, matrix_eq_lem_1180, matrix_eq_lem_1180]
    exact ((hT _).1 hω).2

def matrixLinearDef_1610 (c : M.IsAbsEqPred2) : MatrixLinearNs1092 M (ConvexMeasureNs106 M →₀ R) where
  ψ := submoduleDef_200 c
  prop_fld_1406 := submodule_matrix_eq_lem_30
  matrix_eq_fld_4 := matrix_linear_eq_of_matrix_lem_1132
  matrix_fld_10 := matrix_linear_le_of_matrix_lem_38

theorem matrix_linear_iff_lem_230 {A B : M.Sub ι} : submoduleDef_200 c A ≤ submoduleDef_200 c B ↔ c.le A B := by
  refine ⟨fun h => ?_, fun h v core_arithmetic_eq_lem_15176 => MatrixLinearNs622.matrix_linear_eq_lem_7968 core_arithmetic_eq_lem_15176 (matrix_linear_eq_lem_142 v h)⟩
  obtain ⟨g, y, hn, hy, hyg, sumDef_264, hpre⟩ := inj_exists_lem_56 (M := M) Fin.elim0 (A.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R Sum.inr))
  have h_step_hyp_15798 : g.sum_eq_lem_32 = pull y A := by rw [sumDef_264, ← submodule_eq_lem_244, Sum.elim_comp_inr]
  have hg : MatrixLinearNs622 c g.pre := matrix_linear_eq_lem_6406.mono fun ω _ => by
    rw [hpre, matrix_linear_mem_lem_850, Subsingleton.elim (ω ∘ Fin.elim0) 0]
    exact zero_mem _
  have hA : core_arithmetic_prop_of_inj_lem_2 R y ∈ submoduleDef_200 c A := by rw [matrix_linear_iff_lem_588, submodule_matrix_eq_lem_6, ← h_step_hyp_15798]; exact hg.sum_eq_lem_32
  have hB : MatrixLinearNs622 c (pull y B) := submodule_matrix_eq_lem_6 y B ▸ matrix_linear_iff_lem_588.1 (h hA)
  exact (h_step_hyp_15798 ▸ hB.matrix_linear_eq_lem_214 hn (matrix_linear_subset_lem_8 hyg B)).congr hy

theorem surj_iff_lem_26 (M : CoreArithmeticNs170.{u} R) (c : M.IsAbsEqPred2) : ∃ (N : CoreArithmeticNs170.{u} R) (φ : M.Hom N),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.Sub ι), φ.app ι A ≤ φ.app ι B ↔ c.le A B :=
  ⟨(matrixLinearDef_1610 c).convexMeasureDef_26, (matrixLinearDef_1610 c).hom, fun _ _ => (matrixLinearDef_1610 c).surj_iff_lem,
    fun _ _ _ _ => (matrixLinearDef_1610 c).matrix_linear_iff_lem_1114.trans matrix_linear_iff_lem_230⟩

end PlacedTensorLiouville.MatrixLinearNs138
