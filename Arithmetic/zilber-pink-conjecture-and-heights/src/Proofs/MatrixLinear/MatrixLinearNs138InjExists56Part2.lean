module

public import Proofs.MatrixLinear.MatrixLinearNs138ConvexMeasureNs106Part2
public import Proofs.MatrixLinear.MatrixLinearNs138MatrixLinearNs1092Part2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs138
open CoreArithmeticNs170 Function Set
universe u

variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {c : M.IsAbsEqPred2} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem inj_exists_lem_56 {n : ℕ} (x : Fin n → ConvexMeasureNs106 M) (T : M.Sub (Fin n ⊕ ι)) :
    ∃ (g : MatrixLinearNs10 M) (y : ι → ConvexMeasureNs106 M),
    g.n = n ∧ Injective y ∧ range y ⊆ range g.coeff_nat_deg_sum_iff_lem ∧ g.sum_eq_lem_32 = pull (Sum.elim x y) T ∧
      g.pre = pull x (T.map (IsCoreArithmeticExistsPred526 R Sum.inl)) := by
  let e := Fintype.equivFin ι
  let g : MatrixLinearNs10 M := ⟨n, _, T.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R (Sum.map id e)), x⟩
  refine ⟨g, g.coeff_nat_deg_sum_iff_lem ∘ e, rfl, g.inj_lt_lem_30.comp e.injective, range_comp_subset_range _ _, ?_, ?_⟩
  · show pull _ _ = _
    rw [← submodule_eq_lem_244, Sum.elim_comp_map]
    rfl
  · show pull x ((T.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R (Sum.map id e))).map (IsCoreArithmeticExistsPred526 R Sum.inl)) = _
    refine congrArg (pull x) (Sub.ext fun w => ?_)
    simp only [Sub.matrix_linear_iff_lem_948, Sub.matrix_linear_iff_lem_450]
    refine ⟨fun ⟨z, hz, h⟩ => ⟨_, hz, h⟩, fun ⟨z, hz, h⟩ => ⟨z ∘ Sum.map id e.symm, ?_, h⟩⟩
    simpa [comp_assoc] using hz

def submoduleDef_200 (c : M.IsAbsEqPred2) {α : Type} (S : M.Sub α) : Submodule R (α → ConvexMeasureNs106 M →₀ R) where
  carrier := {v | MatrixLinearNs622 c (core_arithmetic_prop_lem_12 v S)}
  zero_mem' := matrix_linear_eq_lem_6406.mono fun ω _ => by simp [convex_measure_iff_lem_6, polynomial_rings_iff_lem_318]
  add_mem' h h' := (h.convex_measure_prop_lem_8 h').mono fun ω ⟨h1, h2⟩ => by
    rw [convex_measure_iff_lem_6, matrix_linear_eq_lem_3936]
    exact S.1.add_mem h1 h2
  smul_mem' r _ h := h.mono fun ω h1 => by
    rw [convex_measure_iff_lem_6, polynomial_rings_eq_of_mvpoly_poly_lem_856]
    exact S.1.smul_mem r h1

theorem matrix_linear_iff_lem_588 {α : Type} {S : M.Sub α} {v : α → ConvexMeasureNs106 M →₀ R} :
    v ∈ submoduleDef_200 c S ↔ MatrixLinearNs622 c (core_arithmetic_prop_lem_12 v S) := Iff.rfl

theorem submodule_matrix_eq_lem_30 (A B : M.Sub ι) : submoduleDef_200 c (A ⊓ B) = submoduleDef_200 c A ⊓ submoduleDef_200 c B := by
  ext v
  simp only [Submodule.mem_inf, matrix_linear_iff_lem_588, core_arithmetic_prop_lem_12, Sub.matrix_linear_eq_lem_22, Submodule.comap_inf]
  exact ⟨fun h => ⟨h.mono inf_le_left, h.mono inf_le_right⟩, fun h => h.1.convex_measure_prop_lem_8 h.2⟩

theorem matrix_linear_eq_of_matrix_lem_1132 (t : Matrix κ ι R) (B : M.Sub κ) :
    submoduleDef_200 c (B.tensorLiouvilleDef_10 t) = (submoduleDef_200 c B).comap (arithmeticAction (ConvexMeasureNs106 M →₀ R) t) := by
  ext
  simp only [Submodule.mem_comap, matrix_linear_iff_lem_588, matrix_linear_eq_of_matrix_lem_524]

private theorem matrix_linear_iff_lem_18 {n : ℕ} (t : Matrix κ ι R) (V : Matrix κ (Fin n) R) (A : M.Sub ι)
    (z : Fin n ⊕ ι → M.W) :
    z ∈ (A.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R Sum.inr) ⊓ (⊥ : M.Sub κ).tensorLiouvilleDef_10 (t * IsCoreArithmeticExistsPred526 R Sum.inr - V * IsCoreArithmeticExistsPred526 R Sum.inl)).1 ↔
      z ∘ Sum.inr ∈ A.1 ∧ arithmeticAction M.W t (z ∘ Sum.inr) = arithmeticAction M.W V (z ∘ Sum.inl) := by
  simp only [Sub.matrix_linear_eq_lem_22, Submodule.mem_inf, Sub.matrix_linear_iff_of_matrix_lem, Sub.matrix_eq_lem_10, Submodule.mem_bot, matrix_eq_lem_788,
    matrix_linear_eq_lem_7196, sub_eq_zero]
  rw [← matrix_linear_eq_lem_7196 (R := R) Sum.inr z, ← matrix_linear_eq_lem_7196 (R := R) Sum.inl z, core_arithmetic_eq_lem_6568, core_arithmetic_eq_lem_6568]
  rfl

theorem matrix_linear_le_of_matrix_lem_38 (t : Matrix κ ι R) (A : M.Sub ι) :
    submoduleDef_200 c (A.map t) ≤ (submoduleDef_200 c A).map (arithmeticAction (ConvexMeasureNs106 M →₀ R) t) ⊔ submoduleDef_200 c (⊥ : M.Sub κ) := by
  intro v core_arithmetic_eq_lem_15176
  obtain ⟨n, x, V, rfl⟩ := matrix_exists_lem_84 v
  obtain ⟨g, y, -, -, -, sumDef_264, hpre⟩ := inj_exists_lem_56 x
    (A.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R Sum.inr) ⊓ (⊥ : M.Sub κ).tensorLiouvilleDef_10 (t * IsCoreArithmeticExistsPred526 R Sum.inr - V * IsCoreArithmeticExistsPred526 R Sum.inl))
  have hg : MatrixLinearNs622 c g.sum_eq_lem_32 := MatrixLinearNs622.sum_eq_lem_32 <| hpre ▸ core_arithmetic_eq_lem_15176.mono fun ω hω => by
    rw [convex_measure_iff_lem_6, matrix_linear_eq_of_matrix_lem_382, matrix_eq_lem_1180, Sub.polynomial_rings_iff_lem_6] at hω
    obtain ⟨a, ha, core_arithmetic_prop_lem_2528⟩ := hω
    exact Sub.matrix_linear_iff_lem_948.2 ⟨Sum.elim (ω ∘ x) a, (matrix_linear_iff_lem_18 t V A _).2 ⟨ha, core_arithmetic_prop_lem_2528⟩, rfl⟩
  rw [sumDef_264] at hg
  refine Submodule.mem_sup.2 ⟨_, ⟨core_arithmetic_prop_of_inj_lem_2 R y, ?_, rfl⟩, _, ?_, add_sub_cancel _ _⟩
  · rw [SetLike.mem_coe, matrix_linear_iff_lem_588, submodule_matrix_eq_lem_6]
    exact hg.mono fun ω hω => ((matrix_linear_iff_lem_18 t V A _).1 hω).1
  · refine hg.mono fun ω hω => ?_
    simpa [convex_measure_iff_lem_6, core_arithmetic_eq_lem_15990, matrix_linear_eq_of_matrix_lem_382, matrix_eq_lem_1180, sub_eq_zero, comp_assoc] using
      ((matrix_linear_iff_lem_18 t V A _).1 (matrix_linear_mem_lem_850.1 hω)).2.symm

def matrixLinearDef_1610 (c : M.IsAbsEqPred2) : MatrixLinearNs1092 M (ConvexMeasureNs106 M →₀ R) where
  ψ := submoduleDef_200 c
  prop_fld_1406 := submodule_matrix_eq_lem_30
  matrix_eq_fld_4 := matrix_linear_eq_of_matrix_lem_1132
  matrix_fld_10 := matrix_linear_le_of_matrix_lem_38

theorem matrix_linear_iff_lem_230 {A B : M.Sub ι} : submoduleDef_200 c A ≤ submoduleDef_200 c B ↔ c.le A B := by
  obtain ⟨g, y, hn, hy, hyg, sumDef_264, hpre⟩ := inj_exists_lem_56 Fin.elim0 (A.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R Sum.inr))
  have hA : pull y A = g.sum_eq_lem_32 := by rw [sumDef_264, ← submodule_eq_lem_244, Sum.elim_comp_inr]
  have hg : MatrixLinearNs622 c g.sum_eq_lem_32 := MatrixLinearNs622.sum_eq_lem_32 <| hpre ▸ matrix_linear_eq_lem_6406.mono fun ω _ =>
    matrix_linear_mem_lem_850.2 (by convert Submodule.zero_mem _)
  refine ⟨fun h => Le.congr hy ?_, fun h v core_arithmetic_eq_lem_15176 => MatrixLinearNs622.matrix_linear_eq_lem_7968 core_arithmetic_eq_lem_15176 (matrix_linear_eq_lem_142 v h)⟩
  rw [hA]
  exact MatrixLinearNs622.matrix_linear_eq_lem_214 hn (matrix_linear_subset_lem_8 hyg B) (submodule_matrix_eq_lem_6 y B ▸ h (matrix_linear_iff_lem_588.2 (by rwa [submodule_matrix_eq_lem_6, hA])))

theorem surj_iff_lem_26 (M : CoreArithmeticNs170.{u} R) (c : M.IsAbsEqPred2) : ∃ (N : CoreArithmeticNs170.{u} R) (φ : M.Hom N),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.Sub ι), φ.app ι A ≤ φ.app ι B ↔ c.le A B :=
  ⟨(matrixLinearDef_1610 c).convexMeasureDef_26, (matrixLinearDef_1610 c).hom, fun _ _ => (matrixLinearDef_1610 c).surj_iff_lem,
    fun _ _ _ _ => (matrixLinearDef_1610 c).matrix_linear_iff_lem_1114.trans matrix_linear_iff_lem_230⟩

end PlacedTensorLiouville.MatrixLinearNs138
