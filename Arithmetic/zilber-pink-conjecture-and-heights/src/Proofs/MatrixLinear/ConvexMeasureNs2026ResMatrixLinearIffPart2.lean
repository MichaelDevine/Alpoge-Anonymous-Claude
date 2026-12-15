module
public import Proofs.MatrixLinear.ConvexMeasureNs2026MatrixLinearEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart58
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart54

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs2026
open CoreArithmeticNs3666
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

section Res
variable (A B : M.Sub Unit) (h : B ≤ A)

theorem matrix_linear_iff_lem_494 (S : M.Sub Unit) (x : Unit × Unit → M.W) :
    x ∈ CoreArithmeticNs170.submoduleSubmoduleDef_12 A B (tensor_liouville_le_lem_2 A B h Unit S).1 ↔ (fun i => x (i, ())) ∈ (S ⊓ A ⊔ B).1 :=
  ((abs_le_lem_580 A B h).choose_spec Unit S x).trans (by rw [matrix_linear_eq_lem_11104, matrix_linear_eq_lem_11104])
theorem matrix_linear_eq_lem_9606 (S : M.Sub Unit) : tensor_liouville_le_lem_2 A B h Unit (S ⊓ A) = tensor_liouville_le_lem_2 A B h Unit S :=
  CoreArithmeticNs3872.inj_eq_lem_8 (CoreArithmeticNs170.Sub.ext fun x => ((matrix_linear_iff_lem_494 A B h _ x).trans
    (by rw [inf_assoc, inf_idem])).trans (matrix_linear_iff_lem_494 A B h S x).symm)
theorem matrix_linear_eq_lem_8276 : tensor_liouville_le_lem_2 A B h Unit ⊤ = ⊤ := by rw [artin_galois_eq_lem_202]; exact ConvexMeasureNs826.convex_measure_eq_lem_5424 h Unit
theorem matrix_linear_eq_lem_10670 : tensor_liouville_le_lem_2 A B h Unit ⊥ = ⊥ := by rw [artin_galois_eq_lem_202]; exact ConvexMeasureNs826.convex_measure_eq_lem_3434 h Unit
theorem matrix_linear_eq_lem_5430 (x : M.F) (a : ℝ) : (poly_coeff_mem_lem_8 A B h x).step a = tensor_liouville_le_lem_2 A B h Unit (x.step a) := ConvexMeasureRingNs.convex_measure_eq_lem_1106 _ a
theorem matrix_linear_iff_lem_574 {x : M.F} {R : ℝ} (hx : x.ConvexMeasureNs78 R) : (poly_coeff_mem_lem_8 A B h x).ConvexMeasureNs78 R :=
  ⟨fun a ha => by rw [matrix_linear_eq_lem_5430, hx.low a ha, matrix_linear_eq_lem_8276],
    fun a ha => by rw [matrix_linear_eq_lem_5430, hx.high a ha, matrix_linear_eq_lem_10670]⟩
end Res

section Chain
variable (C : M.ConvexMeasureClassesNs)

theorem matrix_linear_iff_lem_306 (S : M.Sub Unit) (x : Unit × Unit × Fin C.n → M.W) :
    x ∈ CoreArithmeticNs170.submoduleSubmoduleDef_12 _ _ (C.convexMeasureDef_832 Unit S).1 ↔
      ∀ j, (fun i => x (i, (), j)) ∈ (S ⊓ C.c j.castSucc ⊔ C.c j.succ).1 :=
  ((C.convex_measure_iff_lem_188 Unit).choose_spec.2.2 S x).trans (by simp only [CoreArithmeticNs170.Sub.matrix_mem_lem_262])
def mvpoly_poly_ne_lem (K : Type) [Field K] {n : ℕ} (j : Fin n) : Matrix (Unit × Fin n) Unit K :=
  fun q _ => if q.2 = j then 1 else 0
theorem matrix_linear_eq_lem_13514 {n : ℕ} (j : Fin n) (y : Unit → M.W) (q : Unit × Fin n) :
    arithmeticAction M.W (mvpoly_poly_ne_lem K j) y q = if q.2 = j then y () else 0 := by
  by_cases hq : q.2 = j <;> simp [matrix_sum_iff_lem_12, mvpoly_poly_ne_lem, hq]
theorem matrix_linear_iff_lem_1056 : ∃ ρ : ∀ j : Fin C.n, TensorLiouvilleNs10 (cont_measurable_norm_eq_lem (C.c j.castSucc) ⊥ bot_le) C.matrixLinearDef_1292, ∀ S H,
    C.convexMeasureDef_832 Unit S ≤ H ↔ ∀ j, (ρ j).app Unit (tensor_liouville_le_lem_2 (C.c j.castSucc) ⊥ bot_le Unit S) ≤ H := by
  have hA : ∀ j : Fin C.n, (C.c j.castSucc).map (mvpoly_poly_ne_lem K j) ≤ CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j => C.c j.castSucc := by
    rintro j _ ⟨y, hy, rfl⟩; refine CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.2 fun j' => ?_
    by_cases hj : j' = j
    · subst hj; simpa [matrix_linear_eq_lem_13514] using hy
    · simp only [matrix_linear_eq_lem_13514, hj, ↓reduceIte]; exact Submodule.zero_mem _
  have hB : ∀ j : Fin C.n, (⊥ : M.Sub Unit).map (mvpoly_poly_ne_lem K j) ≤ CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j => C.c j.succ := by
    rintro j _ ⟨y, hy, rfl⟩; obtain rfl : y = 0 := (Submodule.mem_bot K).1 hy
    rw [map_zero]; exact Submodule.zero_mem _
  choose ρ hρ using fun j => matrix_linear_iff_of_matrix_lem_14 bot_le C.convex_measure_eq_lem_2038 (mvpoly_poly_ne_lem K j) (hA j) (hB j)
  refine ⟨ρ, fun S H => ⟨fun h_eq_hyp_1224 j => le_trans (matrix_linear_iff_of_submodule_lem_14.1 fun x hx => ?_) h_eq_hyp_1224, fun hH => ?_⟩⟩
  · obtain ⟨y, hy, hxy⟩ := (hρ j _ x).1 hx
    have hy' := sup_bot_eq (S ⊓ _) ▸ (matrix_linear_iff_lem_494 _ _ _ S y).1 hy
    refine (matrix_linear_iff_lem_306 C S x).2 fun j' => ?_
    have hd := CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.1 hxy j'
    by_cases hj : j' = j
    · subst hj
      have e : (fun i => x (i, (), j')) = (fun i => y (i, ())) + fun i =>
          ((fun k => x ((), k)) - arithmeticAction M.W (mvpoly_poly_ne_lem K j') fun k => y ((), k)) (i, j') := by
        funext i; simp [matrix_linear_eq_lem_13514]
      exact e ▸ Submodule.add_mem_sup hy' hd
    · exact Submodule.mem_sup_right (by simpa [matrix_linear_eq_lem_13514, hj] using hd)
  · refine matrix_linear_iff_of_submodule_lem_14.1 fun x hx => ?_
    choose a ha b hb e using fun j => Submodule.mem_sup.1 ((matrix_linear_iff_lem_306 C S x).1 hx j)
    have abs_exists_lem_108 : ∀ j, (fun q : Unit × Unit × Fin C.n => if q.2.2 = j then x q else 0) ∈
        CoreArithmeticNs170.submoduleSubmoduleDef_12 _ _ H.1 := by
      intro j; refine matrix_linear_iff_of_submodule_lem_14.2 (hH j) ((hρ j _ _).2 ⟨fun p => a j p.1,
        (matrix_linear_iff_lem_494 _ _ _ S _).2 (Submodule.mem_sup_left (ha j)), CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.2 fun j' => ?_⟩)
      by_cases hj : j' = j
      · subst hj
        convert hb j' using 1
        funext i; simp only [matrix_linear_eq_lem_13514, Pi.sub_apply, ↓reduceIte]
        rw [← congrFun (e j') i, Pi.add_apply]; abel
      · simp only [matrix_linear_eq_lem_13514, hj, ↓reduceIte, Pi.sub_apply, sub_zero]; exact Submodule.zero_mem _
    have hsum : x = ∑ j, fun q : Unit × Unit × Fin C.n => if q.2.2 = j then x q else 0 := by
      funext q; simp [Finset.sum_apply]
    exact hsum ▸ Submodule.sum_mem _ fun j _ => abs_exists_lem_108 j
end Chain

end PlacedTensorLiouville.ConvexMeasureNs2026
