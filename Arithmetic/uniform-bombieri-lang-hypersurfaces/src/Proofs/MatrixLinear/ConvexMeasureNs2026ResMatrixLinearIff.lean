module

public import Proofs.MatrixLinear.ConvexMeasureNs2026MatrixLinearEq
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart27
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart23

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs2026
open CoreArithmeticNs3666
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

section Res
variable (A B : M.Sub Unit) (h : B ≤ A)

theorem matrix_linear_iff_lem_494 (S : M.Sub Unit) (x : Unit × Unit → M.W) :
    x ∈ CoreArithmeticNs170.submoduleSubmoduleDef_12 A B (tensor_liouville_le_lem_2 A B h Unit S).1 ↔ (fun i => x (i, ())) ∈ (S ⊓ A ⊔ B).1 := by
  have := (abs_le_lem_580 A B h).choose_spec Unit S x
  rwa [matrix_linear_eq_lem_11104, matrix_linear_eq_lem_11104] at this
theorem matrix_linear_eq_lem_9606 (S : M.Sub Unit) : tensor_liouville_le_lem_2 A B h Unit (S ⊓ A) = tensor_liouville_le_lem_2 A B h Unit S := by
  refine le_antisymm ((tensor_liouville_le_lem_2 A B h Unit).mono inf_le_left) (matrix_linear_iff_of_submodule_lem_14.1 fun x hx => ?_)
  rwa [matrix_linear_iff_lem_494, inf_assoc, inf_idem, ← matrix_linear_iff_lem_494 A B h]
theorem matrix_linear_eq_lem_8276 : tensor_liouville_le_lem_2 A B h Unit ⊤ = ⊤ := by
  obtain ⟨S, hS⟩ := surj_eq_lem_28 A B h Unit ⊤
  exact top_unique (hS ▸ (tensor_liouville_le_lem_2 A B h Unit).mono le_top)
theorem matrix_linear_eq_lem_10670 : tensor_liouville_le_lem_2 A B h Unit ⊥ = ⊥ :=
  CoreArithmeticExtendNs4.convex_measure_le_lem_4276 (by rw [ConvexMeasureNs826.convex_measure_eq_lem_1920, tensor_liouville_eq_lem_782, bot_inf_eq, bot_inf_eq, sub_self])
theorem matrix_linear_eq_lem_5430 (x : M.F) (a : ℝ) : (poly_coeff_mem_lem_8 A B h x).step a = tensor_liouville_le_lem_2 A B h Unit (x.step a) := rfl
theorem matrix_linear_iff_lem_574 {x : M.F} {R : ℝ} (hx : x.ConvexMeasureNs78 R) : (poly_coeff_mem_lem_8 A B h x).ConvexMeasureNs78 R :=
  ⟨fun a ha => by rw [matrix_linear_eq_lem_5430, hx.low a ha, matrix_linear_eq_lem_8276], fun a ha => by rw [matrix_linear_eq_lem_5430, hx.high a ha, matrix_linear_eq_lem_10670]⟩

end Res

section Chain
variable (C : M.ConvexMeasureClassesNs)

theorem matrix_linear_iff_lem_306 (S : M.Sub Unit) (x : Unit × Unit × Fin C.n → M.W) :
    x ∈ CoreArithmeticNs170.submoduleSubmoduleDef_12 _ _ (C.convexMeasureDef_832 Unit S).1 ↔
      ∀ j, (fun i => x (i, (), j)) ∈ (S ⊓ C.c j.castSucc ⊔ C.c j.succ).1 := by
  refine ((C.convex_measure_iff_lem_188 Unit).choose_spec.2.2 S x).trans ?_
  simp only [CoreArithmeticNs170.Sub.matrix_mem_lem_262]

def mvpoly_poly_ne_lem (K : Type) [Field K] {n : ℕ} (j : Fin n) : Matrix (Unit × Fin n) Unit K :=
  fun q _ => if q.2 = j then 1 else 0
theorem matrix_linear_eq_lem_13514 {n : ℕ} (j : Fin n) (y : Unit → M.W) (q : Unit × Fin n) :
    arithmeticAction M.W (mvpoly_poly_ne_lem K j) y q = if q.2 = j then y () else 0 := by
  simp [matrix_sum_iff_lem_12, mvpoly_poly_ne_lem, ite_smul]

theorem matrix_linear_iff_lem_1056 : ∃ ρ : ∀ j : Fin C.n, TensorLiouvilleNs10 (cont_measurable_norm_eq_lem (C.c j.castSucc) ⊥ bot_le) C.matrixLinearDef_1292, ∀ S H,
    C.convexMeasureDef_832 Unit S ≤ H ↔ ∀ j, (ρ j).app Unit (tensor_liouville_le_lem_2 (C.c j.castSucc) ⊥ bot_le Unit S) ≤ H := by
  have hA : ∀ j : Fin C.n, (C.c j.castSucc).map (mvpoly_poly_ne_lem K j) ≤ CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j : Fin C.n => C.c j.castSucc := by
    rintro j _ ⟨y, hy, rfl⟩
    refine CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.2 fun k => ?_
    simp only [matrix_linear_eq_lem_13514]
    split_ifs with hk
    exacts [hk ▸ hy, Submodule.zero_mem _]
  choose ρ hρ using fun j => matrix_linear_iff_of_matrix_lem_14 bot_le C.convex_measure_eq_lem_2038 (mvpoly_poly_ne_lem K j) (hA j) (by simp)
  refine ⟨ρ, fun S H => ⟨fun h j => le_trans (matrix_linear_iff_of_submodule_lem_14.1 fun x hx => ?_) h,
    fun h => matrix_linear_iff_of_submodule_lem_14.1 fun x hx => ?_⟩⟩
  · obtain ⟨y, hy, hx⟩ := (hρ j _ x).1 hx
    rw [matrix_linear_iff_lem_494, sup_bot_eq] at hy
    refine (matrix_linear_iff_lem_306 C S x).2 fun k => Submodule.mem_sup.2
      ⟨fun _ => arithmeticAction M.W (mvpoly_poly_ne_lem K j) (fun u => y ((), u)) ((), k), ?_, _, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.1 hx k, ?_⟩
    · simp only [matrix_linear_eq_lem_13514]
      split_ifs with hk
      exacts [hk ▸ hy, Submodule.zero_mem _]
    · funext i
      simp
  · choose a ha b hb e using fun j => Submodule.mem_sup.1 ((matrix_linear_iff_lem_306 C S x).1 hx j)
    have sum : x = ∑ j, fun q => arithmeticAction M.W (mvpoly_poly_ne_lem K j) (a j + b j) q.2 := by
      funext q
      simp [matrix_linear_eq_lem_13514, e]
    rw [sum]
    refine Submodule.sum_mem _ fun j _ => matrix_linear_iff_of_submodule_lem_14.2 (h j) ((hρ j _ _).2
      ⟨fun q => a j q.1, (matrix_linear_iff_lem_494 _ ⊥ bot_le S _).2 (Submodule.mem_sup_left (ha j)), ?_⟩)
    refine CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.2 fun k => ?_
    simp only [Pi.sub_apply, matrix_linear_eq_lem_13514]
    split_ifs with hk
    · simpa [hk] using hb j
    · rw [sub_self]
      exact Submodule.zero_mem _
end Chain

end PlacedTensorLiouville.ConvexMeasureNs2026
