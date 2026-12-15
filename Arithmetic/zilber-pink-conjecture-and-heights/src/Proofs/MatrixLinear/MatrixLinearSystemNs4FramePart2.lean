module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart34
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrix76

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.MatrixLinearSystemNs4
open ConvexMeasureNs826 CoreArithmeticNs170 Matrix
variable {K : Type} [Field K] {ι : Type} [Fintype ι]

structure IsFrame (b : Submodule K (ι → K)) {r : ℕ} (t : Matrix ι (Fin r) K)
    (s : Matrix (Fin r) ι K) : Prop where
  left_inv : s * t = 1
  matrix_linear_mem_of_submodule_matrix_lem_24 : ∀ j, (fun i => t i j) ∈ b
  fix : ∀ v ∈ b, t *ᵥ s *ᵥ v = v

theorem finrank_matrix_exists_of_submodule_lem (b : Submodule K (ι → K)) :
    ∃ (t : Matrix ι (Fin (Module.finrank K b)) K)
      (s : Matrix (Fin (Module.finrank K b)) ι K), IsFrame b t s := by
  classical
  let T := b.subtype ∘ₗ (Module.finBasis K b).equivFun.symm.toLinearMap
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (b.injective_subtype.comp (LinearEquiv.injective _)))
  refine ⟨T.toMatrix', S.toMatrix', ⟨?_, fun j => ?_, fun v core_arithmetic_eq_lem_15176 => ?_⟩⟩
  · rw [← LinearMap.toMatrix'_comp, hS, LinearMap.toMatrix'_id]
  · simp only [LinearMap.toMatrix'_apply]
    exact ((Module.finBasis K b).equivFun.symm _).2
  · obtain ⟨c, rfl⟩ : ∃ c, T c = v :=
      ⟨(Module.finBasis K b).equivFun ⟨v, core_arithmetic_eq_lem_15176⟩, by simp [T]⟩
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, ← LinearMap.comp_apply S, hS]
    rfl

section ConvexMeasureNs1594
variable {W : Type} [AddCommGroup W] [Module K W] {κ : Type}

theorem matrix_sum_eq_lem_116 (t : Matrix κ ι K) (v : ι → K) (w : W) :
    arithmeticAction W t (fun i => v i • w) = fun k => (t *ᵥ v) k • w := by
  funext k; simp [matrix_sum_iff_lem_12, mulVec, dotProduct, Finset.sum_smul, mul_smul]

theorem matrix_linear_eq_of_matrix_lem_118 (l : Module.Dual K W) (t : Matrix κ ι K) (x : ι → W) :
    (fun k => l (arithmeticAction W t x k)) = t *ᵥ fun i => l (x i) := by
  funext k; simp [matrix_sum_iff_lem_12, mulVec, dotProduct]
end ConvexMeasureNs1594

variable {M : ConvexMeasureNs826.{0} K} {b : Submodule K (ι → K)} {r : ℕ} {t : Matrix ι (Fin r) K}
  {s : Matrix (Fin r) ι K}

abbrev IsSubmoduleAbsSubmoduleExistsPred (b : Submodule K (ι → K)) (U : M.Sub Unit) : Submodule K (ι → M.toCoreArithmeticNs170.W) :=
  Submodule.span K
    {x | ∃ v ∈ b, ∃ w : M.toCoreArithmeticNs170.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w}

theorem IsFrame.submodule_eq_lem_150 (h : IsFrame b t s) (U : M.Sub Unit) :
    ((U.pow (Fin r)).map t).1 = IsSubmoduleAbsSubmoduleExistsPred b U := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨y, hy, rfl⟩
    rw [show arithmeticAction _ t y = ∑ j, fun i => t i j • y j by funext; simp [matrix_sum_iff_lem_12]]
    exact sum_mem fun j _ =>
      Submodule.subset_span ⟨_, h.matrix_linear_mem_of_submodule_matrix_lem_24 j, y j, Sub.submodule_iff_lem_6.1 hy j, rfl⟩
  · rintro _ ⟨v, core_arithmetic_eq_lem_15176, w, hw, rfl⟩
    exact ⟨fun j => (s *ᵥ v) j • w, Sub.submodule_iff_lem_6.2 fun j => U.1.smul_mem _ hw,
      by rw [matrix_sum_eq_lem_116, h.fix v core_arithmetic_eq_lem_15176]⟩

theorem IsFrame.matrix_linear_eq_lem_6102 (h : IsFrame b t s) (U : M.Sub Unit) :
    matrixLinearDef_900 ((U.pow (Fin r)).map t : M.Sub ι) = r * matrixLinearDef_900 U := by
  have hk : CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t (⊥ : M.Sub ι) = ⊥ := bot_unique fun x hx => by
    rw [Sub.matrix_eq_lem_10, Submodule.mem_bot, ← core_arithmetic_eq_lem_248 (R := K) x, ← h.left_inv, core_arithmetic_eq_lem_24950,
      (Submodule.mem_bot K).1 hx, map_zero]
  have e := convex_measure_eq_of_matrix_lem_64 t (U.pow (Fin r))
  rw [hk, inf_bot_eq, convex_measure_eq_zero_lem_754, add_zero, card_eq_lem_550, Fintype.card_fin] at e
  exact e.symm

theorem matrix_linear_mem_lem_2388 {U : M.Sub Unit} {x : ι → M.toCoreArithmeticNs170.W} :
    x ∈ IsSubmoduleAbsSubmoduleExistsPred b U ↔
      x ∈ (U.pow ι).1 ∧ ∀ l : Module.Dual K M.toCoreArithmeticNs170.W, (fun i => l (x i)) ∈ b := by
  obtain ⟨t, s, h⟩ := finrank_matrix_exists_of_submodule_lem b
  rw [← h.submodule_eq_lem_150 U]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨Sub.sum_le_of_matrix_lem_28 t U ⟨y, hy, rfl⟩, fun l => ?_⟩
    rw [matrix_linear_eq_of_matrix_lem_118, show t *ᵥ _ = ∑ j, (l (y j)) • fun i => t i j by
      funext; simp [mulVec, dotProduct, mul_comm]]
    exact b.sum_mem fun j _ => b.smul_mem _ (h.matrix_linear_mem_of_submodule_matrix_lem_24 j)
  · rintro ⟨hx, hl⟩
    refine ⟨arithmeticAction _ s x, Sub.sum_le_of_matrix_lem_28 s U ⟨x, hx, rfl⟩, funext fun i => ?_⟩
    refine Module.eval_apply_injective K (LinearMap.ext fun l => ?_)
    have e := congrFun (matrix_linear_eq_of_matrix_lem_118 l t (arithmeticAction _ s x)) i
    simp only [Module.Dual.eval_apply] at e ⊢
    rw [e, matrix_linear_eq_of_matrix_lem_118, h.fix _ (hl l)]

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.MatrixLinearSystemNs4
