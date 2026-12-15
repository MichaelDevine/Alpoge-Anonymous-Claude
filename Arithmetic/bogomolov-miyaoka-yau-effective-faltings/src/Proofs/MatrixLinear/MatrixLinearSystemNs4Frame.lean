module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart34
import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrix76

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.MatrixLinearSystemNs4
open ConvexMeasureNs826 CoreArithmeticNs170 Matrix

variable {K : Type} [Field K] {ι : Type} [Fintype ι]

structure IsFrame (b : Submodule K (ι → K)) {r : ℕ} (t : Matrix ι (Fin r) K) (s : Matrix (Fin r) ι K) : Prop where
  left_inv : s * t = 1
  matrix_linear_mem_of_submodule_matrix_lem_24 : ∀ j, (fun i => t i j) ∈ b
  fix : ∀ v ∈ b, t *ᵥ s *ᵥ v = v

theorem finrank_matrix_exists_of_submodule_lem (b : Submodule K (ι → K)) :
    ∃ (t : Matrix ι (Fin (Module.finrank K b)) K) (s : Matrix (Fin (Module.finrank K b)) ι K), IsFrame b t s := by
  classical
  let e := (Module.finBasis K b).equivFun.symm
  let T : (Fin (Module.finrank K b) → K) →ₗ[K] (ι → K) := b.subtype ∘ₗ e.toLinearMap
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (b.subtype_injective.comp e.injective))
  refine ⟨LinearMap.toMatrix' T, LinearMap.toMatrix' S, ?_, fun j => ?_, fun v core_arithmetic_eq_lem_15176 => ?_⟩
  · rw [← LinearMap.toMatrix'_comp, hS, LinearMap.toMatrix'_id]
  · exact (e (Pi.single j 1)).2
  · obtain ⟨c, rfl⟩ : ∃ c, T c = v := ⟨e.symm ⟨v, core_arithmetic_eq_lem_15176⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, ← LinearMap.comp_apply S, hS, LinearMap.id_apply]

section ConvexMeasureNs1594
variable {W : Type} [AddCommGroup W] [Module K W] {κ : Type}

theorem matrix_sum_eq_lem_116 (t : Matrix κ ι K) (v : ι → K) (w : W) : arithmeticAction W t (fun i => v i • w) = fun k => (t *ᵥ v) k • w := by
  funext k
  simp [matrix_sum_iff_lem_12, mulVec, dotProduct, Finset.sum_smul, mul_smul]

theorem matrix_sum_eq_lem_112 (t : Matrix κ ι K) (y : ι → W) : arithmeticAction W t y = ∑ j, fun k => t k j • y j := by
  funext k
  simp [matrix_sum_iff_lem_12]

theorem matrix_linear_eq_of_matrix_lem_118 (l : Module.Dual K W) (t : Matrix κ ι K) (x : ι → W) :
    (fun k => l (arithmeticAction W t x k)) = t *ᵥ fun i => l (x i) := by
  funext k
  simp [matrix_sum_iff_lem_12, mulVec, dotProduct]
end ConvexMeasureNs1594

variable {M : ConvexMeasureNs826.{0} K} {b : Submodule K (ι → K)} {r : ℕ} {t : Matrix ι (Fin r) K} {s : Matrix (Fin r) ι K}

abbrev IsSubmoduleAbsSubmoduleExistsPred (b : Submodule K (ι → K)) (U : M.Sub Unit) : Submodule K (ι → M.toCoreArithmeticNs170.W) :=
  Submodule.span K {x | ∃ v ∈ b, ∃ w : M.toCoreArithmeticNs170.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w}

theorem matrix_linear_mem_lem_2594 {κ : Type} [Fintype κ] {U : M.Sub Unit} (v : κ → K) {w : M.toCoreArithmeticNs170.W}
    (hw : (fun _ : Unit => w) ∈ U.1) : (fun i => v i • w) ∈ (U.pow κ).1 :=
  Sub.submodule_iff_lem_6.2 fun i => U.1.smul_mem (v i) hw

theorem IsFrame.submodule_eq_lem_150 (h : IsFrame b t s) (U : M.Sub Unit) : ((U.pow (Fin r)).map t).1 = IsSubmoduleAbsSubmoduleExistsPred b U := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨y, hy, rfl⟩
    rw [matrix_sum_eq_lem_112]
    exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨_, h.matrix_linear_mem_of_submodule_matrix_lem_24 j, y j, Sub.submodule_iff_lem_6.1 hy j, rfl⟩
  · rintro _ ⟨v, core_arithmetic_eq_lem_15176, w, hw, rfl⟩
    exact ⟨_, matrix_linear_mem_lem_2594 (s *ᵥ v) hw, by rw [matrix_sum_eq_lem_116, h.fix v core_arithmetic_eq_lem_15176]⟩

theorem IsFrame.matrix_linear_eq_lem_6102 (h : IsFrame b t s) (U : M.Sub Unit) : matrixLinearDef_900 ((U.pow (Fin r)).map t : M.Sub ι) = r * matrixLinearDef_900 U := by
  have ker : (Sub.tensorLiouvilleDef_10 t ⊥ : M.Sub (Fin r)) = ⊥ := bot_unique fun y hy => by
    have e : arithmeticAction M.toCoreArithmeticNs170.W t y = 0 := hy
    have := congrArg (arithmeticAction M.toCoreArithmeticNs170.W s) e
    rwa [core_arithmetic_eq_lem_6568, h.left_inv, core_arithmetic_eq_lem_248, map_zero] at this
  have := convex_measure_eq_of_matrix_lem_64 t (U.pow (Fin r))
  rw [ker, inf_bot_eq, convex_measure_eq_zero_lem_754, add_zero, card_eq_lem_550, Fintype.card_fin] at this
  exact this.symm

theorem matrix_linear_mem_lem_2388 {U : M.Sub Unit} {x : ι → M.toCoreArithmeticNs170.W} :
    x ∈ IsSubmoduleAbsSubmoduleExistsPred b U ↔ x ∈ (U.pow ι).1 ∧ ∀ l : Module.Dual K M.toCoreArithmeticNs170.W, (fun i => l (x i)) ∈ b := by
  obtain ⟨t, s, h⟩ := finrank_matrix_exists_of_submodule_lem b
  rw [← h.submodule_eq_lem_150]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨Sub.sum_le_of_matrix_lem_28 t U ⟨y, hy, rfl⟩, fun l => ?_⟩
    have e : (t *ᵥ fun j => l (y j)) = ∑ j, l (y j) • fun i => t i j := by
      funext i
      simp [mulVec, dotProduct, mul_comm]
    rw [matrix_linear_eq_of_matrix_lem_118, e]
    exact b.sum_mem fun j _ => b.smul_mem _ (h.matrix_linear_mem_of_submodule_matrix_lem_24 j)
  · rintro ⟨hx, hl⟩
    refine ⟨arithmeticAction _ s x, Sub.sum_le_of_matrix_lem_28 s U ⟨x, hx, rfl⟩, funext fun i => ?_⟩
    refine Module.eval_apply_injective K (LinearMap.ext fun l => ?_)
    have e := matrix_linear_eq_of_matrix_lem_118 l t (arithmeticAction _ s x)
    rw [matrix_linear_eq_of_matrix_lem_118 l s, h.fix _ (hl l)] at e
    exact congrFun e i

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.MatrixLinearSystemNs4
