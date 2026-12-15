module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure624
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart5
import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart2

@[expose] public section

open scoped BigOperators Kronecker
noncomputable section
namespace PlacedTensorLiouville
namespace ConvexMeasureNs2026
namespace CoreArithmeticNs2876
open CoreArithmeticNs170.Sub ConvexMeasureNs826
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}
variable {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

theorem matrix_linear_iff_lem_1110 {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.convexMeasureDef_624 T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr matrix_linear_iff_lem_6 (matrix_linear_iff_of_matrix_lem.trans (matrix_linear_iff_lem_6.trans (forall_congr' fun i => Iff.of_eq ?_)))
  congr 1
  funext k
  exact congrFun (matrix_linear_eq_of_matrix_lem_370 Prod.swap _ (by simp) (fun p q h => ite_eq_right fun e => h (by rw [e]; rfl)) x) (k, i)

theorem core_arithmetic_le_lem_6574 {S S' : M.Sub ι} {T T' : M.Sub κ} (h : S ≤ S') (h' : T ≤ T') : S.convexMeasureDef_624 T ≤ S'.convexMeasureDef_624 T' :=
  fun _ hx => matrix_linear_iff_lem_1110.2 ⟨fun k => h ((matrix_linear_iff_lem_1110.1 hx).1 k), fun i => h' ((matrix_linear_iff_lem_1110.1 hx).2 i)⟩

theorem core_arithmetic_eq_lem_24562 (S S' : M.Sub ι) (T : M.Sub κ) : (S ⊓ S').convexMeasureDef_624 T = S.convexMeasureDef_624 T ⊓ S'.convexMeasureDef_624 T := submodule_iff_lem_212 fun x => by
  simp only [matrix_linear_iff_lem_1110, matrix_linear_iff_lem_16, forall_and]
  tauto

theorem matrix_abs_lt_lem_22 (T : M.Sub κ) : (⊥ : M.Sub ι).convexMeasureDef_624 T = ⊥ := bot_unique fun _ hx =>
  submodule_iff_lem_2.2 (funext fun p => congrFun (submodule_iff_lem_2.1 ((matrix_linear_iff_lem_1110.1 hx).1 p.2)) p.1)

theorem core_arithmetic_iff_lem_388 (S : M.Sub ι) (T : M.Sub κ) : T.convexMeasureDef_624 S = (S.convexMeasureDef_624 T).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 K (Equiv.prodComm ι κ)) :=
  submodule_iff_lem_212 fun x => by
    rw [matrix_linear_iff_lem_450, matrix_linear_iff_lem_1110, matrix_linear_iff_lem_1110]
    exact and_comm

theorem core_arithmetic_iff_lem_238 {S : M.Sub ι} {T : M.Sub κ} {B : M.Sub (ι × κ)} :
    T.convexMeasureDef_624 S ≤ B.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 K (Equiv.prodComm ι κ)) ↔ S.convexMeasureDef_624 T ≤ B := by
  refine ⟨fun h x hx => ?_, fun h => (core_arithmetic_iff_lem_388 S T).trans_le (matrix_le_lem_8 _ h)⟩
  exact matrix_linear_iff_lem_450 (x := fun p => x p.swap).1 (h (matrix_linear_iff_lem_1110.2 (matrix_linear_iff_lem_1110.1 hx).symm))

omit [Fintype ι'] [Fintype κ'] in
theorem sum_eq_of_matrix_lem_26 (t : Matrix ι' ι K) (t' : Matrix κ' κ K) (x : ι × κ → M.W) (k' : κ') :
    (fun i' => arithmeticAction M.W (t ⊗ₖ t') x (i', k')) = arithmeticAction M.W t (∑ k, t' k' k • fun i => x (i, k)) := by
  funext i'
  simp [matrix_sum_iff_lem_12, Fintype.sum_prod_type, Finset.smul_sum, mul_smul]

omit [Fintype ι'] [Fintype κ'] in
theorem sum_eq_of_matrix_lem_146 (t : Matrix ι' ι K) (t' : Matrix κ' κ K) (x : ι × κ → M.W) (i' : ι') :
    (fun k' => arithmeticAction M.W (t ⊗ₖ t') x (i', k')) = arithmeticAction M.W t' (∑ i, t i' i • fun k => x (i, k)) := by
  funext k'
  simp [matrix_sum_iff_lem_12, Fintype.sum_prod_type_right, Finset.smul_sum, smul_smul, mul_comm]

theorem matrix_linear_le_of_matrix_lem (S : M.Sub ι) (T : M.Sub κ) (t : Matrix ι' ι K) (t' : Matrix κ' κ K) :
    (S.convexMeasureDef_624 T).map (t ⊗ₖ t') ≤ (S.map t).convexMeasureDef_624 (T.map t') := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨col, row⟩ := matrix_linear_iff_lem_1110.1 hx
  refine matrix_linear_iff_lem_1110.2 ⟨fun k' => ?_, fun i' => ?_⟩
  · exact ⟨_, S.1.sum_mem fun k _ => S.1.smul_mem _ (col k), (sum_eq_of_matrix_lem_26 t t' x k').symm⟩
  · exact ⟨_, T.1.sum_mem fun i _ => T.1.smul_mem _ (row i), (sum_eq_of_matrix_lem_146 t t' x i').symm⟩

theorem core_arithmetic_le_of_matrix_lem_74 (S : M.Sub ι') (T : M.Sub κ') (t : Matrix ι' ι K) (t' : Matrix κ' κ K) :
    (S.tensorLiouvilleDef_10 t).convexMeasureDef_624 (T.tensorLiouvilleDef_10 t') ≤ (S.convexMeasureDef_624 T).tensorLiouvilleDef_10 (t ⊗ₖ t') :=
  matrix_iff_lem_18.1 ((matrix_linear_le_of_matrix_lem _ _ t t').trans (core_arithmetic_le_lem_6574 (matrix_iff_lem_18.2 le_rfl) (matrix_iff_lem_18.2 le_rfl)))

theorem matrix_linear_eq_of_matrix_lem_328 [DecidableEq κ] (S : M.Sub ι) (T : M.Sub κ) (t : Matrix ι' ι K) :
    S.convexMeasureDef_624 T ⊓ tensorLiouvilleDef_10 (t ⊗ₖ (1 : Matrix κ κ K)) ⊥ = (S ⊓ tensorLiouvilleDef_10 t ⊥).convexMeasureDef_624 T := by
  have col : ∀ (x : ι × κ → M.W) k, (fun i' => arithmeticAction M.W (t ⊗ₖ (1 : Matrix κ κ K)) x (i', k)) =
      arithmeticAction M.W t fun i => x (i, k) := fun x k => by
    simp [sum_eq_of_matrix_lem_26, Matrix.one_apply]
  refine submodule_iff_lem_212 fun x => ?_
  simp only [matrix_linear_iff_lem_16, matrix_linear_iff_lem_1110, matrix_linear_iff_of_matrix_lem, submodule_iff_lem_2, forall_and, ← col, funext_iff, Prod.forall, Pi.zero_apply]
  tauto

def CoreArithmeticNs3854 (𝒰 𝒰' : Set (M.Sub Unit)) : Prop :=
  ∀ ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι S → CoreArithmeticNs170.ConvexMeasureNs104 𝒰' κ T →
    matrixLinearDef_900 (M := M) (S.convexMeasureDef_624 T) = matrixLinearDef_900 S * matrixLinearDef_900 T

namespace CoreArithmeticNs3854
variable {𝒰 𝒰' : Set (M.Sub Unit)} (h : CoreArithmeticNs3854 𝒰 𝒰')
include h

theorem symm : CoreArithmeticNs3854 𝒰' 𝒰 := fun _ _ _ _ T S hT hS => by
  rw [core_arithmetic_iff_lem_388, core_arithmetic_eq_lem_11262, h S T hS hT, mul_comm]

theorem matrix_eq_lem_50 [DecidableEq κ] {S : M.Sub ι} {T : M.Sub κ} (hS : CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι S) (hT : CoreArithmeticNs170.ConvexMeasureNs104 𝒰' κ T)
    (t : Matrix ι' ι K) : (S.convexMeasureDef_624 T).map (t ⊗ₖ (1 : Matrix κ κ K)) = (S.map t).convexMeasureDef_624 T := by
  refine core_arithmetic_le_lem_3452 ((matrix_linear_le_of_matrix_lem S T t 1).trans_eq (by rw [CoreArithmeticNs170.Sub.matrix_eq_lem])) (le_of_eq ?_)
  have matrix_linear_mem_lem_64 := convex_measure_eq_of_matrix_lem_64 (t ⊗ₖ (1 : Matrix κ κ K)) (S.convexMeasureDef_624 T)
  rw [matrix_linear_eq_of_matrix_lem_328, h _ _ hS hT, h _ _ (hS.inf ((CoreArithmeticNs170.ConvexMeasureNs104.bot _).comap t)) hT, convex_measure_eq_of_matrix_lem_64 t S] at matrix_linear_mem_lem_64
  rw [h _ _ (hS.map t) hT]
  linarith

theorem matrix_eq_lem_44 [DecidableEq ι] {S : M.Sub ι} {T : M.Sub κ} (hS : CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι S) (hT : CoreArithmeticNs170.ConvexMeasureNs104 𝒰' κ T)
    (t : Matrix κ' κ K) : (S.convexMeasureDef_624 T).map ((1 : Matrix ι ι K) ⊗ₖ t) = S.convexMeasureDef_624 (T.map t) := by
  refine le_antisymm ((matrix_linear_le_of_matrix_lem S T 1 t).trans_eq (by rw [CoreArithmeticNs170.Sub.matrix_eq_lem])) fun y hy => ?_
  obtain ⟨x, hx, e⟩ := (h.symm.matrix_eq_lem_50 hT hS t).ge
    (matrix_linear_iff_lem_1110 (x := fun p => y p.swap).2 (matrix_linear_iff_lem_1110.1 hy).symm)
  refine ⟨fun p => x p.swap, matrix_linear_iff_lem_1110.2 (matrix_linear_iff_lem_1110.1 hx).symm, funext fun p => ?_⟩
  refine Eq.trans ?_ (congrFun e p.swap)
  exact Fintype.sum_equiv (Equiv.prodComm ι κ) _ _ fun q => congrArg (· • _) (mul_comm _ _)

theorem core_arithmetic_eq_of_matrix_lem_168 {S : M.Sub ι} {T : M.Sub κ} (hS : CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι S) (hT : CoreArithmeticNs170.ConvexMeasureNs104 𝒰' κ T) (t : Matrix ι' ι K)
    (t' : Matrix κ' κ K) : (S.convexMeasureDef_624 T).map (t ⊗ₖ t') = (S.map t).convexMeasureDef_624 (T.map t') := by
  classical
  rw [← h.matrix_eq_lem_44 (hS.map t) hT, ← h.matrix_eq_lem_50 hS hT, matrix_eq_lem_46, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one]

theorem core_arithmetic_eq_lem_9486 {S S' : M.Sub ι} {T : M.Sub κ} (hS : CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι S) (hS' : CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι S')
    (hT : CoreArithmeticNs170.ConvexMeasureNs104 𝒰' κ T) : (S ⊔ S').convexMeasureDef_624 T = S.convexMeasureDef_624 T ⊔ S'.convexMeasureDef_624 T := by
  refine (core_arithmetic_le_lem_3452 (sup_le (core_arithmetic_le_lem_6574 le_sup_left le_rfl) (core_arithmetic_le_lem_6574 le_sup_right le_rfl))
    (le_of_eq ?_)).symm
  have coreArithmeticDef_2934 := convex_measure_eq_lem_6674 (M := M) (S.convexMeasureDef_624 T) (S'.convexMeasureDef_624 T)
  rw [← core_arithmetic_eq_lem_24562, h _ _ hS hT, h _ _ hS' hT, h _ _ (hS.inf hS') hT] at coreArithmeticDef_2934
  rw [h _ _ (hS.sup hS') hT]
  linear_combination matrixLinearDef_900 T * convex_measure_eq_lem_6674 S S' - coreArithmeticDef_2934

theorem core_arithmetic_le_lem_4788 {J : Type} [Fintype J] {S : J → M.Sub ι} {T : M.Sub κ} (hS : ∀ j, CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι (S j))
    (hT : CoreArithmeticNs170.ConvexMeasureNs104 𝒰' κ T) : CoreArithmeticNs170.Sub.convexMeasureDef_624 (⨆ j, S j : M.Sub ι) T ≤ (⨆ j, (S j).convexMeasureDef_624 T : M.Sub (ι × κ)) := by
  classical
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  induction (Finset.univ : Finset J) using Finset.induction_on with
  | empty => exact (matrix_abs_lt_lem_22 T).le
  | insert j s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, h.core_arithmetic_eq_lem_9486 (hS j) (CoreArithmeticNs170.ConvexMeasureNs104.convex_measure_mem_lem s fun j _ => hS j) hT]
    exact sup_le_sup_left ih _

theorem core_arithmetic_le_lem_3238 {J J' : Type} [Fintype J] [Fintype J'] {S : J → M.Sub ι} {T : J' → M.Sub κ}
    (hS : ∀ j, CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι (S j)) (hT : ∀ j, CoreArithmeticNs170.ConvexMeasureNs104 𝒰' κ (T j)) {B : M.Sub (ι × κ)}
    (hB : ∀ j j', (S j).convexMeasureDef_624 (T j') ≤ B) : CoreArithmeticNs170.Sub.convexMeasureDef_624 (⨆ j, S j : M.Sub ι) (⨆ j, T j : M.Sub κ) ≤ B := by
  have word : CoreArithmeticNs170.ConvexMeasureNs104 𝒰' κ (⨆ j, T j : M.Sub κ) :=
    Finset.sup_univ_eq_iSup T ▸ CoreArithmeticNs170.ConvexMeasureNs104.convex_measure_mem_lem _ fun j _ => hT j
  refine (h.core_arithmetic_le_lem_4788 hS word).trans (iSup_le (α := M.Sub _) fun j => ?_)
  exact core_arithmetic_iff_lem_238.1 ((h.symm.core_arithmetic_le_lem_4788 hT (hS j)).trans
    (iSup_le (α := M.Sub _) fun j' => core_arithmetic_iff_lem_238.2 (hB j j')))
end CoreArithmeticNs3854

end CoreArithmeticNs2876
end ConvexMeasureNs2026
end PlacedTensorLiouville
