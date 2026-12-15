module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure624
import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticEqPart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart3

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
  rw [CoreArithmeticNs170.Sub.convexMeasureDef_624, matrix_linear_eq_lem_22, Submodule.mem_inf, matrix_linear_iff_lem_6]
  refine and_congr Iff.rfl (matrix_linear_iff_of_matrix_lem.trans (matrix_linear_iff_lem_6.trans (forall_congr' fun i => ?_)))
  refine iff_of_eq (congrArg (· ∈ T.1) (funext fun k => ?_))
  show ∑ q : ι × κ, _ • x q = x (i, k)
  rw [Finset.sum_eq_single (i, k) (fun q _ hq => by aesop (add simp Prod.ext_iff)) (by simp)]
  simp

theorem core_arithmetic_le_lem_6574 {S S' : M.Sub ι} {T T' : M.Sub κ} (h : S ≤ S') (h' : T ≤ T') : S.convexMeasureDef_624 T ≤ S'.convexMeasureDef_624 T' :=
  fun _ hx => matrix_linear_iff_lem_1110.2 ⟨fun k => h ((matrix_linear_iff_lem_1110.1 hx).1 k), fun i => h' ((matrix_linear_iff_lem_1110.1 hx).2 i)⟩

theorem core_arithmetic_eq_lem_24562 (S S' : M.Sub ι) (T : M.Sub κ) : (S ⊓ S').convexMeasureDef_624 T = S.convexMeasureDef_624 T ⊓ S'.convexMeasureDef_624 T := by
  ext x
  simp [matrix_linear_iff_lem_1110, forall_and]
  tauto

theorem matrix_abs_lt_lem_22 (T : M.Sub κ) : (⊥ : M.Sub ι).convexMeasureDef_624 T = ⊥ :=
  bot_unique fun _ hx => (Submodule.mem_bot K).2 <| funext fun p =>
    congrFun ((Submodule.mem_bot K).1 ((matrix_linear_iff_lem_1110.1 hx).1 p.2)) p.1

theorem core_arithmetic_iff_lem_388 (S : M.Sub ι) (T : M.Sub κ) : T.convexMeasureDef_624 S = (S.convexMeasureDef_624 T).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 K (Equiv.prodComm ι κ)) := by
  ext x
  rw [matrix_linear_iff_lem_450, matrix_linear_iff_lem_1110, matrix_linear_iff_lem_1110]
  exact And.comm

theorem core_arithmetic_iff_lem_238 {S : M.Sub ι} {T : M.Sub κ} {B : M.Sub (ι × κ)} :
    T.convexMeasureDef_624 S ≤ B.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 K (Equiv.prodComm ι κ)) ↔ S.convexMeasureDef_624 T ≤ B := by
  refine ⟨fun h x hx => ?_, fun h => (core_arithmetic_iff_lem_388 S T).trans_le (matrix_le_lem_8 _ h)⟩
  have := matrix_linear_iff_lem_450.1 (h (show x ∘ Prod.swap ∈ (T.convexMeasureDef_624 S).1 from matrix_linear_iff_lem_1110.2 (matrix_linear_iff_lem_1110.1 hx).symm))
  exact this

omit [Fintype ι'] [Fintype κ'] in
theorem sum_eq_of_matrix_lem_26 (t : Matrix ι' ι K) (t' : Matrix κ' κ K) (x : ι × κ → M.W) (k' : κ') :
    (fun i' => arithmeticAction M.W (t ⊗ₖ t') x (i', k')) = arithmeticAction M.W t (∑ k, t' k' k • fun i => x (i, k)) := by
  funext i'
  simp [matrix_sum_iff_lem_12, Fintype.sum_prod_type, Finset.smul_sum, mul_smul]

omit [Fintype ι'] [Fintype κ'] in
theorem sum_eq_of_matrix_lem_146 (t : Matrix ι' ι K) (t' : Matrix κ' κ K) (x : ι × κ → M.W) (i' : ι') :
    (fun k' => arithmeticAction M.W (t ⊗ₖ t') x (i', k')) = arithmeticAction M.W t' (∑ i, t i' i • fun k => x (i, k)) := by
  funext k'
  simp [matrix_sum_iff_lem_12, Fintype.sum_prod_type, Finset.smul_sum, mul_smul, smul_comm (t _ _)]
  exact Finset.sum_comm

theorem matrix_linear_le_of_matrix_lem (S : M.Sub ι) (T : M.Sub κ) (t : Matrix ι' ι K) (t' : Matrix κ' κ K) :
    (S.convexMeasureDef_624 T).map (t ⊗ₖ t') ≤ (S.map t).convexMeasureDef_624 (T.map t') := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨hc, hr⟩ := matrix_linear_iff_lem_1110.1 hx
  refine matrix_linear_iff_lem_1110.2 ⟨fun k' => ?_, fun i' => ?_⟩
  · rw [sum_eq_of_matrix_lem_26]
    exact polynomial_rings_iff_lem_6.2 ⟨_, Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hc k), rfl⟩
  · rw [sum_eq_of_matrix_lem_146]
    exact polynomial_rings_iff_lem_6.2 ⟨_, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hr i), rfl⟩

theorem core_arithmetic_le_of_matrix_lem_74 (S : M.Sub ι') (T : M.Sub κ') (t : Matrix ι' ι K) (t' : Matrix κ' κ K) :
    (S.tensorLiouvilleDef_10 t).convexMeasureDef_624 (T.tensorLiouvilleDef_10 t') ≤ (S.convexMeasureDef_624 T).tensorLiouvilleDef_10 (t ⊗ₖ t') :=
  matrix_iff_lem_18.1 <| (matrix_linear_le_of_matrix_lem _ _ t t').trans <|
    core_arithmetic_le_lem_6574 ((submodule_matrix_iff_lem_2 t).l_u_le S) ((submodule_matrix_iff_lem_2 t').l_u_le T)

theorem matrix_linear_eq_of_matrix_lem_328 [DecidableEq κ] (S : M.Sub ι) (T : M.Sub κ) (t : Matrix ι' ι K) :
    S.convexMeasureDef_624 T ⊓ tensorLiouvilleDef_10 (t ⊗ₖ (1 : Matrix κ κ K)) ⊥ = (S ⊓ tensorLiouvilleDef_10 t ⊥).convexMeasureDef_624 T := by
  ext x
  have hcol : ∀ k, arithmeticAction M.W t (fun i => x (i, k)) = fun i' => arithmeticAction M.W (t ⊗ₖ (1 : Matrix κ κ K)) x (i', k) :=
    fun k => by simp [sum_eq_of_matrix_lem_26, Matrix.one_apply]
  simp only [matrix_linear_eq_lem_22, Submodule.mem_inf, matrix_linear_iff_lem_1110, matrix_linear_iff_of_matrix_lem, matrix_eq_lem_10, Submodule.mem_bot, hcol,
    funext_iff, Prod.forall, Pi.zero_apply, forall_and]
  tauto

private theorem matrix_eq_lem_1946 [DecidableEq ι] (S : M.Sub ι) (T : M.Sub κ) (t : Matrix κ' κ K) :
    S.convexMeasureDef_624 T ⊓ tensorLiouvilleDef_10 ((1 : Matrix ι ι K) ⊗ₖ t) ⊥ = S.convexMeasureDef_624 (T ⊓ tensorLiouvilleDef_10 t ⊥) := by
  ext x
  have artin_galois_le_lem_3434 : ∀ i, arithmeticAction M.W t (fun k => x (i, k)) = fun k' => arithmeticAction M.W ((1 : Matrix ι ι K) ⊗ₖ t) x (i, k') :=
    fun i => by simp [sum_eq_of_matrix_lem_146, Matrix.one_apply]
  simp only [matrix_linear_eq_lem_22, Submodule.mem_inf, matrix_linear_iff_lem_1110, matrix_linear_iff_of_matrix_lem, matrix_eq_lem_10, Submodule.mem_bot, artin_galois_le_lem_3434,
    funext_iff, Prod.forall, Pi.zero_apply, forall_and]
  tauto

def CoreArithmeticNs3854 (𝒰 𝒰' : Set (M.Sub Unit)) : Prop :=
  ∀ ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι S → CoreArithmeticNs170.ConvexMeasureNs104 𝒰' κ T →
    matrixLinearDef_900 (M := M) (S.convexMeasureDef_624 T) = matrixLinearDef_900 S * matrixLinearDef_900 T

namespace CoreArithmeticNs3854
variable {𝒰 𝒰' : Set (M.Sub Unit)} (h : CoreArithmeticNs3854 𝒰 𝒰')
include h

theorem symm : CoreArithmeticNs3854 𝒰' 𝒰 := fun _ _ _ _ S T hS hT => by
  rw [core_arithmetic_iff_lem_388 T S, core_arithmetic_eq_lem_11262, h T S hT hS, mul_comm]

theorem matrix_eq_lem_50 [DecidableEq κ] {S : M.Sub ι} {T : M.Sub κ} (hS : CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι S) (hT : CoreArithmeticNs170.ConvexMeasureNs104 𝒰' κ T)
    (t : Matrix ι' ι K) : (S.convexMeasureDef_624 T).map (t ⊗ₖ (1 : Matrix κ κ K)) = (S.map t).convexMeasureDef_624 T := by
  refine core_arithmetic_le_lem_3452 ((matrix_linear_le_of_matrix_lem S T t 1).trans_eq (by simp)) ?_
  have e₁ := convex_measure_eq_of_matrix_lem_64 (t ⊗ₖ (1 : Matrix κ κ K)) (S.convexMeasureDef_624 T)
  rw [matrix_linear_eq_of_matrix_lem_328, h S T hS hT, h _ T (hS.inf ((CoreArithmeticNs170.ConvexMeasureNs104.bot ι').comap t)) hT] at e₁
  rw [h _ T (hS.map t) hT]
  linear_combination e₁ - matrixLinearDef_900 T * convex_measure_eq_of_matrix_lem_64 t S

theorem matrix_eq_lem_44 [DecidableEq ι] {S : M.Sub ι} {T : M.Sub κ} (hS : CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι S) (hT : CoreArithmeticNs170.ConvexMeasureNs104 𝒰' κ T)
    (t : Matrix κ' κ K) : (S.convexMeasureDef_624 T).map ((1 : Matrix ι ι K) ⊗ₖ t) = S.convexMeasureDef_624 (T.map t) := by
  refine core_arithmetic_le_lem_3452 ((matrix_linear_le_of_matrix_lem S T 1 t).trans_eq (by simp)) ?_
  have e₁ := convex_measure_eq_of_matrix_lem_64 ((1 : Matrix ι ι K) ⊗ₖ t) (S.convexMeasureDef_624 T)
  rw [matrix_eq_lem_1946, h S T hS hT, h S _ hS (hT.inf ((CoreArithmeticNs170.ConvexMeasureNs104.bot κ').comap t))] at e₁
  rw [h S _ hS (hT.map t)]
  linear_combination e₁ - matrixLinearDef_900 S * convex_measure_eq_of_matrix_lem_64 t T

theorem core_arithmetic_eq_of_matrix_lem_168 {S : M.Sub ι} {T : M.Sub κ} (hS : CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι S) (hT : CoreArithmeticNs170.ConvexMeasureNs104 𝒰' κ T) (t : Matrix ι' ι K)
    (t' : Matrix κ' κ K) : (S.convexMeasureDef_624 T).map (t ⊗ₖ t') = (S.map t).convexMeasureDef_624 (T.map t') := by
  classical
  rw [← Matrix.mul_one t, ← Matrix.one_mul t', Matrix.mul_kronecker_mul, ← matrix_eq_lem_46,
    h.matrix_eq_lem_44 hS hT, h.matrix_eq_lem_50 hS (hT.map t'), Matrix.mul_one, Matrix.one_mul]

theorem core_arithmetic_eq_lem_9486 {S S' : M.Sub ι} {T : M.Sub κ} (hS : CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι S) (hS' : CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι S')
    (hT : CoreArithmeticNs170.ConvexMeasureNs104 𝒰' κ T) : (S ⊔ S').convexMeasureDef_624 T = S.convexMeasureDef_624 T ⊔ S'.convexMeasureDef_624 T := by
  refine (core_arithmetic_le_lem_3452 (sup_le (core_arithmetic_le_lem_6574 le_sup_left le_rfl) (core_arithmetic_le_lem_6574 le_sup_right le_rfl)) ?_).symm
  have e₁ := convex_measure_eq_lem_6674 (S.convexMeasureDef_624 T) (S'.convexMeasureDef_624 T)
  rw [← core_arithmetic_eq_lem_24562, h S T hS hT, h S' T hS' hT, h _ T (hS.inf hS') hT] at e₁
  rw [h _ T (hS.sup hS') hT]
  linear_combination matrixLinearDef_900 T * convex_measure_eq_lem_6674 S S' - e₁

theorem core_arithmetic_le_lem_4788 {J : Type} [Fintype J] {S : J → M.Sub ι} {T : M.Sub κ} (hS : ∀ j, CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι (S j))
    (hT : CoreArithmeticNs170.ConvexMeasureNs104 𝒰' κ T) : CoreArithmeticNs170.Sub.convexMeasureDef_624 (⨆ j, S j : M.Sub ι) T ≤ (⨆ j, (S j).convexMeasureDef_624 T : M.Sub (ι × κ)) := by
  classical
  suffices ∀ s : Finset J, (s.sup S).convexMeasureDef_624 T ≤ s.sup fun j => (S j).convexMeasureDef_624 T by
    simpa only [Finset.sup_univ_eq_iSup] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [matrix_abs_lt_lem_22]
  | insert j s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, h.core_arithmetic_eq_lem_9486 (hS j) (.convex_measure_mem_lem s fun j _ => hS j) hT]
    exact sup_le_sup_left ih _

theorem core_arithmetic_le_lem_3238 {J J' : Type} [Fintype J] [Fintype J'] {S : J → M.Sub ι} {T : J' → M.Sub κ}
    (hS : ∀ j, CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι (S j)) (hT : ∀ j, CoreArithmeticNs170.ConvexMeasureNs104 𝒰' κ (T j)) {B : M.Sub (ι × κ)}
    (hB : ∀ j j', (S j).convexMeasureDef_624 (T j') ≤ B) : CoreArithmeticNs170.Sub.convexMeasureDef_624 (⨆ j, S j : M.Sub ι) (⨆ j, T j : M.Sub κ) ≤ B := by
  have hT' : CoreArithmeticNs170.ConvexMeasureNs104 𝒰' κ (⨆ j, T j : M.Sub κ) :=
    Finset.sup_univ_eq_iSup T ▸ .convex_measure_mem_lem _ fun j _ => hT j
  refine (h.core_arithmetic_le_lem_4788 hS hT').trans (iSup_le fun j => core_arithmetic_iff_lem_238.1 ?_)
  exact (h.symm.core_arithmetic_le_lem_4788 hT (hS j)).trans (iSup_le fun j' => core_arithmetic_iff_lem_238.2 (hB j j'))
end CoreArithmeticNs3854

end CoreArithmeticNs2876
end ConvexMeasureNs2026
end PlacedTensorLiouville
