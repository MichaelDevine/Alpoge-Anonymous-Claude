module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticNs760Part2
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart16

@[expose] public section

open Finset Matrix
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1106
open CoreArithmeticNs170 CoreArithmeticNs170.Sub
variable {M : CoreArithmeticNs170.{0} ℚ} {ι ι' κ κ' μ μ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  [Fintype μ] [Fintype μ']

theorem core_arithmetic_iff_of_matrix_lem_14 {p : Matrix κ μ ℚ} {K : κ → M.Sub Unit} {x} :
    x ∈ (polynomial_rings_eq_lem_4394 p K).1 ↔ ∀ k, (fun _ => arithmeticAction M.W p x k) ∈ (K k).1 := by
  simp only [polynomial_rings_eq_lem_4394, core_arithmetic_iff_lem_1006, mem_univ, forall_true_left]
  rfl

theorem core_arithmetic_eq_of_matrix_lem_318 (p : Matrix κ μ ℚ) (p' : Matrix κ' μ ℚ) (K : κ → M.Sub Unit) (K' : κ' → M.Sub Unit) :
    polynomial_rings_eq_lem_4394 (fromRows p p') (Sum.elim K K') = polynomial_rings_eq_lem_4394 p K ⊓ polynomial_rings_eq_lem_4394 p' K' :=
  submodule_iff_lem_212 fun x => by simp only [core_arithmetic_iff_of_matrix_lem_14, Sub.matrix_linear_iff_lem_16, matrix_eq_lem_2080, Sum.forall, Sum.elim_inl, Sum.elim_inr]

theorem core_arithmetic_eq_of_matrix_lem_366 (p : Matrix κ μ ℚ) (p' : Matrix κ' μ' ℚ) (K : κ → M.Sub Unit) (K' : κ' → M.Sub Unit) :
    polynomial_rings_eq_lem_4394 (fromBlocks p 0 0 p') (Sum.elim K K') = (polynomial_rings_eq_lem_4394 p K).convex_measure_eq_lem_4092 (polynomial_rings_eq_lem_4394 p' K') :=
  submodule_iff_lem_212 fun x => by
    simp only [core_arithmetic_iff_of_matrix_lem_14, matrix_linear_iff_lem_678, matrix_eq_lem_1444, matrix_eq_zero_lem_84, add_zero, zero_add, Sum.forall, Sum.elim_inl,
      Sum.elim_inr]

theorem matrix_eq_lem_208 [IsEmpty κ] (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) : polynomial_rings_eq_lem_4394 p K = ⊤ := by simp [polynomial_rings_eq_lem_4394]

theorem core_arithmetic_eq_of_matrix_lem_352 (m : Matrix μ' μ ℚ) (K : κ → M.Sub Unit) :
    ((univ.inf K).pow μ').tensorLiouvilleDef_10 m = polynomial_rings_eq_lem_4394 (m.submatrix Prod.fst id) (K ∘ (Prod.snd : μ' × κ → κ)) :=
  submodule_iff_lem_212 fun x => by
    simp only [core_arithmetic_iff_of_matrix_lem_14, matrix_linear_iff_of_matrix_lem, Sub.submodule_iff_lem_6, core_arithmetic_iff_lem_1006, mem_univ, forall_true_left, Prod.forall]
    rfl

theorem matrix_eq_lem_882 (K : κ → M.Sub Unit) : polynomial_rings_eq_lem_4394 (of fun _ (_ : Unit) => 1) K = univ.inf K :=
  inf_congr rfl fun k _ => by
    have : (fun (_ : Unit) (_ : Unit) => (1 : ℚ)) = (1 : Matrix Unit Unit ℚ) := by ext; simp
    exact (congrArg (tensorLiouvilleDef_10 · (K k)) this).trans (matrix_eq_lem_2506 _)

theorem matrix_eq_lem_2192 (U : ι → M.Sub Unit) : det_ne_zero_of_lin_indep_lem (of fun (_ : Unit) _ => 1) U = univ.sup U :=
  sup_congr rfl fun k _ => by
    have : (of fun (_ : Unit) (_ : Unit) => (1 : ℚ)) = (1 : Matrix Unit Unit ℚ) := by ext; simp
    exact (congrArg (Sub.map · (U k)) this).trans (Sub.matrix_eq_lem _)

theorem matrix_eq_lem_430 (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) : (det_ne_zero_of_lin_indep_lem q U).map p = det_ne_zero_of_lin_indep_lem (p * q) U := by
  unfold det_ne_zero_of_lin_indep_lem
  rw [apply_sup_eq_sup_comp (Sub.map p) (Sub.core_arithmetic_prop_of_matrix_lem_2 p) (Sub.matrix_eq_lem_58 p)]
  exact sup_congr rfl fun i _ => Sub.matrix_eq_lem_46 p _ (U i)

theorem core_arithmetic_eq_of_matrix_lem_666 (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit) (U' : ι' → M.Sub Unit) :
    det_ne_zero_of_lin_indep_lem (fromCols q q') (Sum.elim U U') = det_ne_zero_of_lin_indep_lem q U ⊔ det_ne_zero_of_lin_indep_lem q' U' := by
  unfold det_ne_zero_of_lin_indep_lem
  rw [← univ_disjSum_univ, sup_disjSum]
  rfl

theorem core_arithmetic_eq_of_matrix_lem_94 (q : Matrix μ ι ℚ) (q' : Matrix μ' ι' ℚ) (U : ι → M.Sub Unit) (U' : ι' → M.Sub Unit) :
    det_ne_zero_of_lin_indep_lem (fromBlocks q 0 0 q') (Sum.elim U U') = (det_ne_zero_of_lin_indep_lem q U).convex_measure_eq_lem_4092 (det_ne_zero_of_lin_indep_lem q' U') := by
  classical
  have h := matrix_eq_lem_624 (fromRows 1 0 : Matrix (μ ⊕ μ') μ ℚ) (fromRows 0 1 : Matrix (μ ⊕ μ') μ' ℚ)
    (det_ne_zero_of_lin_indep_lem q U) (det_ne_zero_of_lin_indep_lem q' U')
  rw [fromCols_fromRows_eq_fromBlocks, fromBlocks_one, Sub.matrix_eq_lem, matrix_eq_lem_430, matrix_eq_lem_430] at h
  rw [h, ← core_arithmetic_eq_of_matrix_lem_666, fromRows_mul, fromRows_mul, fromCols_fromRows_eq_fromBlocks]
  simp

theorem core_arithmetic_eq_of_matrix_lem_30 {ν ν' : Type} [Fintype ν] [Fintype ν'] (t : Matrix κ ι ℚ) (X : M.Sub ν) (X' : M.Sub ν')
    (m : Matrix ι ν ℚ) (m' : Matrix κ ν' ℚ) (L : M.Sub Unit) :
    (X.map m ⊔ L.pow ι) ⊓ (X'.map m' ⊔ L.pow κ).tensorLiouvilleDef_10 t =
      (X.convex_measure_eq_lem_4092 X' ⊓ (L.pow κ).tensorLiouvilleDef_10 (fromCols (t * m) (-m'))).map (fromCols m 0) ⊔ L.pow ι := by
  have h_step_hyp_60490 : ∀ {l}, l ∈ (L.pow ι).1 → arithmeticAction M.W t l ∈ (L.pow κ).1 := fun hl => sum_le_of_matrix_lem_28 t L ⟨_, hl, rfl⟩
  refine submodule_iff_lem_212 fun x => ⟨fun ⟨h, h'⟩ => ?_, fun h => ?_⟩
  · obtain ⟨_, ⟨y, hy, rfl⟩, l, hl, rfl⟩ := submodule_matrix_iff_lem.1 h
    obtain ⟨_, ⟨y', hy', rfl⟩, l', hl', e⟩ := submodule_matrix_iff_lem.1 (matrix_linear_iff_of_matrix_lem.1 h')
    refine submodule_matrix_iff_lem.2 ⟨_, ⟨Sum.elim y y', ⟨⟨hy, hy'⟩, matrix_linear_iff_of_matrix_lem.2 ?_⟩, rfl⟩, l, hl, by simp [matrix_eq_lem_122]⟩
    have : arithmeticAction M.W (fromCols (t * m) (-m')) (Sum.elim y y') = l' - arithmeticAction M.W t l := by
      rw [map_add] at e
      simp only [matrix_eq_lem_122, core_arithmetic_eq_lem_24950, polynomial_rings_eq_lem_5172, Sum.elim_inl, Sum.elim_inr]
      linear_combination (norm := abel) -e
    exact this ▸ (L.pow κ).1.sub_mem hl' (h_step_hyp_60490 hl)
  · obtain ⟨_, ⟨z, ⟨hz₀, hz⟩, rfl⟩, l, hl, rfl⟩ := submodule_matrix_iff_lem.1 h
    obtain ⟨hy, hy'⟩ := matrix_linear_iff_lem_678.1 hz₀
    refine ⟨submodule_matrix_iff_lem.2 ⟨_, ⟨_, hy, rfl⟩, l, hl, by simp [matrix_eq_lem_122]⟩, matrix_linear_iff_of_matrix_lem.2 <|
      submodule_matrix_iff_lem.2 ⟨_, ⟨_, hy', rfl⟩, _, (L.pow κ).1.add_mem (matrix_linear_iff_of_matrix_lem.1 hz) (h_step_hyp_60490 hl), ?_⟩⟩
    simp only [matrix_eq_lem_122, core_arithmetic_eq_lem_24950, polynomial_rings_eq_lem_5172, matrix_eq_zero_lem_84, map_add, add_zero]
    abel

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1106
