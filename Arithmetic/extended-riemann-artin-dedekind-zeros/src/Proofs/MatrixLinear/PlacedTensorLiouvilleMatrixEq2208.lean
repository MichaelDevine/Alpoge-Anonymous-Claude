module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart16

@[expose] public section

open scoped ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

theorem matrix_eq_lem_2208 {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W]
    {ι κ J : Type} [Fintype ι] [Fintype J] [DecidableEq J] (t : J → Matrix κ ι R) (x : ι × J → W)
    (j : J) :
    (fun k => arithmeticAction W (Matrix.blockDiagonal t) x (k, j)) = arithmeticAction W (t j) fun i => x (i, j) := by
  funext k; simp [matrix_sum_iff_lem_12, Matrix.blockDiagonal_apply, Fintype.sum_prod_type]

namespace CoreArithmeticNs170.Sub
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

theorem matrix_eq_lem_172 [DecidableEq J] (t : J → Matrix κ ι R) (A : J → M.Sub ι) :
    (coreArithmeticDef_34 A).map (Matrix.blockDiagonal t) = coreArithmeticDef_34 fun j => (A j).map (t j) := by
  refine Sub.ext fun x => ⟨fun hx => ?_, fun h => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := polynomial_rings_iff_lem_6.1 hx
    exact matrix_linear_iff_lem_6.2 fun j => polynomial_rings_iff_lem_6.2 ⟨_, matrix_linear_iff_lem_6.1 hy j, (matrix_eq_lem_2208 t y j).symm⟩
  choose y hy e using matrix_linear_iff_lem_6.1 h
  exact polynomial_rings_iff_lem_6.2 ⟨fun p => y p.2 p.1, matrix_linear_iff_lem_6.2 hy,
    funext fun p => (congrFun (matrix_eq_lem_2208 t _ p.2) p.1).trans (congrFun (e p.2) p.1)⟩

theorem matrix_eq_lem_2900 [DecidableEq J] (t : J → Matrix κ ι R) (B : J → M.Sub κ) :
    (coreArithmeticDef_34 B).tensorLiouvilleDef_10 (Matrix.blockDiagonal t) = coreArithmeticDef_34 fun j => (B j).tensorLiouvilleDef_10 (t j) :=
  Sub.ext fun x => by simp only [matrix_linear_iff_of_matrix_lem, matrix_linear_iff_lem_6, matrix_eq_lem_2208]

omit [Fintype κ] in
theorem polynomial_rings_mem_lem_578 {t : Matrix κ ι R} {x : ι → M.W} {U : ι → M.Sub Unit} {V : M.Sub Unit} (k : κ)
    (hx : ∀ i, (fun _ : Unit => x i) ∈ (U i).1)
    (h : ∀ i, (U i).map (t k i • (1 : Matrix Unit Unit R)) ≤ V) :
    (fun _ : Unit => arithmeticAction M.W t x k) ∈ V.1 := by
  convert V.1.sum_mem (t := Finset.univ) fun i _ => h i (polynomial_rings_iff_lem_6.2 ⟨_, hx i, rfl⟩) using 1
  funext; simp [matrix_sum_iff_lem_12, Finset.sum_apply]

end CoreArithmeticNs170.Sub

namespace CoreArithmeticNs3730
variable {R : Type} [CommRing R] (M : CoreArithmeticNs3730.{u} R) {ι J : Type} [Fintype ι] [Fintype J]
open CoreArithmeticNs170 CoreArithmeticNs170.Sub

theorem sum_le_lem_1504 (U : M.toCoreArithmeticNs170.Sub Unit) (V : J → M.toCoreArithmeticNs170.Sub Unit) {X : M.toCoreArithmeticNs170.Sub J}
    (h : ∀ x ∈ X.1, ∀ j, (fun _ : Unit => x j) ∈ (V j).1) :
    ∑ j, M.rel U (V j) ≤ M.rel (U.pow J) X := by
  classical
  let C (j : J) := (V j).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R fun _ : Unit => j)
  let Y (s : Finset J) := U.pow J ⊓ s.inf C
  have key (s : Finset J) : ∑ j ∈ s, M.rel U (V j) ≤ M.rel (U.pow J) (Y s) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hU : U ≤ (Y s).map (IsCoreArithmeticExistsPred526 R fun _ => a) := Sub.convex_measure_iff_lem.2 fun u hu => polynomial_rings_iff_lem_6.2
        ⟨Pi.single a (u ()), by
          simp only [Y, matrix_linear_eq_lem_22, matrix_eq_lem_854, Finset.inf_eq_iInf, Submodule.mem_inf,
            Submodule.mem_iInf]
          refine ⟨submodule_iff_lem_6.2 fun i => ?_, fun j hj => matrix_linear_iff_lem_450.2 ?_⟩ <;>
            simp only [Pi.single_apply, Function.comp_def] <;> split_ifs with e
          exacts [hu, U.1.zero_mem, absurd (e ▸ hj) ha, (V j).1.zero_mem], by ext; simp⟩
      rw [Finset.sum_insert ha,
        show Y (insert a s) = Y s ⊓ C a by simp only [Y, Finset.inf_insert]; ac_rfl,
        M.rel_add inf_le_left inf_le_left, M.prop_fld_2318 (Y s), add_comm]
      exact add_le_add ih ((M.convex_measure_le_lem_2076 hU _).trans_eq (M.matrix_linear_eq_of_matrix_lem_10 _ _ _))
  exact (key _).trans <| (M.convex_measure_le_lem_3936 _ <| le_inf inf_le_left <| Finset.le_inf fun j _ =>
    inf_le_right.trans <| Sub.convex_measure_iff_lem.2 fun x hx => matrix_linear_iff_lem_450.2 (h x hx j)).trans_eq
    (M.prop_fld_2318 _ _)

end CoreArithmeticNs3730

end PlacedTensorLiouville
