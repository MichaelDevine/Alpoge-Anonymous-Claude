import Proofs.WittSubspace.AllDegreesFormLinIndepEq
import Proofs.CoreArithmetic.CoreArithmeticBlocksNs2BlocksMatrixEq2208

noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module

private def matrixDef_292 {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] (b : Basis n ℚ 𝔽) (ι : Type) [DecidableEq ι] :
    Matrix ι (ι × n) 𝔽 :=
  Matrix.of fun i p => if i = p.1 then b p.2 else 0

private theorem combinatorics_graph_eq_of_matrix_lem_34 {𝔽 n ι κ : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n]
    (b : Basis n ℚ 𝔽) (t : Matrix κ ι ℚ) :
    lin_indep_eq_lem b (t.map (algebraMap ℚ 𝔽)) = Matrix.blockDiagonal fun _ : n => t :=
  CoreArithmeticBlocksNs2.core_arithmetic_eq_of_matrix_lem_104 b t

private theorem combinatorics_graph_eq_of_matrix_lem_128 {M : ConvexMeasureNs826.{0} ℚ} {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J] [DecidableEq J]
    (t : Matrix κ ι ℚ) (B : M.Sub κ) :
    (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : J => B).tensorLiouvilleDef_10 (Matrix.blockDiagonal fun _ : J => t) = CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : J => B.tensorLiouvilleDef_10 t :=
  CoreArithmeticNs170.Sub.ext fun x => by simp only [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6, CoreArithmeticBlocksNs2.matrix_eq_lem_2208]

namespace WittSubspaceNs622
variable {A : MatrixLinearNs110} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : WittSubspaceNs622 A.toConvexMeasureNs210 𝔽 ω)

private theorem card_lt_lem : (0 : ℝ) < Fintype.card (Fin (finrank ℚ 𝔽)) := by
  rw [Fintype.card_fin]; exact_mod_cast Module.finrank_pos

private theorem matrix_linear_iff_lem_976 {ι : Type} [Fintype ι] {S T : E.B.M.Sub ι} : E.st.e ι S ≤ E.st.e ι T ↔ S ≤ T := by
  refine ⟨fun h => ?_, fun h => OrderHomClass.mono (E.st.e ι) h⟩
  have h1 : E.st.e ι (S ⊓ T) = E.st.e ι S := by rw [map_inf, inf_eq_left.2 h]
  have h2 : ConvexMeasureNs826.matrixLinearDef_900 (S ⊓ T) = ConvexMeasureNs826.matrixLinearDef_900 S := by
    have h3 := congrArg ConvexMeasureNs826.matrixLinearDef_900 h1
    rw [E.st.matrixLinearDef_900, E.st.matrixLinearDef_900] at h3
    exact mul_left_cancel₀ card_lt_lem.ne' h3
  exact inf_eq_left.1 (inf_le_left.eq_of_not_lt fun hlt => (ConvexMeasureNs826.tendsto_mono_exists_lem_2 hlt).ne h2)

private theorem inj_eq_lem_460 {ι : Type} [Fintype ι] : Function.Injective (E.st.e ι) := fun _ _ h =>
  le_antisymm (E.matrix_linear_iff_lem_976.1 h.le) (E.matrix_linear_iff_lem_976.1 h.ge)

private theorem combinatorics_graph_eq_lem_10 {ι : Type} [Fintype ι] : E.ext ι ⊥ = ⊥ :=
  E.inj_eq_lem_460 (by rw [map_bot (E.st.e ι), E.matrix_linear_eq_lem_2918]; exact CoreArithmeticNs170.Sub.matrix_linear_eq_zero_lem_1442)

private theorem artin_galois_eq_of_inf_place_lem {ι : Type} [Fintype ι] (U V : A.M.Sub ι) : E.ext ι (U ⊓ V) = E.ext ι U ⊓ E.ext ι V :=
  E.inj_eq_lem_460 (by rw [map_inf (E.st.e ι), E.matrix_linear_eq_lem_2918, E.matrix_linear_eq_lem_2918, E.matrix_linear_eq_lem_2918]; exact CoreArithmeticNs170.Sub.submodule_eq_lem_58 (fun _ => U) fun _ => V)

private theorem matrix_eq_lem_22 {ι : Type} [Fintype ι] (U V : A.M.Sub ι) : E.ext ι (U ⊔ V) = E.ext ι U ⊔ E.ext ι V :=
  E.inj_eq_lem_460 (by rw [map_sup (E.st.e ι), E.matrix_linear_eq_lem_2918, E.matrix_linear_eq_lem_2918, E.matrix_linear_eq_lem_2918]; exact CoreArithmeticNs170.Sub.submodule_eq_lem_424 (fun _ => U) fun _ => V)

private theorem schemes_curves_eq_lem_18 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (U : A.M.Sub ι) :
    E.ext κ (U.map t) = (E.ext ι U).map (t.map (algebraMap ℚ 𝔽)) :=
  E.inj_eq_lem_460 (by rw [E.st.map, E.matrix_linear_eq_lem_2918, E.matrix_linear_eq_lem_2918, combinatorics_graph_eq_of_matrix_lem_34, CoreArithmeticBlocksNs2.polynomial_rings_eq_lem_584])

private theorem combinatorics_graph_eq_of_matrix_lem_12 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (U : A.M.Sub κ) :
    E.ext ι (U.tensorLiouvilleDef_10 t) = (E.ext κ U).tensorLiouvilleDef_10 (t.map (algebraMap ℚ 𝔽)) :=
  E.inj_eq_lem_460 (by rw [E.st.comap, E.matrix_linear_eq_lem_2918, E.matrix_linear_eq_lem_2918, combinatorics_graph_eq_of_matrix_lem_34, combinatorics_graph_eq_of_matrix_lem_128])

private theorem combinatorics_graph_eq_of_finrank_lem_6 {ι : Type} [Fintype ι] (U : A.M.Sub ι) : ConvexMeasureNs826.matrixLinearDef_900 (E.ext ι U) = ConvexMeasureNs826.matrixLinearDef_900 U := by
  have h := E.st.matrixLinearDef_900 (E.ext ι U)
  rw [E.matrix_linear_eq_lem_2918, ConvexMeasureNs826.card_sum_eq_lem_26, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact (mul_left_cancel₀ card_lt_lem.ne' h).symm

private theorem matrix_le_lem_202 {ι : Type} [Fintype ι] (U V : A.M.Sub ι) : ConvexMeasureNs2062.convexMeasureDef_34 (E.ext ι U) (E.ext ι V) = ConvexMeasureNs2062.convexMeasureDef_34 U V := by
  rw [ConvexMeasureNs2062.convexMeasureDef_34, ConvexMeasureNs2062.convexMeasureDef_34, ← E.matrix_eq_lem_22, ← E.artin_galois_eq_of_inf_place_lem, ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.convex_measure_eq_lem_1920,
    ConvexMeasureNs826.convex_measure_eq_lem_1920, E.combinatorics_graph_eq_of_finrank_lem_6, E.combinatorics_graph_eq_of_finrank_lem_6]

private theorem matrix_le_lem_212 {ι : Type} [Fintype ι] [DecidableEq ι] (c : 𝔽) (S : E.B.M.Sub ι) :
    S.map (c • (1 : Matrix ι ι 𝔽)) ≤ S := by
  rintro _ ⟨x, hx, rfl⟩
  rw [convex_measure_eq_lem_5700, core_arithmetic_eq_lem_248]
  exact S.1.smul_mem c hx

private theorem sum_eq_lem_2582 {n : Type} [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽) (j k : n) :
    ∑ m, b.repr 1 m * b.repr (b j * b m) k = if j = k then 1 else 0 := by
  have h : ∑ m, b.repr 1 m • (b j * b m) = b j := by
    simp_rw [← mul_smul_comm, ← Finset.mul_sum, b.sum_repr, mul_one]
  have h2 := congrArg (fun y => b.repr y k) h
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
    b.repr_self, Finsupp.single_apply] at h2
  exact h2

private theorem combinatorics_graph_eq_lem_3418 {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι) :
    (E.ext _ (E.st.e ι S)).map (matrixDef_292 E.b ι) = S := by
  refine E.inj_eq_lem_460 ?_
  rw [E.st.map, E.matrix_linear_eq_lem_2918]
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
    have key : PlacedTensorLiouville.arithmeticAction A.M.W (lin_indep_eq_lem E.b (matrixDef_292 E.b ι)) v =
        ∑ m, PlacedTensorLiouville.arithmeticAction A.M.W (lin_indep_eq_lem E.b (E.b m • (1 : Matrix ι ι 𝔽))) fun p => v (p, m) := by
      funext ⟨i, k⟩
      simp only [matrix_sum_iff_lem_12, Finset.sum_apply, lin_indep_eq_lem, matrixDef_292, Matrix.of_apply, Matrix.smul_apply,
        Matrix.one_apply, Algebra.leftMulMatrix_eq_repr_mul, Fintype.sum_prod_type]
      simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply,
        zero_smul, apply_ite (fun y : 𝔽 => E.b.repr y k), ite_smul, Finset.sum_ite_irrel, Finset.sum_const_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
    rw [key]
    refine (E.st.e ι S).1.sum_mem fun m _ => ?_
    have hle : (E.st.e ι S).map (lin_indep_eq_lem E.b (E.b m • (1 : Matrix ι ι 𝔽))) ≤ E.st.e ι S := by
      rw [← E.st.map]; exact OrderHomClass.mono _ (E.matrix_le_lem_212 _ S)
    exact hle ⟨_, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.1 core_arithmetic_eq_lem_15176 m, rfl⟩
  · refine ⟨fun q => E.b.repr 1 q.2 • x q.1, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.2 fun m => (E.st.e ι S).1.smul_mem (E.b.repr 1 m) hx, ?_⟩
    funext ⟨i, k⟩
    simp only [matrix_sum_iff_lem_12, lin_indep_eq_lem, matrixDef_292, Matrix.of_apply, Algebra.leftMulMatrix_eq_repr_mul, Fintype.sum_prod_type]
    simp only [ite_mul, zero_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply, zero_smul,
      apply_ite (fun y : 𝔽 => E.b.repr y k), ite_smul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, smul_smul, ← Finset.sum_smul]
    simp only [mul_comm _ (E.b.repr 1 _), sum_eq_lem_2582, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]

private theorem finrank_prop_lem_20 {ι : Type} [Fintype ι] {S : E.B.M.Sub ι} (h : CoreArithmeticNs170.ConvexMeasureNs104 E.B.IsAbsExistsPred4 ι S) :
    CoreArithmeticNs170.ConvexMeasureNs104 A.IsAbsExistsPred4 (ι × Fin (finrank ℚ 𝔽)) (E.st.e ι S) := by
  induction h with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [E.step, E.matrix_linear_eq_lem_2918]
    exact CoreArithmeticNs170.ConvexMeasureNs104.coreArithmeticDef_34 fun _ => CoreArithmeticNs170.ConvexMeasureNs104.gen ⟨x, a, hx, rfl⟩
  | bot => rw [map_bot]; exact CoreArithmeticNs170.ConvexMeasureNs104.bot _
  | inf _ _ a b => rw [map_inf]; exact a.inf b
  | sup _ _ a b => rw [map_sup]; exact a.sup b
  | map t _ a => rw [E.st.map]; exact a.map _
  | comap t _ a => rw [E.st.comap]; exact a.comap _

private theorem combinatorics_graph_prop_lem_1656 {ι : Type} [Fintype ι] {U : A.M.Sub ι} (h : CoreArithmeticNs170.ConvexMeasureNs104 A.IsAbsExistsPred4 ι U) :
    CoreArithmeticNs170.ConvexMeasureNs104 E.B.IsAbsExistsPred4 ι (E.ext ι U) := by
  induction h with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [← E.step]
    exact CoreArithmeticNs170.ConvexMeasureNs104.gen ⟨x, a, hx, rfl⟩
  | bot => rw [E.combinatorics_graph_eq_lem_10]; exact CoreArithmeticNs170.ConvexMeasureNs104.bot _
  | inf _ _ a b => rw [E.artin_galois_eq_of_inf_place_lem]; exact a.inf b
  | sup _ _ a b => rw [E.matrix_eq_lem_22]; exact a.sup b
  | map t _ a => rw [E.schemes_curves_eq_lem_18]; exact a.map _
  | comap t _ a => rw [E.combinatorics_graph_eq_of_matrix_lem_12]; exact a.comap _

private theorem convex_measure_exists_lem_190 {ι : Type} [Fintype ι] (S : E.B.M.Sub ι) (ε : ℝ) (hε : 0 < ε) :
    ∃ S', CoreArithmeticNs170.ConvexMeasureNs104 E.B.IsAbsExistsPred4 ι S' ∧ ConvexMeasureNs2062.convexMeasureDef_34 S S' < ε := by
  classical
  obtain ⟨Y, hY, hd⟩ := A.dense _ (E.st.e ι S) ε hε
  refine ⟨(E.ext _ Y).map (matrixDef_292 E.b ι), (E.combinatorics_graph_prop_lem_1656 hY).map _, ?_⟩
  calc ConvexMeasureNs2062.convexMeasureDef_34 S ((E.ext _ Y).map (matrixDef_292 E.b ι))
      = ConvexMeasureNs2062.convexMeasureDef_34 ((E.ext _ (E.st.e ι S)).map (matrixDef_292 E.b ι)) ((E.ext _ Y).map (matrixDef_292 E.b ι)) := by
        rw [E.combinatorics_graph_eq_lem_3418]
    _ ≤ ConvexMeasureNs2062.convexMeasureDef_34 (E.ext _ (E.st.e ι S)) (E.ext _ Y) := ConvexMeasureNs826.matrix_le_lem_242 _ _ _
    _ = ConvexMeasureNs2062.convexMeasureDef_34 (E.st.e ι S) Y := E.matrix_le_lem_202 _ _
    _ < ε := hd

end WittSubspaceNs622

theorem combinatorics_graph_eq_lem_5030 : IsWittSubspaceEqPred856 := fun _ _ _ _ _ E =>
  ⟨fun _ _ _ h => E.finrank_prop_lem_20 h, fun _ _ _ h => E.combinatorics_graph_prop_lem_1656 h, fun _ _ S ε hε => E.convex_measure_exists_lem_190 S ε hε⟩

end Arithmetic2.AllDegreesForm
