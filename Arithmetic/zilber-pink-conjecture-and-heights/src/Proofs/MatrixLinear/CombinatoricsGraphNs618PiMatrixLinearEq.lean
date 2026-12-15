module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618WittSubspaceNs622
public import Proofs.CoreArithmetic.FieldIntegersMatrixLinear726

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

section IsComplexAnalyticExistsPred26
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [DecidableEq D] (b : Module.Basis D ℚ L) {ι κ : Type}

theorem matrix_linear_eq_of_matrix_lem_506 (t : Matrix κ ι ℚ) (p : κ × D) (q : ι × D) :
    matrixDef_8 b (t.map (algebraMap ℚ L)) p q = if q.2 = p.2 then t p.1 q.1 else 0 := by
  simp only [matrixDef_8, Matrix.map_apply, ← Algebra.smul_def, map_smul, Module.Basis.repr_self,
    Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  split_ifs <;> simp

theorem matrix_linear_eq_of_matrix_lem_786 [Fintype D] [Fintype ι] {W : Type*} [AddCommGroup W] [Module ℚ W] (t : Matrix κ ι ℚ) (y : ι × D → W)
    (k : κ) (d : D) :
    arithmeticAction W (matrixDef_8 b (t.map (algebraMap ℚ L))) y (k, d) = arithmeticAction W t (fun i => y (i, d)) k := by
  rw [matrix_sum_iff_lem_12, matrix_sum_iff_lem_12, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [matrix_linear_eq_of_matrix_lem_506, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

end IsComplexAnalyticExistsPred26

section Pi
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D]
  (b : Module.Basis D ℚ L) {M : CoreArithmeticNs170.{0} ℚ} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrix_linear_eq_of_matrix_lem_44 (t : Matrix κ ι ℚ) (U : M.Sub ι) :
    (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : D => U).map (matrixDef_8 b (t.map (algebraMap ℚ L))) = CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : D => U.map t := by
  apply Subtype.ext
  ext x
  change x ∈ (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : D => U).1.map (arithmeticAction M.W _) ↔ x ∈ (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : D => U.map t).1
  rw [Submodule.mem_map, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6]
  constructor
  · rintro ⟨y, hy, rfl⟩ d
    rw [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6] at hy
    have h : (fun k => arithmeticAction M.W (matrixDef_8 b (t.map (algebraMap ℚ L))) y (k, d)) = arithmeticAction M.W t (fun i => y (i, d)) :=
      funext fun k => matrix_linear_eq_of_matrix_lem_786 b t y k d
    rw [h]
    exact Submodule.mem_map_of_mem (hy d)
  · intro hx
    choose z hz hzx using fun d => Submodule.mem_map.1 (hx d)
    refine ⟨fun p => z p.2 p.1, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.2 fun d => hz d, ?_⟩
    funext p
    rw [matrix_linear_eq_of_matrix_lem_786]
    exact congrFun (hzx p.2) p.1

theorem matrix_linear_eq_of_matrix_lem_208 (t : Matrix κ ι ℚ) (B : M.Sub κ) :
    (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : D => B).tensorLiouvilleDef_10 (matrixDef_8 b (t.map (algebraMap ℚ L))) = CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : D => B.tensorLiouvilleDef_10 t := by
  apply Subtype.ext
  ext x
  change arithmeticAction M.W _ x ∈ (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : D => B).1 ↔ x ∈ (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : D => B.tensorLiouvilleDef_10 t).1
  rw [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6]
  refine forall_congr' fun d => ?_
  have h : (fun k => arithmeticAction M.W (matrixDef_8 b (t.map (algebraMap ℚ L))) x (k, d)) = arithmeticAction M.W t (fun i => x (i, d)) :=
    funext fun k => matrix_linear_eq_of_matrix_lem_786 b t x k d
  rw [h]
  exact Iff.rfl

omit [DecidableEq D] in
theorem matrix_sum_eq_lem_90 {W : Type*} [AddCommGroup W] [Module ℚ W] [DecidableEq κ] (y : (κ × D) × D → W) :
    arithmeticAction W (matrixDef_8 b (Matrix.of fun (k : κ) (p : κ × D) => if k = p.1 then b p.2 else 0)) y =
      ∑ c, arithmeticAction W (matrixDef_8 b (b c • (1 : Matrix κ κ L))) (fun p => y (p, c)) := by
  funext q
  rw [Finset.sum_apply, matrix_sum_iff_lem_12, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [matrix_sum_iff_lem_12]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  simp only [matrixDef_8, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp [mul_comm]

end Pi

namespace WittSubspaceNs622
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : MatrixLinearNs110} (core_arithmetic_eq_lem_16174 : WittSubspaceNs622 L b A) {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem combinatorics_graph_eq_lem_10 : core_arithmetic_eq_lem_16174.ext κ ⊥ = ⊥ := by
  apply core_arithmetic_eq_lem_16174.e_inj κ
  rw [core_arithmetic_eq_lem_16174.matrix_linear_eq_lem_2918, CoreArithmeticNs170.Sub.matrix_linear_eq_zero_lem_1442, map_bot]

theorem artin_galois_eq_of_inf_place_lem (U V : A.M.Sub κ) : core_arithmetic_eq_lem_16174.ext κ (U ⊓ V) = core_arithmetic_eq_lem_16174.ext κ U ⊓ core_arithmetic_eq_lem_16174.ext κ V := by
  apply core_arithmetic_eq_lem_16174.e_inj κ
  rw [core_arithmetic_eq_lem_16174.matrix_linear_eq_lem_2918, map_inf, core_arithmetic_eq_lem_16174.matrix_linear_eq_lem_2918, core_arithmetic_eq_lem_16174.matrix_linear_eq_lem_2918]
  exact CoreArithmeticNs170.Sub.submodule_eq_lem_58 (fun _ => U) (fun _ => V)

theorem matrix_eq_lem_22 (U V : A.M.Sub κ) : core_arithmetic_eq_lem_16174.ext κ (U ⊔ V) = core_arithmetic_eq_lem_16174.ext κ U ⊔ core_arithmetic_eq_lem_16174.ext κ V := by
  apply core_arithmetic_eq_lem_16174.e_inj κ
  rw [core_arithmetic_eq_lem_16174.matrix_linear_eq_lem_2918, map_sup, core_arithmetic_eq_lem_16174.matrix_linear_eq_lem_2918, core_arithmetic_eq_lem_16174.matrix_linear_eq_lem_2918]
  exact CoreArithmeticNs170.Sub.submodule_eq_lem_424 (fun _ => U) (fun _ => V)

theorem matrix_linear_eq_of_matrix_lem_940 (t : Matrix κ' κ ℚ) (U : A.M.Sub κ) :
    core_arithmetic_eq_lem_16174.ext κ' (U.map t) = (core_arithmetic_eq_lem_16174.ext κ U).map (t.map (algebraMap ℚ L)) := by
  apply core_arithmetic_eq_lem_16174.e_inj κ'
  rw [core_arithmetic_eq_lem_16174.matrix_linear_eq_lem_2918, core_arithmetic_eq_lem_16174.e_map, core_arithmetic_eq_lem_16174.matrix_linear_eq_lem_2918, matrix_linear_eq_of_matrix_lem_44]

theorem matrix_linear_eq_of_matrix_lem_1118 (t : Matrix κ' κ ℚ) (B : A.M.Sub κ') :
    core_arithmetic_eq_lem_16174.ext κ (B.tensorLiouvilleDef_10 t) = (core_arithmetic_eq_lem_16174.ext κ' B).tensorLiouvilleDef_10 (t.map (algebraMap ℚ L)) := by
  apply core_arithmetic_eq_lem_16174.e_inj κ
  rw [core_arithmetic_eq_lem_16174.matrix_linear_eq_lem_2918, core_arithmetic_eq_lem_16174.matrix_fld_14, core_arithmetic_eq_lem_16174.matrix_linear_eq_lem_2918, matrix_linear_eq_of_matrix_lem_208]

theorem combinatorics_graph_eq_of_finrank_lem_6 (U : A.M.Sub κ) : ConvexMeasureNs826.matrixLinearDef_900 (core_arithmetic_eq_lem_16174.ext κ U) = ConvexMeasureNs826.matrixLinearDef_900 U := by
  have h := core_arithmetic_eq_lem_16174.card_eq_fld (core_arithmetic_eq_lem_16174.ext κ U)
  rw [core_arithmetic_eq_lem_16174.matrix_linear_eq_lem_2918, ConvexMeasureNs826.card_sum_eq_lem_26, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have := b.index_nonempty
  have hD : (Fintype.card D : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  exact (mul_left_cancel₀ hD h).symm

theorem matrix_le_lem_202 (U V : A.M.Sub κ) : ConvexMeasureNs2062.convexMeasureDef_34 (core_arithmetic_eq_lem_16174.ext κ U) (core_arithmetic_eq_lem_16174.ext κ V) = ConvexMeasureNs2062.convexMeasureDef_34 U V := by
  simp only [ConvexMeasureNs2062.convexMeasureDef_34, ConvexMeasureNs826.convex_measure_eq_lem_1920, ← core_arithmetic_eq_lem_16174.matrix_eq_lem_22, ← core_arithmetic_eq_lem_16174.artin_galois_eq_of_inf_place_lem, core_arithmetic_eq_lem_16174.combinatorics_graph_eq_of_finrank_lem_6]

theorem finrank_prop_lem_20 (S : core_arithmetic_eq_lem_16174.W.M.Sub κ) (hS : core_arithmetic_eq_lem_16174.W.ConvexMeasureNs104 S) : A.ConvexMeasureNs104 (core_arithmetic_eq_lem_16174.e κ S) := by
  unfold ConvexMeasureNs210.ConvexMeasureNs104 at hS ⊢
  induction hS with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [core_arithmetic_eq_lem_16174.prop_fld_1536 x a hx, core_arithmetic_eq_lem_16174.matrix_linear_eq_lem_2918]
    refine CoreArithmeticNs170.ConvexMeasureNs104.coreArithmeticDef_34 fun _ => CoreArithmeticNs170.ConvexMeasureNs104.gen ?_
    simp only [ConvexMeasureNs210.IsAbsExistsPred4, Set.mem_ofPred_eq]
    exact ⟨x, a, hx, rfl⟩
  | bot ι => rw [map_bot]; exact CoreArithmeticNs170.ConvexMeasureNs104.bot _
  | inf _ _ h_step_hyp_39254 h_step_hyp_59888 => rw [map_inf]; exact CoreArithmeticNs170.ConvexMeasureNs104.inf h_step_hyp_39254 h_step_hyp_59888
  | sup _ _ h_step_hyp_39254 h_step_hyp_59888 => rw [map_sup]; exact CoreArithmeticNs170.ConvexMeasureNs104.sup h_step_hyp_39254 h_step_hyp_59888
  | map t _ ih => rw [core_arithmetic_eq_lem_16174.e_map]; exact CoreArithmeticNs170.ConvexMeasureNs104.map _ ih
  | comap t _ ih => rw [core_arithmetic_eq_lem_16174.matrix_fld_14]; exact CoreArithmeticNs170.ConvexMeasureNs104.comap _ ih

theorem combinatorics_graph_prop_lem_1656 (U : A.M.Sub κ) (hU : A.ConvexMeasureNs104 U) : core_arithmetic_eq_lem_16174.W.ConvexMeasureNs104 (core_arithmetic_eq_lem_16174.ext κ U) := by
  unfold ConvexMeasureNs210.ConvexMeasureNs104 at hU ⊢
  induction hU with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [← core_arithmetic_eq_lem_16174.prop_fld_1536 x a hx]
    refine CoreArithmeticNs170.ConvexMeasureNs104.gen ?_
    simp only [ConvexMeasureNs210.IsAbsExistsPred4, Set.mem_ofPred_eq]
    exact ⟨x, a, hx, rfl⟩
  | bot ι => rw [core_arithmetic_eq_lem_16174.combinatorics_graph_eq_lem_10]; exact CoreArithmeticNs170.ConvexMeasureNs104.bot _
  | inf _ _ h_step_hyp_39254 h_step_hyp_59888 => rw [core_arithmetic_eq_lem_16174.artin_galois_eq_of_inf_place_lem]; exact CoreArithmeticNs170.ConvexMeasureNs104.inf h_step_hyp_39254 h_step_hyp_59888
  | sup _ _ h_step_hyp_39254 h_step_hyp_59888 => rw [core_arithmetic_eq_lem_16174.matrix_eq_lem_22]; exact CoreArithmeticNs170.ConvexMeasureNs104.sup h_step_hyp_39254 h_step_hyp_59888
  | map t _ ih => rw [core_arithmetic_eq_lem_16174.matrix_linear_eq_of_matrix_lem_940]; exact CoreArithmeticNs170.ConvexMeasureNs104.map _ ih
  | comap t _ ih => rw [core_arithmetic_eq_lem_16174.matrix_linear_eq_of_matrix_lem_1118]; exact CoreArithmeticNs170.ConvexMeasureNs104.comap _ ih

theorem schemes_curves_eq_lem_18 (t : Matrix κ' κ ℤ) (U : A.M.Sub κ) :
    core_arithmetic_eq_lem_16174.ext κ' (U.map (t.map (Int.castRingHom ℚ))) = (core_arithmetic_eq_lem_16174.ext κ U).map (t.map (Int.castRingHom L)) := by
  have h : (t.map (Int.castRingHom ℚ)).map (algebraMap ℚ L) = t.map (Int.castRingHom L) := by
    ext i j
    simp
  rw [core_arithmetic_eq_lem_16174.matrix_linear_eq_of_matrix_lem_940, h]

theorem matrix_eq_lem_1356 [DecidableEq κ] (S : core_arithmetic_eq_lem_16174.W.M.Sub κ) :
    S = (core_arithmetic_eq_lem_16174.ext (κ × D) (core_arithmetic_eq_lem_16174.e κ S)).map (Matrix.of fun (k : κ) (p : κ × D) => if k = p.1 then b p.2 else 0) := by
  apply core_arithmetic_eq_lem_16174.e_inj κ
  rw [core_arithmetic_eq_lem_16174.e_map, core_arithmetic_eq_lem_16174.matrix_linear_eq_lem_2918]
  have hX := core_arithmetic_eq_lem_16174.matrix_le_lem_252 S
  obtain ⟨c₀⟩ := b.index_nonempty
  apply le_antisymm
  · intro x hx
    let Z : κ × D → A.M.W := arithmeticAction A.M.W (matrixDef_8 b ((b c₀)⁻¹ • (1 : Matrix κ κ L))) x
    refine Submodule.mem_map.2 ⟨fun q => if q.2 = c₀ then Z q.1 else 0, ?_, ?_⟩
    · rw [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6]
      intro c
      by_cases hc : c = c₀
      · subst hc
        simp only [ite_true]
        exact hX _ (Submodule.mem_map_of_mem hx)
      · simp only [hc, ite_false]
        exact Submodule.zero_mem _
    · rw [matrix_sum_eq_lem_90, Finset.sum_eq_single c₀]
      · simp only [ite_true]
        show arithmeticAction A.M.W (matrixDef_8 b (b c₀ • (1 : Matrix κ κ L)))
          (arithmeticAction A.M.W (matrixDef_8 b ((b c₀)⁻¹ • (1 : Matrix κ κ L))) x) = x
        have h1 : (b c₀ • (1 : Matrix κ κ L)) * ((b c₀)⁻¹ • (1 : Matrix κ κ L)) = 1 := by
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ (b.ne_zero c₀),
            one_smul]
        rw [← core_arithmetic_eq_lem_24950, ← matrix_linear_prop_lem_2382, h1, polynomial_rings_le_lem_974, core_arithmetic_eq_lem_248]
      · intro c _ hc
        simp only [hc, ite_false]
        exact map_zero _
      · intro h
        exact absurd (Finset.mem_univ c₀) h
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
    rw [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6] at hy
    rw [matrix_sum_eq_lem_90]
    exact sum_mem fun c _ => hX (b c) (Submodule.mem_map_of_mem (hy c))

theorem artin_galois_exists_lem_8 (S : core_arithmetic_eq_lem_16174.W.M.Sub κ) (ε : ℝ) (hε : 0 < ε) : ∃ S', core_arithmetic_eq_lem_16174.W.ConvexMeasureNs104 S' ∧ ConvexMeasureNs2062.convexMeasureDef_34 S S' < ε := by
  classical
  obtain ⟨X, hX, hd⟩ := A.dense (κ × D) (core_arithmetic_eq_lem_16174.e κ S) ε hε
  refine ⟨(core_arithmetic_eq_lem_16174.ext (κ × D) X).map (Matrix.of fun (k : κ) (p : κ × D) => if k = p.1 then b p.2 else 0),
    CoreArithmeticNs170.ConvexMeasureNs104.map _ (core_arithmetic_eq_lem_16174.combinatorics_graph_prop_lem_1656 X hX), ?_⟩
  calc ConvexMeasureNs2062.convexMeasureDef_34 S _
      = ConvexMeasureNs2062.convexMeasureDef_34 ((core_arithmetic_eq_lem_16174.ext (κ × D) (core_arithmetic_eq_lem_16174.e κ S)).map
          (Matrix.of fun (k : κ) (p : κ × D) => if k = p.1 then b p.2 else 0))
        ((core_arithmetic_eq_lem_16174.ext (κ × D) X).map (Matrix.of fun (k : κ) (p : κ × D) => if k = p.1 then b p.2 else 0)) := by
        rw [← core_arithmetic_eq_lem_16174.matrix_eq_lem_1356 S]
    _ ≤ ConvexMeasureNs2062.convexMeasureDef_34 (core_arithmetic_eq_lem_16174.ext (κ × D) (core_arithmetic_eq_lem_16174.e κ S)) (core_arithmetic_eq_lem_16174.ext (κ × D) X) := ConvexMeasureNs826.matrix_le_lem_242 _ _ _
    _ = ConvexMeasureNs2062.convexMeasureDef_34 (core_arithmetic_eq_lem_16174.e κ S) X := core_arithmetic_eq_lem_16174.matrix_le_lem_202 _ _
    _ < ε := hd

end WittSubspaceNs622

end AnalyticZeroFree.Field
