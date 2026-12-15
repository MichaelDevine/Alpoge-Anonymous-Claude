import Proofs.WittSubspace.AllDegreesFormLinIndepEq
import Proofs.MatrixLinear.CoreArithmeticBlocksNs2BlocksMatrixEq2208
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs226Part2

open scoped NNReal ENNReal BigOperators Kronecker
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module WittSubspaceNs70

section Stable
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽}
  {M : ConvexMeasureNs826.{0} ℚ} {N : ConvexMeasureNs826.{0} 𝔽}

private theorem matrix_eq_lem_1772 {ι : Type} [DecidableEq ι] (a : 𝔽) :
    lin_indep_eq_lem b (a • (1 : Matrix ι ι 𝔽)) = (1 : Matrix ι ι ℚ) ⊗ₖ Algebra.leftMulMatrix b a := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  by_cases h : k = i
  · subst h
    simp [lin_indep_eq_lem]
  · simp [lin_indep_eq_lem, h]

private theorem matrix_linear_eq_lem_3356 {ι κ : Type} (f : κ → ι) :
    lin_indep_eq_lem b (IsCoreArithmeticExistsPred526 𝔽 f) = IsCoreArithmeticExistsPred526 ℚ fun p : κ × n => (f p.1, p.2) := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  by_cases h : i = f k
  · subst h
    by_cases h' : l' = l
    · subst h'
      simp [lin_indep_eq_lem, IsCoreArithmeticExistsPred526]
    · simp [lin_indep_eq_lem, IsCoreArithmeticExistsPred526, h', Matrix.one_apply_ne (Ne.symm h')]
  · simp [lin_indep_eq_lem, IsCoreArithmeticExistsPred526, h]

private theorem matrix_linear_eq_of_matrix_lem_668 {ι : Type} [Fintype ι] [DecidableEq ι] (U : M.Sub ι) (a : 𝔽) :
    (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : n => U).map (lin_indep_eq_lem b (a • (1 : Matrix ι ι 𝔽))) ≤ CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : n => U := by
  rw [matrix_eq_lem_1772]
  exact CoreArithmeticBlocksNs2.core_arithmetic_eq_of_matrix_lem_536 _ U

omit [Algebra ℚ 𝔽] in
private theorem matrix_le_lem_212 {ι : Type} [Fintype ι] [DecidableEq ι] (S : N.Sub ι) (a : 𝔽) :
    S.map (a • (1 : Matrix ι ι 𝔽)) ≤ S := by
  rintro _ ⟨x, hx, rfl⟩
  rw [convex_measure_eq_lem_5700, core_arithmetic_eq_lem_248]
  exact S.1.smul_mem a hx

omit [DecidableEq n] in
private theorem matrix_card_ne_zero_lem [Nonempty n] : (Fintype.card n : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.2 Fintype.card_ne_zero

namespace MatrixLinearStableNs
variable (st : MatrixLinearStableNs b M N) [Nonempty n]

omit [Nonempty n] in
private theorem matrix_le_lem_252 {ι : Type} [Fintype ι] [DecidableEq ι] (S : N.Sub ι) (a : 𝔽) :
    (st.e ι S).map (lin_indep_eq_lem b (a • (1 : Matrix ι ι 𝔽))) ≤ st.e ι S := by
  rw [← st.map]
  exact OrderHomClass.mono _ (matrix_le_lem_212 S a)

include st in
private theorem matrix_linear_iff_lem_976 {ι : Type} [Fintype ι] {S T : N.Sub ι} : st.e ι S ≤ st.e ι T ↔ S ≤ T := by
  refine ⟨fun h => ?_, fun h => OrderHomClass.mono _ h⟩
  have l : ConvexMeasureNs826.matrixLinearDef_900 (S ⊓ T) = ConvexMeasureNs826.matrixLinearDef_900 S := by
    have e := congrArg ConvexMeasureNs826.matrixLinearDef_900 (show st.e ι (S ⊓ T) = st.e ι S by rw [map_inf, inf_eq_left.2 h])
    rw [st.matrixLinearDef_900, st.matrixLinearDef_900] at e
    exact mul_left_cancel₀ (matrix_card_ne_zero_lem (n := n)) e
  rcases (inf_le_left : S ⊓ T ≤ S).lt_or_eq with lt | eq
  · exact absurd l (ConvexMeasureNs826.tendsto_mono_exists_lem_2 lt).ne
  · exact inf_eq_left.1 eq

private theorem inj_eq_lem_460 {ι : Type} [Fintype ι] : Function.Injective (st.e ι) := fun _ _ h =>
  le_antisymm (st.matrix_linear_iff_lem_976.1 h.le) (st.matrix_linear_iff_lem_976.1 h.ge)

open Classical in
private def lift {ι : Type} [Fintype ι] (S : M.Sub (ι × n)) : N.Sub ι :=
  if h : ∃ T, st.e ι T = S then h.choose else ⊥

omit [Nonempty n] in
private theorem mvpoly_poly_eq_lem_790 {ι : Type} [Fintype ι] {S : M.Sub (ι × n)} (h : ∃ T, st.e ι T = S) :
    st.e ι (st.lift S) = S := by
  simp only [lift, h, ↓reduceDIte]
  exact h.choose_spec

omit [Nonempty n] in
private theorem matrix_linear_exists_lem_444 {ι : Type} [Fintype ι] (U : M.Sub ι) : ∃ T, st.e ι T = CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : n => U := by
  classical exact st.combinatorics_graph_eq_lem_462 _ (matrix_linear_eq_of_matrix_lem_668 U)

omit [Nonempty n] in
private theorem artin_galois_eq_lem_14 (φ : M.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170) {ι : Type} [Fintype ι] (S : N.Sub ι) :
    ∃ T, st.e ι T = φ.app _ (st.e ι S) := by
  classical
  refine st.combinatorics_graph_eq_lem_462 _ fun a => ?_
  rw [← φ.core_arithmetic_eq_lem_4674]
  exact φ.mono (st.matrix_le_lem_252 S a)

private def extend_2 (ι : Type) [Fintype ι] : M.Sub ι →o N.Sub ι where
  toFun U := st.lift (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : n => U)
  monotone' U V h := st.matrix_linear_iff_lem_976.1 (by
    rw [st.mvpoly_poly_eq_lem_790 (st.matrix_linear_exists_lem_444 U), st.mvpoly_poly_eq_lem_790 (st.matrix_linear_exists_lem_444 V)]
    exact CoreArithmeticNs170.Sub.matrix_linear_le_lem_38 fun _ => h)

private theorem matrix_linear_eq_lem_2764 {ι : Type} [Fintype ι] (U : M.Sub ι) :
    st.e ι (st.extend_2 ι U) = CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : n => U :=
  st.mvpoly_poly_eq_lem_790 (st.matrix_linear_exists_lem_444 U)

private def matrixLinearDef_324 (φ : M.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170) (ι : Type) [Fintype ι] (S : N.Sub ι) : N.Sub ι :=
  st.lift (φ.app _ (st.e ι S))

omit [Nonempty n] in
private theorem matrix_linear_eq_lem_6438 (φ : M.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170) {ι : Type} [Fintype ι] (S : N.Sub ι) :
    st.e ι (st.matrixLinearDef_324 φ ι S) = φ.app _ (st.e ι S) :=
  st.mvpoly_poly_eq_lem_790 (st.artin_galois_eq_lem_14 φ S)

private def convex_measure_le_lem_14 (φ : M.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170) : N.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170 where
  app ι _ :=
    { toFun := st.matrixLinearDef_324 φ ι
      map_sup' := fun S T => st.inj_eq_lem_460 (by simp only [map_sup, matrix_linear_eq_lem_6438])
      map_inf' := fun S T => st.inj_eq_lem_460 (by simp only [map_inf, matrix_linear_eq_lem_6438])
      map_top' := st.inj_eq_lem_460 (by simp only [map_top, matrix_linear_eq_lem_6438])
      map_bot' := st.inj_eq_lem_460 (by simp only [map_bot, matrix_linear_eq_lem_6438]) }
  core_arithmetic_eq_lem_4674 t S := st.inj_eq_lem_460 (by
    show st.e _ (st.matrixLinearDef_324 φ _ (S.map t)) = st.e _ ((st.matrixLinearDef_324 φ _ S).map t)
    simp only [st.map, matrix_linear_eq_lem_6438, φ.core_arithmetic_eq_lem_4674])
  matrix_fld_26 t S := st.inj_eq_lem_460 (by
    show st.e _ (st.matrixLinearDef_324 φ _ (S.tensorLiouvilleDef_10 t)) = st.e _ ((st.matrixLinearDef_324 φ _ S).tensorLiouvilleDef_10 t)
    simp only [st.comap, matrix_linear_eq_lem_6438, φ.matrix_fld_26])

private theorem matrix_linear_eq_lem_14114 (φ : M.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170) {ι : Type} [Fintype ι] (S : N.Sub ι) :
    st.e ι ((st.convex_measure_le_lem_14 φ).app ι S) = φ.app _ (st.e ι S) :=
  st.matrix_linear_eq_lem_6438 φ S

private def matrixLinearDef_30 {G : Type} [Group G] (a : CoreArithmeticNs170.ConvexMeasureNs1594 G M.toCoreArithmeticNs170)
    (hlg : ∀ g ι [Fintype ι] (S : M.Sub ι), ConvexMeasureNs826.matrixLinearDef_900 ((a.hom g).app ι S) = ConvexMeasureNs826.matrixLinearDef_900 S) : ConvexMeasureNs826.ConvexMeasureNs1594 G N where
  hom g := st.convex_measure_le_lem_14 (a.hom g)
  one ι _ S := st.inj_eq_lem_460 (by rw [matrix_linear_eq_lem_14114, a.one])
  mul g h ι _ S := st.inj_eq_lem_460 (by simp only [matrix_linear_eq_lem_14114, a.mul])
  matrixLinearDef_900 g ι _ S := mul_left_cancel₀ (matrix_card_ne_zero_lem (n := n)) (by rw [← st.matrixLinearDef_900, ← st.matrixLinearDef_900, matrix_linear_eq_lem_14114, hlg])

private theorem matrix_linear_eq_lem_5992 {ι : Type} [Fintype ι] (U : M.Sub ι) : ConvexMeasureNs826.matrixLinearDef_900 (st.extend_2 ι U) = ConvexMeasureNs826.matrixLinearDef_900 U := by
  refine mul_left_cancel₀ (matrix_card_ne_zero_lem (n := n)) ?_
  rw [← st.matrixLinearDef_900, matrix_linear_eq_lem_2764, ConvexMeasureNs826.card_sum_eq_lem_26]
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem matrix_linear_eq_lem_16 {ι : Type} [Fintype ι] : st.extend_2 ι ⊤ = ⊤ :=
  st.inj_eq_lem_460 (by rw [matrix_linear_eq_lem_2764, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_288, map_top])

private theorem matrix_linear_eq_lem_3118 {ι : Type} [Fintype ι] (U V : M.Sub ι) :
    st.extend_2 ι (U ⊓ V) = st.extend_2 ι U ⊓ st.extend_2 ι V :=
  st.inj_eq_lem_460 (by rw [map_inf (st.e ι), matrix_linear_eq_lem_2764, matrix_linear_eq_lem_2764, matrix_linear_eq_lem_2764]; exact CoreArithmeticNs170.Sub.submodule_eq_lem_58 (fun _ => U) fun _ => V)

private theorem matrix_linear_eq_lem_10300 {κ : Type} [Fintype κ] (U : κ → M.Sub Unit) :
    st.e (Unit × κ) (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun i => st.extend_2 Unit (U i)) = CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : n => CoreArithmeticNs170.Sub.coreArithmeticDef_34 U := by
  rw [CoreArithmeticNs170.Sub.submodule_eq_lem_2, map_finset_inf]
  simp only [Function.comp_def, st.comap, st.matrix_linear_eq_lem_2764, matrix_linear_eq_lem_3356]
  refine CoreArithmeticNs170.Sub.ext fun x => ?_
  simp only [CoreArithmeticNs170.Sub.matrix_eq_lem_854, Submodule.mem_finsetInf, Finset.mem_univ, forall_const,
    CoreArithmeticNs170.Sub.matrix_linear_iff_lem_450, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6, Function.comp_apply]
  exact forall_comm

private theorem card_eq_of_matrix_lem_24 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ 𝔽) (U : κ → M.Sub Unit) :
    (Fintype.card n : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun r => v r i) (st.extend_2 Unit (U i))) =
      ConvexMeasureNs826.matrixLinearDef_900 (⨆ p : κ × n, CoreArithmeticNs170.Sub.suppSumDef (fun r => lin_indep_eq_lem b v r p) (U p.1)) := by
  rw [ConvexMeasureNs826.matrix_eq_lem_654, ← st.matrixLinearDef_900, st.map, st.matrix_linear_eq_lem_10300]
  exact congrArg ConvexMeasureNs826.matrixLinearDef_900 (CoreArithmeticBlocksNs2.matrix_eq_lem_2972 b v U)

private theorem matrix_linear_prop_lem_30 (A : ConvexMeasureNs210 ℚ) (st : MatrixLinearStableNs b A.M N) :
    A.ConvexMeasureNs68 N (st.extend_2 Unit) (st.matrixLinearDef_30 A.act A.prop_fld_1460) where
  matrixLinearDef_900 := st.matrix_linear_eq_lem_5992
  top := st.matrix_linear_eq_lem_16
  act g S := st.inj_eq_lem_460 (by
    show st.e _ ((st.convex_measure_le_lem_14 (A.act.hom g)).app Unit (st.extend_2 Unit S)) = _
    rw [matrix_linear_eq_lem_14114, matrix_linear_eq_lem_2764, matrix_linear_eq_lem_2764, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_9818])
  pair _ _ _ _ a a' := by
    rw [← matrix_linear_eq_lem_3118, ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.convex_measure_eq_lem_1920, matrix_linear_eq_lem_5992]
  power := fun {_} c {_ _} _ _ v x a hx => mul_left_cancel₀ (matrix_card_ne_zero_lem (n := n)) (by
    rw [st.card_eq_of_matrix_lem_24, st.card_eq_of_matrix_lem_24]
    exact A.power c (lin_indep_eq_lem b v) (fun p => x p.1) (fun p => a p.1) fun p j => hx p.1 j)

end MatrixLinearStableNs
end Stable

theorem finrank_eq_lem_230 : IsFinrankEqPred6 := by
  intro schemes_curves_eq_lem_248 A 𝔽 _ _ ω
  let b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽 := Basis.localizationLocalization ℚ (nonZeroDivisors ℤ) 𝔽 ω
  have : Nonempty (Fin (finrank ℚ 𝔽)) := b.index_nonempty
  obtain ⟨N, ⟨st⟩⟩ := schemes_curves_eq_lem_248 𝔽 _ b A.M
  exact ⟨{ b := b
           b_eq := fun j => Basis.localizationLocalization_apply ℚ (nonZeroDivisors ℤ) 𝔽 ω j
           B := (MatrixLinearStableNs.matrix_linear_prop_lem_30 A st).convexMeasureDef_26
           st := st
           act := fun g _ _ S => st.matrix_linear_eq_lem_14114 (A.act.hom g) S
           ext := st.extend_2
           matrix_linear_eq_lem_2918 := fun _ _ U => st.matrix_linear_eq_lem_2764 U
           step := fun _ _ => rfl }⟩

end Arithmetic2.AllDegreesForm
