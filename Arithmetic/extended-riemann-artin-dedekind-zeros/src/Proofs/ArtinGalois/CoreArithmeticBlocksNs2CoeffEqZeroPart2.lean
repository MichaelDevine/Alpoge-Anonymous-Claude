module

public import Proofs.MatrixLinear.CoreArithmeticBlocksNs2HelpersComplexAnalytic134

@[expose] public section

open scoped BigOperators TensorProduct ENNReal
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticBlocksNs2
open CoreArithmeticNs170 ConvexMeasureNs826
universe u

variable {K K' : Type} [Field K] [Field K'] [Algebra K K'] {ι κ : Type}

theorem coeff_eq_zero_of_mvpoly_poly_lem_50 [Algebra.IsAlgebraic K K'] [Finite ι] [Finite κ] (t : Matrix κ ι K')
    (F₀ : IntermediateField K K') [FiniteDimensional K F₀] :
    ∃ (F : IntermediateField K K') (_ : FiniteDimensional K F) (s : Matrix κ ι F),
      F₀ ≤ F ∧ s.map F.val = t := by
  let E := IntermediateField.adjoin K (Set.range fun p : κ × ι => t p.1 p.2)
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  refine ⟨F₀ ⊔ E, inferInstance, Matrix.of fun k i => ⟨t k i, (le_sup_right : E ≤ F₀ ⊔ E)
    (IntermediateField.subset_adjoin K _ ⟨(k, i), rfl⟩)⟩, le_sup_left, rfl⟩

def IsTendstoExistsPred6 (M : CoreArithmeticNs170.{u} K) (S : Submodule K' (ι → K' ⊗[K] M.W)) : Prop :=
  ∃ (F : IntermediateField K K') (n : Type) (_ : Fintype n) (_ : DecidableEq n)
    (b : Module.Basis n K F) (X : M.Sub (ι × n)), ArtinGaloisNs2940 b S X

theorem ArtinGaloisNs2940.artin_galois_prop_of_submodule_lem_10 {M : CoreArithmeticNs170.{u} K} {F : IntermediateField K K'} {n : Type} [Fintype n]
    [DecidableEq n] {b : Module.Basis n K F} {S : Submodule K' (ι → K' ⊗[K] M.W)}
    {X : M.Sub (ι × n)} (h : ArtinGaloisNs2940 b S X) :
    IsTendstoExistsPred6 M S := ⟨F, n, inferInstance, inferInstance, b, X, h⟩

variable {M : ConvexMeasureNs826.{u} K} [Fintype ι] [Fintype κ]

theorem card_lt_lem {F n : Type} [Field F] [Algebra K F] [Fintype n] (b : Module.Basis n K F) :
    (0 : ℝ) < Fintype.card n :=
  Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr b.index_nonempty)

private theorem card_eq_of_submodule_lem_2 {S : Submodule K' (ι → K' ⊗[K] M.W)} {F E : IntermediateField K K'}
    {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {b : Module.Basis n K F}
    {c : Module.Basis m K E} {X : M.Sub (ι × n)} {Y : M.Sub (ι × m)} (hX : ArtinGaloisNs2940 b S X)
    (hY : ArtinGaloisNs2940 c S Y) : (Fintype.card m : ℝ) * matrixLinearDef_900 X = Fintype.card n * matrixLinearDef_900 Y := by
  have := Module.Finite.of_basis b
  have := Module.Finite.of_basis c
  have d := Module.finBasis K ↥(F ⊔ E)
  obtain ⟨Z, IsConvexMeasureExistsPred82, e₁⟩ := hX.up (IntermediateField.inclusion le_sup_left) (fun _ => rfl) d
  obtain ⟨Z', hZ', e₂⟩ := hY.up (IntermediateField.inclusion le_sup_right) (fun _ => rfl) d
  cases IsConvexMeasureExistsPred82.core_arithmetic_exists_lem_10 hZ'
  refine mul_left_cancel₀ (card_lt_lem d).ne' ?_
  linear_combination (-(Fintype.card m : ℝ)) * e₁ + (Fintype.card n : ℝ) * e₂

theorem tendsto_surj_exists_lem (S : Submodule K' (ι → K' ⊗[K] M.W)) : ∃ r : ℝ,
    ∀ (F : IntermediateField K K') (n : Type) [Fintype n] [DecidableEq n] (b : Module.Basis n K F)
      (X : M.Sub (ι × n)), ArtinGaloisNs2940 b S X → matrixLinearDef_900 X = Fintype.card n * r := by
  by_cases hS : IsTendstoExistsPred6 M.toCoreArithmeticNs170 S
  · obtain ⟨F₁, n₁, _, _, b₁, X₁, h₁⟩ := hS
    refine ⟨matrixLinearDef_900 X₁ / Fintype.card n₁, fun F n _ _ b X h => ?_⟩
    rw [mul_div_assoc', eq_div_iff (card_lt_lem b₁).ne']
    linear_combination -card_eq_of_submodule_lem_2 h₁ h
  · exact ⟨0, fun F n _ _ b X h => (hS h.artin_galois_prop_of_submodule_lem_10).elim⟩

def mvpolyPolySuppDef (S : Submodule K' (ι → K' ⊗[K] M.W)) : ℝ := (tendsto_surj_exists_lem S).choose

theorem ArtinGaloisNs2940.matrix_linear_eq_lem_11716 {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n]
    {b : Module.Basis n K F}
    {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)} (h : ArtinGaloisNs2940 b S X) :
    matrixLinearDef_900 X = Fintype.card n * mvpolyPolySuppDef S :=
  (tendsto_surj_exists_lem S).choose_spec F n b X h

private theorem submodule_eq_lem_82 {M : CoreArithmeticNs170.{u} K} : IsTendstoExistsPred6 M (⊥ : Submodule K' (ι → K' ⊗[K] M.W)) :=
  (ArtinGaloisNs2940.IsWittSubspaceLePred2 (M := M) (ι := ι) (Module.finBasis K (⊥ : IntermediateField K K'))).artin_galois_prop_of_submodule_lem_10

variable [Algebra.IsAlgebraic K K']

theorem CoreArithmeticStruct82 {S : Submodule K' (ι → K' ⊗[K] M.W)} {T : Submodule K' (κ → K' ⊗[K] M.W)}
    (hS : IsTendstoExistsPred6 M.toCoreArithmeticNs170 S) (hT : IsTendstoExistsPred6 M.toCoreArithmeticNs170 T) (t : Matrix κ ι K') :
    ∃ (F : IntermediateField K K') (n : Type) (_ : Fintype n) (_ : DecidableEq n)
      (b : Module.Basis n K F) (X : M.Sub (ι × n)) (Y : M.Sub (κ × n)) (s : Matrix κ ι F),
      ArtinGaloisNs2940 b S X ∧ ArtinGaloisNs2940 b T Y ∧ s.map (algebraMap F K') = t := by
  obtain ⟨F₁, n₁, _, _, b₁, X₁, h₁⟩ := hS
  obtain ⟨F₂, n₂, _, _, b₂, Y₁, h₂⟩ := hT
  have := Module.Finite.of_basis b₁
  have := Module.Finite.of_basis b₂
  obtain ⟨F, hF, s, hle, hs⟩ := coeff_eq_zero_of_mvpoly_poly_lem_50 t (F₁ ⊔ F₂)
  have d := Module.finBasis K F
  obtain ⟨X, hX, -⟩ := h₁.up (IntermediateField.inclusion (le_sup_left.trans hle)) (fun _ => rfl) d
  obtain ⟨Y, hY, -⟩ := h₂.up (IntermediateField.inclusion (le_sup_right.trans hle)) (fun _ => rfl) d
  exact ⟨F, _, inferInstance, inferInstance, d, X, Y, s, hX, hY, hs⟩

omit [Algebra.IsAlgebraic K K'] in
theorem abs_eq_lem_1530 {M : CoreArithmeticNs170.{u} K} (A : M.Sub ι) : IsTendstoExistsPred6 M (complexAnalyticDef_134 K' A.1) :=
  (ArtinGaloisNs2940.complexAnalyticDef_134 (Module.finBasis K (⊥ : IntermediateField K K')) A).artin_galois_prop_of_submodule_lem_10

theorem abs_eq_lem_1420 (M : ConvexMeasureNs826.{u} K) : SubmoduleStruct54 K' (K' ⊗[K] M.W) fun _ => {S | IsTendstoExistsPred6 M.toCoreArithmeticNs170 S} where
  bot_mem _ := submodule_eq_lem_82
  inf_mem hA hB := by
    obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := CoreArithmeticStruct82 (M := M) hA hB (0 : Matrix _ _ K')
    exact (hX.convex_measure_prop_lem_8 hY).artin_galois_prop_of_submodule_lem_10
  sup_mem hA hB := by
    obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := CoreArithmeticStruct82 (M := M) hA hB (0 : Matrix _ _ K')
    exact (hX.abs_eq_lem_14 hY).artin_galois_prop_of_submodule_lem_10
  map_mem t _ hA := by
    obtain ⟨F, n, _, _, b, X, Y, s, hX, -, rfl⟩ := CoreArithmeticStruct82 (M := M) hA submodule_eq_lem_82 t
    exact (hX.map s).artin_galois_prop_of_submodule_lem_10
  polynomial_rings_mem_lem_380 t _ hB := by
    obtain ⟨F, n, _, _, b, X, Y, s, -, hY, rfl⟩ := CoreArithmeticStruct82 (M := M) submodule_eq_lem_82 hB t
    exact (hY.tensorLiouvilleDef_10 s).artin_galois_prop_of_submodule_lem_10

variable (K') in
def IsAbsLePred134 (M : ConvexMeasureNs826.{u} K) : CoreArithmeticNs170.{u} K' :=
  CoreArithmeticNs170.convexMeasureDef_16 (K' ⊗[K] M.W) (fun _ => {S | IsTendstoExistsPred6 M.toCoreArithmeticNs170 S}) (abs_eq_lem_1420 M)

theorem artin_galois_le_lem_924 {S T : (IsAbsLePred134 K' M).Sub ι} (h : S ≤ T) : mvpolyPolySuppDef (M := M) S.1 ≤ mvpolyPolySuppDef (M := M) T.1 := by
  obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := CoreArithmeticStruct82 (M := M) S.2 T.2 (0 : Matrix ι ι K')
  have h' := tendsto_mono_exists_lem_2.monotone ((hX.val_iff_lem hY).mp h)
  rw [hX.matrix_linear_eq_lem_11716, hY.matrix_linear_eq_lem_11716] at h'
  exact le_of_mul_le_mul_left h' (card_lt_lem b)

theorem artin_galois_prop_of_matrix_lem_32 (t : Matrix κ ι K') (S : (IsAbsLePred134 K' M).Sub ι) (T : (IsAbsLePred134 K' M).Sub κ) :
    mvpolyPolySuppDef (M := M) (S.map t ⊔ T).1 - mvpolyPolySuppDef (M := M) T.1 =
      mvpolyPolySuppDef (M := M) S.1 - mvpolyPolySuppDef (M := M) (S ⊓ T.tensorLiouvilleDef_10 t).1 := by
  obtain ⟨F, n, _, _, b, X, Y, s, hX, hY, rfl⟩ := CoreArithmeticStruct82 (M := M) S.2 T.2 t
  have e₁ : matrixLinearDef_900 (M := M) (X.map (matrixMatrixDef_180 b s) ⊔ Y) =
      Fintype.card n * mvpolyPolySuppDef (M := M) (S.map (s.map (algebraMap F K')) ⊔ T).1 :=
    ((hX.map s).abs_eq_lem_14 hY).matrix_linear_eq_lem_11716
  have e₄ : matrixLinearDef_900 (M := M) (X ⊓ Y.tensorLiouvilleDef_10 (matrixMatrixDef_180 b s)) =
      Fintype.card n * mvpolyPolySuppDef (M := M) (S ⊓ T.tensorLiouvilleDef_10 (s.map (algebraMap F K'))).1 :=
    (hX.convex_measure_prop_lem_8 (hY.tensorLiouvilleDef_10 s)).matrix_linear_eq_lem_11716
  have key := congrArg ENNReal.toReal (M.rel_map (matrixMatrixDef_180 b s) X Y)
  rw [core_arithmetic_eq_lem_10086, core_arithmetic_eq_lem_10086] at key
  simp only [ConvexMeasureNs2062.rel, convex_measure_eq_lem_1920,
    inf_eq_right.mpr (le_sup_right : Y ≤ X.map (matrixMatrixDef_180 b s) ⊔ Y)] at key
  refine mul_left_cancel₀ (card_lt_lem b).ne' ?_
  linear_combination -e₁ + hY.matrix_linear_eq_lem_11716 + hX.matrix_linear_eq_lem_11716 - e₄ + key

theorem artin_galois_eq_lem_6516 (M : ConvexMeasureNs826.{u} K) : ConvexMeasureStruct74 (IsAbsLePred134 K' M)
    fun S T => ENNReal.ofReal (mvpolyPolySuppDef (M := M) S.1 - mvpolyPolySuppDef (M := M) (S ⊓ T).1) where
  convex_measure_eq_zero_lem_766 h := by simp only [inf_eq_left.mpr h, sub_self, ENNReal.ofReal_zero]
  prop_fld_2318 A B := by simp only [← inf_assoc, inf_idem]
  rel_add hCB hBA := by
    simp only [inf_eq_right.mpr (hCB.trans hBA), inf_eq_right.mpr hBA, inf_eq_right.mpr hCB]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (artin_galois_le_lem_924 hBA)) (sub_nonneg.mpr (artin_galois_le_lem_924 hCB))]
    congr 1
    ring
  rel_map t A B := by
    simp only [inf_eq_right.mpr (le_sup_right : B ≤ A.map t ⊔ B)]
    rw [artin_galois_prop_of_matrix_lem_32]

variable (K') in
def artinGaloisDef_190 (M : ConvexMeasureNs826.{u} K) : CoreArithmeticNs3730.{u} K' :=
  CoreArithmeticNs3730.convexMeasureDef_16 (IsAbsLePred134 K' M) (fun S T => ENNReal.ofReal (mvpolyPolySuppDef (M := M) S.1 - mvpolyPolySuppDef (M := M) (S ⊓ T).1))
    (artin_galois_eq_lem_6516 M)

variable (K') in
def artinGaloisDef_1052 (M : ConvexMeasureNs826.{u} K) (ι : Type) [Fintype ι] :
    BoundedLatticeHom (M.Sub ι) ((artinGaloisDef_190 K' M).toCoreArithmeticNs170.Sub ι) where
  toFun A := ⟨complexAnalyticDef_134 K' A.1, abs_eq_lem_1530 A⟩
  map_sup' A B := Subtype.ext (matrix_linear_eq_lem_6530 A B)
  map_inf' A B := Subtype.ext (submodule_eq_lem_248 A B)
  map_top' := Subtype.ext matrix_linear_eq_lem_11212
  map_bot' := Subtype.ext matrix_linear_eq_lem_4982

theorem artin_galois_eq_of_matrix_lem_100 (t : Matrix κ ι K) (A : M.Sub ι) :
    artinGaloisDef_1052 K' M κ (A.map t) = (artinGaloisDef_1052 K' M ι A).map (t.map (algebraMap K K')) :=
  Subtype.ext (matrix_linear_eq_of_matrix_lem_50 t A)

theorem artin_galois_eq_of_matrix_lem_50 (t : Matrix κ ι K) (B : M.Sub κ) :
    artinGaloisDef_1052 K' M ι (B.tensorLiouvilleDef_10 t) = (artinGaloisDef_1052 K' M κ B).tensorLiouvilleDef_10 (t.map (algebraMap K K')) :=
  Subtype.ext (matrix_linear_eq_of_matrix_lem_40 t B)

theorem card_eq_lem_146 {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n]
    {b : Module.Basis n K F}
    {S : (artinGaloisDef_190 K' M).toCoreArithmeticNs170.Sub ι} {X : M.Sub (ι × n)} (h : ArtinGaloisNs2940 b S.1 X) :
    Fintype.card n * ((artinGaloisDef_190 K' M).rel S ⊥).toReal = matrixLinearDef_900 X := by
  have d := Module.finBasis K (⊥ : IntermediateField K K')
  have h0 := (ArtinGaloisNs2940.IsWittSubspaceLePred2 (M := M.toCoreArithmeticNs170) (ι := ι) (K' := K') d).matrix_linear_eq_lem_11716
  rw [convex_measure_eq_zero_lem_754, zero_eq_mul] at h0
  replace h0 := h0.resolve_left (card_lt_lem d).ne'
  change _ * (ENNReal.ofReal (_ - mvpolyPolySuppDef (M := M) (S ⊓ ⊥).1)).toReal = _
  rw [inf_bot_eq, h.matrix_linear_eq_lem_11716, ENNReal.toReal_ofReal] <;> erw [h0]
  · ring
  · exact sub_nonneg.mpr (h0.ge.trans (artin_galois_le_lem_924 bot_le))

theorem card_eq_of_matrix_lem_18 {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n]
    (b : Module.Basis n K F)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    Fintype.card n * ((artinGaloisDef_190 K' M).rel ((artinGaloisDef_1052 K' M ι A).map (t.map F.val)) ⊥).toReal =
      matrixLinearDef_900 (M := M) ((Sub.coreArithmeticDef_34 fun _ : n => A).map (matrixMatrixDef_180 b t)) :=
  card_eq_lem_146 ((ArtinGaloisNs2940.complexAnalyticDef_134 b A).map t)

theorem artin_galois_eq_lem_8164 (A : M.Sub ι) : ((artinGaloisDef_190 K' M).rel (artinGaloisDef_1052 K' M ι A) ⊥).toReal = matrixLinearDef_900 A := by
  have b := Module.finBasis K (⊥ : IntermediateField K K')
  have h := card_eq_lem_146 (S := artinGaloisDef_1052 K' M ι A) (ArtinGaloisNs2940.complexAnalyticDef_134 b A)
  rw [card_sum_eq_lem_26, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact mul_left_cancel₀ (card_lt_lem b).ne' h

theorem MatrixStruct8 (S : (artinGaloisDef_190 K' M).toCoreArithmeticNs170.Sub ι) :
    ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ) (t : Matrix ι κ K'), S = (artinGaloisDef_1052 K' M κ A).map t := by
  classical
  obtain ⟨F, n, _, _, b, X, h⟩ : IsTendstoExistsPred6 M.toCoreArithmeticNs170 S.1 := S.2
  exact ⟨ι × n, inferInstance, X, (matrixDef_292 b ι).map (algebraMap F K'), Subtype.ext h.matrix_linear_eq_lem_5110⟩

theorem core_arithmetic_ne_of_matrix_lem (S T : (artinGaloisDef_190 K' M).toCoreArithmeticNs170.Sub ι) : (artinGaloisDef_190 K' M).rel S T ≠ ∞ :=
  ENNReal.ofReal_ne_top

end PlacedTensorLiouville.CoreArithmeticBlocksNs2
