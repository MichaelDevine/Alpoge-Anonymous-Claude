module

public import Proofs.MatrixLinear.CoreArithmeticBlocksNs2PPComplexAnalytic134

@[expose] public section

open scoped BigOperators TensorProduct ENNReal
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticBlocksNs2
open CoreArithmeticNs170 ConvexMeasureNs826
universe u

variable {K K' : Type} [Field K] [Field K'] [Algebra K K'] {ι κ : Type}

theorem coeff_eq_zero_of_mvpoly_poly_lem_50 [Algebra.IsAlgebraic K K'] [Finite ι] [Finite κ] (t : Matrix κ ι K')
    (F₀ : IntermediateField K K') [FiniteDimensional K F₀] :
    ∃ (F : IntermediateField K K') (_ : FiniteDimensional K F) (s : Matrix κ ι F), F₀ ≤ F ∧ s.map F.val = t := by
  let T : Set K' := Set.range fun p : κ × ι => t p.1 p.2
  have : FiniteDimensional K (IntermediateField.adjoin K T) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have mem : ∀ k i, t k i ∈ F₀ ⊔ IntermediateField.adjoin K T := fun k i =>
    (le_sup_right : _ ≤ F₀ ⊔ _) (IntermediateField.subset_adjoin K T ⟨(k, i), rfl⟩)
  exact ⟨F₀ ⊔ .adjoin K T, inferInstance, Matrix.of fun k i => ⟨t k i, mem k i⟩, le_sup_left, rfl⟩

def IsTendstoExistsPred6 (M : CoreArithmeticNs170.{u} K) (S : Submodule K' (ι → K' ⊗[K] M.W)) : Prop :=
  ∃ (F : IntermediateField K K') (n : Type) (_ : Fintype n) (_ : DecidableEq n) (b : Module.Basis n K F)
    (X : M.Sub (ι × n)), ArtinGaloisNs2940 b S X

theorem ArtinGaloisNs2940.artin_galois_prop_of_submodule_lem_10 {M : CoreArithmeticNs170.{u} K} {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n]
    {b : Module.Basis n K F} {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)} (h : ArtinGaloisNs2940 b S X) :
    IsTendstoExistsPred6 M S := ⟨F, n, _, inferInstance, b, X, h⟩

variable {M : ConvexMeasureNs826.{u} K} [Fintype ι] [Fintype κ]

theorem card_lt_lem {F n : Type} [Field F] [Algebra K F] [Fintype n] (b : Module.Basis n K F) :
    (0 : ℝ) < Fintype.card n := by
  have := b.index_nonempty
  exact_mod_cast Fintype.card_pos

theorem tendsto_surj_exists_lem (S : Submodule K' (ι → K' ⊗[K] M.W)) : ∃ r : ℝ,
    ∀ (F : IntermediateField K K') (n : Type) [Fintype n] [DecidableEq n] (b : Module.Basis n K F)
      (X : M.Sub (ι × n)), ArtinGaloisNs2940 b S X → matrixLinearDef_900 X = Fintype.card n * r := by
  by_cases hS : IsTendstoExistsPred6 M.toCoreArithmeticNs170 S
  swap
  · exact ⟨0, fun _ _ _ _ _ _ h => (hS h.artin_galois_prop_of_submodule_lem_10).elim⟩
  obtain ⟨F₀, n₀, _, _, b₀, X₀, h₀⟩ := hS
  refine ⟨matrixLinearDef_900 (M := M) X₀ / Fintype.card n₀, fun F n _ _ b X h => ?_⟩
  have : FiniteDimensional K F₀ := .of_basis b₀
  have : FiniteDimensional K F := .of_basis b
  let c := Module.finBasis K (F₀ ⊔ F : IntermediateField K K')
  obtain ⟨Y₀, k₀, e₀⟩ := h₀.up (IntermediateField.inclusion le_sup_left) (fun _ => rfl) c
  obtain ⟨Y, k, e⟩ := h.up (IntermediateField.inclusion le_sup_right) (fun _ => rfl) c
  cases k₀.core_arithmetic_exists_lem_10 k
  have := card_lt_lem b₀
  rw [← mul_div_assoc, eq_div_iff this.ne']
  refine mul_left_cancel₀ (card_lt_lem c).ne' ?_
  linear_combination Fintype.card n * e₀ - Fintype.card n₀ * e

def mvpolyPolySuppDef (S : Submodule K' (ι → K' ⊗[K] M.W)) : ℝ := (tendsto_surj_exists_lem S).choose

theorem ArtinGaloisNs2940.matrix_linear_eq_lem_11716 {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n] {b : Module.Basis n K F}
    {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)} (h : ArtinGaloisNs2940 b S X) :
    matrixLinearDef_900 X = Fintype.card n * mvpolyPolySuppDef S := (tendsto_surj_exists_lem S).choose_spec F n b X h

variable [Algebra.IsAlgebraic K K']

theorem CoreArithmeticStruct82 {S : Submodule K' (ι → K' ⊗[K] M.W)} {T : Submodule K' (κ → K' ⊗[K] M.W)}
    (hS : IsTendstoExistsPred6 M.toCoreArithmeticNs170 S) (hT : IsTendstoExistsPred6 M.toCoreArithmeticNs170 T) (t : Matrix κ ι K') :
    ∃ (F : IntermediateField K K') (n : Type) (_ : Fintype n) (_ : DecidableEq n) (b : Module.Basis n K F)
      (X : M.Sub (ι × n)) (Y : M.Sub (κ × n)) (s : Matrix κ ι F),
      ArtinGaloisNs2940 b S X ∧ ArtinGaloisNs2940 b T Y ∧ s.map (algebraMap F K') = t := by
  obtain ⟨F₁, n₁, _, _, b₁, X₁, h₁⟩ := hS
  obtain ⟨F₂, n₂, _, _, b₂, X₂, h₂⟩ := hT
  have : FiniteDimensional K F₁ := .of_basis b₁
  have : FiniteDimensional K F₂ := .of_basis b₂
  obtain ⟨F, _, s, le, e⟩ := coeff_eq_zero_of_mvpoly_poly_lem_50 t (F₁ ⊔ F₂)
  let c := Module.finBasis K F
  obtain ⟨X, hX, -⟩ := h₁.up (IntermediateField.inclusion (le_sup_left.trans le)) (fun _ => rfl) c
  obtain ⟨Y, hY, -⟩ := h₂.up (IntermediateField.inclusion (le_sup_right.trans le)) (fun _ => rfl) c
  exact ⟨F, _, _, inferInstance, c, X, Y, s, hX, hY, e⟩

omit [Algebra.IsAlgebraic K K'] in
theorem abs_eq_lem_1530 {M : CoreArithmeticNs170.{u} K} (A : M.Sub ι) : IsTendstoExistsPred6 M (complexAnalyticDef_134 K' A.1) :=
  (ArtinGaloisNs2940.complexAnalyticDef_134 (Module.finBasis K (⊥ : IntermediateField K K')) A).artin_galois_prop_of_submodule_lem_10

theorem abs_eq_lem_1420 (M : ConvexMeasureNs826.{u} K) : SubmoduleStruct54 K' (K' ⊗[K] M.W) fun _ => {S | IsTendstoExistsPred6 M.toCoreArithmeticNs170 S} where
  bot_mem _ _ := (ArtinGaloisNs2940.IsWittSubspaceLePred2 (Module.finBasis K (⊥ : IntermediateField K K'))).artin_galois_prop_of_submodule_lem_10
  inf_mem hA hB := by
    obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := CoreArithmeticStruct82 hA hB 0
    exact (hX.convex_measure_prop_lem_8 hY).artin_galois_prop_of_submodule_lem_10
  sup_mem hA hB := by
    obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := CoreArithmeticStruct82 hA hB 0
    exact (hX.abs_eq_lem_14 hY).artin_galois_prop_of_submodule_lem_10
  map_mem t _ hA := by
    obtain ⟨F, n, _, _, b, X, -, s, hX, -, rfl⟩ := CoreArithmeticStruct82 hA (abs_eq_lem_1530 ⊥) t
    exact (hX.map s).artin_galois_prop_of_submodule_lem_10
  polynomial_rings_mem_lem_380 t _ hB := by
    obtain ⟨F, n, _, _, b, -, Y, s, -, hY, rfl⟩ := CoreArithmeticStruct82 (abs_eq_lem_1530 ⊥) hB t
    exact (hY.tensorLiouvilleDef_10 s).artin_galois_prop_of_submodule_lem_10

variable (K') in
def IsAbsLePred134 (M : ConvexMeasureNs826.{u} K) : CoreArithmeticNs170.{u} K' := CoreArithmeticNs170.convexMeasureDef_16 (K' ⊗[K] M.W) (fun _ => {S | IsTendstoExistsPred6 M.toCoreArithmeticNs170 S}) (abs_eq_lem_1420 M)

theorem artin_galois_le_lem_924 {S T : (IsAbsLePred134 K' M).Sub ι} (h : S ≤ T) : mvpolyPolySuppDef (M := M) S.1 ≤ mvpolyPolySuppDef (M := M) T.1 := by
  obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := CoreArithmeticStruct82 S.2 T.2 0
  have := core_arithmetic_le_lem_1328 ((hX.val_iff_lem hY).1 h)
  rw [hX.matrix_linear_eq_lem_11716, hY.matrix_linear_eq_lem_11716] at this
  exact le_of_mul_le_mul_left this (card_lt_lem b)

theorem artin_galois_prop_of_matrix_lem_32 (t : Matrix κ ι K') (S : (IsAbsLePred134 K' M).Sub ι) (T : (IsAbsLePred134 K' M).Sub κ) :
    mvpolyPolySuppDef (M := M) (S.map t ⊔ T).1 - mvpolyPolySuppDef (M := M) T.1 = mvpolyPolySuppDef (M := M) S.1 - mvpolyPolySuppDef (M := M) (S ⊓ T.tensorLiouvilleDef_10 t).1 := by
  obtain ⟨F, n, _, _, b, X, Y, s, hX, hY, rfl⟩ := CoreArithmeticStruct82 S.2 T.2 t
  have e := congrArg ENNReal.toReal (M.rel_map (matrixMatrixDef_180 b s) X Y)
  rw [core_arithmetic_le_lem_3296 le_sup_right, ← M.prop_fld_2318, core_arithmetic_le_lem_3296 inf_le_left, ((hX.map s).abs_eq_lem_14 hY).matrix_linear_eq_lem_11716,
    (hX.convex_measure_prop_lem_8 (hY.tensorLiouvilleDef_10 s)).matrix_linear_eq_lem_11716, hX.matrix_linear_eq_lem_11716, hY.matrix_linear_eq_lem_11716, ← mul_sub, ← mul_sub] at e
  exact mul_left_cancel₀ (card_lt_lem b).ne' e

theorem artin_galois_eq_lem_6516 (M : ConvexMeasureNs826.{u} K) : ConvexMeasureStruct74 (IsAbsLePred134 K' M)
    fun S T => ENNReal.ofReal (mvpolyPolySuppDef (M := M) S.1 - mvpolyPolySuppDef (M := M) (S ⊓ T).1) where
  convex_measure_eq_zero_lem_766 h := by rw [inf_eq_left.2 h, sub_self, ENNReal.ofReal_zero]
  prop_fld_2318 A B := by rw [← inf_assoc, inf_idem]
  rel_add h h' := by
    rw [inf_eq_right.2 h, inf_eq_right.2 h', inf_eq_right.2 (h.trans h'),
      ← ENNReal.ofReal_add (sub_nonneg.2 (artin_galois_le_lem_924 h')) (sub_nonneg.2 (artin_galois_le_lem_924 h)), sub_add_sub_cancel]
  rel_map t A B := by rw [inf_eq_right.2 le_sup_right, artin_galois_prop_of_matrix_lem_32]

variable (K') in
def artinGaloisDef_190 (M : ConvexMeasureNs826.{u} K) : CoreArithmeticNs3730.{u} K' :=
  CoreArithmeticNs3730.convexMeasureDef_16 (IsAbsLePred134 K' M) (fun S T => ENNReal.ofReal (mvpolyPolySuppDef (M := M) S.1 - mvpolyPolySuppDef (M := M) (S ⊓ T).1)) (artin_galois_eq_lem_6516 M)

variable (K') in
def artinGaloisDef_1052 (M : ConvexMeasureNs826.{u} K) (ι : Type) [Fintype ι] : BoundedLatticeHom (M.Sub ι) ((artinGaloisDef_190 K' M).toCoreArithmeticNs170.Sub ι) where
  toFun A := ⟨complexAnalyticDef_134 K' A.1, abs_eq_lem_1530 A⟩
  map_sup' A B := Subtype.ext (matrix_linear_eq_lem_6530 A B)
  map_inf' A B := Subtype.ext (submodule_eq_lem_248 A B)
  map_top' := Subtype.ext (matrix_linear_eq_lem_11212 (M := M.toCoreArithmeticNs170))
  map_bot' := Subtype.ext (matrix_linear_eq_lem_4982 (M := M.toCoreArithmeticNs170))

theorem artin_galois_eq_of_matrix_lem_100 (t : Matrix κ ι K) (A : M.Sub ι) :
    artinGaloisDef_1052 K' M κ (A.map t) = (artinGaloisDef_1052 K' M ι A).map (t.map (algebraMap K K')) := Subtype.ext (matrix_linear_eq_of_matrix_lem_50 t A)

theorem artin_galois_eq_of_matrix_lem_50 (t : Matrix κ ι K) (B : M.Sub κ) :
    artinGaloisDef_1052 K' M ι (B.tensorLiouvilleDef_10 t) = (artinGaloisDef_1052 K' M κ B).tensorLiouvilleDef_10 (t.map (algebraMap K K')) := Subtype.ext (matrix_linear_eq_of_matrix_lem_40 t B)

theorem card_eq_lem_146 {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n] {b : Module.Basis n K F}
    {S : (artinGaloisDef_190 K' M).toCoreArithmeticNs170.Sub ι} {X : M.Sub (ι × n)} (h : ArtinGaloisNs2940 b S.1 X) :
    Fintype.card n * ((artinGaloisDef_190 K' M).rel S ⊥).toReal = matrixLinearDef_900 X := by
  have h₀ : mvpolyPolySuppDef (M := M) (⊥ : (IsAbsLePred134 K' M).Sub ι).1 = 0 :=
    (mul_eq_zero.1 ((ArtinGaloisNs2940.IsWittSubspaceLePred2 b).matrix_linear_eq_lem_11716.symm.trans convex_measure_eq_zero_lem_754)).resolve_left (card_lt_lem b).ne'
  have h₁ : mvpolyPolySuppDef (M := M) (⊥ : (IsAbsLePred134 K' M).Sub ι).1 ≤ mvpolyPolySuppDef (M := M) S.1 := artin_galois_le_lem_924 (bot_le (a := S))
  rw [h.matrix_linear_eq_lem_11716]
  change _ * (ENNReal.ofReal (mvpolyPolySuppDef (M := M) S.1 - mvpolyPolySuppDef (M := M) (S ⊓ ⊥).1)).toReal = _
  rw [inf_bot_eq]
  exact congrArg _ ((ENNReal.toReal_ofReal (sub_nonneg.2 h₁)).trans (by rw [h₀, sub_zero]))

theorem card_eq_of_matrix_lem_18 {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n] (b : Module.Basis n K F)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    Fintype.card n * ((artinGaloisDef_190 K' M).rel ((artinGaloisDef_1052 K' M ι A).map (t.map F.val)) ⊥).toReal =
      matrixLinearDef_900 (M := M) ((Sub.coreArithmeticDef_34 fun _ : n => A).map (matrixMatrixDef_180 b t)) := card_eq_lem_146 ((ArtinGaloisNs2940.complexAnalyticDef_134 b A).map t)

theorem artin_galois_eq_lem_8164 (A : M.Sub ι) : ((artinGaloisDef_190 K' M).rel (artinGaloisDef_1052 K' M ι A) ⊥).toReal = matrixLinearDef_900 A := by
  let b := Module.finBasis K (⊥ : IntermediateField K K')
  refine mul_left_cancel₀ (card_lt_lem b).ne' ?_
  rw [card_eq_lem_146 (S := artinGaloisDef_1052 K' M ι A) (ArtinGaloisNs2940.complexAnalyticDef_134 b A), card_sum_eq_lem_26]
  simp

theorem MatrixStruct8 (S : (artinGaloisDef_190 K' M).toCoreArithmeticNs170.Sub ι) :
    ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ) (t : Matrix ι κ K'), S = (artinGaloisDef_1052 K' M κ A).map t := by
  classical
  obtain ⟨F, n, _, _, b, X, h⟩ := S.2
  exact ⟨ι × n, inferInstance, X, _, Subtype.ext h.matrix_linear_eq_lem_5110⟩

theorem core_arithmetic_ne_of_matrix_lem (S T : (artinGaloisDef_190 K' M).toCoreArithmeticNs170.Sub ι) : (artinGaloisDef_190 K' M).rel S T ≠ ∞ := ENNReal.ofReal_ne_top

end PlacedTensorLiouville.CoreArithmeticBlocksNs2
