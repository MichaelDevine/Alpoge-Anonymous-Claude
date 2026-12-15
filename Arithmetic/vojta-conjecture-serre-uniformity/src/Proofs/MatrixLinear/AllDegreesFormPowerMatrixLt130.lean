import Proofs.WittSubspace.AllDegreesFormLinIndepEq

open PlacedTensorLiouville
open scoped ENNReal

namespace Arithmetic2.AllDegreesForm

private theorem matrix_lt_lem_130 {ι κ : Type} (n : Type) [DecidableEq n] (f : κ → ι) :
    matrixMatrixDef_176 n (IsCoreArithmeticExistsPred526 ℤ f) = IsCoreArithmeticExistsPred526 ℤ (Prod.map f id : κ × n → ι × n) := by
  classical
  ext k i
  obtain ⟨k, j⟩ := k
  obtain ⟨i, j'⟩ := i
  by_cases hj : j = j' <;> by_cases hi : i = f k <;> simp [matrixMatrixDef_176, IsCoreArithmeticExistsPred526, Prod.ext_iff, hj, hi, eq_comm]

private theorem matrix_linear_eq_lem_13730 {M : CoreArithmeticNs170 ℤ} {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n]
    [DecidableEq n] (X : M.Sub (ι × n)) (Y : M.Sub (κ × n)) :
    X.tensorLiouvilleDef_10 (matrixMatrixDef_176 n (IsCoreArithmeticExistsPred526 ℤ Sum.inl)) ⊓ Y.tensorLiouvilleDef_10 (matrixMatrixDef_176 n (IsCoreArithmeticExistsPred526 ℤ Sum.inr)) =
      (X.convex_measure_eq_lem_4092 Y).map (IsCoreArithmeticExistsPred526 ℤ (Equiv.sumProdDistrib ι κ n)) := by
  rw [matrix_lt_lem_130, matrix_lt_lem_130]
  ext y
  simp only [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_22, Submodule.mem_inf, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_450, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_948, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨y ∘ (Equiv.sumProdDistrib ι κ n).symm, ⟨h1, h2⟩, funext fun p => by simp⟩
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, h2⟩

section Power
variable {T T' : Closed2} {n : Type} [Fintype n] [DecidableEq n] (h : WittSubspaceNs156 T T' n) (a : T.ConvexMeasureNs1594 (SchemesCurvesNs400 CombinatoricsGraphNs16))

private def matrixLinearDef_1602 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {ι : Type} [Fintype ι] (S : T'.Sub ι) : T'.Sub ι :=
  (h.e ι).symm (a.app g (h.e ι S))

private theorem matrix_linear_eq_lem_8376 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {ι : Type} [Fintype ι] (S : T'.Sub ι) :
    h.e ι (matrixLinearDef_1602 h a g S) = a.app g (h.e ι S) :=
  (h.e ι).apply_symm_apply _

private theorem matrix_linear_eq_lem_3066 {ι κ : Type} [Fintype ι] [Fintype κ] (S : T'.Sub ι) (B : T'.Sub κ) :
    h.e (ι ⊕ κ) (S.convex_measure_eq_lem_4092 B) = ((h.e ι S).convex_measure_eq_lem_4092 (h.e κ B)).map (IsCoreArithmeticExistsPred526 ℤ (Equiv.sumProdDistrib ι κ n)) := by
  rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_10700, OrderIso.map_inf, h.comap, h.comap, matrix_linear_eq_lem_13730]

end Power

theorem card_ne_zero_lem_34 : IsWittSubspaceExistsPred44 := by
  intro T T' n _ _ _ h a
  have card : (Fintype.card n : ℝ≥0∞) ≠ 0 := by simp [Fintype.card_ne_zero]
  have hC : ∀ {ι : Type} [Fintype ι] {S : T'.Sub ι}, S ∈ T'.C ι → h.e ι S ∈ T.C (ι × n) :=
    fun hS => (h.mem _).1 hS
  refine ⟨{
    app := matrixLinearDef_1602 h a
    mem := ?_, one := ?_, mul := ?_, rel := ?_, o := ?_, sup := ?_, map := ?_, convex_measure_prop_of_matrix_lem_4 := ?_,
    convex_measure_eq_lem_4092 := ?_, tensorPower := ?_ }, fun g ι _ S => matrix_linear_eq_lem_8376 h a g S⟩
  · intro g ι _ S hS
    exact (h.mem _).2 (by rw [matrix_linear_eq_lem_8376]; exact a.mem g _ (hC hS))
  · intro ι _ S hS
    apply (h.e ι).injective
    rw [matrix_linear_eq_lem_8376, a.one _ (hC hS)]
  · intro g k ι _ S hS
    apply (h.e ι).injective
    simp only [matrix_linear_eq_lem_8376]
    exact a.mul g k _ (hC hS)
  · intro g ι _ S hS S' hS'
    have e := h.rel (matrixLinearDef_1602 h a g S) (matrixLinearDef_1602 h a g S')
    rw [matrix_linear_eq_lem_8376, matrix_linear_eq_lem_8376, a.rel g _ (hC hS) _ (hC hS'), ← h.rel S S'] at e
    exact (ENNReal.mul_right_inj card (ENNReal.natCast_ne_top _)).1 e
  · intro g ι _
    apply (h.e ι).injective
    rw [matrix_linear_eq_lem_8376, h.o, a.o]
  · intro g ι _ S hS S' hS'
    apply (h.e ι).injective
    simp only [matrix_linear_eq_lem_8376, OrderIso.map_sup]
    exact a.sup g _ (hC hS) _ (hC hS')
  · intro g ι κ _ _ t S hS
    apply (h.e κ).injective
    simp only [matrix_linear_eq_lem_8376, h.map]
    exact a.map g _ _ (hC hS)
  · intro g ι κ _ _ t S hS B hB
    apply (h.e ι).injective
    simp only [matrix_linear_eq_lem_8376, OrderIso.map_inf, h.comap]
    exact a.convex_measure_prop_of_matrix_lem_4 g _ _ (hC hS) _ (hC hB)
  · intro g ι κ _ _ S hS B hB
    apply (h.e (ι ⊕ κ)).injective
    simp only [matrix_linear_eq_lem_8376, matrix_linear_eq_lem_3066]
    rw [a.map g _ _ (T.prop_fld_1370 _ (hC hS) _ (hC hB)), a.convex_measure_eq_lem_4092 g _ (hC hS) _ (hC hB)]
  · intro g t ι _ S hS
    apply (h.e ι).injective
    simp only [matrix_linear_eq_lem_8376, h.tensorPower]
    exact a.tensorPower g t _ (hC hS)

end Arithmetic2.AllDegreesForm
