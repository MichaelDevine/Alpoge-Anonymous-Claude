import Proofs.MatrixLinear.MatrixLinearNs86MatrixLinearStruct368

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open Module
open scoped Classical

namespace CoreArithmeticNs1674

variable {k X Y W : Type} [Field k] [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup W] [Module k W]

theorem core_arithmetic_eq_lem_14518 (hf : MatrixLinearStruct368) {E : X →ₗ[k] Y} (E' : Y →ₗ[k] W) (h : IsMatrixLinearEqPred2022 E) : IsMatrixLinearEqPred2022 (E' ∘ₗ E) :=
  (hf k X Y).2.1 W E E' (Or.inl h)

theorem core_arithmetic_eq_lem_15930 (hf : MatrixLinearStruct368) (E : X →ₗ[k] Y) {E' : Y →ₗ[k] W} (h : IsMatrixLinearEqPred2022 E') : IsMatrixLinearEqPred2022 (E' ∘ₗ E) :=
  (hf k X Y).2.1 W E E' (Or.inr h)

theorem core_arithmetic_eq_lem_8660 (hf : MatrixLinearStruct368) {E E' : X →ₗ[k] Y} (h : IsMatrixLinearEqPred2022 E) (h' : IsMatrixLinearEqPred2022 E') : IsMatrixLinearEqPred2022 (E + E') :=
  ((hf k X Y).1 E E' h h').1

theorem abelian_heights_eq_zero_of_submodule_lem (hf : MatrixLinearStruct368) {E E' : X →ₗ[k] Y} (h : IsMatrixLinearEqPred2022 E) (h' : IsMatrixLinearEqPred2022 E') : IsMatrixLinearEqPred2022 (E - E') :=
  ((hf k X Y).1 E E' h h').2

theorem core_arithmetic_eq_lem_8876 (hf : MatrixLinearStruct368) {E E' : End k X} (h : IsMatrixLinearEqPred2022 E) (h' : IsMatrixLinearEqPred2022 E') :
    matrixLinearDef_904 (E + E') = matrixLinearDef_904 E + matrixLinearDef_904 E' :=
  ((hf k X X).2.2.1 E E' 0 h h').1

theorem core_arithmetic_eq_lem_15536 (hf : MatrixLinearStruct368) {E E' : End k X} (h : IsMatrixLinearEqPred2022 E) (h' : IsMatrixLinearEqPred2022 E') :
    matrixLinearDef_904 (E - E') = matrixLinearDef_904 E - matrixLinearDef_904 E' :=
  ((hf k X X).2.2.1 E E' 0 h h').2.1

theorem core_arithmetic_eq_lem_25164 (hf : MatrixLinearStruct368) (u : X →ₗ[k] Y) (v : Y →ₗ[k] X) (hu : IsMatrixLinearEqPred2022 u) :
    matrixLinearDef_904 (u ∘ₗ v) = matrixLinearDef_904 (v ∘ₗ u) :=
  (hf k X Y).2.2.2.1 u v hu

end CoreArithmeticNs1674

open CoreArithmeticNs1674 in
theorem core_arithmetic_eq_lem_6560 : IsMatrixLinearEqPred444 := by
  intro hf k A V _ _ _ _ _ p s T T' U U' hps hT hT'
  obtain ⟨he, matrix_linear_eq_zero_lem_1192⟩ := hps
  have polynomial_rings_prop_lem_388 : ∀ (T : End k A) (U : End k V), IsMatrixLinearEqPred2022 (p ∘ₗ T - U ∘ₗ p) → IsMatrixLinearEqPred2022 (p ∘ₗ T ∘ₗ s - U) := by
    intro T U h
    have eq : p ∘ₗ T ∘ₗ s - U = (p ∘ₗ T - U ∘ₗ p) ∘ₗ s - U ∘ₗ (LinearMap.id - p ∘ₗ s) := by
      ext x; simp
    rw [eq]
    exact abelian_heights_eq_zero_of_submodule_lem hf (core_arithmetic_eq_lem_15930 hf s h) (core_arithmetic_eq_lem_14518 hf U matrix_linear_eq_zero_lem_1192)
  have key : ∀ (T T' : End k A) (U U' : End k V), IsMatrixLinearEqPred2022 (p ∘ₗ T - U ∘ₗ p) → IsMatrixLinearEqPred2022 (p ∘ₗ T' - U' ∘ₗ p) →
      IsMatrixLinearEqPred2022 (p ∘ₗ (T * T') ∘ₗ s - U * U') ∧
      matrixLinearDef_1120 p s (T * T') (U * U') = matrixLinearDef_904 ((LinearMap.id - s ∘ₗ p) ∘ₗ T ∘ₗ T') +
        matrixLinearDef_904 ((LinearMap.id - s ∘ₗ p) ∘ₗ T' ∘ₗ T) -
        matrixLinearDef_904 (((LinearMap.id - s ∘ₗ p) ∘ₗ T') ∘ₗ ((LinearMap.id - s ∘ₗ p) ∘ₗ T)) +
        matrixLinearDef_904 ((p ∘ₗ T ∘ₗ s - U) ∘ₗ (p ∘ₗ T' ∘ₗ s - U')) + matrixLinearDef_904 ((p ∘ₗ T ∘ₗ s - U) ∘ₗ U') +
        matrixLinearDef_904 (U ∘ₗ (p ∘ₗ T' ∘ₗ s - U')) := by
    intro T T' U U' h h'
    have hE := polynomial_rings_prop_lem_388 T U h
    have h_exp_le_hyp_114 := polynomial_rings_prop_lem_388 T' U' h'
    have eq : p ∘ₗ (T * T') ∘ₗ s - U * U' = (((p ∘ₗ T ∘ₗ s - U) ∘ₗ (p ∘ₗ T' ∘ₗ s - U') +
        (p ∘ₗ T ∘ₗ s - U) ∘ₗ U') + U ∘ₗ (p ∘ₗ T' ∘ₗ s - U')) +
        (p ∘ₗ T) ∘ₗ ((LinearMap.id - s ∘ₗ p) ∘ₗ T' ∘ₗ s) := by
      ext x; simp; abel
    have h1 := core_arithmetic_eq_lem_15930 hf (p ∘ₗ T' ∘ₗ s - U') hE
    have h2 := core_arithmetic_eq_lem_15930 hf U' hE
    have h3 := core_arithmetic_eq_lem_14518 hf U h_exp_le_hyp_114
    have h4 := core_arithmetic_eq_lem_15930 hf (T' ∘ₗ s) he
    have h5 := core_arithmetic_eq_lem_14518 hf (p ∘ₗ T) h4
    refine ⟨eq ▸ core_arithmetic_eq_lem_8660 hf (core_arithmetic_eq_lem_8660 hf (core_arithmetic_eq_lem_8660 hf h1 h2) h3) h5, ?_⟩
    have matrix_linear_eq_lem_2540 : matrixLinearDef_904 ((p ∘ₗ T) ∘ₗ ((LinearMap.id - s ∘ₗ p) ∘ₗ T' ∘ₗ s)) =
        matrixLinearDef_904 ((LinearMap.id - s ∘ₗ p) ∘ₗ T' ∘ₗ T) -
        matrixLinearDef_904 (((LinearMap.id - s ∘ₗ p) ∘ₗ T') ∘ₗ ((LinearMap.id - s ∘ₗ p) ∘ₗ T)) := by
      rw [← core_arithmetic_eq_lem_25164 hf _ _ h4]
      have matrixLinearDef_1088 : ((LinearMap.id - s ∘ₗ p) ∘ₗ T' ∘ₗ s) ∘ₗ (p ∘ₗ T) =
          (LinearMap.id - s ∘ₗ p) ∘ₗ T' ∘ₗ T -
          ((LinearMap.id - s ∘ₗ p) ∘ₗ T') ∘ₗ ((LinearMap.id - s ∘ₗ p) ∘ₗ T) := by
        ext x; simp; abel
      rw [matrixLinearDef_1088, core_arithmetic_eq_lem_15536 hf (core_arithmetic_eq_lem_15930 hf (T' ∘ₗ T) he)
        (core_arithmetic_eq_lem_14518 hf ((LinearMap.id - s ∘ₗ p) ∘ₗ T') (core_arithmetic_eq_lem_15930 hf T he))]
    show matrixLinearDef_904 ((LinearMap.id - s ∘ₗ p) ∘ₗ T ∘ₗ T') + matrixLinearDef_904 (p ∘ₗ (T * T') ∘ₗ s - U * U') = _
    rw [eq, core_arithmetic_eq_lem_8876 hf (core_arithmetic_eq_lem_8660 hf (core_arithmetic_eq_lem_8660 hf h1 h2) h3) h5, core_arithmetic_eq_lem_8876 hf (core_arithmetic_eq_lem_8660 hf h1 h2) h3,
      core_arithmetic_eq_lem_8876 hf h1 h2, matrix_linear_eq_lem_2540]
    ring
  obtain ⟨linear_recurrence_eq_lem_486, r1⟩ := key T T' U U' hT hT'
  obtain ⟨linear_recurrence_eq_lem_500, r2⟩ := key T' T U' U hT' hT
  have hE := polynomial_rings_prop_lem_388 T U hT
  have h_exp_le_hyp_114 := polynomial_rings_prop_lem_388 T' U' hT'
  refine ⟨?_, ?_, ?_, ?_⟩
  · have lsub : matrixLinearDef_1120 p s (T * T' - T' * T) (U * U' - U' * U) =
        matrixLinearDef_1120 p s (T * T') (U * U') - matrixLinearDef_1120 p s (T' * T) (U' * U) := by
      unfold matrixLinearDef_1120
      have witt_subspace_eq_lem_336 : (LinearMap.id - s ∘ₗ p) ∘ₗ (T * T' - T' * T) =
          (LinearMap.id - s ∘ₗ p) ∘ₗ (T * T') - (LinearMap.id - s ∘ₗ p) ∘ₗ (T' * T) :=
        LinearMap.comp_sub _ _ _
      have core_arithmetic_exists_lem_182 : p ∘ₗ (T * T' - T' * T) ∘ₗ s - (U * U' - U' * U) =
          (p ∘ₗ (T * T') ∘ₗ s - U * U') - (p ∘ₗ (T' * T) ∘ₗ s - U' * U) := by
        ext x; simp; abel
      rw [witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, core_arithmetic_eq_lem_15536 hf (core_arithmetic_eq_lem_15930 hf _ he) (core_arithmetic_eq_lem_15930 hf _ he), core_arithmetic_eq_lem_15536 hf linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500]
      ring
    have s1 := core_arithmetic_eq_lem_25164 hf ((LinearMap.id - s ∘ₗ p) ∘ₗ T) ((LinearMap.id - s ∘ₗ p) ∘ₗ T')
      (core_arithmetic_eq_lem_15930 hf T he)
    have s2 := core_arithmetic_eq_lem_25164 hf (p ∘ₗ T' ∘ₗ s - U') (p ∘ₗ T ∘ₗ s - U) h_exp_le_hyp_114
    have witt_subspace_eq_lem_2272 := core_arithmetic_eq_lem_25164 hf (p ∘ₗ T ∘ₗ s - U) U' hE
    have witt_subspace_eq_lem_3180 := core_arithmetic_eq_lem_25164 hf (p ∘ₗ T' ∘ₗ s - U') U h_exp_le_hyp_114
    rw [lsub, r1, r2, s1, s2, ← witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180]
    ring
  · have eq : p ∘ₗ (T * T' - T' * T) - (U * U' - U' * U) ∘ₗ p =
        ((p ∘ₗ T - U ∘ₗ p) ∘ₗ T' + U ∘ₗ (p ∘ₗ T' - U' ∘ₗ p)) -
        ((p ∘ₗ T' - U' ∘ₗ p) ∘ₗ T + U' ∘ₗ (p ∘ₗ T - U ∘ₗ p)) := by
      ext x; simp; abel
    rw [eq]
    exact abelian_heights_eq_zero_of_submodule_lem hf (core_arithmetic_eq_lem_8660 hf (core_arithmetic_eq_lem_15930 hf T' hT) (core_arithmetic_eq_lem_14518 hf U hT'))
      (core_arithmetic_eq_lem_8660 hf (core_arithmetic_eq_lem_15930 hf T hT') (core_arithmetic_eq_lem_14518 hf U' hT))
  · unfold matrixLinearDef_1120
    have witt_subspace_eq_lem_336 : (LinearMap.id - s ∘ₗ p) ∘ₗ (T + T') =
        (LinearMap.id - s ∘ₗ p) ∘ₗ T + (LinearMap.id - s ∘ₗ p) ∘ₗ T' := LinearMap.comp_add _ _ _
    have core_arithmetic_exists_lem_182 : p ∘ₗ (T + T') ∘ₗ s - (U + U') = (p ∘ₗ T ∘ₗ s - U) + (p ∘ₗ T' ∘ₗ s - U') := by
      ext x; simp; abel
    rw [witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, core_arithmetic_eq_lem_8876 hf (core_arithmetic_eq_lem_15930 hf _ he) (core_arithmetic_eq_lem_15930 hf _ he), core_arithmetic_eq_lem_8876 hf hE h_exp_le_hyp_114]
    ring
  · intro h_step_hyp_4496 h
    unfold matrixLinearDef_1120
    have q : p ∘ₗ T ∘ₗ s - h_step_hyp_4496 = (p ∘ₗ T ∘ₗ s - U) + (U - h_step_hyp_4496) := by abel
    rw [q, core_arithmetic_eq_lem_8876 hf hE h]
    ring

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86
