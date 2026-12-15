import Mathlib

namespace Deduction.ZetaLSeriesNs44.ConvexMeasureNs86

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Complex MeasureTheory

open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private theorem ideal_submodule_eq_lem_10 (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {ι : Type*}
    (e : Module.Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 K)⁰ K) ≃ ι) :
    ((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K).toAddSubgroup =
      AddSubgroup.closure (Set.range ((NumberField.basisOfFractionalIdeal K I).reindex e)) := by
  ext x
  rw [Module.Basis.range_reindex, ← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup,
    Submodule.mem_toAddSubgroup, NumberField.mem_span_basisOfFractionalIdeal]
  rfl

private noncomputable def IsMatrixExistsPred2 (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃
      Module.Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 K)⁰ K) :=
  Fintype.equivOfCardEq (by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ← Module.finrank_eq_card_chooseBasisIndex,
      NumberField.fractionalIdeal_rank])

theorem ideal_norm_ideal_submodule_eq_lem (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0)
    (h_le_hyp_2354 : M ≤ Λ) :
    ((M : Submodule (𝓞 K) K).toAddSubgroup.addSubgroupOf
        (Λ : Submodule (𝓞 K) K).toAddSubgroup).FiniteIndex ∧
      FractionalIdeal.absNorm M = (Nat.card (↥(Λ : Submodule (𝓞 K) K).toAddSubgroup ⧸
        (M : Submodule (𝓞 K) K).toAddSubgroup.addSubgroupOf
          (Λ : Submodule (𝓞 K) K).toAddSubgroup) : ℚ) * FractionalIdeal.absNorm Λ := by
  classical
  set h_eq_hyp_8596 := Units.mk0 Λ hΛ with h_step_hyp_37260
  set matrixLinearDef_1312 := Units.mk0 M hM with hIM
  set h_eq_hyp_336 := (NumberField.basisOfFractionalIdeal K h_eq_hyp_8596).reindex (IsMatrixExistsPred2 h_eq_hyp_8596).symm
  set bM := (NumberField.basisOfFractionalIdeal K matrixLinearDef_1312).reindex (IsMatrixExistsPred2 matrixLinearDef_1312).symm
  have h_eq_hyp_2136 : |(NumberField.integralBasis K).det h_eq_hyp_336| = FractionalIdeal.absNorm Λ :=
    NumberField.det_basisOfFractionalIdeal_eq_absNorm K h_eq_hyp_8596 (IsMatrixExistsPred2 h_eq_hyp_8596)
  have hNM : |(NumberField.integralBasis K).det bM| = FractionalIdeal.absNorm M :=
    NumberField.det_basisOfFractionalIdeal_eq_absNorm K matrixLinearDef_1312 (IsMatrixExistsPred2 matrixLinearDef_1312)
  have hrel : (((M : Submodule (𝓞 K) K).toAddSubgroup.relIndex
      (Λ : Submodule (𝓞 K) K).toAddSubgroup : ℕ) : ℚ) = |h_eq_hyp_336.det bM| :=
    AddSubgroup.relIndex_eq_abs_det _ _ (fun x hx => h_le_hyp_2354 hx) bM h_eq_hyp_336
      (ideal_submodule_eq_lem_10 matrixLinearDef_1312 _) (ideal_submodule_eq_lem_10 h_eq_hyp_8596 _)
  have hmul : FractionalIdeal.absNorm M =
      (((M : Submodule (𝓞 K) K).toAddSubgroup.relIndex
        (Λ : Submodule (𝓞 K) K).toAddSubgroup : ℕ) : ℚ) * FractionalIdeal.absNorm Λ := by
    rw [hrel, ← h_eq_hyp_2136, ← hNM, ← Module.Basis.det_mul_det _ h_eq_hyp_336 bM, abs_mul, mul_comm]
  have prop_fld_1538 : FractionalIdeal.absNorm M ≠ 0 := by
    rw [Ne, FractionalIdeal.absNorm_eq_zero_iff]; exact hM
  refine ⟨?_, hmul⟩
  rw [AddSubgroup.finiteIndex_iff]
  intro h0
  apply prop_fld_1538
  rw [hmul]
  change (((M : Submodule (𝓞 K) K).toAddSubgroup.addSubgroupOf
    (Λ : Submodule (𝓞 K) K).toAddSubgroup).index : ℚ) * _ = 0
  rw [h0]; simp

end Deduction.ZetaLSeriesNs44.ConvexMeasureNs86
