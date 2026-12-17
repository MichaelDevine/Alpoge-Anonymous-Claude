import Mathlib

namespace AuxNs288.aux_sym_9369.aux_sym_318

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Complex MeasureTheory

open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private theorem number_field_submodule_lem (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {ι : Type*}
    (e : Module.Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 K)⁰ K) ≃ ι) :
    ((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K).toAddSubgroup =
      AddSubgroup.closure (Set.range ((NumberField.basisOfFractionalIdeal K I).reindex e)) := by
  ext x
  rw [Module.Basis.range_reindex, ← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup,
    Submodule.mem_toAddSubgroup, NumberField.mem_span_basisOfFractionalIdeal]
  rfl

private noncomputable def auxDef_188 (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃
      Module.Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 K)⁰ K) :=
  Fintype.equivOfCardEq (by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ← Module.finrank_eq_card_chooseBasisIndex,
      NumberField.fractionalIdeal_rank])

theorem submodule_card_eq_lem (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0)
    (h_step_8671 : M ≤ Λ) :
    ((M : Submodule (𝓞 K) K).toAddSubgroup.addSubgroupOf
        (Λ : Submodule (𝓞 K) K).toAddSubgroup).FiniteIndex ∧
      FractionalIdeal.absNorm M = (Nat.card (↥(Λ : Submodule (𝓞 K) K).toAddSubgroup ⧸
        (M : Submodule (𝓞 K) K).toAddSubgroup.addSubgroupOf
          (Λ : Submodule (𝓞 K) K).toAddSubgroup) : ℚ) * FractionalIdeal.absNorm Λ := by
  classical
  set h_step_49116 := Units.mk0 Λ hΛ with h_step_32898
  set aux_sym_8909 := Units.mk0 M hM with hIM
  set h_step_2139 := (NumberField.basisOfFractionalIdeal K h_step_49116).reindex (auxDef_188 h_step_49116).symm
  set bM := (NumberField.basisOfFractionalIdeal K aux_sym_8909).reindex (auxDef_188 aux_sym_8909).symm
  have h_step_12207 : |(NumberField.integralBasis K).det h_step_2139| = FractionalIdeal.absNorm Λ :=
    NumberField.det_basisOfFractionalIdeal_eq_absNorm K h_step_49116 (auxDef_188 h_step_49116)
  have hNM : |(NumberField.integralBasis K).det bM| = FractionalIdeal.absNorm M :=
    NumberField.det_basisOfFractionalIdeal_eq_absNorm K aux_sym_8909 (auxDef_188 aux_sym_8909)
  have hrel : (((M : Submodule (𝓞 K) K).toAddSubgroup.relIndex
      (Λ : Submodule (𝓞 K) K).toAddSubgroup : ℕ) : ℚ) = |h_step_2139.det bM| :=
    AddSubgroup.relIndex_eq_abs_det _ _ (fun x hx => h_step_8671 hx) bM h_step_2139
      (number_field_submodule_lem aux_sym_8909 _) (number_field_submodule_lem h_step_49116 _)
  have hmul : FractionalIdeal.absNorm M =
      (((M : Submodule (𝓞 K) K).toAddSubgroup.relIndex
        (Λ : Submodule (𝓞 K) K).toAddSubgroup : ℕ) : ℚ) * FractionalIdeal.absNorm Λ := by
    rw [hrel, ← h_step_12207, ← hNM, ← Module.Basis.det_mul_det _ h_step_2139 bM, abs_mul, mul_comm]
  have aux_sym_7333 : FractionalIdeal.absNorm M ≠ 0 := by
    rw [Ne, FractionalIdeal.absNorm_eq_zero_iff]; exact hM
  refine ⟨?_, hmul⟩
  rw [AddSubgroup.finiteIndex_iff]
  intro h0
  apply aux_sym_7333
  rw [hmul]
  change (((M : Submodule (𝓞 K) K).toAddSubgroup.addSubgroupOf
    (Λ : Submodule (𝓞 K) K).toAddSubgroup).index : ℚ) * _ = 0
  rw [h0]; simp

end AuxNs288.aux_sym_9369.aux_sym_318
