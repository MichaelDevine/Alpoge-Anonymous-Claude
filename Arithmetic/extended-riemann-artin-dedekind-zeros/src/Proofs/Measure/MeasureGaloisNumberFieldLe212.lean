module

public import Proofs.Measure.MeasureGaloisNumberField138
public import Proofs.Measure.MeasureGaloisNumberFieldEq79
public import Proofs.Measure.MeasureGaloisNumberFieldLe25
public import Proofs.Measure.MeasureGaloisNumberFieldLe100

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_10207

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs3919

theorem dist_sqrt_le_lem_5 (hH : aux_sym_9833.Field.AuxNs305.expNnrealDef_4 L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
    ∀ (X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) (aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q'), R.auxDef_12946 X aux_sym_7894 →
    ∃ y : AuxStruct101.w.W.M.F, AuxStruct101.w.IsRat y R.Z AuxStruct101.D ∧
      dist y (finsetDef_254 R X) ≤ 2 * AuxStruct101.x ^ (-12 : ℝ) * Real.sqrt (AuxStruct101.x * AuxStruct101.I) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := AuxNs5298.aux_le_lem_7783 hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := AuxNs5298.sqrt_le_lem_45 (L := L) β₀ A a K₀ Q cH
  refine ⟨max c₁ c₂, fun h_step_22687 hc aux_sym_10075 aux_sym_1105 c B => ?_⟩
  obtain ⟨x₁, k₁⟩ := h₁ h_step_22687 (le_trans (le_max_left _ _) hc) aux_sym_10075 aux_sym_1105 c B
  obtain ⟨x₂, k₂⟩ := h₂ h_step_22687 (le_trans (le_max_right _ _) hc) aux_sym_10075 aux_sym_1105 c B
  refine ⟨max x₁ x₂, fun AuxStruct101 R hx X aux_sym_7894 h_step_4137 => ?_⟩
  haveI := AuxStruct101.fld_337
  have hU : AuxNs2909 fun o (ν : Fin AuxStruct101.N) => X (.inl ν) o :=
    AuxNs5298.aux_lem_23340 (fun o => ((fun k => X k o), fun b => aux_sym_7894 b o)) h_step_4137
  obtain ⟨y, hy, hdy⟩ := AuxStruct101.aux_sym_10807 (fun ν => X (.inl ν)) hU
  obtain ⟨aux_sym_5944, hnum⟩ := k₂ AuxStruct101 R (le_trans (le_max_right _ _) hx)
  have h_step_42453 := k₁ AuxStruct101 R (le_trans (le_max_left _ _) hx) (fun ν => X (.inl ν)) hU
  refine ⟨y, ⟨hy.fin, hy.mean, hy.range.mono aux_sym_5944, hy.ht⟩, ?_⟩
  have aux_sym_903 : dist (AuxStruct101.w.algHomNnrealFinsetDef AuxStruct101.J fun ν => X (.inl ν)) (finsetDef_254 R X) ≤
      AuxStruct101.N * (R.sc'.e * R.sc'.T ^ 2) := by
    calc dist (AuxStruct101.w.algHomNnrealFinsetDef AuxStruct101.J fun ν => X (.inl ν)) (finsetDef_254 R X)
        ≤ ∑ ν : Fin AuxStruct101.N, dist (AuxStruct101.w.aux_sym_8035 (AuxStruct101.J ν) (X (.inl ν)))
            (R.ℛ.aux_sym_3555 (algHomDef_93 AuxStruct101.a₀ (R.S (.inl ν))) AuxStruct101.q (X (.inl ν))) :=
          AuxNs5298.dist_le_lem_145 _ _ _
      _ ≤ ∑ h_step_15438 : Fin AuxStruct101.N, R.sc'.e * R.sc'.T ^ 2 := Finset.sum_le_sum fun ν _ => h_step_42453 ν
      _ = AuxStruct101.N * (R.sc'.e * R.sc'.T ^ 2) := by simp
  have hcard : Real.sqrt (Fintype.card (Fin AuxStruct101.N)) = Real.sqrt AuxStruct101.N := by simp
  calc dist y (finsetDef_254 R X)
      ≤ dist y (AuxStruct101.w.algHomNnrealFinsetDef AuxStruct101.J fun ν => X (.inl ν)) + dist (AuxStruct101.w.algHomNnrealFinsetDef AuxStruct101.J fun ν => X (.inl ν)) (finsetDef_254 R X) :=
        dist_triangle _ _ _
    _ ≤ AuxStruct101.x ^ (-A) * Real.sqrt AuxStruct101.N + AuxStruct101.N * (R.sc'.e * R.sc'.T ^ 2) :=
        add_le_add (by rw [← hcard]; exact hdy) aux_sym_903
    _ ≤ 2 * AuxStruct101.x ^ (-12 : ℝ) * Real.sqrt (AuxStruct101.x * AuxStruct101.I) := hnum

end AuxNs3919

end aux_sym_10207
