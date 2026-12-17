module

public import Proofs.Measure.MeasureGaloisNumberField61
public import Proofs.Measure.MeasureGaloisNumberFieldLe193
public import Proofs.Measure.MeasureFilterDistEqZero4

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs1123.AuxNs1514

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_sqrt_eq_zero_lem :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
    ∀ p ∈ R.finsetDef_14, ∀ (X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) (aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q'), R.auxDef_12946 X aux_sym_7894 →
      (R.fld_382 p.1).aux_sym_10069 ((R.fld_382 p.1).aux_sym_344 (R.aux_sym_4493 X aux_sym_7894)) = 0 ∧
        dist ((R.fld_382 p.1).aux_sym_344 (R.aux_sym_4493 X aux_sym_7894)) AuxNs423.o ≤ AuxStruct101.a₀ * Real.sqrt AuxStruct101.I * AuxStruct101.x ^ 4 := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hc₀⟩ := aux_sym_10207.MeasureGaloisNs114.sqrt_le_lem_77 (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun h_step_22687 h_step_21470 aux_sym_10075 aux_sym_1105 c B => ?_⟩
  obtain ⟨x₀, hx₀⟩ := hc₀ h_step_22687 h_step_21470 aux_sym_10075 aux_sym_1105 c B
  refine ⟨x₀, fun AuxStruct101 R hx p _ X aux_sym_7894 h_step_4137 => ⟨?_, ?_⟩⟩
  · exact ((R.fld_382 p.1).aux_sym_195.dist_nnreal_eq_zero_lem (R.aux_sym_4493 X aux_sym_7894) (R.aux_sym_4493 X aux_sym_7894)).2.1
  · calc dist ((R.fld_382 p.1).aux_sym_344 (R.aux_sym_4493 X aux_sym_7894)) AuxNs423.o
          = dist ((R.fld_382 p.1).aux_sym_195.aux_sym_344 (R.aux_sym_4493 X aux_sym_7894)) ((R.fld_382 p.1).aux_sym_195.aux_sym_344 0) :=
            congrArg (dist ((R.fld_382 p.1).aux_sym_195.aux_sym_344 (R.aux_sym_4493 X aux_sym_7894))) (R.fld_382 p.1).aux_sym_195.aux_lem_1131.symm
      _ ≤ dist (R.aux_sym_4493 X aux_sym_7894) 0 :=
          ((R.fld_382 p.1).aux_sym_195.dist_nnreal_eq_zero_lem _ _).1.trans
            (aux_sym_6440.dist_le_lem_184 (R.fld_382 p.1).aux_sym_195.aux_sym_1852 _ _)
      _ = aux_sym_2804 (R.aux_sym_4493 X aux_sym_7894) := rfl
      _ ≤ AuxStruct101.a₀ * Real.sqrt AuxStruct101.I * AuxStruct101.x ^ 4 := hx₀ AuxStruct101 R hx X aux_sym_7894 h_step_4137

end aux_sym_10207.AuxNs1123.AuxNs1514
