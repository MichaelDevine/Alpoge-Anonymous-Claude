module

public import Proofs.Measure.MeasureGaloisNumberField138
public import Proofs.Measure.MeasureGaloisNumberFieldEq
public import Proofs.Galois.GaloisNumberFieldNnreal14

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_10207

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs3919

variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {AuxStruct101 : aux_sym_2318 L β₀ A a c B} {K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105 : ℕ}

theorem aux_le_lem_10458 (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105) (X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q)
    (aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q') (hX : R.auxDef_12946 X aux_sym_7894)
    (hT : ∀ k, AuxNs5212 AuxStruct101.w R.sc' R.aux_sym_2847 R.B' AuxStruct101.aux_sym_3042 (algHomDef_93 AuxStruct101.a₀ (R.S k))) (hA : aux_sym_7570 AuxStruct101.w R.sc' AuxStruct101.aux_sym_3042 AuxStruct101.q) :
    R.auxDef_9476 X = finsetDef_254 R X ⊞₂ finsetDef_433 R X ∧ AuxNs3846 (R.auxDef_9476 X) ∧ 0 ≤ aux_sym_153 R.fld_382 R.supp := by
  haveI := AuxStruct101.fld_337
  have hU : AuxNs2909 fun o k => X k o := by
    have h1 : AuxNs2909 (aux_sym_352 (fun o k => X k o) (fun o b => aux_sym_7894 b o)) := hX
    exact aux_sym_1069.aux_sym_9113 h1
  have hN : ∀ k, AuxNs3846 (R.ℛ.aux_sym_3555 (algHomDef_93 AuxStruct101.a₀ (R.S k)) AuxStruct101.q (X k)) := fun k =>
    R.ℛ.aux_sym_3123 (X k) (hT k) hA (R.aux_lem_7411 hX k)
  have hF : ∀ k, aux_sym_34 (X k) (R.ℛ.aux_sym_3555 (algHomDef_93 AuxStruct101.a₀ (R.S k)) AuxStruct101.q (X k)) := fun k =>
    R.ℛ.fix (X k) (hT k) hA (R.aux_lem_7411 hX k)
  refine ⟨?_, ?_, ?_⟩
  · exact AuxNs205.finset_eq_lem_83 (Γ := fun _ => aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) hU _ hN hF
  · exact AuxNs3715.of_finset_lem_55 AuxStruct101.w _ _ fun k _ => hN k
  · refine Finset.sum_nonneg fun p _ => mul_nonneg ?_ (R.fld_382 p).aux_sym_596
    simp only [Ext.logCardDef_9]
    exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

end AuxNs3919

end aux_sym_10207
