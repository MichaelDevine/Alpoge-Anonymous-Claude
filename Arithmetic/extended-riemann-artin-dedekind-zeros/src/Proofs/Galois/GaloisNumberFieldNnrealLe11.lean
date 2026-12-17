module

public import Proofs.Measure.MeasureGaloisNumberField61

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs3196

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {AuxStruct101 : aux_sym_2318 L β₀ A a c B} {K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105 : ℕ}

theorem aux_sym_3481 (hN : AuxStruct101.N = 0) : 0 ≤ AuxStruct101.D := by
  haveI : IsEmpty (Fin AuxStruct101.N) := by rw [hN]; infer_instance
  obtain ⟨y, hy, -⟩ := AuxStruct101.aux_sym_10807 (fun ν => isEmptyElim ν) (by
    refine ⟨⟨∅, ?_⟩, fun c => ?_⟩
    · intro x x' _
      exact Subsingleton.elim _ _
    · simp only [Fintype.card_pi, Finset.univ_eq_empty, Finset.prod_empty, Nat.cast_one, div_one]
      have hc : ∀ ω : aux_sym_1797, (fun ν : Fin AuxStruct101.N => (isEmptyElim ν : aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) ω) = c :=
        fun ω => Subsingleton.elim _ _
      simp only [hc, eq_self_iff_true, aux_sym_297, Set.setOf_true]
      simp)
  exact (Ext.aux_sym_5700 _ hy.fin).trans hy.ht

end aux_sym_10207.AuxNs3196
