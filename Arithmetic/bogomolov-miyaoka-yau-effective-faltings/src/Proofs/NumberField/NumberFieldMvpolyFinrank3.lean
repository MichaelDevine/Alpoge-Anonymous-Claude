module
public import Proofs.NumberField.NumberFieldMvpolyFinset5

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs2404.AuxNs3439

open aux_sym_4157 aux_sym_5167.AuxNs1607 IsDedekindDomain NumberField Real Module Height

def numberFieldMvpolyFinrankDef_108 (E C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d n : ℕ, ∃ (G : MvPolynomial (Fin 4) ℤ) (e : ℕ), e ≤ E d n ∧ G.IsHomogeneous e ∧
    ¬ (∑ i, MvPolynomial.X i) ∣ G ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ t : Fin 4 → F, Function.Injective t → MvPolynomial.aeval t G ≠ 0 →
        logHeight (auxDef_12327 t) ≤ idealLogSumDef_2 (auxDef_4462 t) +
          1 / ((n : ℝ) + 1) * sumDef_78 (auxDef_4462 t) + log |(discr F : ℝ)| + (C d n : ℝ)

def auxDef_1291 : Prop :=
  ∀ E C : ℕ → ℕ → ℕ → ℕ, AuxNs3439.numberFieldMvpolyFinrankDef_94 E C → numberFieldMvpolyFinrankDef_108 (fun d n => 4 * E 5 d n) (C 5)

end aux_sym_5167.AuxNs2404.AuxNs3439
