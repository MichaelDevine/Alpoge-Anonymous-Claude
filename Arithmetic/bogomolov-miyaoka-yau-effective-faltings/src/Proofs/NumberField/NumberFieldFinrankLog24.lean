import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation6

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open NumberField Module TopologicalSpace aux_sym_5167.AuxNs416
open aux_sym_4157 (aux_sym_8097)

def auxDef_5015 (G : ℕ → ℕ) (n β : ℕ) : ℕ := n + 2 ^ β * (1 + 2 ^ β * G (2 ^ β))

def auxDef_10831 (g j : ℕ) : ℕ := aux_sym_8097 3 (10 ^ 15 * (auxDef_5015 (AuxNs391.aux_sym_6031 0)^[9] g (auxDef_6723 g j) + 1) ^ 5) +
  (aux_sym_8097 3 (aux_sym_4185 g 3) + aux_sym_8097 4 (aux_sym_4185 g 4) + 1)

def logDef_111 : Prop := AuxNs4761 (fun g j _ => auxDef_10831 g j) fun g j d L =>
  auxDef_10831 g j * (d * (1 + Real.log d) ^ auxDef_10831 g j + L)

def numberFieldFinrankLogDef_45 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (K A : V.AuxNs84) (p : ℕ) (D : Fin p → V.AuxNs84),
    K.AuxNs3658 → A.AuxNs6264 → (∀ i, (D i).algHomDef_115) → ∀ ε : ℝ, 0 < ε →
  ∃ (B : ℕ) (Z : Closeds V.X), Z ≠ ⊤ ∧ ∀ (h_step_55577 aux_sym_966 : V.AuxNs5602) (aux_sym_7133 : Fin p → V.AuxNs5602),
    K.numberFieldNormLogDef_8 h_step_55577 → A.numberFieldNormLogDef_8 aux_sym_966 → (∀ i, (D i).numberFieldNormLogDef_8 (aux_sym_7133 i)) →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.AuxStruct13 F), P.pt ∉ Z →
    ∀ (T : Finset (aux_sym_9762 F)) (j : T → Fin p),
      h_step_55577.aux_decl_136 P + (∑ w : T, (aux_sym_7133 (j w) F P w - w.1.aux_sym_4393)) / finrank k F ≤ ε * aux_sym_966.aux_decl_136 P +
        C * ((1 + Real.log (finrank ℚ F)) ^ B + Real.log |(discr F : ℝ)| / finrank ℚ F)

def numberFieldFinrankLogDef_97 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (K D A : V.AuxNs84),
    K.AuxNs3658 → D.algHomDef_115 → A.AuxNs6264 → ∀ ε : ℝ, 0 < ε →
  ∃ (B : ℕ) (Z : Closeds V.X), Z ≠ ⊤ ∧ ∀ (S : Finset (aux_sym_9762 k)) (h_step_55577 aux_sym_7133 aux_sym_966 : V.AuxNs5602),
    K.numberFieldNormLogDef_8 h_step_55577 → D.numberFieldNormLogDef_8 aux_sym_7133 → A.numberFieldNormLogDef_8 aux_sym_966 →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.AuxStruct13 F), P.pt ∉ Z →
    h_step_55577.aux_decl_136 P + aux_sym_7133.aux_decl_136 P ≤ aux_sym_7133.finrankSumDef P S + ε * aux_sym_966.aux_decl_136 P +
      C * Real.log (2 * finrank ℚ F) ^ B * (1 + Real.log |(discr F : ℝ)| / finrank ℚ F)

end aux_sym_5167.V.AuxNs1303
