module
public import Proofs.Scheme.SchemeNumberFieldPlace

@[expose] public section

namespace aux_sym_5167.AuxNs416
open NumberField Module TopologicalSpace

def numberFieldFinrankFinsetDef_19 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (K A : V.AuxNs84) (p : ℕ) (D : Fin p → V.AuxNs84),
    K.AuxNs3658 → A.AuxNs6264 → (∀ i, (D i).algHomDef_115) → ∀ (r : ℕ) (ε : ℝ), 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (h_step_55577 aux_sym_966 : V.AuxNs5602) (aux_sym_7133 : Fin p → V.AuxNs5602),
    K.numberFieldNormLogDef_8 h_step_55577 → A.numberFieldNormLogDef_8 aux_sym_966 → (∀ i, (D i).numberFieldNormLogDef_8 (aux_sym_7133 i)) →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.AuxStruct13 F, P.pt ∉ Z →
    ∀ (T : Finset (aux_sym_9762 F)) (j : T → Fin p),
      h_step_55577.aux_decl_136 P + (∑ w : T, (aux_sym_7133 (j w) F P w - w.1.aux_sym_4393)) / finrank k F ≤ numberFieldFinrankLogDef_100 k F + ε * aux_sym_966.aux_decl_136 P + C

def numberFieldFinrankLogDef_119 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (K A : V.AuxNs84) (p : ℕ) (D : Fin p → V.AuxNs84),
    K.AuxNs3658 → A.AuxNs6264 → (∀ i, (D i).algHomDef_115) → ∀ ε : ℝ, 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (h_step_55577 aux_sym_966 : V.AuxNs5602) (aux_sym_7133 : Fin p → V.AuxNs5602),
    K.numberFieldNormLogDef_8 h_step_55577 → A.numberFieldNormLogDef_8 aux_sym_966 → (∀ i, (D i).numberFieldNormLogDef_8 (aux_sym_7133 i)) → ∀ r : ℕ,
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.AuxStruct13 F, P.pt ∉ Z →
    ∀ (T : Finset (aux_sym_9762 F)) (j : T → Fin p),
      h_step_55577.aux_decl_136 P + (∑ w : T, (aux_sym_7133 (j w) F P w - w.1.aux_sym_4393)) / finrank k F ≤
        ε * aux_sym_966.aux_decl_136 P + C * (1 + Real.log |(discr F : ℝ)|)

def numberFieldFinrankFinsetDef_30 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (K D A : V.AuxNs84),
    K.AuxNs3658 → D.algHomDef_115 → A.AuxNs6264 → ∀ (r : ℕ) (ε : ℝ), 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (S : Finset (aux_sym_9762 k)) (h_step_55577 aux_sym_7133 aux_sym_966 : V.AuxNs5602),
    K.numberFieldNormLogDef_8 h_step_55577 → D.numberFieldNormLogDef_8 aux_sym_7133 → A.numberFieldNormLogDef_8 aux_sym_966 →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.AuxStruct13 F, P.pt ∉ Z →
    h_step_55577.aux_decl_136 P + aux_sym_7133.sumDef_4 P S ≤ numberFieldFinrankLogDef_100 k F + ε * aux_sym_966.aux_decl_136 P + C

def numberFieldFinrankFinsetDef_11 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (K D A : V.AuxNs84),
    K.AuxNs3658 → D.algHomDef_115 → A.AuxNs6264 → ∀ (r : ℕ) (ε : ℝ), 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (S : Finset (aux_sym_9762 k)) (h_step_55577 aux_sym_7133 aux_sym_966 : V.AuxNs5602),
    K.numberFieldNormLogDef_8 h_step_55577 → D.numberFieldNormLogDef_8 aux_sym_7133 → A.numberFieldNormLogDef_8 aux_sym_966 →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.AuxStruct13 F, P.pt ∉ Z →
    h_step_55577.aux_decl_136 P + aux_sym_7133.aux_decl_136 P ≤ aux_sym_7133.finrankSumDef P S + numberFieldFinrankLogDef_100 k F + ε * aux_sym_966.aux_decl_136 P + C

def numberFieldFinrankFinsetDef_27 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (K D A : V.AuxNs84),
    K.AuxNs3658 → D.algHomDef_115 → A.AuxNs6264 → ∀ ε : ℝ, 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (S : Finset (aux_sym_9762 F))
    (h_step_55577 aux_sym_7133 aux_sym_966 : V.AuxNs5602), K.numberFieldNormLogDef_8 h_step_55577 → D.numberFieldNormLogDef_8 aux_sym_7133 → A.numberFieldNormLogDef_8 aux_sym_966 →
  ∃ C : ℝ, ∀ P : V.AuxStruct13 F, P.pt ∉ Z →
    h_step_55577.aux_decl_136 P + (∑ w ∈ S, aux_sym_7133 F P w) / finrank k F ≤ ε * aux_sym_966.aux_decl_136 P + C

end aux_sym_5167.AuxNs416
