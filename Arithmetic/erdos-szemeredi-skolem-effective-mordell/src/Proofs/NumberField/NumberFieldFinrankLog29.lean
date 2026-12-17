module
public import Proofs.NumberField.NumberFieldMvpolyPoly69
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly71

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs4487

open NumberField Module Real aux_sym_4157 Height
open AuxNs3019.AuxNs1254 AuxNs3019.AuxNs6255 AuxNs3019.AuxNs2440 AuxNs3019.aux_sym_2892 aux_sym_5167.V.aux_sym_7037

def auxDef_4542 (B : ℕ) : ℕ := B + 10200

def auxDef_5056 (B : ℕ) : ℕ := 136 * (2 * auxDef_4542 B ^ 2 + 10)

def auxDef_1098 (R C : ℕ → ℕ → ℕ) (U : ℕ → ℕ) (B : ℕ) : ℕ :=
  auxDef_9669 (auxDef_4542 B ^ 2) (R (auxDef_4542 B ^ 2) (auxDef_5056 B))
      (C (auxDef_4542 B ^ 2) (auxDef_5056 B) + 10) +
    2 * (2 * auxDef_4542 B) *
      (B + auxDef_11596 (2 * auxDef_4542 B) (U (4 * (4 * (2 * auxDef_4542 B) + 1) ^ 3))) + 1

def auxDef_13558 (R C : ℕ → ℕ → ℕ) (U : ℕ → ℕ) (B : ℕ) : ℕ :=
  B + 2 + auxDef_1098 R C U (B + 2) + 1

def aux_sym_8316 (M t : ℕ) : ℕ := (2 * M + 2) * (t + 1) + (2 * M ^ 2 + 3 * M + 2)

def auxDef_4904 (G : ℕ → ℕ) : ℕ :=
  auxDef_13558 (fun M t => G (aux_sym_8316 M t) + M) (fun M t => G (aux_sym_8316 M t) + 1)
    (fun c => G (c + 2)) (G 7)

def auxDef_2665 {K : Type} [Field K] {M : ℕ} (e e' : Fin M → K) :
    (Fin M ⊕ Fin M) ⊕ (Fin M × Fin M ⊕ Fin M × Fin M) → K :=
  Sum.elim (Sum.elim e e') (Sum.elim (fun p => e p.1 - e p.2) fun p => e' p.1 - e' p.2)

def auxDef_10120 {K : Type} [Field K] {M : ℕ} (e : Fin M → K) (x : K) : Unit ⊕ Fin M → K :=
  Sum.elim (fun _ => x) fun a => x - e a

def auxDef_4734 : Prop :=
  ∀ (G : ℕ → ℕ) (g M : ℕ) (K : Type) [Field K] [NumberField K] (e e' : Fin M → K) (T : Set K),
    auxDef_8823 G → 2 * M ^ 2 + 3 * M + 2 ≤ g → finrank ℚ K ≤ g → (G g + M : ℕ) < T.encard →
      ∃ x ∈ T, (∀ a, x ≠ e a) ∧ numberFieldDef_32 (auxDef_2665 e e') (auxDef_10120 e x) (fun _ _ => 1)
        (1 / ((g : ℝ) + 1) * (∑ j, logHeight₁ (auxDef_2665 e e' j) +
          ∑ l, logHeight₁ (auxDef_10120 e x l)) + (log |(discr K : ℝ)| / (g + 1) + G g))

def numberFieldFinrankDef_101 : Prop :=
  ∀ (M : ℕ) (K : Type) [Field K] [NumberField K] (e e' : Fin M → K) (x : K) (E : ℝ), 0 < M →
    auxDef_10889 e → auxDef_10889 e' → (∀ a, x ≠ e a) →
      numberFieldDef_32 (auxDef_2665 e e') (auxDef_10120 e x) (fun _ _ => 1) E →
        finrank ℚ K * aux_sym_5624 e e' x ≤ E

def auxDef_4005 : Prop :=
  ∀ (G : ℕ → ℕ) (M t : ℕ), 0 < M → auxDef_8823 G →
    numberFieldFinrankLogDef_108 M 2 t (G (aux_sym_8316 M t) + M) (G (aux_sym_8316 M t) + 1)

def auxDef_13935 : Prop := auxDef_4734 → numberFieldFinrankDef_101 → auxDef_4005

def auxDef_10741 : Prop :=
  AuxNs1403 → polyDef_115 → ∀ G : ℕ → ℕ, numberFieldPolyFinrankDef_11 G → polyDef_60 (G 7)

end AuxNs3019.AuxNs4487
