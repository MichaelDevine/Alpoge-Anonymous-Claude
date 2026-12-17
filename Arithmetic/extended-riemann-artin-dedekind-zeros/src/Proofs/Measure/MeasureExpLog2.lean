module
public import Proofs.Measure.MeasureZmodExp8
public import Proofs.Measure.MeasureZmodNnreal19
public import Proofs.General.LogNnrealDefs4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs5455
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

def logDef_54 (η : ℝ) : ℤ := ⌈Real.log 1.8 / η⌉

def AuxNs6111 (η : ℝ) {Λ : Type} (f : Λ → ℤ → ℕ) : Prop :=
  ∀ ℓ (k : ℤ), f ℓ k ≠ 0 → 0 ≤ k ∧ Real.exp ((k + 1) * η) ≤ 1.8

def expDef_78 (c : ℝ) (n : ℕ) (η : ℝ) {Λ : Type} (f : Λ → ℤ → ℕ) : Prop :=
  (∀ ℓ (k : ℤ), 1.4 * (1 - 1 / 400) ≤ Real.exp (k * η) → Real.exp ((k + 1) * η) ≤ 1.4 * (1 + 1 / 400) →
      c * n ≤ f ℓ k) ∧
    ∀ ℓ (k : ℤ), f ℓ k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47

def auxDef_13315 (m : ℕ) {Λ : Type} (f : Λ → ℤ → ℕ) (α : Λ × Fin (m + 1)) : ℤ → ℕ := fun k => f α.1 k + α.2 - m

def auxDef_4878 (m : ℕ) {Λ : Type} (f : Λ → ℤ → ℕ) (α : Λ × Fin (m + 1)) : aux_sym_2427 := aux_sym_2427.aux_decl_583 (auxDef_13315 m f α)

def nnrealDef_224 (h η : ℝ) (m : ℕ) {Λ : Type} (f : Λ → ℤ → ℕ) (α : Λ × Fin (m + 1)) : ℕ → ℝ → ℝ≥0 :=
  (auxDef_4878 m f α).aux_sym_3831 h η

def aux_sym_7643 (m : ℕ) {Λ : Type} (e : ℕ → ℕ) (α : Λ × Fin (m + 1)) : ℕ := 2 ^ e α.2

instance (m : ℕ) {Λ : Type} (e : ℕ → ℕ) (α : Λ × Fin (m + 1)) : NeZero (aux_sym_7643 m e α) :=
  ⟨pow_ne_zero _ two_ne_zero⟩

def logCardSumDef_2 (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] (f : Λ → ℤ → ℕ) (e : ℕ → ℕ) (E : ℝ) : ℝ :=
  h * ∑ α : Λ × Fin (m + 1), aux_sym_2427.wt (auxDef_4878 m f α) η m 0 (logDef_54 η) * e α.2 * Real.log 2 +
    h * Fintype.card (Λ × Fin (m + 1)) * E

abbrev sqrtCardDef_2 (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (f : Λ → ℤ → ℕ) (e : ℕ → ℕ) (E ρ o ε : ℝ) : Type :=
  AuxStruct23 w sc h η (auxDef_4878 m f) (aux_sym_7643 m e) (logCardSumDef_2 h η m f e E)
    (ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)))) o ε

abbrev nnrealDef_42 (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (f : Λ → ℤ → ℕ) (e : ℕ → ℕ) (A : ℝ≥0) (D R o ε : ℝ) : Type :=
  AuxStruct23 w sc h η (nnrealDef_179 A (auxDef_4878 m f)) (aux_sym_7643 m e) D R o ε

def auxDef_14228 (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (f : Λ → ℤ → ℕ) (e : ℕ → ℕ) (E ρ o ε lo U δ : ℝ) : Prop :=
  ∃ S : sqrtCardDef_2 w sc h η m f e E ρ o ε, aux_sym_7357.AuxNs6750 sc (nnrealDef_224 h η m f) S.y lo U δ

end aux_sym_10207.AuxNs5455
