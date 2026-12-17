module

public import Proofs.Measure.MeasureGaloisNumberField172
public import Proofs.Measure.MeasureMatrixZmod11
public import Proofs.Measure.MeasureGaloisNumberField77

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace aux_sym_10207.AuxNs214

open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def algHomZmodNnrealDef (w : AuxNs1686 L) (P : Nat.Primes) (n : ℕ) {κ : Type} [Fintype κ] {r : ℕ}
    (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (s : (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n))
    (E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) : (w.A.res P).M.F :=
  w.aux_sym_345.aux_decl_413 P n (fun (ν : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) => A ν.1.1 ν.1.2)
    fun (ν : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) o => AuxNs829.aux_sym_8814 (s ν.2) (fun i => E ((ν.1.1, i), ν.2) o) ν.1.2

open Classical in
def aux_sym_7087 (w : AuxNs1686 L) (ω : AuxNs26) (S : ℝ) (n : ℕ) {κ : Type} [Fintype κ] {r : ℕ} (q : ℕ) [NeZero q]
    (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (s : ∀ P : Nat.Primes, (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n))
    (R B e δ : ℝ) : Prop :=
  ∀ Z : κ × Fin (r + 1) → aux_sym_1797 → aux_sym_8728 w.D q, AuxNs2909 (fun o (ν : κ × Fin (r + 1)) => Z ν o) →
    ∃ y : w.W.M.F, w.IsRat y R B ∧
      ∀ E : (P : Nat.Primes) → (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n),
        (∀ P ∈ ω.S, w.algHomZmodDef_5 P n (aux_sym_358 S) (E P) fun ν => w.algHomDef_175 1 (Z ν)) →
          AuxNs5183 w ω y (fun P => algHomZmodNnrealDef w P n A (s P) (E P)) e δ

def aux_sym_6058 (ω : AuxNs26) (S : ℝ) (n q : ℕ) : Prop := ∀ P ∈ ω.S, ((P : ℕ) : ℝ) ^ n * S ^ 80 ≤ q

def AuxNs6111 (ω : AuxNs26) (n k : ℕ) {N : ℕ} (f : Fin N → ℤ → ℕ) (β₀ h η : ℝ) : Prop :=
  0 < h ∧ 0 < η ∧ 1 ≤ n ∧ k ≤ n ∧ (∀ t, auxDef_10122 β₀ η k (f t)) ∧ β₀ ≤ 1 / 100 ∧ 1 ≤ h ∧
    ∀ P ∈ ω.S, 2 * h ≤ ((P : ℕ) : ℝ)

end aux_sym_10207.AuxNs214
