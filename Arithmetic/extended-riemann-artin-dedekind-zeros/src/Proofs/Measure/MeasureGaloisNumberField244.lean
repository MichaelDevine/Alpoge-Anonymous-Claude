module

public import Proofs.Measure.MeasureGaloisNumberField204

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : AuxNs3964 L)

def finsetDef_11 (σ : ℕ → ℝ) (r : ℕ) {q : ℕ} (X : aux_sym_1797 → aux_sym_8728 E.w.D q) : E.w.W.M.F :=
  aux_sym_4518 (Finset.range r) fun j => (σ j - σ (j + 1)).toNNReal • aux_sym_9505 E.w.W (E.aux_sym_81 (j + 1) X)

def auxDef_6628 (m r q : ℕ) : Prop :=
  E.sc.Y ^ m * (E.Υ : ℝ) ^ 4 ≤ q ∧ E.P ^ r * E.Υ ^ 4 ≤ q ∧ (q * E.Υ ≤ E.top ∨ q = E.top)

open Classical in
def aux_sym_7240 (τ : L ≃ₐ[ℚ] L) (i f : ℕ) : AuxNs2220 L := fun τ' j => if τ' = τ ∧ j = i then f else 0

open Classical in
def algHomDef_224 (σ : ℕ → ℝ) (r : ℕ) (V : (L ≃ₐ[ℚ] L) × ℕ) : AuxNs4072 L :=
  fun τ j k => if (τ, j) = V ∧ k < r then (σ k / (E.A : ℝ)).toNNReal else 0

open Classical in
def algHomDef_114 (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ) (r : ℕ) : AuxNs4072 L :=
  fun τ j k => if j < E.aux_sym_7328 ∧ E.auxDef_12773 (τ, j) = (τ, j) ∧ k < r then (σ (τ, j) k / (E.A : ℝ)).toNNReal else 0

end aux_sym_10207.AuxNs3964

end
