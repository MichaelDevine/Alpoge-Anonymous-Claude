module
public import Proofs.Measure.MeasureGaloisNumberField378
public import Proofs.Measure.MeasureIntegralGalois16
public import Proofs.Metric.DistLogNnreal11

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def auxDef_6478 {g : aux_sym_6503} {ν : Type} (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (x y : ν) (τ : L ≃ₐ[ℚ] L)
    (lo hi : ℝ) : Prop :=
  ∃ A B : (L ≃ₐ[ℚ] L) → AuxNs38 g, (∀ τ', a (x, τ') = (A τ').aux_sym_3831) ∧ (∀ τ', a (y, τ') = (B τ').aux_sym_3831) ∧
    (∀ τ', τ' ≠ τ → B τ' = A τ') ∧ (∀ i, (A τ).φ i = 1) ∧ auxDef_487 (A τ) (B τ) lo hi

def nnrealDef_74 (w : AuxNs1686 L) (p : aux_sym_360 L) {κ ν : Type} [Fintype κ] {aux_sym_4014 : ν → ℕ} (X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ))
    (pos : κ → ν) (s : κ → ℝ≥0) : (w.aux_sym_195 p).T.toAuxStruct262.X :=
  (w.aux_sym_195 p).aux_sym_344 (aux_sym_4646 w.W (fun α => auxDef_7175 p (X (pos α))) s)

def nnrealDef_53 (w : AuxNs1686 L) (p : aux_sym_360 L) {κ ν : Type} [Fintype κ] {aux_sym_4014 : ν → ℕ} (X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ))
    (pos : κ → ν) (t : κ → ℝ≥0) : (w.A.res p.1.P).M.F :=
  aux_sym_4646 (w.A.res p.1.P) (fun α => auxDef_7175 p (X (pos α))) t

open Classical in
def auxDef_5517 (w : AuxNs1686 L) {κ ν : Type} {aux_sym_4014 : ν → ℕ} (X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)) (pos : κ → ν) {ω : ℕ}
    (W : κ → aux_sym_1797 → aux_sym_8728 w.D ω) : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ) :=
  fun γ => if h : ∃ α, pos α = γ then w.auxDef_6287 1 (X γ) (w.algHomDef_175 1 (W h.choose)) else X γ

end aux_sym_9833.Field.AuxNs305.AuxNs6869
