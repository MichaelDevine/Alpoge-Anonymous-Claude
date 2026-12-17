module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs14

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

def algHomNnrealDef_11 (w : AuxNs1686 L) {sc : AuxStruct286} {κ : Type} [Fintype κ] {q : κ → ℕ} [∀ α, NeZero (q α)]
    {a : κ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AuxNs3532 sc (q α) (a α)) (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α))
    {Θ : κ → Type} (V : ∀ α, aux_sym_1797 → Θ α) (aux_sym_4990 : w.W.M.F) (s : κ → aux_sym_360 L → ℝ) (p : aux_sym_360 L) : ℝ :=
  (w.aux_sym_195 p).b ((w.algHomNnrealFinsetDef J X ⊞₂ aux_sym_4990) ⊞₂ aux_sym_9505 w.W (fun o α => V α o))
    ((w.aux_sym_195 p).aux_sym_344 (aux_sym_4646 w.W (fun α o => (p.1.ι (w.algHomDef_175 1 (X α) o), V α o)) (fun α => (s α p).toNNReal)))

def expLogCardDef (sc : AuxStruct286) (g : aux_sym_6503) {κ : Type} [Fintype κ] (iA : κ → ℕ) (Θ : κ → Type) [∀ α, Fintype (Θ α)]
    (s : κ → aux_sym_360 L → ℝ) (p : aux_sym_360 L) : ℝ :=
  ∑ α, (s α p * (Real.log (p.1.P : ℕ) + Real.log (Fintype.card (Θ α)) + 3 * g.η) +
    200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) + g.β / sc.T

def nnrealDef_101 (w : AuxNs1686 L) (p : aux_sym_360 L) {κ : Type} [Fintype κ] {N : κ → ℕ} (Y : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (N α))
    (t : κ → ℝ≥0) : w.W.M.F :=
  aux_sym_4646 w.W (fun α o => p.1.ι (w.algHomDef_175 1 (Y α) o)) t

end aux_sym_9833.Field.AuxNs305.AuxNs6869
