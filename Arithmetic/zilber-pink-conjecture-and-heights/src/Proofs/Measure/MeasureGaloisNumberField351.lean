module

public import Proofs.Measure.MeasureGaloisNumberFieldDefs18
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero61
public import Proofs.Measure.MeasureGaloisNumberFieldEq147

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830.AuxNs3726
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869 aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem of_alg_hom_nnreal_lem_28 {w : AuxNs1686 L} {c cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {aux_sym_3172 : ℝ}
    {Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172} {X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → aux_sym_1797 → aux_sym_8728 w.D ω} (hG : AlgHomNnrealCardStruct2 K aux_sym_4014 a Λ X pos ω W) {aux_sym_6369 : aux_sym_788} (hBX : aux_sym_6369.Is (fun o α => X (pos α) o)) (t : κ → ℝ≥0)
    (ht : ∀ α, t α ≤ 1) :
    aux_sym_4646 (w.A.res p.1.P) (fun α o => auxDef_7175 p (X (pos α)) o + auxDef_7175 p (W α) o) t ⊞₂ aux_sym_6369.top (w.A.res p.1.P) =
      aux_sym_4646 (w.A.res p.1.P) (fun α => auxDef_7175 p (W α)) t ⊞₂ aux_sym_6369.top (w.A.res p.1.P) := by
  rw [← AuxNs3556.eq_of_alg_hom_nnreal_lem hG hBX t _ (Or.inl rfl),
    ← AuxNs3556.eq_of_alg_hom_nnreal_lem hG hBX t _ (Or.inr rfl), AuxNs3556.of_alg_hom_nnreal_lem_11 hG hBX t ht]

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830.AuxNs3726
