module
public import Proofs.Measure.MeasureGaloisNumberField367
public import Proofs.Measure.MeasureGaloisNumberField286
public import Proofs.Measure.MeasureGaloisNumberField343
public import Proofs.Measure.MeasureZmodFinsetIff2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure AlgHomNnrealCardStruct2 {w : AuxNs1686 L} {c cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ) {ν : Type} [Fintype ν]
    [DecidableEq ν] (aux_sym_4014 : ν → ℕ) [∀ γ, NeZero (aux_sym_4014 γ)] (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) {aux_sym_3172 : ℝ}
    (Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172) (X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω]
    (W : κ → aux_sym_1797 → aux_sym_8728 w.D ω) : Prop where
  fld_2660 : aux_sym_3172 ≤ (sc.T ^ 5)⁻¹
  fld_97 : K.algHomNnrealDef_10 aux_sym_4014 a
  card : (Fintype.card ν : ℝ) ≤ aux_sym_5427 ^ 4
  aux_sym_3607 : AuxNs2909 (fun o γ => X γ o)
  aux_sym_1218 : aux_sym_2804 (Λ.aux_sym_283 X) ^ 2 ≤ aux_sym_5427 ^ 6
  inj : Function.Injective pos
  fld_1969 : AuxNs2909 (fun o => ((fun γ => X γ o), (fun α => W α o)))
  dvd : aux_sym_1974 p ∣ ω
  side : ∀ α, (Fintype.card w.D : ℝ) * ω ≤ sc.τ * aux_sym_4014 (pos α) / 4

def nnrealFinsetDef_9 (w : AuxNs1686 L) (p : aux_sym_360 L) {κ : Type} {ω : ℕ} (W : κ → aux_sym_1797 → aux_sym_8728 w.D ω)
    (C : (w.A.res p.1.P).M.F) : Prop :=
  ∃ (n : ℕ) (Γ : Fin n → Type) (f : ∀ i, (κ → aux_sym_8728 w.D ω) → Γ i) (s : Fin n → ℝ≥0),
    C = aux_sym_4518 Finset.univ fun i => s i • aux_sym_9505 (w.A.res p.1.P) (fun o => f i fun α => W α o)

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830
