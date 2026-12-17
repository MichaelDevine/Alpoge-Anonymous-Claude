module
public import Proofs.Measure.MeasureZmodDistDefs4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def algHomDef_267 (R : ℕ) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (r : ℕ) : L ≃ₐ[ℚ] L := if r + 1 = R then τ₀ else τ₁

structure AuxNs423 (g : aux_sym_6503) (n R : ℕ) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (ϑ : ℝ) where
  S : ℕ → (L ≃ₐ[ℚ] L) → AuxNs38 g
  l : ℕ → ℕ
  Lw : ℕ → ℕ
  aux_sym_5963 : ∀ r τ' i, (S r τ').φ i = 1
  aux_sym_1246 : ∀ r τ' i, (S r τ').f i ≤ n
  aux_sym_6420 : ∀ τ' i, (S 0 τ').f i = 0
  aux_sym_6851 : ∀ r < R, Real.exp ((Lw r : ℝ) * g.η) ≤ ϑ
  aux_sym_2959 : ∀ r < R, ∀ i, (S (r + 1) (algHomDef_267 R τ₀ τ₁ r)).f i =
    (S r (algHomDef_267 R τ₀ τ₁ r)).f i + if l r ≤ i ∧ i < l r + Lw r then 1 else 0
  fld_2627 : ∀ r < R, ∀ τ', τ' ≠ algHomDef_267 R τ₀ τ₁ r → (S (r + 1) τ').f = (S r τ').f

def AuxNs423.mono {g : aux_sym_6503} {n R : ℕ} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ h_step_43419 : ℝ} (C : AuxNs423 g n R τ₀ τ₁ ϑ) (h : ϑ ≤ h_step_43419) :
    AuxNs423 g n R τ₀ τ₁ h_step_43419 :=
  { C with aux_sym_6851 := fun r hr => (C.aux_sym_6851 r hr).trans h }

end aux_sym_9833.Field.AuxNs305
