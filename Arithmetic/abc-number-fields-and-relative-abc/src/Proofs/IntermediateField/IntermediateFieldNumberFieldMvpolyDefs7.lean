import Proofs.WittVector.WittNumberFieldPlace24
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly139
import Proofs.WittVector.WittMvpolyPoly73
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceDefs10
import Proofs.NumberField.NumberFieldPolyFinrank31

noncomputable section
namespace aux_sym_5167.aux_sym_311
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_4157 V
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

structure AuxStruct121 (E F : Type) [Field E] [Field F] [Algebra E F] (d : ℕ) {φ ζ : Type}
    (z : φ → ζ → F) where
  θ : F
  ε : φ → F
  g : Fin d → E
  a : φ × Option ζ → Fin d → E
  root : θ ^ d + ∑ j, g j • θ ^ (j : ℕ) = 0
  aux_sym_9916 : IntermediateField.adjoin E {θ} = ⊤
  aux_sym_9165 : ∀ f o, o.elim 1 (z f) * ε f = ∑ j, a (f, o) j • θ ^ (j : ℕ)

namespace AuxStruct121
variable {E F : Type} [Field E] [Field F] [Algebra E F] {d : ℕ} {φ ζ : Type} [Fintype φ]
  {z : φ → ζ → F}
  (κ : AuxStruct121 E F d z)
def aux_sym_257 (β : φ → F) (N : ℕ) : F := ∑ f, κ.ε f ^ N / β f
def aux_sym_654 : F := d * κ.θ ^ (d - 1) + ∑ j, κ.g j • ((j : ℕ) * κ.θ ^ ((j : ℕ) - 1))
def aux_sym_5421 (β : φ → F) (N M : ℕ) : E := (Algebra.norm E
    (κ.aux_sym_257 β N) * Algebra.norm E κ.aux_sym_654 ^ M)⁻¹
end AuxStruct121

def AuxNs33 : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F = d →
  (∀ (x : 𝓞 F) (m : ℕ), m ≠ 0 → ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
    ht (y : F) ≤ Real.log m + C * (1 + Real.log |(discr F : ℝ)|)) ∧
  ∀ (x : (F →+* ℂ) → ℂ) (L : ℝ), 0 ≤ L →
      (∀ τ, x (ComplexEmbedding.conjugate τ) = star (x τ) ∧ ‖x τ‖ ≤ 1) →
    ∃ y : F, (∀ τ : F →+* ℂ, ‖τ y - x τ‖ ≤ Real.exp (-L)) ∧ ht y ≤
        L + C * (1 + Real.log |(discr F : ℝ)|)

end aux_sym_5167.aux_sym_311
