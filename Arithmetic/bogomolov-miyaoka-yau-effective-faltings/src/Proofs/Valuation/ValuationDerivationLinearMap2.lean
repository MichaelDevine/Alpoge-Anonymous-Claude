import Proofs.Measure.MeasureIntermediateFieldValuationDefs
import Proofs.IntermediateField.IntermediateFieldDerivationKaehlerDefs2

noncomputable section

namespace aux_sym_5167.AuxNs6225

open Module AuxNs6291
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (X : Frame Ω F) (b : Valuation Ω ℝ≥0)

section

variable {S : AuxNs5357 L} (M : AuxStruct121 Ω F S) (P : Finset S.aux_sym_10325)

def auxDef_10379 : Set F := {η | η ∈ X.R 2 0 ∧ aux_sym_5384 X 2 b η ≤ 1 ∧ ∀ β ∈ P, ∃ a ∈ M.AuxStruct4 β, ∃ a' ∈ M.AuxStruct4 β,
  η * M.gen X β ^ 2 = M.par β * a + M.par (S.aux_sym_2786 β) * a'}

structure AuxStruct266 : Prop where
  model : AuxNs6188 X b M
  sub : P ⊆ S.aux_decl_114
  gen : ∀ β : S.aux_sym_10325, ∃ s ∈ X.R 3 0, aux_sym_5384 X 3 b s ≤ 1 ∧ β.2.val (M.red β.1 (s * M.gen X β ^ 3)) ≠ 0
  free : ∀ β ∈ P, ∃ η ∈ X.R 2 0, aux_sym_5384 X 2 b η ≤ 1 ∧
    ∀ β' ∈ P, β'.2.val (M.red β'.1 (η * M.gen X β' ^ 2)) = if β' = β then 1 else 0

end

variable (L) in
def AuxNs5434 {r : ℕ} (ξ : Fin r → F →ₗ[Ω] Ω) (y : ℝ) : Prop := ∀ ε > 0, ∃ (S : AuxNs5357 L) (M : AuxStruct121 Ω F S) (P : Finset S.aux_sym_10325),
  AuxStruct266 X b M P ∧ (2 * aux_sym_2928 Ω F - 2) * drop (aux_sym_156 b (auxDef_10379 X b M P))
    (aux_sym_156 b (auxDef_10379 X b M P) ⊔ fun η => Finset.univ.sup fun a => b (ξ a η)) (X.R 2 0) + 3 * ∑ β ∈ P, M.aux_sym_272 β ≤ y + ε

def AuxNs1184 : Prop := auxDef_6787 fun L Ω F _ _ _ _ _ _ t C => ∀ (r : ℕ) (ξ : Fin r → F →ₗ[Ω] Ω) (d : Derivation ℤ Ω Ω)
  (a : Derivation ℤ F F), d t = 1 → (∀ c, d (algebraMap L Ω c) = 0) → AuxNs1031 d a →
  (∀ η ∈ C.X.R 2 0, (∀ i, ξ i η = 0) → aux_sym_1211 C.X a η = 0) →
    ∀ φ : aux_sym_3292 L t → ℝ, AuxNs46 φ → (∀ b, AuxNs5434 L C.X b.1 ξ (φ b)) → C.aux_sym_5702 ≤ aux_sym_181 φ

end aux_sym_5167.AuxNs6225
