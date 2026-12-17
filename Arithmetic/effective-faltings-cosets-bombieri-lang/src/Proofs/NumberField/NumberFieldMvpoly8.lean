module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation45
public import Proofs.General.AuxLemmas951
import Proofs.MvPolynomial.MvpolyMatrixDet143

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial AuxNs4389
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

@[reducible] def AuxNs3590.aux_sym_4606 (ω : AuxNs3590 ρ) :
    AuxNs2798 fun _ : Unit => (1 : MvPolynomial (Fin (r + 1)) k) where
  M := ω.M
  g := ω.g
  c := ω.c
  homogeneous := ω.homogeneous
  glue _ _ _ _ _ h := absurd (h.2 ()).1 (by simp)
  aux_sym_6958 _ _ _ _ _ h := absurd (h.2 ()).1 (by simp)

theorem AuxNs4373.aux_sym_4606 {g : ℕ} [NumberField k] {θ : k} [Fintype ι] {ω : AuxNs3590 ρ}
    (h : AuxNs4373 g θ ρ ω) : AuxNs4389.AuxNs4373 g θ _ ω.aux_sym_4606 := by
  obtain ⟨h1, h2, -, h4, h5, aux_sym_10106, -, h_step_21241⟩ := h
  refine ⟨h1, h2, ?_, h4, h5, aux_sym_10106, fun _ => ⟨1, aux_sym_5167.V.aux_sym_7037.aux_sym_413 g, map_one _⟩, h_step_21241⟩
  simp only [Fintype.card_unit]
  omega

def auxDef_4840 (G : ℕ → ℕ) (m : ℕ) : ℕ := 4 * (m + 1) ^ 3 * (aux_sym_7037.auxDef_10692 G m + 1)

end AuxNs3019.AuxNs3294
