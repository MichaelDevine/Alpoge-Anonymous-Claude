import Proofs.NumberField.NumberFieldMvpolyAlgHom24
import Proofs.NumberField.NumberFieldMvpolyCardDefs
import Proofs.NumberField.NumberFieldMvpolyMatrix110
import Proofs.NumberField.NumberFieldFinrankLog44
import Proofs.NumberField.NumberFieldPlaceMvpoly134

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439
open aux_sym_5167.V aux_sym_5167.aux_sym_10058 NumberField

namespace AuxNs4113

theorem of_number_field_lem_6 {F : Type} [Field F] [NumberField F] {ι κ : Type} [Fintype ι] [Fintype κ]
    {n s k Q Q₁ : ℕ}
    {J : ℝ} (h : auxDef_7476 F ι κ n s k Q J) (hQ : Q ≤ Q₁) : auxDef_7476 F ι κ n s k Q₁ J := by
  intro z ρ u g τ γ M h1 h2 h3 h4 h5
  refine h z ρ u g τ γ M h1 (fun i => ⟨⟨(h2 i).1.1, fun a => ?_⟩, (h2 i).2⟩) h3 h4 h5
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (aux_sym_349.aux_le_lem_8466 _)).trans ((h2 i).1.2 a)

end AuxNs4113

end aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439
