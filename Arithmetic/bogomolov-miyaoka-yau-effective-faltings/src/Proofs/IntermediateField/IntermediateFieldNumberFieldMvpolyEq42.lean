module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly94

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open NumberField MvPolynomial

namespace AuxNs4373
variable {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ} {ι : Type} [Fintype ι]
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : AuxNs2798 ρ} (h : AuxNs4373 g θ ρ ω)
include h

theorem aux_sym_5582 : IntermediateField.adjoin ℚ {θ} = ⊤ := h.1

theorem aeval_ne_zero_lem_14 :
    ∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ aux_sym_5167.V.aux_sym_7037.aux_sym_388 g μ ∧ aeval (fun _ => θ) μ = 0 :=
  h.2.1

theorem aux_le_lem_9187 : r + 1 ≤ g := h.2.2.2.1

theorem aux_lem_3013 : ω.g ≤ g := h.2.2.2.2.2.1

theorem aux_lem_12398 : ∀ i, ∃ q, aux_sym_5167.V.aux_sym_7037.aux_sym_388 g q ∧ aux_sym_9076 θ q = ρ i :=
  h.2.2.2.2.2.2.1

theorem aux_eq_lem_12386 : ∀ a b l, ∃ q, aux_sym_5167.V.aux_sym_7037.aux_sym_388 g q ∧ aux_sym_9076 θ q = ω.c a b l :=
  h.2.2.2.2.2.2.2

end AuxNs4373

theorem le_of_number_field_lem_80 {r : ℕ} {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F)
    (t : F) (e : ℕ) : 0 ≤ sumDef_48 z t e :=
  finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _

theorem log_le_lem_384 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

end AuxNs3019.AuxNs4389
