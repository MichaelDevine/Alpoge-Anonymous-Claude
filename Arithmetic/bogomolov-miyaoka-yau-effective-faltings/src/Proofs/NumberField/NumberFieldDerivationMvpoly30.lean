module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyNeZero9
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationExists
import Proofs.MvPolynomial.MvpolyFinsetFinsuppEq4

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open NumberField Height Module MvPolynomial

namespace AuxNs455
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : AuxNs455 k r)

private theorem of_derivation_aeval_lem_3 {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (hρ : ∀ i, aeval Z.ξ (ρ i) = 0) (δ : Derivation ℚ Z.K Z.K) :
    aux_sym_5167.AuxNs3151.AuxNs332 ρ Z.ξ (fun l => δ (Z.ξ l)) := by
  refine ⟨Z.aux_ne_zero_lem_1091, fun i => ⟨hρ i, ?_⟩⟩
  rw [← aeval_eq_of_derivation_lem_3, hρ i, map_zero]

private theorem of_aeval_lem_8 {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {deg : ι → ℕ}
    (aux_sym_8921 : ∀ i, (ρ i).IsHomogeneous (deg i)) (hρ : ∀ i, aeval Z.ξ (ρ i) = 0) :
    aux_sym_5167.AuxNs3151.AuxNs332 ρ Z.ξ Z.ξ := by
  refine ⟨Z.aux_ne_zero_lem_1091, fun i => ⟨hρ i, ?_⟩⟩
  have h := congrArg (aeval Z.ξ) (aux_sym_8921 i).sum_X_mul_pderiv
  simpa only [map_sum, map_mul, aeval_X, map_nsmul, hρ i, nsmul_zero] using h

theorem aeval_sum_eq_of_derivation_lem_5 {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {deg : ι → ℕ}
    (hρ : ∀ i, (ρ i).IsHomogeneous (deg i)) (ω : AuxNs2798 ρ) (aux_sym_5944 : ∀ i, aeval Z.ξ (ρ i) = 0)
    (a : Fin ω.g) (b : Fin (r + 1)) (hb : Z.ξ b ≠ 0) (δ : Derivation ℚ Z.K Z.K) :
    Z.aux_sym_198 ω a δ = ∑ l, aeval (fun l' => Z.ξ l' / Z.ξ b) (ω.c a b l) * δ (Z.ξ l / Z.ξ b) := by
  have hg := ω.glue Z.K Z.ξ _ (Z.of_derivation_aeval_lem_3 aux_sym_5944 δ) a b Z.o
  rw [Z.one, one_pow, one_mul] at hg
  have hs := (ω.aux_sym_6958 Z.K Z.ξ Z.ξ (Z.of_aeval_lem_8 hρ aux_sym_5944)).mpr ⟨1, by simp⟩ a b
  have hc : ∀ l, aeval (fun l' => Z.ξ l' / Z.ξ b) (ω.c a b l) =
      aeval Z.ξ (ω.c a b l) / Z.ξ b ^ ω.M := by
    intro l
    rw [eq_div_iff (pow_ne_zero _ hb), mul_comm,
      ← (ω.homogeneous a b l).aeval_eq_of_mvpoly_lem_2]
    rw [show (fun i => Z.ξ b * (Z.ξ i / Z.ξ b)) = Z.ξ from funext fun i => by field_simp]
  have key : ∀ l, aeval Z.ξ (ω.c a b l) / Z.ξ b ^ ω.M * δ (Z.ξ l / Z.ξ b) =
      aeval Z.ξ (ω.c a b l) * δ (Z.ξ l) / Z.ξ b ^ (ω.M + 1) -
        aeval Z.ξ (ω.c a b l) * Z.ξ l * (δ (Z.ξ b) / Z.ξ b ^ (ω.M + 2)) := by
    intro l
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  simp_rw [hc]
  rw [Finset.sum_congr rfl fun l _ => key l, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.sum_mul, hs, zero_mul, sub_zero, hg, mul_div_cancel_left₀ _ (pow_ne_zero _ hb)]
  rfl

end AuxNs455

end AuxNs3019.AuxNs4389
