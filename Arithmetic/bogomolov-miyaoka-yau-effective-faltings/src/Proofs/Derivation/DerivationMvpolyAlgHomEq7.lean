module
public import Proofs.NumberField.NumberFieldPlaceDerivation5
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq26

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial DerivationMvpolyNs26 IntermediateFieldDerivationNs55 aux_sym_5167.V.AuxNs1561

namespace DerivationMvpolyNs7
variable {t : ℕ}

theorem aux_lem_569 (D : Derivation ℚ (mvpolyLocalizationDef_6 t) (mvpolyLocalizationDef_6 t))
    (hD : ∀ a, (aux_sym_4531 ℚ t).aux_sym_42 a 0 (auxDef_13871 t) D ∈ (algebraMap ℚ (mvpolyLocalizationDef_6 t)).range)
    (l : Fin (t + t + 1)) : ∃ q : ℚ, D (auxDef_13871 t l) = algebraMap ℚ _ q * auxDef_13871 t l := by
  have aux_sym_1515 : ∀ a, ∃ c : ℚ, D (auxDef_2379 t a : mvpolyLocalizationDef_6 t) = algebraMap ℚ _ c * auxDef_2379 t a := by
    intro a
    obtain ⟨c, hc⟩ := hD a
    rw [auxDef_13871, eq_of_derivation_lem_607] at hc
    refine ⟨c, ?_⟩
    rw [hc, mul_comm _ (D _), mul_assoc, inv_mul_cancel₀ (auxDef_2379 t a).ne_zero, mul_one]
  rcases aux_sym_3886 l with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact ⟨0, by simp [auxDef_13871]⟩
  · obtain ⟨c, hc⟩ := aux_sym_1515 a
    exact ⟨c, by simpa only [auxDef_13871, aux_eq_lem_3031] using hc⟩
  · obtain ⟨c, hc⟩ := aux_sym_1515 a
    refine ⟨-c, ?_⟩
    have h0 := (auxDef_2379 t a).ne_zero
    simp only [auxDef_13871, aux_eq_lem_13162]
    rw [Derivation.leibniz_inv, hc, smul_eq_mul, map_neg]
    field_simp

theorem aux_ne_zero_lem_909 (l : Fin (t + t + 1)) : auxDef_13871 t l ≠ 0 := by
  rcases aux_sym_3886 l with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    simp [auxDef_13871, (auxDef_2379 t _).ne_zero]

end DerivationMvpolyNs7

open DerivationMvpolyNs7 in
theorem aux_lem_5612 (t : ℕ) : (aux_sym_4531 ℚ t).auxDef_983 0 (auxDef_13871 t) := by
  intro D hD b l
  obtain ⟨p, hp⟩ := aux_lem_569 D hD l
  obtain ⟨q, hq⟩ := aux_lem_569 D hD b
  have hb := aux_ne_zero_lem_909 (t := t) b
  have key : D (auxDef_13871 t l / auxDef_13871 t b) =
      algebraMap ℚ _ (p - q) * (auxDef_13871 t l / auxDef_13871 t b) := by
    rw [Derivation.leibniz_div, hp, hq, map_sub]
    simp only [smul_eq_mul]
    field_simp
  rw [key]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin ⟨l, rfl⟩)

end AuxNs3019.AuxNs3294
