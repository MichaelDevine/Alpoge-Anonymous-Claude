import Proofs.General.AuxLemmas897
import Proofs.Computability.Computable57
import Proofs.Computability.ComputableFinsetSumMem2
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly63
import Proofs.General.AuxLeLemmas62

namespace aux_sym_5167.AuxNs2305.NumberFieldComputableNs

open aux_sym_5167.V.aux_sym_7037

def auxDef_964 (g d : ℕ) : ℕ := aux_sym_1727^[15] (aux_sym_1727^[8] (finsetSumDef_54 E.aux_sym_9577 aux_sym_10515)) (g + d)

theorem aux_lem_10430 {g : ℕ} (hg : 2 ≤ g) (d : ℕ) :
    aux_sym_5167.aux_sym_3096.numberFieldFinrankFinsetDef_22 g d (auxDef_964 g d : ℕ) :=
  aux_sym_5167.aux_sym_3096.aux_lem_20251 aux_sym_5167.aux_sym_3096.aux_sym_7037.aux_lem_5992.aux_lem_13644 hg d

theorem computable_lem_786 : Computable₂ auxDef_964 :=
  (aux_sym_5167.aux_sym_3096.computable_lem_286 (aux_sym_5167.aux_sym_3096.computable_lem_286 aux_sym_5167.aux_sym_3096.aux_sym_7037.computable_lem_262 8) 15).comp
    Primrec.nat_add.to_comp

theorem computable_le_lem_6 :
    ∃ A : ℕ → ℕ → ℕ, Computable₂ A ∧ ∀ g d, 2 ≤ g → aux_sym_5167.aux_sym_3096.numberFieldFinrankFinsetDef_22 g d (A g d) :=
  ⟨auxDef_964, computable_lem_786, fun _ d hg => aux_lem_10430 hg d⟩

theorem aux_lem_23232 : aux_sym_5167.aux_sym_3096.numberFieldMvpolyIdealDef_15 :=
  aux_sym_5167.aux_sym_3096.aux_lem_11442 aux_sym_5167.aux_sym_3096.aux_sym_7037.aux_lem_14312

theorem aux_lem_8845 {g : ℕ} (hg : 2 ≤ g) (d : ℕ) : aux_sym_5167.aux_sym_3096.numberFieldFinrankFinsetDef_22 g d (ack 28 (g + d + 5) : ℕ) := by
  intro F _ _ hd K L _ _ _ _ _ _ _ _ hp hf hgen S hS
  obtain ⟨z, G, h₁, h₂, h₃, h₄, h₅⟩ := aux_lem_10430 hg d F hd K L hp hf hgen S hS
  refine ⟨z, G, h₁, h₂, h₃, h₄, h₅.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 (aux_sym_5167.aux_sym_3096.aux_sym_7037.aux_le_lem_7371 (g + d))) ?_)⟩
  have h₆ : (1 : ℝ) ≤ |(NumberField.discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
  exact add_nonneg (add_nonneg zero_le_one (div_nonneg (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _)
    (Nat.cast_nonneg _))) (Real.log_nonneg h₆)

end aux_sym_5167.AuxNs2305.NumberFieldComputableNs
