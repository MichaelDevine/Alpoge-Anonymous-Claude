import Proofs.NumberField.NumberFieldPlaceMvpoly23
import Proofs.NumberField.NumberFieldFinrankLogLe7

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField Polynomial aux_sym_5167.D

variable {F : Type} [Field F] [NumberField F]

theorem aux_le_lem_6563 : 1 ≤ aux_sym_7889 F := by
  have hd : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hl := Real.log_nonneg hd
  have hr := aux_le_lem_9731 F
  unfold aux_sym_7889
  nlinarith

theorem aux_le_lem_3711 (G : (AuxStruct153 F)[X]) (α β : F) (lam : AuxStruct153 F) : 0 ≤ numberFieldDef_65 G α β lam := by
  have h₀ : ∀ x : F, 0 ≤ aux_sym_4157.ht x := fun x => by
    unfold aux_sym_4157.ht
    exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have h₁ : ∀ P : AuxStruct153 F, 0 ≤ mvpolyCoeffSumDef P := fun P => by
    unfold mvpolyCoeffSumDef
    exact Finset.sum_nonneg fun _ _ => h₀ _
  have h₂ : 0 ≤ coeffSumDef G := by
    unfold coeffSumDef
    exact Finset.sum_nonneg fun _ _ => h₁ _
  unfold numberFieldDef_65
  linarith [h₀ α, h₀ β, h₁ lam]

end aux_sym_5167.aux_sym_10058
