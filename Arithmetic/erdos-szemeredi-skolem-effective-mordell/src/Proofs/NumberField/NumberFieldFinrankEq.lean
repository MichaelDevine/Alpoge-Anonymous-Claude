module
public import Proofs.NumberField.NumberFieldPlaceFinrank48

public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

private theorem finrank_eq_lem_20 {K : Type} [Field K] [NumberField K] {n : ℕ}
    (x : Fin n → K) (hx : x ≠ 0) :
    aux_decl_372 x = Height.logHeight x / (Module.finrank ℚ K : ℝ) := by
  rw [aux_decl_372, auxDef_2074, Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx]
  rfl

private theorem finrank_eq_of_number_field_lem_3 {K : Type} [Field K] [NumberField K] (a : K) :
    numberFieldDef_78 a = Height.logHeight₁ a / (Module.finrank ℚ K : ℝ) := by
  have h1 : (Fin.cons 1 ![a] : Fin 2 → K) = ![1, a] := rfl
  have aux_sym_8036 : (![1, a] : Fin 2 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  rw [numberFieldDef_78, aux_sym_9179, h1, finrank_eq_lem_20 _ aux_sym_8036, Height.logHeight₁_eq_logHeight,
    Height.logHeight_swap]

theorem aux_lem_2895 : numberFieldFinrankDef_97 :=
  ⟨fun _ _ _ a => finrank_eq_of_number_field_lem_3 a, fun _ _ _ _ x hx => finrank_eq_lem_20 x hx⟩

end aux_sym_5167.AuxNs191.AuxNs380
