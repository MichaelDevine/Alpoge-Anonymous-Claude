module
public import Proofs.NumberField.NumberFieldPlaceFinrank42
public import Proofs.NumberField.NumberFieldPlaceMatrixEq11

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

theorem aux_lem_12412 : logFinsetDef_2 := by
  refine ⟨fun a h0 hg i => ?_, log_eq_zero_lem_8⟩
  have h1 : a 1 = -a 0 := by omega
  have aux_sym_3246 : ∀ j : Fin 2, (a j).natAbs = (a 0).natAbs :=
    Fin.forall_fin_two.2 ⟨rfl, by rw [h1, Int.natAbs_neg]⟩
  have hd : a i ∣ Finset.univ.gcd a :=
    Finset.dvd_gcd fun j _ => Int.natAbs_dvd_natAbs.1 (by rw [aux_sym_3246 i, aux_sym_3246 j])
  rw [hg] at hd
  exact Int.isUnit_iff_abs_eq.1 (isUnit_of_dvd_one hd)

end aux_sym_5167.AuxNs191.AuxNs380
