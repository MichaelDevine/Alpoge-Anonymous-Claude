module
public import Proofs.MvPolynomial.MvpolyMatrixLinearMap

public section

universe u

namespace aux_sym_5167.aux_sym_6953.AuxNs41

open AuxNs5437

private theorem matrix_card_eq_zero_of_finset_lem (hloc : matrixFinsetDef_2.{u})
    (hlift : matrixFinsetDef_4.{u})
    {ι B : Type u} [Fintype ι] [LinearOrder ι] [CommRing B] {C : AuxNs5437 ι B} {j : ℕ}
    {d₀ : ℤ} (hC : C.matrixDef_97 j d₀) {n : ℕ} {m : ℤ}
    {w : Finset ι → Fin (C.rank (j + 1)) → auxDef_7772 ι B} (hn : 1 ≤ n) (hw : AuxNs3712 n w)
    (h_step_16362 : AuxNs4429 (C.aux_decl_169 (j + 1) m) w) (hw0 : C.matrixFinsetDef_11 j w = 0)
    (J : Finset ι) :
    ∃ v : Fin (C.rank (j + 2)) → auxDef_7772 ι B, (J.card ≠ n → v = 0) ∧
      (∀ l, AuxNs6681 J (v l)) ∧ (∀ l, coeffSumDef_3 (C.aux_decl_169 (j + 2) m l) (v l)) ∧
      ((C.diff (j + 1)).map (mvpolyRingHomDef_11 ι B)).mulVec v = w J := by
  by_cases aux_sym_5952 : J.card = n
  · obtain ⟨v, h_step_4865, aux_sym_6589⟩ := hloc ι B C j d₀ hC J (Finset.card_pos.1 (by omega)) m (w J)
      (hw.aux_sym_7447 J) (h_step_16362 J) (congrFun hw0 J)
    obtain ⟨v', h_step_31366, h_step_45337, hv'⟩ := hlift ι B C (j + 1) J m v h_step_4865 (aux_sym_6589 ▸ h_step_16362 J)
    exact ⟨v', fun h => absurd aux_sym_5952 h, h_step_31366, h_step_45337, hv'.trans aux_sym_6589⟩
  · have h_step_54908 : w J = 0 := not_imp_comm.1 (hw.card_eq J) aux_sym_5952
    refine ⟨0, fun _ => rfl, fun l => ?_, fun l => ?_, by simp [h_step_54908]⟩ <;>
      simp [AuxNs6681, coeffSumDef_3]

theorem aux_lem_6892 : auxDef_5229 := by
  intro hloc hlift ι B _ _ _ C j d₀ hC n m w hn hw h_step_16362 hw0
  choose v aux_sym_10642 h_step_4865 h_step_41484 aux_sym_6589 using matrix_card_eq_zero_of_finset_lem hloc hlift hC hn hw h_step_16362 hw0
  exact ⟨v, ⟨fun J aux_sym_5952 => not_imp_comm.1 (aux_sym_10642 J) aux_sym_5952, h_step_4865⟩, h_step_41484, funext aux_sym_6589⟩

end aux_sym_5167.aux_sym_6953.AuxNs41
