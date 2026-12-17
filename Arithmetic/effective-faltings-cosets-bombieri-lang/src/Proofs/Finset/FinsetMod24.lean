module
public import Proofs.NumberField.NumberFieldDerivationKaehler

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

theorem aux_lem_8181 : auxDef_1895 := by
  intro h_step_47720 hDiv h_step_5138 h_step_7842 k K _ _ _ _ n m A hA aux_sym_6778 ω hω q
  obtain ⟨y, aux_sym_4921, hgen⟩ := hA.2.2.2 q
  by_cases hex : ∃ p : PrimeSpectrum A, p ≤ q ∧ p.asIdeal.height = 1
  · have key : ∀ p : PrimeSpectrum A, p ≤ q → p.asIdeal.height = 1 →
        ∃ h ∈ subalgebraDef_22 A p,
          ω = h • (PiTensorProduct.tprod K fun _ => wedgeD_2 k n y : PluriFormInternal k K n m) := by
      intro p hpq hp
      obtain ⟨O, hO, h_step_54569⟩ := hDiv k K n A hA aux_sym_6778 p hp
      have hreg := hω O hO
      rw [h_step_54569] at hreg
      exact h_step_5138 k K n m A q y aux_sym_4921 hgen p hpq ω hreg
    obtain ⟨p₀, h_step_46776, hp₀⟩ := hex
    obtain ⟨h, -, hh⟩ := key p₀ h_step_46776 hp₀
    by_cases hW : (PiTensorProduct.tprod K fun _ => wedgeD_2 k n y : PluriFormInternal k K n m) = 0
    · refine ⟨0, Fin.elim0, Fin.elim0, fun a => a.elim0, fun a => a.elim0, ?_⟩
      rw [hh, hW, smul_zero, Finset.univ_eq_empty, Finset.sum_empty]
    · have hmem : h ∈ subalgebraDef_22 A q := by
        refine h_step_47720 k K n A hA q h fun p hpq hp => ?_
        obtain ⟨h', hh', h_step_22505⟩ := key p hpq hp
        have heq : h' = h := smul_left_injective K hW (h_step_22505.symm.trans hh)
        exact heq ▸ hh'
      refine ⟨1, fun _ => h, fun _ _ => y, fun _ => hmem, fun _ _ i => aux_sym_4921 i, ?_⟩
      rw [hh, Fin.sum_univ_one]
  · have aux_sym_3246 : ∀ z : K, z ∈ subalgebraDef_22 A q := fun z =>
      h_step_47720 k K n A hA q z fun p hpq hp => absurd ⟨p, hpq, hp⟩ hex
    obtain ⟨t, c, z, -, -, hrep⟩ := h_step_7842 k K n m ω
    exact ⟨t, c, z, fun _ => aux_sym_3246 _, fun _ _ _ => aux_sym_3246 _, hrep⟩

end aux_sym_5167.V.aux_sym_956
