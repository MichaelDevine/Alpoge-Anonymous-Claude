module
public import Proofs.SchemesCurves.SchemeSettingBombieriLang

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

theorem core_arithmetic_eq_lem_6318 : IsSchemesCurvesEqPred50 := by
  intro h_step_hyp_53914 hDiv h_eq_hyp_862 h_step_hyp_8914 k K _ _ _ _ n m A hA matrix_linear_mem_lem_1702 ω hω q
  obtain ⟨y, polynomial_rings_eq_lem_3176, hgen⟩ := hA.2.2.2 q
  by_cases hex : ∃ p : PrimeSpectrum A, p ≤ q ∧ p.asIdeal.height = 1
  · have key : ∀ p : PrimeSpectrum A, p ≤ q → p.asIdeal.height = 1 →
        ∃ h ∈ IsIdealAbsPrimeExistsPred A p,
          ω = h • (PiTensorProduct.tprod K fun _ => wedgeD k n y : PluriForm k K n m) := by
      intro p hpq hp
      obtain ⟨O, hO, h_step_hyp_61662⟩ := hDiv k K n A hA matrix_linear_mem_lem_1702 p hp
      have hreg := hω O hO
      rw [h_step_hyp_61662] at hreg
      exact h_eq_hyp_862 k K n m A q y polynomial_rings_eq_lem_3176 hgen p hpq ω hreg
    obtain ⟨p₀, h_step_hyp_52838, hp₀⟩ := hex
    obtain ⟨h, -, hh⟩ := key p₀ h_step_hyp_52838 hp₀
    by_cases hW : (PiTensorProduct.tprod K fun _ => wedgeD k n y : PluriForm k K n m) = 0
    · refine ⟨0, Fin.elim0, Fin.elim0, fun a => a.elim0, fun a => a.elim0, ?_⟩
      rw [hh, hW, smul_zero, Finset.univ_eq_empty, Finset.sum_empty]
    · have hmem : h ∈ IsIdealAbsPrimeExistsPred A q := by
        refine h_step_hyp_53914 k K n A hA q h fun p hpq hp => ?_
        obtain ⟨h', hh', h_step_hyp_25444⟩ := key p hpq hp
        have heq : h' = h := smul_left_injective K hW (h_step_hyp_25444.symm.trans hh)
        exact heq ▸ hh'
      refine ⟨1, fun _ => h, fun _ _ => y, fun _ => hmem, fun _ _ i => polynomial_rings_eq_lem_3176 i, ?_⟩
      rw [hh, Fin.sum_univ_one]
  · have core_arithmetic_eq_lem_7230 : ∀ z : K, z ∈ IsIdealAbsPrimeExistsPred A q := fun z =>
      h_step_hyp_53914 k K n A hA q z fun p hpq hp => absurd ⟨p, hpq, hp⟩ hex
    obtain ⟨t, c, z, -, -, hrep⟩ := h_step_hyp_8914 k K n m ω
    exact ⟨t, c, z, fun _ => core_arithmetic_eq_lem_7230 _, fun _ _ _ => core_arithmetic_eq_lem_7230 _, hrep⟩

end Arithmetic2.V.SchemeSetting
